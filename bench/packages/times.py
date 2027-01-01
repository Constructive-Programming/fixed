"""times.py OUT ROUNDS NAME=CLASSPATH_FILE...: times of compiles and links after real edits, a row for each sample (README.md).

Each compiler is one warm JVM, or with FRESH=1 a new one for each step. They take turns, in an order that changes with the
round, and the first WARM rounds are not written. An edit puts a number that was never used into one source and changes the
answer, so work of an earlier edit cannot pass. After each link the program must print what the same sources print as one
unit, built for development by the first compiler. `made` is the number of files that a link added to what it keeps."""
import hashlib, os, re, shutil, signal, statistics, subprocess as sp, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
out, rounds, compilers = sys.argv[1], int(sys.argv[2]), dict(a.split('=') for a in sys.argv[3:])
warm, cpus, fresh = int(os.environ.get('WARM', 3)), os.environ.get('CPUS', '0-3'), 'FRESH' in os.environ
streams, others = ('numbers', 'records', 'series'), {'median_filter': 'imaging', 'points': 'runtime', 'rbset': 'runtime', 'rstr': None}
programs = os.environ.get('PROGRAMS', ' '.join([*streams, *others])).split()
inputs = {p: '1000\n3\n' for p in streams} | {p: open(f'{here}/../{d}/{p}.input').read() if d else 'x\n' for p, d in others.items()}

# where an edit goes, and what it writes for edit k: in the library (`range` and `take`), in the functions of a program, in `main`
LIB = [(r'Step\.Emit\(i, build', lambda m, k: f'Step.Emit(i.wrappingAdd({k}), build'), (r'Stream\.unfold\(\(n, s\), (?=\(p, build\) ->\n        let \(left, t\) = p\n        if left == 0: Step\.Done\n        else:\n            match)', lambda m, k: f'Stream.unfold((n.wrappingAdd({k}), s), ')]
number = lambda pattern: [(pattern, lambda m, k: m[1] + str(int(m[2]) + k))]
OWN = {'numbers': number(r'(wrappingMul\()(3)(?=\)\)\n        \|> fold)'), 'records': number(r'(== "4096": 1 else: )(2)'), 'series': [(r'acc\.wrappingAdd\(x\)\)$', lambda m, k: f'acc.wrappingAdd(x.wrappingAdd({k})))')],
       'median_filter': number(r'(y \* 31\) % )(\d+)'), 'points': number(r'(i % )(\d+)'), 'rbset': [(r'(?<=fn has\(t: Set, x: u64\) -> bool =\n    )(?=t\.para)', lambda m, k: f'if x < {3 * 97 * k}: false else: ')], 'rstr': number(r'(i % )(\d+)')}
MAIN = {p: number(r'(fold\()(\d+)(?=, \((?:acc|c), (?:r|_|q)\))') for p in programs} | {'rstr': number(r'(, )(\d+)(?=\)\.show\(\)\))'), 'median_filter': [(r'readSize\(\)(?=\))', lambda m, k: f'readSize() + {k}')]}


def serve(classpath):
    java = ['taskset', '-c', cpus, 'java', '-XX:ActiveProcessorCount=4', '-Xss64m', '-Xmx3g', '-cp', open(classpath).read().strip(), f'{here}/Serve.java']
    return sp.Popen(java, stdin=sp.PIPE, stdout=sp.PIPE, stderr=sp.DEVNULL, text=True)


def ask(c, *args):
    vm = serve(compilers[c]) if fresh else running[c]
    vm.stdin.write('\t'.join(args) + '\n'); vm.stdin.flush()
    signal.alarm(300); ms, code = vm.stdout.readline().split(); signal.alarm(0)
    if fresh: vm.stdin.close(); vm.wait()
    assert code == '0', (c, args)
    return float(ms)


def put(source, edit, k):
    """Writes `source` with edit `k` in place of any earlier one."""
    text = pristine.setdefault(source, open(source).read())
    for pattern, new in edit:
        text, n = re.subn(pattern, lambda m: new(m, k), text, flags=re.M); assert n == 1, (source, pattern, n)
    open(source, 'w').write(text)


def answer(exe, p): return sp.run([exe], input=inputs[p], capture_output=True, text=True, check=True, timeout=60).stdout


def whole(package, client, p):
    """What the two sources print as one unit."""
    lines = [l.removeprefix('pub ') for s in (package, client) for l in open(s).read().split('\n')]
    uses = dict.fromkeys(l for l in lines if l.startswith('use ') and not re.match(r'use (stream|pipes|kernel)\.', l))
    unit = f'{at}/whole-{p}'
    open(f'{unit}.fixed', 'w').write('\n'.join([*uses, *(l for l in lines if not l.startswith('use '))]))
    ask(first, 'ship', f'{unit}.fixed', '-o', f'{unit}.exe', '--dev', '--lock', f'{unit}.lock')
    return answer(f'{unit}.exe', p)


def files(d): return {n: hashlib.sha256(open(f'{d}/{n}', 'rb').read()).hexdigest() for n in ('interface.json', 'body.json', 'package.ll')}
def kept(d): return set(os.listdir(f'{d}/link')) if os.path.isdir(f'{d}/link') else set()
def source(d): return f'{d}-src/src.fixed'


def timed(r, p, step, args, before=lambda c: None, after=lambda c: ''):
    order = list(compilers); k = r % len(order)
    for c in order[k:] + order[:k]:
        before(c); ms = ask(c, *args(c)); made = after(c)
        if r >= 0: print(r, p, step, c, f'{ms:.2f}', made, sep='\t', file=rows, flush=True)


def layout(r, p, kind, package, client, packageEdit, clientEdit):
    """One round of a package and its client, whose folders `package(c)` and `client(c)` give."""
    global edits
    seen = answers.setdefault((p, kind), {}); texts = {}
    def compiled(step, of, edit, other, k, new=True):
        was = {}
        def before(c): was[c] = files(of(c)) if os.path.isdir(of(c)) else None, files(other(c)) if os.path.isdir(other(c)) else None; put(source(of(c)), edit, k)
        def after(c):
            assert was[c][1] is None or files(other(c)) == was[c][1], ('the other package changed', c, p)
            assert was[c][0] is None or files(of(c))['package.ll'] != was[c][0]['package.ll'], ('the same code', c, p, step)
            return ''
        timed(r, p, f'{kind} {step}: compile', lambda c: ('compile', f'{of(c)}-src', '-o', of(c)), before, after)
    def linked(step, *flags, before=lambda c: None):
        had = {}
        def prepare(c): before(c); had[c] = kept(client(c))
        def right(c):
            key = open(source(package(c))).read(), open(source(client(c))).read()
            if key not in seen: seen[key] = whole(source(package(c)), source(client(c)), p); assert list(seen.values()).count(seen[key]) == 1, ('an answer seen before', p, kind)
            assert answer(f'{at}/{c}/{p}/{kind}.exe', p) == seen[key], (c, p, kind, step)
            return len(kept(client(c)) - had[c])
        timed(r, p, f'{kind} {step}: link', lambda c: ('link', client(c), package(c), '-o', f'{at}/{c}/{p}/{kind}.exe', '--lock', f'{at}/{c}/{p}/lock', *flags), prepare, right)
    k = edits; edits += 4
    compiled('both edited, package', package, packageEdit, client, k); compiled('both edited, client', client, clientEdit, package, k); linked('both edited')
    linked('nothing edited')
    compiled('client edited', client, clientEdit, package, k + 1); linked('client edited')
    compiled('package edited', package, packageEdit, client, k + 2); linked('package edited')
    compiled('package edit undone', package, packageEdit, client, k); linked('package edit undone')
    compiled('public function added', package, [*packageEdit, (r'\Z', lambda m, k: f'\npub fn added{k}(n: u64) -> u64 = n.wrappingAdd({k})\n')], client, k + 3); linked('public function added')
    linked('nothing kept', before=lambda c: shutil.rmtree(f'{client(c)}/link', ignore_errors=True))
    linked('for development', '--dev')


def ships(r, p):
    global edits
    d = lambda c: f'{at}/{c}/{p}/one/src.fixed'
    for step, flags in (('one unit edited: ship', ()), ('one unit edited: ship --dev', ('--dev',))):
        edits += 1
        timed(r, p, step, lambda c: ('ship', d(c), '-o', f'{at}/{c}/{p}/one.exe', '--lock', f'{at}/{c}/{p}/lock', *flags), lambda c: put(d(c), OWN[p], edits))


first = next(iter(compilers))
running = {} if fresh else {c: serve(f) for c, f in compilers.items()}
pristine, answers, edits = {}, {}, 1
with tempfile.TemporaryDirectory(prefix='fixed-packages-') as at, open(out, 'w') as rows:
    print('round', 'program', 'step', 'compiler', 'ms', 'made', sep='\t', file=rows)
    for c in compilers: sp.run([sys.executable, f'{here}/layouts.py', f'{at}/{c}'], check=True)
    for r in range(-warm, rounds):
        for p in programs:
            ships(r, p)
            if p in streams: layout(r, p, 'lib', lambda c: f'{at}/{c}/lib', lambda c: f'{at}/{c}/{p}/app', LIB, OWN[p])
            layout(r, p, 'own', lambda c: f'{at}/{c}/{p}/own', lambda c: f'{at}/{c}/{p}/run', OWN[p], MAIN[p])
        print('round', r, 'edits', edits, 'answers', sum(map(len, answers.values())), flush=True)
    for vm in running.values(): vm.stdin.close()
