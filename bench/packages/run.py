"""run.py NAME=CLASSPATH_FILE...: the code that each compiler makes of the programs, in every layout (README.md).

Checks that all layouts of a program print the same, and prints instructions, cycles (the least of five runs) and the bytes
of code. TMPDIR says where the files go, PROGRAMS which programs to take."""
import concurrent.futures, os, subprocess as sp, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
compilers = dict(a.split('=') for a in sys.argv[1:])
streams = {'numbers': '10000\n20\n', 'records': '100000\n5\n', 'series': '100000\n5\n'}
others = {'median_filter': 'imaging', 'points': 'runtime', 'rbset': 'runtime', 'rstr': None}
inputs = streams | {p: open(f'{here}/../{d}/{p}.input').read() if d else 'x\n' for p, d in others.items()}
programs = os.environ.get('PROGRAMS', ' '.join(inputs)).split()


def fixed(c, *args):
    r = sp.run(['java', '-Xss64m', '-cp', open(compilers[c]).read().strip(), 'fixed.Main', *args], capture_output=True, text=True)
    assert r.returncode == 0, (c, args, r.stderr[-2000:])


def build(at, c, p):
    d = f'{at}/{c}/{p}'; lock = ('--lock', f'{d}/lock')
    fixed(c, 'ship', f'{d}/one/src.fixed', '-o', f'{d}/one.exe', *lock)
    fixed(c, 'compile', f'{d}/own-src', '-o', f'{d}/own'); fixed(c, 'compile', f'{d}/run-src', '-o', f'{d}/run')
    fixed(c, 'link', f'{d}/run', f'{d}/own', '-o', f'{d}/own.exe', *lock)
    if p in streams:
        fixed(c, 'compile', f'{d}/app-src', '-o', f'{d}/app'); fixed(c, 'link', f'{d}/app', f'{at}/{c}/lib', '-o', f'{d}/lib.exe', *lock)


def run(exe, p):
    r = sp.run(['perf', 'stat', '-x,', '-e', 'instructions:u,cycles:u', exe], input=inputs[p], capture_output=True, text=True, check=True, env={**os.environ, 'FIXED_RT_LANES': '1'})
    return r.stdout, *(int(l.split(',')[0]) for l in r.stderr.splitlines() if ':u,' in l)


with tempfile.TemporaryDirectory(prefix='fixed-packages-') as at:
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda c: sp.run([sys.executable, f'{here}/layouts.py', f'{at}/{c}'], check=True), compilers))
        list(pool.map(lambda c: fixed(c, 'compile', f'{at}/{c}/lib-src', '-o', f'{at}/{c}/lib'), compilers))
        list(pool.map(lambda cp: build(at, *cp), [(c, p) for c in compilers for p in programs]))
    print('program', 'layout', 'compiler', 'instructions', 'cycles', 'code', sep='\t')
    for p in programs:
        said = set()
        for layout in ('one', 'own', 'lib')[:3 if p in streams else 2]:
            for c in compilers:
                exe = f'{at}/{c}/{p}/{layout}.exe'; runs = [run(exe, p) for _ in range(5)]; said |= {r[0] for r in runs}
                code = sp.run(['size', exe], capture_output=True, text=True, check=True).stdout.split('\n')[1].split()[0]
                print(p, layout, c, min(r[1] for r in runs), min(r[2] for r in runs), code, sep='\t')
        assert len(said) == 1, (p, said)
