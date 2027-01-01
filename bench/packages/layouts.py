"""layouts.py OUT: writes the programs of this folder in their layouts under OUT (README.md)."""
import json, os, re, sys

out = sys.argv[1]
here = os.path.dirname(os.path.abspath(__file__))
repo = os.path.normpath(f'{here}/../..')
src = f'{repo}/compiler/src/main/resources/stdlib/stream.fixed'

def put(d, text, name='src.fixed', pkg=None, deps={}):
    os.makedirs(f'{out}/{d}', exist_ok=True)
    open(f'{out}/{d}/{name}', 'w').write(text)
    if pkg:
        json.dump({'format': 'fixed-package-manifest', 'version': 1, 'name': pkg, 'versionLabel': '0.1.0', 'sources': [name],
                   'dependencies': {k: os.path.abspath(f'{out}/{v}') for k, v in deps.items()}}, open(f'{out}/{d}/fixed.json', 'w'))

# the library as a package: what a program can name is public, and the names of the others lose their `$`
lib = '\n'.join(l if re.match(r'(rec )?fn \$', l) else re.sub(r'^((rec )?fn|data|codata) ', r'pub \1 ', l) for l in open(src).read().split('\n')).replace('$', '')
put('lib-src', lib, pkg='stream'); main = open(f'{here}/main.txt').read()
for f in sorted(os.listdir(f'{here}/pipelines')):
    n = f[:-6]; p = open(f'{here}/pipelines/{f}').read()
    unit = lambda s: re.sub(r'^(use .*)$', r'use std.io.Console\n\1', p, count=1, flags=re.M).replace('STREAM', s).replace('PUB ', '') + main
    put(f'{n}/one', unit('std.stream'))
    put(f'{n}/app-src', unit('stream'), pkg='app', deps={'stream': 'lib'})
    put(f'{n}/own-src', lib + '\n' + re.sub(r'^use .*\n', '', p, flags=re.M).replace('PUB ', 'pub '), pkg='pipes')
    put(f'{n}/run-src', 'use std.io.Console\nuse pipes.{checksum}\n' + main, pkg='app', deps={'pipes': f'{n}/own'})

# a program of another folder, its functions in a package of their own
for n, f in (('median_filter', 'bench/imaging'), ('points', 'bench/runtime'), ('rbset', 'bench/runtime'), ('rstr', 'bench/comparison/placement')):
    text = open(f'{repo}/{f}/{n}.fixed').read(); at = text.index('\nfn main()'); main = text[at:]
    kernel = text[:at].replace('use std.io.Console\n', '')
    drop = re.compile(r'^(//.*\n)*data Parsed(.*\n)+?(?=fn parse)|^fn parse.*\n|^(// The sizes?:.*\n)?fn readSize\(\).*\n', re.M); kernel = drop.sub('', kernel)
    own = '' if 'readSize' not in text else 'fn readSize() -> u64 with Console + Decode = u64.parse(Console.readLine()).fold((n) -> n, (_) -> 0)\n' 
    if n == 'median_filter': # what the kernel proves of an image's sides is not in its interface: one function of a number
        kernel += main.replace('fn main() -> () with Console + Decode +', 'fn misfit(n: u64) -> f64 with').replace('readSize()', 'n').replace('Console.printLine(sum.show())', 'sum')
        main = '\nfn main() -> () with Console + Decode + Overflow + DivideByZero + Rounding = Console.printLine(misfit(readSize()).show())\n'
    names = [x for x in re.findall(r'^(?:rec )?(?:fn|data|type|let) (\w+)', kernel, re.M) if re.search(rf'\b{x}\b', main)]
    kernel = re.sub(r'^((?:rec )?fn|data|type|let) (\w+)', lambda m: ('pub ' if m[1] in ('data', 'type') or m[2] in names else '') + m[0], kernel, flags=re.M)
    put(f'{n}/one', text); put(f'{n}/own-src', kernel, pkg='kernel')
    put(f'{n}/run-src', f'use std.io.Console\nuse kernel.{{{", ".join(names)}}}\n\n' + own + main, pkg='app', deps={'kernel': f'{n}/own'})
