#!/usr/bin/env python3
"""Test families against MPFR with their own tests, tests/ext_<func>.c (tests/ext.h).

    tools/check_ext.py [--c DIR] [FUNC...]      (default: c/, every tests/ext_*.c)

Compiles DIR (a whole library: c/, or what tools/mini_emit.py wrote) with FMA and without, links each
test, and tests/exports.c (every public name of mathri_special.h against the program it runs), to both and
runs them, as many at once as there are CPUs. CC and CFLAGS (default
`-O2 -march=native`) as in c/Makefile; MPFR_PREFIX as in tools/check_c.py.
"""
import concurrent.futures
import os
import shlex
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checklib import mpfr_prefix  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent


def main():
    a = sys.argv[1:]
    src = ROOT / 'c'
    if a[:1] == ['--c']:
        src, a = Path(a[1]).resolve(), a[2:]
    tests = [ROOT / f'tests/ext_{f}.c' for f in a] or sorted((ROOT / 'tests').glob('ext_*.c'))
    cc = shlex.split(os.environ.get('CC') or 'cc')
    flags = shlex.split(os.environ.get('CFLAGS') or '-O2 -march=native')
    base = [*cc, *flags, '-std=c99', '-D_GNU_SOURCE', '-ffp-contract=off', '-frounding-math', '-Wall', '-Wno-psabi', '-DMATHRI_IMPLS=1', f'-I{src}']
    mpfr = mpfr_prefix()
    out = ROOT / 'build' / 'ext' / src.name
    n = os.cpu_count() or 1
    files, hdrs = [], [*src.glob('*.h')]
    for d in (src, src / 'special'):
        files += [f for f in [d / 'impls.c', *d.glob('impl/*.c'), *d.glob('shared/*.c'), *d.glob('table/*.c')]
                  if f.exists()]
        hdrs += [*d.glob('inline/*.h'), *d.glob('internal.h')]
    hdr = max(h.stat().st_mtime for h in hdrs)
    bad = 0
    with concurrent.futures.ThreadPoolExecutor(n) as ex:
        def run(cmd):
            return subprocess.run([str(c) for c in cmd], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        libs, jobs = {}, []
        for v, extra in (('fma', []), ('nofma', ['-DMATHRI_NO_FMA'])):
            d = out / v
            d.mkdir(parents=True, exist_ok=True)
            # objects of another compiler or other flags are not reused
            stamp, line = d / 'command', shlex.join([*base, *extra])
            if not stamp.exists() or stamp.read_text() != line:
                for o in d.glob('*.o'):
                    o.unlink()
                stamp.write_text(line)
            objs = []
            for f in files:
                o = d / ('_'.join(f.relative_to(src).with_suffix('.o').parts))
                objs.append(o)
                if not (o.exists() and o.stat().st_mtime > max(f.stat().st_mtime, hdr)):
                    jobs.append([*base, *extra, '-c', f, '-o', o])
            libs[v] = (d, extra, objs)
        for cmd, p in zip(jobs, ex.map(run, jobs)):
            if p.returncode:
                sys.exit(f'{shlex.join(map(str, cmd))}\n{p.stdout}')
        links, exes = [], []
        for v, (d, extra, objs) in libs.items():
            lib = d / 'libmathri.a'
            lib.unlink(missing_ok=True)
            for i in range(0, len(objs), 500):
                subprocess.run(['ar', 'rcs', lib, *objs[i:i + 500]], check=True)
            for t in tests:
                e = d / t.stem
                links.append([*base, *extra, f'-I{mpfr}/include', t, lib, '-o', e, f'-L{mpfr}/lib', '-lmpfr', '-lgmp', '-lm'])
                exes.append((f'{t.stem} ({v})', [e]))
            e = d / 'exports'
            links.append([*base, *extra, '-DMATHRI_TEST_SPECIAL=1', ROOT / 'tests/exports.c', lib, '-o', e, '-lm'])
            exes.append((f'exports ({v})', [e, '2000']))
        built = []
        for exe, p in zip(exes, ex.map(run, links)):
            if p.returncode:
                print(f'{exe[0]}: FAILED to compile\n{p.stdout}', end='', flush=True)
                bad += 1
            else:
                built.append(exe)
        exes = built
        for (name, _), p in zip(exes, ex.map(run, [e for _, e in exes])):
            print(f'{name}: {"ok" if p.returncode == 0 else "FAILED"}\n{p.stdout}', end='', flush=True)
            bad += p.returncode != 0
    sys.exit(bad != 0)


main()
