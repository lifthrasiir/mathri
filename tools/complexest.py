#!/usr/bin/env python3
"""Estimated cycles of the complex functions on the Apple M4 and the Ryzen 7 9700X, without the hardware.

    tools/complexest.py csqrt_pe2 ccosf_pe0                  the public names mathri_<name> of c/
    tools/complexest.py --log --mode RD casin_pe4            as the options of tools/m4est.py
    tools/complexest.py --new x.c csqrt_pe2                  with x.c in place of c/complex/csqrt.c
    tools/complexest.py --cpu m4 --c DIR csqrt_pe2           one machine; another tree

What tools/m4est.py and tools/zen5est.py are for the real functions, with their models and set-up: inputs as tests/bench_table.c
draws them for complex functions, the latency chained through both parts. The measured cells beside the estimates are of docs/timings.
The same warnings hold: it is for comparing designs, and differences under 10% are none.
"""
import argparse, csv, random, re, struct, subprocess, sys, tempfile
from multiprocessing import Pool
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if not sys.prefix.startswith(str(ROOT)) and (ROOT / '.venv/bin/python').exists():
    sys.exit(subprocess.call([str(ROOT / '.venv/bin/python'), __file__, *sys.argv[1:]]))
sys.path.insert(0, str(ROOT / 'tools'))
import m4est, zen5est                                                                           # noqa: E402
from estlib import HALF_PI, TIMINGS, Range, draw                                                 # noqa: E402

CPUS = {'m4': ('apple-m4', m4est, m4est.m4cyc, {'RN': 0, 'RU': 1, 'RD': 2, 'RZ': 3}, 320),
        'zen5': ('ryzen-9700x', zen5est, zen5est.zen5cyc, {'RN': 0, 'RD': 1, 'RU': 2, 'RZ': 3}, 240)}

SRC = '''#include "mathri_complex.h"
#define CX(a,b) (((union { T p[2]; T _Complex z; }){{(a),(b)}}).z)
typedef T V_ __attribute__((vector_size(16)));typedef I M_ __attribute__((vector_size(16)));
static inline __attribute__((always_inline)) T dep(T y,M_ m){V_ v={y};return((V_)((M_)v&m))[0];}
__attribute__((noinline)) void T_(const T*a,const T*b,T _Complex*o,long n){for(long i=0;i<n;i++)o[i]=F(CX(a[i],b[i]));}
__attribute__((noinline)) void L_(const T*a,const T*b,T _Complex*o,long n){T _Complex y=0;M_ m={0};__asm__("":"+m"(m));
for(long i=0;i<n;i++)y=F(CX(a[i]+dep(__real__ y,m),b[i]+dep(__imag__ y,m)));*o=y;}
int main(int c,char**v){void*volatile p[]={(void*)T_,(void*)L_};return p[c]!=0;}
'''


def library(est, c, fam, new):
    """The objects of the function and of the real programs it reaches."""
    lib = est.tree(c)
    src = Path(new or lib.c / 'complex' / f'{fam}.c'); text = src.read_text(encoding='utf-8')
    todo, seen, objs = [(src, text)], {src}, []
    at = {'mathri_' + ('tab_' if t == 'table' else '') + s.stem: s for t in ('shared', 'table', 'inline') for s in (lib.c / t).glob('*.[ch]')}
    impl = {}   # the files of a program or a public name
    for s in (lib.c / 'impl').glob('*.c'):
        t = s.read_text(encoding='utf-8')
        for n in {s.stem, *(f'{f}_{a}' for f, a in re.findall(r'^MATHRI_THUNK\w*\((\w+), (\w+), ', t, re.M))}: impl.setdefault(n, []).append(s)
    while todo:
        s, t = todo.pop()
        if s.suffix == '.c': objs.append(s)
        for n in set(re.findall(r'\bmathri_\w+', t)):
            r = at.get(n) or at.get(re.sub(r'_x\d+$', '', n)); k = re.sub(r'^mathri_(impl_)?|__\w+$|_any$', '', n)
            for r in [r] if r else impl.get(k, []):
                if r not in seen: seen.add(r); todo.append((r, r.read_text(encoding='utf-8')))
    out = lib.out / 'complex'; out.mkdir(parents=True, exist_ok=True); done = []
    newest = max(p.stat().st_mtime for g in ('*.h', 'inline/*.h') for p in lib.c.glob(g))
    lib.flags = [f for f in lib.flags if f != '-DMATHRI_IMPLS=1'] + ['-I', str(lib.c / 'complex')]
    jobs = []
    for s in objs:
        o = out / ('new.o' if s == src and new else '_'.join(s.relative_to(lib.c).with_suffix('.o').parts)); done.append(str(o))
        if s == src and new or not o.exists() or o.stat().st_mtime < max(newest, s.stat().st_mtime): jobs.append((s, o))
    with Pool() as p:
        for e in p.imap_unordered(lib.compile, jobs):
            if e: sys.exit(e)
    return lib, done


def estimate(job):
    cpu, name, lib, objs, log, mode = job; _, est, sim, modes, n = CPUS[cpu]; cyc = m4est.m4cyc
    fam = name.rsplit('_', 1)[0]; f32 = fam.endswith('f'); inf = float('inf')
    try:
        with tempfile.TemporaryDirectory() as d:
            c, elf = Path(d) / 'd.c', Path(d) / 'e'; c.write_text(SRC)
            cyc._run([*lib.cc, *lib.flags, '-O3', '-w', '-fno-builtin', '-static', '-DF=mathri_' + name, '-DT=' + ('float' if f32 else 'double'),
                      '-DI=' + ('int' if f32 else 'long long'), '-I', str(lib.c), str(c), *objs, '-lm', '-o', str(elf)])
            emu = sim.Emulator(elf); emu.mode = modes[mode]
        rng = random.Random(1); r = Range(-inf, inf, True, True) if log else Range(-HALF_PI, HALF_PI); code = 'f' if f32 else 'd'
        v = [[draw(rng, r, f32, log) for _ in range(n)] for _ in range(2)]
        ptr = [emu.alloc(struct.pack(f'<{n}{code}', *x)) for x in v]; out = emu.alloc(bytes(16 * n + 256))
        run = (lambda *t: sim.simulate(*t, None)) if cpu == 'zen5' else sim.simulate
        lat = run(*emu.trace('L_', *ptr, out, n)).cycles / (.8 * n)
        insns, mem = emu.trace('T_', *ptr, out, n); t = run(insns, mem)
        return lat, t.cycles / (.8 * n), len(insns) / n, t.mispredicts / (.8 * n)
    except cyc.Error as e: return str(e)[-1500:]


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--new', metavar='FILE.c', help='take the function from this file')
    p.add_argument('--c', metavar='DIR', help='the library (default c/)')
    p.add_argument('--cpu', choices=CPUS, help='one machine')
    p.add_argument('--log', action='store_true', help='log-uniform inputs, not typical ones')
    p.add_argument('--mode', default='RN', help='the rounding modes of the caller, with commas')
    p.add_argument('names', nargs='+')
    a = p.parse_args(); jobs = []
    with open(TIMINGS / 'mathri-complex.tsv', encoding='utf-8') as t: rows = list(csv.DictReader(t, delimiter='\t'))
    for cpu in [a.cpu] if a.cpu else CPUS:
        for n in a.names:
            lib, objs = library(CPUS[cpu][1], a.c, n.rsplit('_', 1)[0], a.new)
            jobs += [(cpu, n, lib, objs, a.log, m) for m in a.mode.split(',')]
    with Pool() as pool:
        for (cpu, n, _, _, log, m), r in zip(jobs, pool.imap(estimate, jobs)):
            if isinstance(r, str): print(f'{cpu} {n} {m}: {r}', file=sys.stderr); continue
            c = [(x['latency'], x['throughput']) for x in rows if (x['arch'], x['program'], x['mode'], x['domain'], x['fma'])
                 == (CPUS[cpu][0], 'mathri_' + n, m, 'log-uniform' if log else 'typical', 'yes')]
            print(f'{cpu:5s}{n:14s}{m}{r[0]:7.1f}{r[1]:7.1f}{r[2]:7.0f}{r[3]:6.2f}' + (f'   {c[0][0]} / {c[0][1]}' if c else ''), flush=True)


if __name__ == '__main__': sys.exit(main())
