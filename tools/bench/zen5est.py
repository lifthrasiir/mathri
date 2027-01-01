#!/usr/bin/env python3
"""Estimated Zen 5 cycles (Ryzen 7 9700X) of the library's programs (tools/bench/zen5cyc), without the hardware.

    tools/bench/zen5est.py exp_cr exp_in exp_p0:4 hypotf_in:16     programs of c/ (mathri_impl_<name>), `:L` lanes
    tools/bench/zen5est.py --new x.c exp_in exp_in:4               the same names in x.c, printed by tools/emit1.py
    tools/bench/zen5est.py --no-fma --log sin_p0                   the FMA-free build, log-uniform inputs
    tools/bench/zen5est.py --mode RD sin_p0                        called in round-down (less checked: tools/bench/zen5cyc/README.md)

What tools/bench/m4est.py is for the M4.  The special functions and `sincos` pairs are included, functions of integers and
complex ones are not.  Prints latency and throughput as tests/bench_table.c takes them (its inputs, chained through the
first result, throughput per element), instructions per call and mispredicts per call, and beside them the measured
cell of docs/timings/*.tsv (round to nearest), which may be of an older program.

An estimate, to compare designs: against 1,099 cells that the model was not fitted to, the mean error is 5% in latency and
11% in throughput (scalar 4% and 9%); single cells are off by up to a factor of 2.  With --log it is
8% and 13%.  Compare a new program with the estimate of the old one, not with its measured cell, and take differences
under 10% for none.  Never put an estimate in a table of the docs.  More in tools/bench/zen5cyc/README.md.

Setup: python3 -m venv .venv; .venv/bin/pip install -r tools/bench/m4cyc/requirements.txt ziglang (or zig in PATH).
Objects are kept in build/zen5/. Options go before the names. --range LO:HI (one per argument) replaces the inputs.
"""
import argparse, csv, random, shlex, shutil, struct, subprocess, sys, tempfile
from multiprocessing import Pool
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if not sys.prefix.startswith(str(ROOT)) and (ROOT / '.venv/bin/python').exists():
    sys.exit(subprocess.call([str(ROOT / '.venv/bin/python'), __file__, *sys.argv[1:]]))
sys.path.insert(0, str(ROOT / 'tools' / 'bench' / 'zen5cyc'))
import zen5cyc                                                                                  # noqa: E402
from zen5cyc import m4cyc                                                                       # noqa: E402
from estlib import TIMINGS, Program, Range, Tree, domains, inputs, parse_domain                 # noqa: E402

ZIG = 'zig' if shutil.which('zig') else f'{shlex.quote(sys.executable)} -m ziglang'
CC = shlex.split(zen5cyc.CC.replace('zig', ZIG, 1))
FLAGS = shlex.split(zen5cyc.CFLAGS) + ['-std=gnu99', '-Wno-psabi', '-DMATHRI_IMPLS=1']
CALLS = 240         # of a scalar program; fewer of an SPMD one, whose branches are rarer

# the previous result, masked to a zero that the compiler does not know, as in tests/bench_table.c
SCALAR = '''typedef {t} V_ __attribute__((vector_size(16)));typedef {i} M_ __attribute__((vector_size(16)));
static inline __attribute__((always_inline)) {t} dep({t} y,M_ m){{V_ v;v[0]=y;return((V_)((M_)v&m))[0];}}
'''


def tree(c=None, fma=True):
    """The library in the directory `c`, by default that of the repository."""
    c = Path(c or ROOT / 'c').resolve(); out = ROOT / 'build' / 'zen5' / ('fma' if fma else 'nofma')
    return Tree(c, out if c == ROOT / 'c' else out / c.name, CC, FLAGS + ([] if fma else ['-DMATHRI_NO_FMA']), [*shlex.split(ZIG), 'ar'])


def link(lib, src, objs, out):
    """The executable of a driver."""
    m4cyc._run([*lib.cc, *lib.flags, '-w', '-fno-builtin', '-static', '-I', str(lib.c), str(src), *objs, '-lm', '-o', str(out)])


def estimate(job):
    """(spec, (latency, throughput, instructions, mispredicts) or an error message)."""
    spec, objs, prefix, domain, log, lib, core, mode = job; p = Program(spec, prefix); w, L = p.bits, p.lanes
    inc = ''.join(f'#include "{h}"\n' for h in ('mathri.h', 'mathri_special.h') if (lib.c / h).exists())
    y = 'y.lo' if p.kind == 'in' else 'y.sin' if p.pair else 'y'; t, i = ('float', 'int32_t') if p.f32 else ('double', 'int64_t')
    pre = SCALAR.format(t=t, i=i) if L == 1 else f'typedef {i} M_ __attribute__((vector_size(sizeof({p.type}))));\n'
    n = CALLS if L == 1 else max(48, CALLS // L) * L; m = n // L
    src = inc + pre + p.loops(len(domain[0]), f'dep({y},m)' if L == 1 else f'({p.type})((M_)({y})&m)', 'M_ m={0};__asm__("":"+m"(m));')
    try:
        with tempfile.TemporaryDirectory() as d:
            c, elf = Path(d) / 'd.c', Path(d) / 'e'; c.write_text(src); link(lib, c, objs, elf); emu = zen5cyc.Emulator(elf); emu.mode = ('RN', 'RD', 'RU', 'RZ').index(mode)
        code = 'f' if p.f32 else 'd'
        ptr = [emu.alloc(struct.pack(f'<{n}{code}', *v)) for v in inputs(random.Random(1), domain, p.f32, n, log)]
        out = emu.alloc(bytes(2 * n * w // 8 + 256))
        lat = zen5cyc.simulate(*emu.trace('L_', *ptr, out, m), core).cycles / (.8 * m)
        insns, mem = emu.trace('T_', *ptr, out, m); r = zen5cyc.simulate(insns, mem, core)
        return spec, (lat, r.cycles / (.8 * n), len(insns) / m, r.mispredicts / (.8 * m))
    except m4cyc.Error as e: return spec, str(e)[-1500:]


def measured(fma=True, log=False, mode='RN'):
    """{name: (latency, throughput)} of the Ryzen in docs/timings, in a rounding mode; the name of 4 lanes ends in :4."""
    cells = {}
    for f in 'mathri', 'mathri-special':
        with open(TIMINGS / f'{f}.tsv', encoding='utf-8') as t:
            for r in csv.DictReader(t, delimiter='\t'):
                if (r['arch'], r['mode'], r['fma'], r['domain']) == ('ryzen-9700x', mode, 'yes' if fma else 'no', 'log-uniform' if log else 'typical'):
                    cells[r['program'].removeprefix('mathri_') + (':' + r['lanes'] if r['lanes'] != '1' else '')] = float(r['latency']), float(r['throughput'])
    return cells


def domain_of(spec, log=False):
    """The inputs of a program in tests/bench_table.c."""
    fam = Program(spec).family; text = domains().get((fam, 'log-uniform' if log else 'typical'))
    if text is None: sys.exit(f'{fam}: not in docs/timings/domains.tsv; give --range')
    return parse_domain(text) or sys.exit(f'{fam}: integer and complex arguments are not supported')


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--new', metavar='FILE.c', help='take the programs from this file')
    p.add_argument('--c', metavar='DIR', help='the library to take the programs from (default c/)')
    p.add_argument('--prefix', help='of the function names (default mathri_impl_, with --new mathri_new_)')
    p.add_argument('--no-fma', action='store_true', help='the build without FMA')
    p.add_argument('--log', action='store_true', help='log-uniform inputs, not typical ones')
    p.add_argument('--mode', choices=('RN', 'RD', 'RU', 'RZ'), default='RN', help='the rounding mode of the caller')
    p.add_argument('--range', action='append', metavar='LO:HI', help='of one argument, uniform (with --log: log-uniform)')
    p.add_argument('names', nargs='+')
    a = p.parse_args()
    lib = tree(a.c, not a.no_fma)
    given = [Range(*map(float, r.split(':'))) for r in a.range or []]
    doms = [(given, '') if given else domain_of(n, a.log) for n in a.names]
    objs = [str(lib.library(sorted({Program(n).family for n in a.names})))]
    if a.new:
        o = lib.out / 'new.o'; e = lib.compile((a.new, o))
        if e: sys.exit(e)
        objs.insert(0, str(o))
    prefix = a.prefix or ('mathri_new_' if a.new else 'mathri_impl_')
    jobs = [(n, objs, prefix, d, a.log, lib, None, a.mode) for n, d in zip(a.names, doms)]
    cells = {} if given else measured(not a.no_fma, a.log, a.mode); bad = 0
    print(f'{"":24s}{"lat":>7s}{"thr":>7s}{"instr":>7s}{"miss":>6s}   measured')
    with Pool() as pool:
        for spec, r in pool.imap(estimate, jobs):
            if isinstance(r, str): print(f'{spec}: {r}', file=sys.stderr); bad = 1; continue
            c = cells.get(spec)
            print(f'{spec:24s}{r[0]:7.1f}{r[1]:7.2f}{r[2]:7.0f}{r[3]:6.2f}' + (f'   {c[0]:g} / {c[1]:g}' if c else ''), flush=True)
    return bad


if __name__ == '__main__': sys.exit(main())
