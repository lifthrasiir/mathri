#!/usr/bin/env python3
"""Estimated Apple M4 cycles of the library's programs (tools/bench/m4cyc), without the hardware.

    tools/bench/m4est.py exp_cr exp_in exp_p0:4 hypotf_in:8        programs of c/ (mathri_impl_<name>), `:L` lanes
    tools/bench/m4est.py --new x.c exp_in exp_in:4                 the same names in x.c, printed by tools/emit1.py
    tools/bench/m4est.py --c build/mini rcbrt_p0 sincos_p0         programs of another tree (tools/mini_emit.py)

The special functions (c/special) and `sincos` pairs (chained through both) are included.

Prints latency and throughput as in docs/timings.md (its inputs, `in` chained through lo, throughput per
element), instructions per call and mispredicts per call, and beside them the measured cell of docs/*.md
(round to nearest, with FMA). A docs cell may be of an older program: the pages say which.

An estimate, to compare designs: against the docs, the mean error of the scalar programs is 3-6% in latency and
10-13% in throughput, of the SPMD ones 7-17% in both, with the throughput 12-16% too low; single cells are off by
up to 40%, some throughputs by a factor of 2. Compare a new program with the estimate of the old one, not with
its measured cell, and take differences under 10% for none. Never put an estimate in a table of the docs.

--log takes the log-uniform inputs of docs/timings/domains.tsv, --mode the caller's rounding mode, --no-fma the build without FMA;
the cells beside the estimates are then of the same case in docs/timings. A write of FPCR counts as 45 cycles and empties the pipeline.

With inputs that are not in domains.tsv, the latency chains the result into the first argument, times 2^-200 (binary32: 2^-100). A result of about 1/that or more, or an
infinity, would change the argument: for such a scalar function --finite clears the top exponent bit of the result first, which
adds about 2 cycles to the latency.

Setup: python3 -m venv .venv; .venv/bin/pip install -r tools/bench/m4cyc/requirements.txt ziglang (or zig in PATH).
Objects are kept in build/m4/. Options go before the names. --range LO:HI (one per argument) replaces the inputs.
"""
import argparse, csv, glob, random, re, shlex, shutil, struct, subprocess, sys, tempfile
from multiprocessing import Pool
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if not sys.prefix.startswith(str(ROOT)) and (ROOT / '.venv/bin/python').exists():
    sys.exit(subprocess.call([str(ROOT / '.venv/bin/python'), __file__, *sys.argv[1:]]))
sys.path.insert(0, str(ROOT / 'tools' / 'bench' / 'm4cyc'))
import m4cyc                                                                                    # noqa: E402
from estlib import HALF_PI, TIMINGS, Program, Tree, domains, parse_domain, inputs as draw_all                                                       # noqa: E402

ZIG = 'zig' if shutil.which('zig') else f'{shlex.quote(sys.executable)} -m ziglang'
CC = shlex.split(m4cyc.CC.replace('zig', ZIG, 1))
FLAGS = shlex.split(m4cyc.CFLAGS) + ['-std=c99', '-Wno-psabi', '-DMATHRI_IMPLS=1', '-DMATHRI_M4=1']


def tree(c=None, fma=True):
    """The library in the directory `c`, by default that of the repository."""
    c = Path(c or ROOT / 'c').resolve(); out = ROOT / 'build' / ('m4' if fma else 'm4-nofma')
    return Tree(c, out if c == ROOT / 'c' else out / c.name, CC, FLAGS + ([] if fma else ['-DMATHRI_NO_FMA']), [*shlex.split(ZIG), 'ar'])


def inputs(fam):
    """The ranges of tests/bench_table.c."""
    b = fam if fam == 'erf' else re.sub('f$', '', fam)
    if b in ('log', 'log2', 'log10', 'rsqrt'): return [(1e-9, HALF_PI)]
    if b in ('log1p', 'log2p1', 'log10p1'): return [(0, HALF_PI)]
    if b in ('asin', 'acos', 'atanh', 'asinpi', 'acospi'): return [(-1, 1)]
    if b in ('hypot', 'atan2', 'atan2pi'): return [(-1, 1)] * 2
    if b == 'acosh': return [(1, 1 + HALF_PI)]
    if b in ('pow', 'powr'): return [(1e-9, HALF_PI), (-4, 4)]
    if b in ('pown', 'rootn', 'compoundn'): sys.exit(f'{fam}: integer arguments are not supported')
    return [(-HALF_PI, HALF_PI)]


def draw(rng, r, f32):
    """An input of the range r; 'log': every binade alike, the subnormals as one, with a random sign, as the `log-uniform`
    of tests/bench_table.c for a function of all reals."""
    if r != 'log': return rng.uniform(*r)
    q, m, w, k = ('f', 23, 'I', 255) if f32 else ('d', 52, 'Q', 2047)
    u = rng.getrandbits(1) << (31 if f32 else 63) | rng.randrange(k) << m | rng.getrandbits(m)
    return struct.unpack(q, struct.pack(w, u))[0]


def estimate(job):
    spec, objs, prefix, ranges, lib, finite, domain, log, mode = job; p = Program(spec, prefix); f32, w, L = p.f32, p.bits, p.lanes
    inc = 'mathri_special.h' if (lib.c / 'mathri_special.h').exists() else 'mathri.h'
    y = 'y.lo' if p.kind == 'in' else '(y.sin+y.cos)' if p.pair else 'y'
    if finite:
        if L > 1 or p.pair: return spec, '--finite is for a scalar function with one result'
        t, m = ('u32', '0xbfffffffu') if f32 else ('u64', '0xbfffffffffffffffull')
        y = f'vget_lane_f{w}(vreinterpret_f{w}_{t}(vand_{t}(vreinterpret_{t}_f{w}(vset_lane_f{w}(y,vdup_n_f{w}(0),0)),vdup_n_{t}({m}))),0)'
    n = 320; m = n // L; tiny = '0' if domain or ranges[0] == 'log' else '0x1p-100f' if f32 else '0x1p-200'
    src = f'#include <arm_neon.h>\n#include "{inc}"\n' + p.loops(len(domain[0] if domain else ranges), f'{y}*{tiny}')
    if domain:      # as tests/bench_table.c: the previous result, masked to a zero that the compiler does not know
        y = 'y.lo' if p.kind == 'in' else 'y.sin' if p.pair else 'y'; i = 'int32_t' if f32 else 'int64_t'; t = 'float' if f32 else 'double'
        pre = (f'typedef {t} V_ __attribute__((vector_size(16)));typedef {i} M_ __attribute__((vector_size(16)));\n'
               f'static inline __attribute__((always_inline)) {t} dep({t} y,M_ m){{V_ v={{y}};return((V_)((M_)v&m))[0];}}\n' if L == 1 else
               f'typedef {i} M_ __attribute__((vector_size(sizeof({p.type}))));\n')
        src = (f'#include <arm_neon.h>\n#include "mathri.h"\n#include "{inc}"\n' + pre
               + p.loops(len(domain[0]), f'dep({y},m)' if L == 1 else f'({p.type})((M_)({y})&m)', 'M_ m={0};__asm__("":"+m"(m));'))
    try:
        with tempfile.TemporaryDirectory() as d:
            c, elf = Path(d) / 'd.c', Path(d) / 'e'; c.write_text(src)
            m4cyc._run(CC + ['-O3', '-w', '-fno-sanitize=all', '-fno-builtin', '-static', '-DMATHRI_IMPLS=1',
                             '-I', str(lib.c), str(c), *objs, '-lm', '-o', str(elf)])
            emu = m4cyc.Emulator(elf); emu.mode = {'RN': 0, 'RU': 1, 'RD': 2, 'RZ': 3}[mode]
        rng = random.Random(1); code = 'f' if f32 else 'd'
        args = draw_all(rng, domain, f32, n, log) if domain else [[draw(rng, r, f32) for _ in range(n)] for r in ranges]
        ptr = [emu.alloc(struct.pack(f'<{n}{code}', *v)) for v in args]
        out = emu.alloc(b'\0' * (16 * n + 256))
        lat = m4cyc.simulate(*emu.trace('L_', *ptr, out, m)).cycles / (.8 * m)
        insns, mem = emu.trace('T_', *ptr, out, m); t = m4cyc.simulate(insns, mem)
        return spec, (lat, t.cycles / (.8 * n), len(insns) / m, t.mispredicts / (.8 * m))
    except m4cyc.Error as e: return spec, str(e)[-1500:]


def measured_tsv(fma, log, mode):
    """{name: (latency, throughput)} of the M4 in docs/timings; the name of 4 lanes ends in :4."""
    cells = {}
    for f in 'mathri', 'mathri-special':
        with open(TIMINGS / f'{f}.tsv', encoding='utf-8') as t:
            for r in csv.DictReader(t, delimiter='\t'):
                if (r['arch'], r['mode'], r['fma'], r['domain']) == ('apple-m4', mode, 'yes' if fma else 'no', 'log-uniform' if log else 'typical'):
                    cells[r['program'].removeprefix('mathri_') + ('_x' + r['lanes'] if r['lanes'] != '1' else '')] = float(r['latency']), float(r['throughput'])
    return cells


def measured():
    """The RN cells with FMA of docs/*.md."""
    cells = {}
    for f in sorted(glob.glob(str(ROOT / 'docs' / '*.md'))):
        for line in open(f, encoding='utf-8'):
            m = re.match(r'\| `mathri_(\w+)` \| ([\d.]+) / ([\d.]+)<br>', line)
            if m: cells.setdefault(m[1], (float(m[2]), float(m[3])))
    return cells


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--new', metavar='FILE.c', help='take the programs from this file')
    p.add_argument('--c', metavar='DIR', help='the library to take the programs from (default c/)')
    p.add_argument('--prefix', help='of the function names (default mathri_impl_, with --new mathri_new_)')
    p.add_argument('--range', action='append', metavar='LO:HI', help='of one argument, uniform; or log, every binade alike')
    p.add_argument('--log', action='store_true', help='the log-uniform inputs of docs/timings/domains.tsv')
    p.add_argument('--no-fma', action='store_true', help='the build without FMA')
    p.add_argument('--mode', choices=('RN', 'RD', 'RU', 'RZ'), default='RN', help='the rounding mode of the caller')
    p.add_argument('--finite', action='store_true', help='keep large and infinite results out of the latency chain')
    p.add_argument('names', nargs='+')
    a = p.parse_args()
    lib = tree(a.c, not a.no_fma)
    fams = sorted({Program(n).family for n in a.names}); objs = [str(lib.library(fams))]
    if a.new:
        o = lib.out / 'new.o'; e = lib.compile((a.new, o))
        if e: sys.exit(e)
        objs.insert(0, str(o))
    prefix = a.prefix or ('mathri_new_' if a.new else 'mathri_impl_')
    given = [r if r == 'log' else tuple(map(float, r.split(':'))) for r in a.range or []]
    def domain(n):
        text = domains().get((Program(n).family, 'log-uniform' if a.log else 'typical'))
        return text and parse_domain(text)
    jobs = []
    for n in a.names:
        d = None if given else domain(n)
        if a.log and not d: sys.exit(f'{n}: no log-uniform domain of real arguments in docs/timings/domains.tsv')
        jobs.append((n, objs, prefix, [] if d else given or inputs(Program(n).family), lib, a.finite, d, a.log, a.mode))
    cells = measured_tsv(not a.no_fma, a.log, a.mode) or measured(); bad = 0
    print(f'{"":24s}{"lat":>7s}{"thr":>7s}{"instr":>7s}{"miss":>6s}   docs, M4 measured')
    with Pool() as pool:
        for spec, r in pool.imap(estimate, jobs):
            if isinstance(r, str): print(f'{spec}: {r}', file=sys.stderr); bad = 1; continue
            c = cells.get(spec.replace(':', '_x')) if not given else None
            print(f'{spec:24s}{r[0]:7.1f}{r[1]:7.1f}{r[2]:7.0f}{r[3]:6.2f}' + (f'   {c[0]:g} / {c[1]:g}' if c else ''), flush=True)
    return bad


if __name__ == '__main__': sys.exit(main())
