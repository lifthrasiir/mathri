#!/usr/bin/env python3
"""The timings of README.md and docs/: tests/bench_table.c in every build, as published. On macOS, Linux and
Windows (MinGW-w64), AArch64 and x86-64.

    tools/bench/bench_table.py OUTDIR [FILTER [CONFIG...]]

CONFIG is <build>-<mode>, the build fma, nofma (Mathri with and without FMA) or libs (the libraries that
Mathri is compared with), the mode RN, RD, RU or RZ (default: all twelve). Builds the library from c/
(MATHRI_C=DIR: from DIR) with -O3 -DMATHRI_IMPLS=1, once with FMA and once with -DMATHRI_NO_FMA, and
bench_table for each config (-DMATHRI_BENCH_RM=FE_* and -frounding-math in the directed modes), then runs
every config once, all of them again in the same order (RUNS times in all, default 3 on Linux, else 2), on Linux
once more without the randomization of addresses (FIXED=0: not), then up to EXTRA=3 times more the
functions of which the best two undisturbed runs do not agree within 10%. Each run links Mathri's objects in
another order, as the addresses alone make a few functions much slower: run 1 in that of the sources, run i in
a random one, the same in every bench. It writes
  OUTDIR/merged.tsv    `library family function config domain latency throughput`, core cycles, the
                       minimum over the runs, for tools/bench/doc_tables.py;
  OUTDIR/noisy.tsv     the cells of merged.tsv that no run timed undisturbed, with the percentage of the best
                       run: their cycles are too high. Time them again with FILTER;
  OUTDIR/domains.tsv   `family domain set`.
FILTER (bench_table's argument) times only the functions whose names contain it, or one of several separated
by commas (`=j0`: just the function j0); "" for all.
OUTDIR/progress.log tells which run is going, and whether it counts the cycles or derives them from the clock
(tests/bench_cycles.h); the raw runs are kept as OUTDIR/<config>.run<i>.txt (with the times in ns too); the
libraries and binaries are deleted at the end unless KEEP=1. CC (default cc, gcc on Windows) is the compiler, AR the
archiver, XCFLAGS more flags (e.g. -mcpu=apple-m1 -DMATHRI_M4=1 on Linux on an M4, the tuning of macOS' Clang and
the M4's programs; default on x86: -march=native, as its baseline has no FMA); JOBS limits the compilers that run at
once (default: the CPUs; e.g. JOBS=3 in a VM of little memory).

MATHRI_BENCH_GUARD=1 (Windows) makes the timings nearly independent of the load, but not those of a free core:
to compare two builds on a busy machine, never for doc_tables.py (docs/timings.md).

The libs builds time the system's libm and those of the libraries of tools/bench/bench_libs.sh that are in
LIBS=DIR (default build/bench-libs; none is needed).
"""
import concurrent.futures
import ctypes
import os
import random
import re
import shlex
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WINDOWS = sys.platform == 'win32'
LINUX = sys.platform == 'linux'
EXE = '.exe' if WINDOWS else ''
MODES = {'RN': None, 'RD': 'FE_DOWNWARD', 'RU': 'FE_UPWARD', 'RZ': 'FE_TOWARDZERO'}
LIBS = {'cm': 'CORE_MATH', 'llvm': 'LLVM', 'musl': 'MUSL', 'gsl': 'GSL', 'cephes': 'CEPHES',
        'metallic': 'METALLIC', 'pxfm': 'PXFM'}
CLEAN = 90  # the percentage of undisturbed chunks from which a timing counts
WIDTH = 1.06  # and how far above that of a free core their gauge may be
AGREE = 1.1  # two runs that agree
ADDR_NO_RANDOMIZE = 0x0040000  # of personality(2)


def fix_addresses():
    """In the child, before it runs the bench: no randomization of addresses (Linux)."""
    libc = ctypes.CDLL(None, use_errno=True)
    old = libc.personality(ctypes.c_ulong(0xffffffff))
    if old == -1 or libc.personality(ctypes.c_ulong(old | ADDR_NO_RANDOMIZE)) == -1:
        raise OSError(ctypes.get_errno(), 'personality')


def run(cmd, **kw):
    p = subprocess.run([str(a) for a in cmd], **kw)
    if p.returncode:
        sys.exit(f'{shlex.join(str(a) for a in cmd)[:2000]}: exit {p.returncode}')
    return p


class Bench:
    def __init__(self, out, filt, configs):
        self.c = Path(os.environ.get('MATHRI_C') or ROOT / 'c').resolve()
        self.out = Path(out).resolve()
        self.out.mkdir(parents=True, exist_ok=True)
        self.filt, self.configs = filt, configs
        self.cc = shlex.split(os.environ.get('CC') or ('gcc' if WINDOWS else 'cc'), posix=not WINDOWS)
        # by its absolute path: Windows' CreateProcess takes no other
        self.cc[0] = shutil.which(self.cc[0]) or sys.exit(f'{self.cc[0]}: no such compiler')
        self.ar = os.environ.get('AR') or 'ar'
        x = os.environ.get('XCFLAGS')
        macros = run([*self.cc, *shlex.split(x or ''), '-dM', '-E', '-x', 'c', os.devnull], capture_output=True, text=True).stdout
        self.xcflags = shlex.split(x or '')
        if x is None and '__x86_64__' in macros:
            self.xcflags = ['-march=native']
        self.jobs = int(os.environ.get('JOBS') or 0) or os.cpu_count()

    def log(self, msg):
        line = f'{time.strftime("%H:%M:%S")} {msg}'
        print(line, flush=True)
        with open(self.out / 'progress.log', 'a', encoding='utf-8') as f:
            f.write(line + '\n')

    def each(self, cmds):
        with concurrent.futures.ThreadPoolExecutor(self.jobs) as ex:
            jobs = [ex.submit(run, c) for c in cmds]
            try:
                for j in concurrent.futures.as_completed(jobs):
                    j.result()
            except SystemExit:
                ex.shutdown(cancel_futures=True)
                raise

    def library(self, build):
        """c/ compiled as c/Makefile does, without make, which Windows may lack."""
        d = self.out / f'lib-{build}'
        flags = ['-O3', '-DMATHRI_IMPLS=1', *(['-DMATHRI_NO_FMA'] if build == 'nofma' else []), *self.xcflags,
                 '-std=c99', '-ffp-contract=off', '-fno-math-errno', '-Wno-psabi']
        srcs = self.sources()
        lib, stamp = d / 'libmathri.a', d / 'flags.txt'
        sig = repr((self.cc, flags, str(self.c)))
        newest = max(f.stat().st_mtime for f in [*srcs, *self.c.rglob('*.h'), *self.c.glob('**/inline/*')])
        objs = self.objects(build, srcs)
        if (lib.exists() and stamp.exists() and stamp.read_text(encoding='utf-8') == sig and lib.stat().st_mtime > newest
                and all(o.exists() for o in objs)):
            return lib  # of a run with KEEP=1
        shutil.rmtree(d, ignore_errors=True)
        cmds = []
        for f, o in zip(srcs, objs):
            o.parent.mkdir(parents=True, exist_ok=True)
            cmds.append([*self.cc, *flags, '-c', f, '-o', o])
        self.log(f'compiling {len(cmds)} files of the {build} build')
        self.each(cmds)
        self.archive(lib, objs)
        stamp.write_text(sig, encoding='utf-8')
        return lib

    def sources(self):
        dirs = ('impl', 'shared', 'table', 'complex', 'special', 'special/impl', 'special/shared', 'special/table')
        return [self.c / 'impls.c'] + [f for s in dirs for f in sorted((self.c / s).glob('*.c'))]

    def objects(self, build, srcs):
        # special/impls.o under another name: GNU ar's qcs replaces a member of the same name, as r does
        objs = [self.out / f'lib-{build}' / f.relative_to(self.c).with_suffix('.o') for f in srcs]
        return [o.with_name('special_impls.o') if o.parent.name == 'special' and o.name == 'impls.o' else o for o in objs]

    def archive(self, lib, objs):
        """In parts, as Windows' command lines are short and Apple's ar reads no @file. No two may
        have the same name (objects)."""
        lib.unlink(missing_ok=True)
        for i in range(0, len(objs), 256):
            run([self.ar, 'qcs' if i + 256 >= len(objs) else 'qc', lib, *objs[i:i + 256]])

    def ordered(self, build, r):
        """The library of run r: its objects in the order of the sources, then in random ones."""
        d = self.out / f'lib-{build}'
        if r == 1:
            return d / 'libmathri.a'
        lib = d / f'order{r}.a'
        if not lib.exists():
            for f in d.glob('order*.a'):
                f.unlink()  # of the run before
            objs = self.objects(build, self.sources())
            random.Random(r).shuffle(objs)
            self.archive(lib, objs)
        return lib

    def complex_impls(self):
        """The complex functions, which have no table: the first, most accurate name of each."""
        with open(self.out / 'complex_impls.h', 'w', encoding='utf-8') as f:
            for line in open(self.c / 'mathri_complex.h', encoding='utf-8'):
                m = re.match(r'MATHRI_CGRID(32|64)_(p[en]\d+k?)\(MATHRI_CDECL\d+(_2|_n)?, ([a-z0-9]+)\)$', line)
                if m:
                    f.write(f'X({m[1]}, {m[4]}, {m[2]}, { {None: 1, "_2": 2, "_n": 3}[m[3]]})\n')

    def binary(self, config):
        return self.out / f'bt-{config}{EXE}'

    def build(self):
        for b in ('fma', 'nofma'):
            if any(c.startswith(b + '-') for c in self.configs):
                self.library(b)
        self.complex_impls()
        d = Path(os.environ.get('LIBS') or ROOT / 'build/bench-libs')
        self.libs = {m: d / f'lib{l}.a' for l, m in LIBS.items() if (d / f'lib{l}.a').exists()}
        defs = {'fma': [], 'nofma': ['-DMATHRI_NO_FMA'],
                'libs': ['-DMATHRI_BENCH_LIBS', *(f'-DMATHRI_BENCH_{m}' for m in self.libs)]}
        cmds = []
        for config in self.configs:
            b, m = config.split('-')
            rm = [f'-DMATHRI_BENCH_RM={MODES[m]}', '-frounding-math'] if MODES[m] else []
            cmds.append([*self.cc, '-O3', *self.xcflags, '-std=gnu99', '-ffp-contract=off', '-fno-math-errno',
                         '-Wno-psabi', *rm, *defs[b],
                         f'-I{self.c}', f'-I{self.out}', '-c', ROOT / 'tests/bench_table.c',
                         '-o', self.binary(config).with_suffix('.o')])
        self.each(cmds)
        for config in self.configs:
            self.link(config, 1, self.binary(config))

    def link(self, config, r, exe):
        """The bench of a config with the library of run r. -O3 is for the linker too: Apple's merges identical
        functions only with it."""
        b = config.split('-')[0]
        libs = self.libs.values() if b == 'libs' else [self.ordered(b, r)]
        run([*self.cc, '-O3', *self.xcflags, self.binary(config).with_suffix('.o'), *libs, '-lm', '-o', exe])

    def domains(self):
        lines = set()
        for config in self.configs:
            lines |= set(run([self.binary(config), '--domains'], capture_output=True).stdout.decode('utf-8').splitlines())
        (self.out / 'domains.tsv').write_text(''.join(l + '\n' for l in sorted(lines)), encoding='utf-8')

    def time(self, r, config, filt, fixed=False):
        """Run r of a config, on the functions of filt; fixed: without the randomization of addresses."""
        # Linked again in each run, in another order, and a new file each time: some functions are slow for all of a launch, now and then. On x86 that depends on the
        # addresses the launch gets. Without their randomization all launches get the same ones, which are good
        # for most functions but bad for some: one such launch among several others. Where a function is slow for
        # its place in the program, all launches are.
        exe = self.out / f'bt-{config}.run{r}{EXE}'
        self.link(config, r, exe)
        self.log(f'run {r} {config}' + (', fixed addresses' if fixed else '')
                 + (f': {filt.count("=")} functions again' if filt != self.filt else ''))
        env = dict(os.environ)
        if self.width < 1e9:
            env['MATHRI_BENCH_WIDTH'] = str(self.width)  # what a free core is
        with open(self.out / f'{config}.run{r}.txt', 'wb') as f:
            p = run([exe, filt], stdout=f, stderr=subprocess.PIPE, env=env,
                    preexec_fn=fix_addresses if fixed else None)
        for line in p.stderr.decode('utf-8', 'replace').splitlines():
            self.log('  ' + line)
            m = re.match(r'cycles: \w+, width ([\d.]+)', line)
            if m:
                self.width = min(self.width, float(m[1]))
        for line in open(self.out / f'{config}.run{r}.txt', encoding='utf-8'):
            lib, func, name, dom, _, _, lat, thr, clean, width = line.rstrip('\n').split('\t')
            self.cells.setdefault((lib, func, name, config, dom), []).append(
                (float(lat), float(thr), float(clean), float(width)))
        try:
            exe.unlink()
        except OSError:  # Windows' scanner may still hold it
            pass

    def good(self, cell):
        """The undisturbed runs of a cell, judged by the free core of all runs so far."""
        return [x for x in self.cells[cell] if x[2] >= CLEAN and x[3] <= WIDTH * self.width]

    def settled(self, cell):
        g = self.good(cell)
        return len(g) >= 2 and all(sorted(x[i] for x in g)[1] <= AGREE * min(x[i] for x in g) for i in (0, 1))

    def times(self, runs, extra, fixed):
        for config in self.configs:
            for f in self.out.glob(f'{config}.run*.txt'):
                f.unlink()  # of a bench before this one
        self.cells, self.width = {}, float(os.environ.get('MATHRI_BENCH_WIDTH') or 1e9)
        for r in range(1, runs + 1):
            for config in self.configs:
                self.time(r, config, self.filt)
        if fixed:
            runs += 1
            for config in self.configs:
                self.time(runs, config, self.filt, fixed=True)
        for r in range(runs + 1, runs + extra + 1) if runs > 1 else ():
            for config in self.configs:
                again = sorted({k[1] for k in self.cells if k[3] == config and not self.settled(k)})
                if again:
                    self.time(r, config, ','.join('=' + f for f in again))

    def merge(self):
        noisy = []
        with open(self.out / 'merged.tsv', 'w', encoding='utf-8') as o:
            for k, v in self.cells.items():
                good = self.good(k)
                if not good:
                    noisy.append((k, max(x[2] for x in v)))
                lat, thr = (min(x[i] for x in good or v) for i in (0, 1))
                o.write('\t'.join(k) + f'\t{lat:.2f}\t{thr:.2f}\n')
        with open(self.out / 'noisy.tsv', 'w', encoding='utf-8') as o:
            for k, c in noisy:
                o.write('\t'.join(k) + f'\t{c:.0f}\n')
        self.log(f'done: {len(self.cells)} cells, {len(noisy)} of them disturbed in every run (noisy.tsv), '
                 f'{sum(not self.settled(k) for k in self.cells)} without two runs that agree')

    def clean(self):
        for d in ('lib-fma', 'lib-nofma'):
            shutil.rmtree(self.out / d, ignore_errors=True)
        for f in [*self.out.glob('bt-*'), self.out / 'complex_impls.h']:
            try:
                f.unlink(missing_ok=True)
            except OSError as e:
                print(f'{f}: {e}', file=sys.stderr)


def main():
    if len(sys.argv) < 2 or sys.argv[1].startswith('-'):
        sys.exit(__doc__)
    configs = sys.argv[3:] or [f'{b}-{m}' for b in ('fma', 'nofma', 'libs') for m in MODES]
    for c in configs:
        if not re.fullmatch('(fma|nofma|libs)-(RN|RD|RU|RZ)', c):
            sys.exit(f'{c}: not a config')
    runs = int(os.environ.get('RUNS') or (3 if LINUX else 2))
    fixed = LINUX and os.environ.get('FIXED') != '0'
    b = Bench(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else '', configs)
    b.build()
    b.domains()
    b.times(runs, int(os.environ.get('EXTRA') or 3), fixed)
    b.merge()
    if os.environ.get('KEEP', '0') != '1':
        b.clean()


if __name__ == '__main__':
    main()
