#!/usr/bin/env python3
"""Emit the certified C into c/ and check every binary64 function (manifest64.txt) against its
promise on random and targeted inputs, with MPFR as the reference (its cos for the functions
mathri_cos*, its tan for mathri_tan*; its sinpi, cospi and tanpi for mathri_{sin,cos,tan}pi_*, by
tests/random_pi64.c; its exp2 and exp for mathri_exp2_* and mathri_exp_*, by
tests/random_exp2_64.c; its log2 and log for mathri_log2_* and mathri_log_*, by
tests/random_log2_64.c; its atan, asin and acos for mathri_atan_*, mathri_asin_* and
mathri_acos_*, by tests/random_atan64.c; sinh, cosh, tanh, asinh, acosh and atanh for
mathri_sinh_* … mathri_atanh_*, by tests/random_hyp64.c; exp10, expm1, exp2m1, exp10m1, log10,
log1p, log2p1, log10p1, atanpi, asinpi, acospi, rsqrt, cbrt, erf, erfc, tgamma and lgamma by tests/random_cm64.c, with CORE-MATH's correctly rounded function as the
reference (CORE_MATH: a CORE-MATH checkout, default ../core-math) and MPFR deciding where the two
differ), its SPMD versions
against it, the rounding-mode guard, the exception flags against C's Annex F on sampled inputs
(tests/flags_sample.c), and the differential test of the printer; every public name
against the program it runs (tests/exports.c, both formats); the functions of two binary64 arguments
(manifest2.txt) as tools/check_c.py checks those of binary32 (tests/random_hypot.c for hypot,
tests/random_atan2.c for atan2).

Usage: tools/check_c64.py [OUTDIR [N]]   (objects and tests, default build/c; N inputs per class,
default 3200000, in a fixed set of jobs (tests/pool.h): the same inputs whatever NTHREADS)

With SIN_WC naming CORE-MATH's src/binary64/sin/sin.wc (COS_WC its cos/cos.wc, TAN_WC tan/tan.wc),
the correctly rounded functions are also run on its hard-to-round inputs (SINPI_WC, COSPI_WC and
TANPI_WC: sinpi/sinpi.wc, cospi/cospi.wc and tanpi/tanpi.wc, for mathri_{sin,cos,tan}pi_cr; EXP2_WC:
exp2/exp2.wc, for mathri_exp2_cr; EXP_WC: exp/exp.wc, for mathri_exp_cr; LOG2_WC: log2/log2.wc,
for mathri_log2_cr; LOG_WC: log/log.wc, for mathri_log_cr; EXP10_WC … LOG10P1_WC likewise, which
default to the files of $CORE_MATH).
With NOFMA=1 (default OUTDIR build/c-nofma), as for a target without FMA, and with LEAN=0, without
Lean: see tools/check_c.py.
A function whose C, test sources, inputs and compiler have not changed since it passed is not
checked again (tools/checklib.py; CHECK_ALL=1 checks every function).
An interval version (p = in) gets -DMATHRI_TEST_IN in every test: both ends against RD and RU
(the random test, and the file of hard cases with each input's neighbours), the SPMD versions, the
rounding modes and the differential test, and no flag test (it is not a C function).
A correctly rounded function that takes the directed modes from an interval version (its C has
MATHRI_RM_DIR), or whose program rounds in every mode itself (Mathri.Registry.crModes64), gets
-DMATHRI_TEST_DIR in the random test, the file of hard cases (with each
input's neighbours), the rounding-mode test and the flag test: called in RD, RU and RZ, it must give
the value rounded in that mode, its SPMD versions the scalar function's bits, and its flags those
of that mode.
A function that runs, outside round-to-nearest, a program proved in the caller's mode (its C has
MATHRI_RM_ALT64) runs its random test in RD, RU and RZ as well, against the same promise, and gets
-DMATHRI_TEST_DIR -DMATHRI_TEST_ANY in the rounding-mode test: its SPMD versions give in each mode
the scalar function's bits.
ONLY=REGEX checks only the binary64 functions whose name matches REGEX from the start, of one
argument or two, and fails if none does. Run under tools/leanw.py: it builds and runs Lean (unless LEAN=0).
"""
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checklib import ROOT, Check, check2, fail, file_hash, flag_defs, rows2, run, say  # noqa: E402

LAYERS = [('mathri', None), ('mathri_ref', '-DMATHRI_VEC_REFERENCE'),
          ('mathri_nb', '-DMATHRI_VEC_NO_BUILTINS'), ('mathri_fb', '-DMATHRI_VEC_FALLBACK')]
PI = re.compile(r'mathri_(sin|cos|tan)pi_')
# atan, asin and acos (not mathri_atanf_ and the like: the underscore ends the name)
ATAN = ('mathri_atan_', 'mathri_asin_', 'mathri_acos_')
# The hyperbolic functions and their inverses, all by tests/random_hyp64.c: before cos and tan,
# which their names start with.
HYP = ('sinh', 'cosh', 'tanh', 'asinh', 'acosh', 'atanh')
POSIX = '-D_POSIX_C_SOURCE=200809L'
# The families checked by tests/random_cm64.c against CORE-MATH's correctly rounded function
# (cr_<f>, src/binary64/<f>/<f>.c of $CORE_MATH, default ../core-math), MPFR deciding where they differ.
CM = ('exp10', 'expm1', 'exp2m1', 'exp10m1', 'log10', 'log1p', 'log2p1', 'log10p1', 'atanpi', 'asinpi', 'acospi',
      'rsqrt', 'cbrt', 'erf', 'erfc', 'tgamma', 'lgamma')


def cm_of(name):
    """The CORE-MATH function of a family of CM, or None."""
    return next((f for f in CM if name.startswith(f'mathri_{f}_')), None)


def core_math():
    d = Path(os.environ.get('CORE_MATH') or ROOT.parent / 'core-math')
    if not (d / 'src' / 'binary64').is_dir():
        fail(f'no CORE-MATH checkout in {d}: set CORE_MATH to one')
    return d
# The file of hard-to-round inputs of a function: the first matching prefix.
WC = [('mathri_sinpi_', 'SINPI_WC'), ('mathri_cospi_', 'COSPI_WC'), ('mathri_tanpi_', 'TANPI_WC'),
      ('mathri_exp2_', 'EXP2_WC'), ('mathri_exp_', 'EXP_WC'), ('mathri_log2_', 'LOG2_WC'),
      ('mathri_log_', 'LOG_WC'), ('mathri_atan_', 'ATAN_WC'),
      ('mathri_asin_', 'ASIN_WC'), ('mathri_acos_', 'ACOS_WC'),
      *((f'mathri_{h}_', f'{h.upper()}_WC') for h in HYP),
      *((f'mathri_{f}_', f'{f.upper()}_WC') for f in CM), ('mathri_cos', 'COS_WC'),
      ('mathri_tan', 'TAN_WC'), ('', 'SIN_WC')]


def wc_of(name):
    """The file of hard-to-round inputs given for the function, or None; for a family of CM, by
    default CORE-MATH's."""
    wc = os.environ.get(next(v for pre, v in WC if name.startswith(pre)))
    if not wc and (f := cm_of(name)):
        wc = core_math() / 'src' / 'binary64' / f / f'{f}.wc'
    return wc or None


def random_test(name):
    """The source of the function's random test."""
    if cm_of(name):
        return 'random_cm64.c'
    if PI.match(name):
        return 'random_pi64.c'
    if name.startswith(('mathri_exp2_', 'mathri_exp_')):
        return 'random_exp2_64.c'
    if name.startswith(('mathri_log2_', 'mathri_log_')):
        return 'random_log2_64.c'
    if name.startswith(ATAN):
        return 'random_atan64.c'
    if name.startswith(tuple(f'mathri_{h}_' for h in HYP)):
        return 'random_hyp64.c'
    return 'random_sin64.c'


def test_defs(name):
    """(-D flags of the random test, -D flags of the hard-case test)."""
    if f := cm_of(name):
        return [f'-DMATHRI_TEST_{f.upper()}'], [f'-DMATHRI_TEST_{f.upper()}']
    if mt := PI.match(name):
        return [f'-DKIND={["sin", "cos", "tan"].index(mt.group(1))}'], \
            [f'-DMATHRI_TEST_{mt.group(1).upper()}PI']
    if name.startswith('mathri_exp2_'):
        return [], ['-DMATHRI_TEST_EXP2']
    if name.startswith('mathri_exp_'):
        return ['-DMATHRI_TEST_EXP'], ['-DMATHRI_TEST_EXP']
    if name.startswith('mathri_log2_'):
        return [], ['-DMATHRI_TEST_LOG2']
    if name.startswith('mathri_log_'):
        return ['-DMATHRI_TEST_LOG'], ['-DMATHRI_TEST_LOG']
    for pre, d, hd in ((ATAN[0], '', '-DMATHRI_TEST_ATAN'), (ATAN[1], '-DMATHRI_TEST_ASIN', '-DMATHRI_TEST_ASIN'),
                       (ATAN[2], '-DMATHRI_TEST_ACOS', '-DMATHRI_TEST_ACOS')):
        if name.startswith(pre):
            return [d] if d else [], [hd]
    for h in HYP:
        if name.startswith(f'mathri_{h}_'):
            return [f'-DMATHRI_TEST_{h.upper()}'], [f'-DMATHRI_TEST_{h.upper()}']
    for pre, d in (('mathri_cos', '-DMATHRI_TEST_COS'), ('mathri_tan', '-DMATHRI_TEST_TAN')):
        if name.startswith(pre):
            return [d], [d]
    return [], []


def main():
    c = Check('build/c')
    n = sys.argv[2] if len(sys.argv) > 2 else '3200000'
    c.emit()
    c.objects(*LAYERS)
    c.check_object()
    c.check_exports()
    c.check_default_link()
    # The lane counts the target has.
    macros = c.macros()
    lanes = [2] + [4] * ('define MATHRI_VEC256 ' in macros) + [8] * ('define MATHRI_VEC512 ' in macros)
    scripts = ['tools/check_c64.py', 'tools/checklib.py']
    common_c = c.common(*scripts, 'tests/spmd_ref.h', 'tests/hard_sin64.c', 'tests/vec_sin64.c', 'tests/rmode.c',
                        'tests/flags_sample.c')
    common_d = c.common(*scripts, 'tests/diff_sin64.c', 'tests/DiffEval64.lean')

    def altm(name):
        """Whether a function runs, outside round-to-nearest, a program proved in the caller's mode
        (MATHRI_RM_ALT64): its random test runs in each directed mode too. An FMA-free program may keep
        the guard where the FMA one does not (MATHRI_RM_ENTRY, in the #else of the same file)."""
        ctext = (Path(c.src) / 'impl' / f'{name[len("mathri_"):]}.c').read_text(encoding='utf-8')
        return 'MATHRI_RM_ALT64(' in ctext and not (c.nofma and f'MATHRI_RM_ENTRY({c.impl(name)},' in ctext)

    def key64(name, p, req):
        """The key of a function's checks: it covers its random test and its file of hard cases."""
        wc = wc_of(name)
        hard = file_hash(wc) if p in ('cr', 'in') and wc else ''
        cm = file_hash(cm_src(f)) if (f := cm_of(name)) else ''
        alt = ' alt' if altm(name) else ''
        return c.key(common_c, name,
                     f'{name} {p} {req} {n} {file_hash("tests/" + random_test(name))} {hard} {cm}{alt}')

    def cm_src(f):
        return core_math() / 'src' / 'binary64' / f / f'{f}.c'

    def cm_obj(f):
        """CORE-MATH's cr_<f>, compiled with its own flags (every rounding mode)."""
        o = c.o(f'cm_{f}.o')
        run(c.cc, '-O2', '-std=gnu11', '-frounding-math', '-ffp-contract=off', '-w', '-c', cm_src(f),
            '-o', o)
        return o

    rows = [r for r in c.manifest('manifest64.txt', 3) if r[2] != ('fma' if c.nofma else 'nofma')]
    only = os.environ.get('ONLY')
    if only:
        rows = [r for r in rows if re.match(only, r[0])]
        if not rows and not rows2(c, 64):
            fail(f'ONLY={only}: no binary64 function matches')
    todo, diffs = [], []
    for name, p, req in rows:
        if not c.cached(name, 'diff', c.key(common_d, name, f'{name} {p} {req}')):
            diffs.append(name)
        if c.cached(name, 'c64', key64(name, p, req)):
            say(f'{name}: passed before')
        else:
            todo.append((name, p, req))

    def dirm(name, p):
        """Whether a correctly rounded function is correctly rounded in every mode: it takes the directed
        modes from an interval version (MATHRI_RM_DIR), or its program rounds in every mode itself
        (Mathri.Registry.crModes64, mathri-emit's comment)."""
        ctext = (Path(c.src) / 'impl' / f'{name[len("mathri_"):]}.c').read_text(encoding='utf-8')
        return p == 'cr' and ('MATHRI_RM_DIR(' in ctext or
                              'by the same program without the rounding-mode guard' in ctext)

    # Random words, and with the file of hard cases (p = cr) those, against MPFR.
    mathri_o = c.lib()
    for name, p, req in todo:
        say(f'{name} (p = {p}):')
        rdef, hdef = test_defs(name)
        ival = ['-DMATHRI_TEST_IN'] if p == 'in' else []
        ival += ['-DMATHRI_TEST_DIR', '-frounding-math'] if dirm(name, p) else []
        cm = [f'-DCM_F=cr_{f}', cm_obj(f)] if (f := cm_of(name)) else []
        c.link(f'random_{name}', POSIX, f'-DFN={c.impl(name)}', rdef, ival, c.inc, c.mpfr_inc,
               f'tests/{random_test(name)}', cm, mathri_o, c.mpfr_lib, '-lm', '-lpthread')
        c.run_exe(f'random_{name}', p, n, c.ncpu)
        for mode in ('FE_DOWNWARD', 'FE_UPWARD', 'FE_TOWARDZERO') if altm(name) else ():
            say(f'{name} (p = {p}, {mode}):')
            c.link(f'random_{name}_{mode}', POSIX, f'-DFN={c.impl(name)}', rdef, ival,
                   f'-DMATHRI_TEST_RMODE={mode}', '-frounding-math', c.inc, c.mpfr_inc,
                   f'tests/{random_test(name)}', cm, mathri_o, c.mpfr_lib, '-lm', '-lpthread')
            c.run_exe(f'random_{name}_{mode}', p, n, c.ncpu)
        vfn = c.spmd_fn(name, p, 64)
        if len(vfn) > 1:  # the SPMD versions' program, within the same bound
            say(f'{name} (p = {p}, SPMD):')
            c.link(f'random_{name}', POSIX, vfn, rdef, c.inc, c.mpfr_inc, f'tests/{random_test(name)}', cm,
                   mathri_o, c.mpfr_lib, '-lm', '-lpthread')
            c.run_exe(f'random_{name}', p, n, c.ncpu)
        wc = wc_of(name)
        if p in ('cr', 'in') and wc:
            c.link(f'hard_{name}', f'-DFN={c.impl(name)}', hdef, ival, c.inc, c.mpfr_inc,
                   'tests/hard_sin64.c', mathri_o, c.mpfr_lib, '-lm')
            c.run_exe(f'hard_{name}', stdin=wc)

    # SPMD: every NAME_xL (L = 2, 4, 8, as the target has them) against NAME, bit for bit, on random words; with the
    # target's layer, the reference layer (MATHRI_VEC_REFERENCE), the reference layer without clang's vector
    # builtins (MATHRI_VEC_NO_BUILTINS) and per-lane code only (MATHRI_VEC_FALLBACK). The file of hard cases
    # (millions of words for some functions) goes to the target's layer only: the other layers differ from it in
    # how lanes are spelled, not in the paths the words take.
    for name, p, req in todo:
        wc = wc_of(name) if p in ('cr', 'in') else None
        ival = ['-DMATHRI_TEST_IN'] if p == 'in' else []
        for o, _ in LAYERS:
            for L in lanes:
                c.link(f'vec64_{name}', POSIX, c.spmd_fn(name, p, 64), f'-DLANES={L}', ival, c.inc,
                       'tests/vec_sin64.c', c.lib(o), '-lpthread')
                c.run_exe(f'vec64_{name}', n, c.ncpu, stdin=wc if o == 'mathri' else None)

    # Rounding modes: in RU, RD and RZ every function and its SPMD versions give the RN bits (the
    # guard), and the guard compiles away with -DMATHRI_RM_GUARD=0.
    # A function without its guard differs on most inexact results, so a few thousand words would show it.
    c.objects(('mathri_norm', '-DMATHRI_RM_GUARD=0'))
    for name, p, req in todo:
        ival = ['-DMATHRI_TEST_IN'] if p == 'in' else []
        ival += ['-DMATHRI_TEST_DIR'] if dirm(name, p) else []
        ival += ['-DMATHRI_TEST_DIR', '-DMATHRI_TEST_ANY'] if altm(name) else []
        for fn in c.rmode_fns(name, p, 64):
            c.link(f'rmode_{name}', '-frounding-math', '-DMATHRI_TEST_F64', ival, fn, c.inc,
                   'tests/rmode.c', mathri_o, '-lm')
            c.run_exe(f'rmode_{name}', 16384 if name.endswith('cr_acc') else 65536)
        # Exception flags (C's Annex F, all but inexact), on sampled inputs; an interval version
        # has none (it is not a C function).
        if p != 'in':
            dflags = ['-DMATHRI_TEST_DIR', '-frounding-math'] if dirm(name, p) else []
            c.link(f'flags64_{name}', '-DF64', *flag_defs(name), dflags, f'-DFN={c.impl(name)}', c.inc,
                   'tests/flags_sample.c', mathri_o, '-lm')
            say('flags: ', end='')
            c.run_flags(f'flags64_{name}', 1000000, p)
        c.passed(name, 'c64', key64(name, p, req))

    check2(c, 64, lanes, scripts)

    # Differential: the C against FloatLib's semantics, bit for bit. The correctly rounded
    # functions get fewer words: FloatLib's semantics is slow on their accurate path.
    if not diffs:
        say('differential test: passed before')
        return
    nd, ndcr = 20000, 1000
    with open(c.o('diff64_c.txt'), 'wb') as f:
        for name, p, req in rows:
            if name in diffs:
                c.link(f'diff64_{name}', f'-DFN={c.impl(name)}', ['-DMATHRI_TEST_IN'] * (p == 'in'), c.inc,
                       'tests/diff_sin64.c', mathri_o)
                c.run_exe(f'diff64_{name}', ndcr if p in ('cr', 'in') else nd, stdout=f)
    if not c.differential('diff64_c.txt', 'diff64_lean.txt',
                          ['diff-eval64', nd, ndcr, 'nofma' if c.nofma else 'all', diffs]):
        return
    for name, p, req in rows:
        if name in diffs:
            c.passed(name, 'diff', c.key(common_d, name, f'{name} {p} {req}'))


if __name__ == '__main__':
    main()
