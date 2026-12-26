#!/usr/bin/env python3
"""Emit the certified C into c/, check the build contract, and check every binary32 function
(manifest.txt):

- exhaustive: its widest SPMD version (x16, or the widest the target has) on every word of its
  domain against the function's reference table: the correctly rounded values and the sides of the
  exact ones, made once with MPFR (tests/reftab.h; tools/reftab.py makes them in $MATHRI_REFTAB,
  default build/reftab, and the run fails without them);
- SPMD: the scalar function and every NAME_xL (L = 4, 8, 16), with the target's layer, the reference
  layer (MATHRI_VEC_REFERENCE), the reference layer without clang's vector builtins
  (MATHRI_VEC_NO_BUILTINS) and per-lane code only (MATHRI_VEC_FALLBACK), against each other on a
  sample: every 32-bit constant of the function's C plus and minus 1 (its exception words and
  thresholds), the special words and random words, each among neighbouring and among random words;
- the exception flags of the scalar function on every word of its domain, against C's Annex F (all
  but inexact; tests/flags32.c);
- the rounding-mode guard, and the differential test of the printer;
- an interval version (p = in): both ends on every word against RD and RU (tests/exhaustive_in.c),
  and both ends in the SPMD, rounding-mode and differential tests (-DMATHRI_TEST_IN);
- a correctly rounded function in every mode, which takes the directed modes from an interval
  version (its C has MATHRI_RM_DIR) or rounds in every mode itself (Mathri.Registry.crModes32):
  the scalar function and its widest SPMD version on every word in RD, RU and RZ
  (tests/exhaustive_dir.c), its flags in every mode, and its SPMD versions against it in each mode
  (-DMATHRI_TEST_DIR);
- every public name against the program it runs (tests/exports.c, both formats);
- the functions of two binary32 arguments (manifest2.txt): against MPFR on random and hard pairs
  (tests/random_hypotf.c for hypotf, tests/random_atan2f.c for atan2f), the SPMD versions against
  the scalar function on pairs (tests/vec2.c), the rounding-mode guard, and the differential test
  (tests/DiffEval2.lean).

The versions of a function are printed from one program, so the exhaustive run of one stands for all of
them. Where the scalar function runs a program of its own (Mathri.Registry.Rung.spmd), it has the
exhaustive tests as well.
A function whose C, test sources and compiler have not changed since it passed is not checked again
(tools/checklib.py; CHECK_ALL=1 checks every function).

Usage: tools/check_c.py [OUTDIR]   (objects and tests; default build/c)

With LEAN=0 the C in c/ is checked as it is, without Lean: nothing is emitted and the differential
tests are skipped. MATHRI_C=DIR takes the C in DIR in place of c/. Two runs at once must not both emit (they would rewrite c/ under each other).
With NOFMA=1 (default OUTDIR build/c-nofma) the C is compiled with -DMATHRI_NO_FMA, as for a target
without FMA: the functions that exist only with FMA (manifest field `fma`) are skipped, the objects
are checked to have no FMA instruction, and the differential test runs the FMA-free ladders.
Without NOFMA=1 the functions that exist only without FMA (manifest field `nofma`) are skipped.
CC, MPFR_PREFIX, NRANDOM, NPAIRS, NM and OBJDUMP override the compiler, MPFR's prefix, the random
SPMD sample, the pairs per class of the two-argument tests and the tools. NTHREADS sets the threads
of the compiler and the tests (default: the CPUs the process may run on), and of the Lean build:
at most NTHREADS modules at once, each on one thread (tools/buildpar.py --jobs). ONLY=REGEX checks
only the binary32 functions whose name matches REGEX from the start, of one argument or two, and
fails if none does. SAMPLE=N replaces every exhaustive test by one on N random words (3200000, as the
binary64 tests take per class), one in each of N equal parts of the words, with every constant of the
function's C plus and minus 1 and the special words (tests/sample32.h): a spot check, for a change that
leaves the programs as they are. It is remembered apart: a function that passed it still has the
exhaustive test to pass, and one that passed that is not sampled. Run under tools/leanw.py: it builds and runs Lean (unless LEAN=0).
"""
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checklib import POLES, Check, any_mode, check2, fail, family, file_hash, rows2, say  # noqa: E402
from reftab import find, header, table_dir  # noqa: E402

LAYERS = [('mathri', None), ('mathri_ref', '-DMATHRI_VEC_REFERENCE'),
          ('mathri_nb', '-DMATHRI_VEC_NO_BUILTINS'), ('mathri_fb', '-DMATHRI_VEC_FALLBACK')]
TEST_DEF = [('mathri_cosf', '-DMATHRI_TEST_COS'), ('mathri_tanf', '-DMATHRI_TEST_TAN'),
            ('mathri_exp2f', '-DMATHRI_TEST_EXP2'), ('mathri_expf', '-DMATHRI_TEST_EXP'),
            ('mathri_log2f', '-DMATHRI_TEST_LOG2'), ('mathri_logf', '-DMATHRI_TEST_LOG'),
            ('mathri_atanf', '-DMATHRI_TEST_ATAN'), ('mathri_asinf', '-DMATHRI_TEST_ASIN'),
            ('mathri_acosf', '-DMATHRI_TEST_ACOS'), ('mathri_sinhf', '-DMATHRI_TEST_SINH'),
            ('mathri_coshf', '-DMATHRI_TEST_COSH'), ('mathri_tanhf', '-DMATHRI_TEST_TANH'),
            ('mathri_asinhf', '-DMATHRI_TEST_ASINH'), ('mathri_acoshf', '-DMATHRI_TEST_ACOSH'),
            ('mathri_atanhf', '-DMATHRI_TEST_ATANH'), ('mathri_sinpif', '-DMATHRI_TEST_SINPI'),
            ('mathri_cospif', '-DMATHRI_TEST_COSPI'), ('mathri_tanpif', '-DMATHRI_TEST_TANPI'),
            *((f'mathri_{f}f', f'-DMATHRI_TEST_{f.upper()}') for f in
              ('exp10', 'expm1', 'exp2m1', 'exp10m1', 'log10', 'log1p', 'log2p1', 'log10p1',
               'atanpi', 'asinpi', 'acospi', 'erf', 'erfc', 'cbrt', 'rsqrt', 'tgamma', 'lgamma'))]
PIF = re.compile(r'mathri_(sin|cos|tan)pif_')


def table_of(name):
    """The reference table of a binary32 function: mathri_sinf_p3_m256 -> sinf."""
    return name[len('mathri_'):].split('_')[0]
POSIX = '-D_POSIX_C_SOURCE=200809L'


def main():
    c = Check('build/c')
    nrandom = os.environ.get('NRANDOM') or '4194304'
    sample = os.environ.get('SAMPLE') or None
    if sample and not (sample.isdigit() and 0 < int(sample) <= 2 ** 31):
        fail(f'SAMPLE={sample}: not a number of words from 1 to 2^31')
    # the tests read these: never from the caller's environment
    for v in ('MATHRI_TEST_SAMPLE', 'MATHRI_TEST_WORDS'):
        os.environ.pop(v, None)
    if sample:
        os.environ['MATHRI_TEST_SAMPLE'] = sample
        say(f'SAMPLE={sample}: on a sample of the words, not all of them')
    c.emit()
    c.objects(*LAYERS)
    c.check_object()
    c.check_exports()
    c.check_default_link()

    # The lane counts the target has, the widest last.
    macros = c.macros()
    lanes = [4] + [8] * ('define MATHRI_VEC256 ' in macros) + [16] * ('define MATHRI_VEC512 ' in macros)
    wide = lanes[-1]
    scripts = ['tools/check_c.py', 'tools/checklib.py']
    common_c = c.common(*scripts, 'tests/lanes32.h', 'tests/spmd_ref.h', 'tests/vec_sinf.c', 'tests/rmode.c',
                        'tests/reftab.h', 'tests/sample32.h', 'tests/xzdec.h', 'tests/flags32.c', 'tests/pool.h', 'tests/mpfr_ref.h',
                        'tests/exhaustive_dir.c', 'tests/pif_ieee.h')
    common_d = c.common(*scripts, 'tests/diff_sinf.c', 'tests/DiffEval.lean')
    rows = [r for r in c.manifest('manifest.txt', 4) if r[3] != ('fma' if c.nofma else 'nofma')]
    only = os.environ.get('ONLY')
    if only:
        rows = [r for r in rows if re.match(only, r[0])]
        if not rows and not rows2(c, 32):
            fail(f'ONLY={only}: no binary32 function matches')
    tabs = table_dir()
    os.environ['MATHRI_REFTAB'] = str(tabs)
    funcs = sorted({table_of(r[0]) for r in rows})
    missing = [f for f in funcs if not find(tabs, f)]
    if missing:
        fail(f'no reference table of {" ".join(missing)} in {tabs}: make them with '
             f'tools/reftab.py {" ".join(missing)}')
    diffs = []
    for name, M, p, req in rows:
        line = f'{name} {M} {p} {req}'
        if not c.cached(name, 'diff', c.key(common_d, name, line)):
            diffs.append(name)
        # the key covers the one exhaustive test the function runs
        ival = ['-DMATHRI_TEST_IN'] if p == 'in' else []
        harness = ('exhaustive_in.c' if ival else 'exhaustive_pif.c' if PIF.match(name) else
                   'exhaustive_sinf_cr.c' if p == 'cr' else 'exhaustive_sinf.c')
        tab = table_of(name)
        # a correctly rounded function in every mode: its C takes the directed modes from an
        # interval version (MATHRI_RM_DIR), or its program rounds in every mode itself
        # (Mathri.Registry.crModes32, mathri-emit's comment)
        ctext = (Path(c.src) / 'impl' / f'{name[len("mathri_"):]}.c').read_text(encoding='utf-8')
        dirm = p == 'cr' and (re.search(r'MATHRI_RM_DIRA?\(', ctext) is not None or
                              'by the same program without the rounding-mode guard' in ctext)
        # a program proved in every rounding mode, printed without the guard (in the FMA-free build
        # the guard stays where the FMA-free program has its own, unless the variant is proved in
        # every mode too)
        anym = any_mode(ctext, c.impl(name), c.nofma)
        k = c.key(common_c, name, f'{line} {file_hash("tests/" + harness)}{" dir" if anym else ""} '
                  f'{header(find(tabs, tab))[3]:016x}')
        ks = f'{k} {sample}'
        if c.cached(name, 'c', k) or sample and c.cached(name, 'sample', ks):
            say(f'{name}: passed before')
            continue
        words = c.o(f'words_{name}.txt')
        words.write_text(c.words(name), encoding='utf-8')
        if sample:
            os.environ['MATHRI_TEST_WORDS'] = str(words)

        # Exhaustive (or on a sample): NAME_x<wide> on every finite float with |x| <= M, against the table of its
        # function (sinf for mathri_sinf*, cosf for mathri_cosf*, …); for a correctly rounded
        # function (p = cr), every word, bit for bit; sinpif, cospif and tanpif on every word
        # (tests/exhaustive_pif.c), the zeros and poles against IEEE 754.
        # The widest version, and the scalar function when that runs a program of its own.
        for L in [wide] + [1] * c.own_scalar(name):
            say(f'{name} (x{L}): ', end='')
            exe = f'exhaustive_{name}'
            common = [POSIX, f'-DFN={c.impl(name)}', f'-DREFTAB="{tab}"', '-Itests']
            fdef = next((d for pre, d in TEST_DEF if name.startswith(pre)), None)
            if (mt := PIF.match(name)) and not ival:
                kind = ['sin', 'cos', 'tan'].index(mt.group(1))
                c.link(exe, common, f'-DKIND={kind}', f'-DLANES={L}', c.inc,
                       'tests/exhaustive_pif.c', c.lib(), '-lm', '-lpthread')
                c.run_exe(exe, p, c.ncpu)
                # without the guard: the same bound and IEEE zeros and poles in each directed mode
                for mode in ('FE_UPWARD', 'FE_DOWNWARD', 'FE_TOWARDZERO') if anym else ():
                    c.link(f'{exe}_{mode}', common, f'-DKIND={kind}', f'-DLANES={L}',
                           f'-DMATHRI_TEST_RMODE={mode}', '-frounding-math', c.inc,
                           'tests/exhaustive_pif.c', c.lib(), '-lm', '-lpthread')
                    say(f'{name} (x{L}, {mode}): ', end='')
                    c.run_exe(f'{exe}_{mode}', p, c.ncpu)
            else:
                if ival:
                    c.link(exe, common, fdef, f'-DLANES={L}', c.inc, c.mpfr_inc,
                           'tests/exhaustive_in.c', c.lib(), c.mpfr_lib, '-lm', '-lpthread')
                    c.run_exe(exe, c.ncpu)
                    # without the guard: the same ends in each directed mode
                    for mode in ('FE_UPWARD', 'FE_DOWNWARD', 'FE_TOWARDZERO') if anym else ():
                        c.link(f'{exe}_{mode}', common, fdef, f'-DLANES={L}',
                               f'-DMATHRI_TEST_RMODE={mode}', '-frounding-math', c.inc, c.mpfr_inc,
                               'tests/exhaustive_in.c', c.lib(), c.mpfr_lib, '-lm', '-lpthread')
                        say(f'{name} (x{L}, {mode}): ', end='')
                        c.run_exe(f'{exe}_{mode}', c.ncpu)
                elif p == 'cr':
                    c.link(exe, common, fdef, f'-DLANES={L}', c.inc,
                           'tests/exhaustive_sinf_cr.c', c.lib(), '-lm', '-lpthread')
                    c.run_exe(exe, c.ncpu)
                else:
                    c.link(exe, common, fdef, f'-DLANES={L}', c.inc,
                           'tests/exhaustive_sinf.c', c.lib(), '-lm', '-lpthread')
                    c.run_exe(exe, M, p, c.ncpu)
                    # without the guard: the same bound in each directed mode
                    for mode in ('FE_UPWARD', 'FE_DOWNWARD', 'FE_TOWARDZERO') if anym else ():
                        c.link(f'{exe}_{mode}', common, fdef, f'-DLANES={L}',
                               f'-DMATHRI_TEST_RMODE={mode}', '-frounding-math', c.inc,
                               'tests/exhaustive_sinf.c', c.lib(), '-lm', '-lpthread')
                        say(f'{name} (x{L}, {mode}): ', end='')
                        c.run_exe(f'{exe}_{mode}', M, p, c.ncpu)
        if dirm:
            # the directed modes, the scalar function and the widest SPMD version
            for L in (1, wide):
                c.link(f'dir_{name}', common, fdef, f'-DLANES={L}', '-frounding-math', c.inc,
                       c.mpfr_inc, 'tests/exhaustive_dir.c', c.lib(), c.mpfr_lib, '-lm', '-lpthread')
                say(f'{name} (x{L}): ', end='')
                c.run_exe(f'dir_{name}', c.ncpu)

        # SPMD: the scalar function and every version against each other on the sample.
        for o, _ in LAYERS:
            for L in lanes:
                c.link(f'vec_{name}', POSIX, c.spmd_fn(name, p, 32), f'-DLANES={L}', ival, c.inc,
                       'tests/vec_sinf.c', c.lib(o), '-lpthread')
                say(f'{o}: ', end='')
                c.run_exe(f'vec_{name}', c.ncpu, words, nrandom)

        # Exception flags (C's Annex F, all but inexact): the scalar function on every word of its
        # domain (an interval version has none: it is not a C function).
        if not ival:
            dflags = (['-DMATHRI_TEST_DIR', fdef, '-frounding-math', c.mpfr_inc] if dirm else [])
            c.link(f'flags_{name}', POSIX, f'-DFN={c.impl(name)}', f'-DREFTAB="{tab}"',
                   f'-DPOLE={POLES.get(family(name), 0)}', f'-DM={0 if M == "full" else M}', '-Itests', c.inc,
                   dflags, 'tests/flags32.c', c.lib(), *([c.mpfr_lib] if dirm else []), '-lm', '-lpthread')
            say('flags: ', end='')
            c.run_flags(f'flags_{name}', c.ncpu, p)

        # Rounding modes: in RU, RD and RZ the function and its SPMD versions give the RN bits; a
        # function without the guard, the scalar function's bits in that mode.
        # A function without its guard differs on most inexact results, so a few thousand words would show it.
        for fn in c.rmode_fns(name, p, 32):
            c.link(f'rmode_{name}', '-frounding-math', fn, ival,
                   ['-DMATHRI_TEST_DIR'] if dirm else [],
                   ['-DMATHRI_TEST_DIR', '-DMATHRI_TEST_ANY'] if anym else [], c.inc, 'tests/rmode.c', c.lib(), '-lm')
            c.run_exe(f'rmode_{name}', 65536)
        c.passed(name, *(('sample', ks) if sample else ('c', k)))

    # The guard compiles away with -DMATHRI_RM_GUARD=0.
    c.objects(('mathri_norm', '-DMATHRI_RM_GUARD=0'))

    check2(c, 32, lanes, ['tools/check_c.py', 'tools/checklib.py'])

    # Differential: the C against FloatLib's semantics, bit for bit (NaN payloads included on
    # AArch64; elsewhere any NaN for a NaN: x86 produces a different default NaN).
    if not diffs:
        say('differential test: passed before')
        return
    n = 20000
    with open(c.o('diff_c.txt'), 'wb') as f:
        for name in diffs:
            ival = ['-DMATHRI_TEST_IN'] * any(r[0] == name and r[2] == 'in' for r in rows)
            c.link(f'diff_{name}', f'-DFN={c.impl(name)}', ival, c.inc, 'tests/diff_sinf.c',
                   c.lib())
            c.run_exe(f'diff_{name}', n, stdout=f)
    if not c.differential('diff_c.txt', 'diff_lean.txt',
                          ['diff-eval', n, 'nofma' if c.nofma else 'all', diffs]):
        return
    for name, M, p, req in rows:
        if name in diffs:
            c.passed(name, 'diff', c.key(common_d, name, f'{name} {M} {p} {req}'))


if __name__ == '__main__':
    main()
