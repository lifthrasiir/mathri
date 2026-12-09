#!/usr/bin/env python3
"""Emit the certified C, check the build contract, and check every binary32 function (manifest.txt):

- exhaustive: its widest SPMD version (x16, or the widest the target has) on every word of its
  domain against the reference (MPFR or libm's double function);
- SPMD: the scalar function and every NAME_xL (L = 4, 8, 16), with the target's layer, the reference
  layer (MATHRI_VEC_REFERENCE), the reference layer without clang's vector builtins
  (MATHRI_VEC_NO_BUILTINS) and per-lane code only (MATHRI_VEC_FALLBACK), against each other on a
  sample: every 32-bit constant of the function's C plus and minus 1 (its exception words and
  thresholds), the special words and random words, each among neighbouring and among random words;
- the rounding-mode guard, and the differential test of the printer;
- every public name against the program it runs (tests/exports.c, both formats);
- the functions of two binary32 arguments (manifest2.txt): against MPFR on random and hard pairs
  (tests/random_hypotf.c for hypotf), the SPMD versions against the scalar function on pairs
  (tests/vec2.c), the rounding-mode guard, and the differential test (tests/DiffEval2.lean).

All versions are printed from one program, so the exhaustive run of one stands for all of them.
A function whose C, test sources and compiler have not changed since it passed is not checked again
(tools/checklib.py; CHECK_ALL=1 checks every function).

Usage: tools/check_c.py [OUTDIR]   (default build/c)

With NOFMA=1 (default OUTDIR build/c-nofma) the C is compiled with -DMATHRI_NO_FMA, as for a target
without FMA: the functions that exist only with FMA (manifest field `fma`) are skipped, the object
is checked to have no FMA instruction, and the differential test runs the FMA-free variants.
CC, MPFR_PREFIX, NRANDOM, NPAIRS, NM and OBJDUMP override the compiler, MPFR's prefix, the random
SPMD sample, the pairs per class of the two-argument tests and the tools. Run under tools/leanw.py:
it builds and runs Lean.
"""
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checklib import Check, file_hash, say  # noqa: E402

LAYERS = [('mathri', None), ('mathri_ref', '-DMATHRI_VEC_REFERENCE'),
          ('mathri_nb', '-DMATHRI_VEC_NO_BUILTINS'), ('mathri_fb', '-DMATHRI_VEC_FALLBACK')]
TEST_DEF = [('mathri_cosf', '-DMATHRI_TEST_COS'), ('mathri_tanf', '-DMATHRI_TEST_TAN'),
            ('mathri_exp2f', '-DMATHRI_TEST_EXP2'), ('mathri_expf', '-DMATHRI_TEST_EXP'),
            ('mathri_log2f', '-DMATHRI_TEST_LOG2'), ('mathri_logf', '-DMATHRI_TEST_LOG'),
            ('mathri_atanf', '-DMATHRI_TEST_ATAN'), ('mathri_asinf', '-DMATHRI_TEST_ASIN'),
            ('mathri_acosf', '-DMATHRI_TEST_ACOS')]
PIF = re.compile(r'mathri_(sin|cos|tan)pif_')
POSIX = '-D_POSIX_C_SOURCE=200809L'


def main():
    c = Check('build/c')
    nrandom = os.environ.get('NRANDOM') or '4194304'
    c.emit()
    c.objects(*LAYERS)
    c.check_object()
    c.check_exports()

    # The lane counts the target has, the widest last.
    macros = c.macros()
    lanes = [4] + [8] * ('define MATHRI_VEC256 ' in macros) + [16] * ('define MATHRI_VEC512 ' in macros)
    wide = lanes[-1]
    scripts = ['tools/check_c.py', 'tools/checklib.py']
    common_c = c.common(*scripts, 'tests/lanes32.h', 'tests/vec_sinf.c', 'tests/rmode.c')
    common_d = c.common(*scripts, 'tests/diff_sinf.c', 'tests/DiffEval.lean')
    rows = [r for r in c.manifest('manifest.txt', 4) if not (c.nofma and r[3] == 'fma')]
    diffs = []
    for name, M, p, req in rows:
        line = f'{name} {M} {p} {req}'
        if not c.cached(name, 'diff', c.key(common_d, name, line)):
            diffs.append(name)
        # the key covers the one exhaustive test the function runs
        harness = ('exhaustive_pif.c' if PIF.match(name) else
                   'exhaustive_sinf_cr.c' if p == 'cr' else 'exhaustive_sinf.c')
        k = c.key(common_c, name, f'{line} {file_hash("tests/" + harness)}')
        if c.cached(name, 'c', k):
            say(f'{name}: passed before')
            continue

        # Exhaustive: NAME_x<wide> on every finite float with |x| <= M, against libm's double sin
        # (cos for mathri_cosf*, tan for mathri_tanf*, exp2 for mathri_exp2f*, exp for mathri_expf*,
        # log2 for mathri_log2f*, log for mathri_logf*, atan, asin and acos for mathri_atanf*, …); for a correctly rounded function (p = cr),
        # every word against MPFR, bit for bit; sinpif, cospif and tanpif on every word against MPFR
        # (tests/exhaustive_pif.c), the zeros and poles against IEEE 754.
        say(f'{name} (x{wide}): ', end='')
        exe = f'exhaustive_{name}'
        common = [POSIX, f'-DFN={c.impl(name)}']
        if mt := PIF.match(name):
            kind = ['sin', 'cos', 'tan'].index(mt.group(1))
            c.link(exe, common, f'-DKIND={kind}', f'-DLANES={wide}', f'-I{c.out}', '-Itests',
                   c.mpfr_inc, 'tests/exhaustive_pif.c', c.o('mathri.o'), c.mpfr_lib, '-lm', '-lpthread')
            c.run_exe(exe, p, c.ncpu)
        else:
            fdef = next((d for pre, d in TEST_DEF if name.startswith(pre)), None)
            if p == 'cr':
                c.link(exe, common, fdef, f'-DLANES={wide}', f'-I{c.out}', '-Itests', c.mpfr_inc,
                       'tests/exhaustive_sinf_cr.c', c.o('mathri.o'), c.mpfr_lib, '-lm', '-lpthread')
                c.run_exe(exe, c.ncpu)
            else:
                c.link(exe, common, fdef, f'-DLANES={wide}', f'-I{c.out}', '-Itests',
                       'tests/exhaustive_sinf.c', c.o('mathri.o'), '-lm', '-lpthread')
                c.run_exe(exe, M, p, c.ncpu)

        # SPMD: the scalar function and every version against each other on the sample.
        words = c.o(f'words_{name}.txt')
        words.write_text(c.words(name), encoding='utf-8')
        for o, _ in LAYERS:
            for L in lanes:
                c.link(f'vec_{name}', POSIX, f'-DFN={c.impl(name)}', f'-DLANES={L}', f'-I{c.out}',
                       'tests/vec_sinf.c', c.o(f'{o}.o'), '-lpthread')
                say(f'{o}: ', end='')
                c.run_exe(f'vec_{name}', c.ncpu, words, nrandom)

        # Rounding modes: in RU, RD and RZ the function and its SPMD versions give the RN bits.
        c.link(f'rmode_{name}', '-frounding-math', f'-DFN={c.impl(name)}', f'-I{c.out}', 'tests/rmode.c',
               c.o('mathri.o'))
        c.run_exe(f'rmode_{name}', 1048576)
        c.passed(name, 'c', k)

    # The guard compiles away with -DMATHRI_RM_GUARD=0.
    c.compile('-DMATHRI_RM_GUARD=0', '-c', c.o('mathri.c'), '-o', c.o('mathri_norm.o'))

    check2(c, lanes)

    # Differential: the C against FloatLib's semantics, bit for bit (NaN payloads included, which
    # match on AArch64; x86 produces a different default NaN for out-of-domain inputs).
    if not diffs:
        say('differential test: passed before')
        return
    n = 20000
    with open(c.o('diff_c.txt'), 'wb') as f:
        for name in diffs:
            c.link(f'diff_{name}', f'-DFN={c.impl(name)}', f'-I{c.out}', 'tests/diff_sinf.c', c.o('mathri.o'))
            c.run_exe(f'diff_{name}', n, stdout=f)
    c.differential('diff_c.txt', 'diff_lean.txt',
                   ['tests/DiffEval.lean', n, 'nofma' if c.nofma else 'all', diffs])
    for name, M, p, req in rows:
        if name in diffs:
            c.passed(name, 'diff', c.key(common_d, name, f'{name} {M} {p} {req}'))


# The MPFR test of each family of two binary32 arguments: the first matching prefix.
RANDOM2 = [('mathri_hypotf_', 'random_hypotf.c')]


def check2(c, lanes):
    """The functions of two binary32 arguments (manifest2.txt, bits 32)."""
    npairs = os.environ.get('NPAIRS') or '1000000'
    scripts = ['tools/check_c.py', 'tools/checklib.py']
    common_c = c.common(*scripts, 'tests/vec2.c', 'tests/rmode.c')
    common_d = c.common(*scripts, 'tests/diff2.c', 'tests/DiffEval2.lean')
    rows = [r for r in c.manifest('manifest2.txt', 4)
            if r[1] == '32' and not (c.nofma and r[3] == 'fma')]
    diffs = []
    for name, bits, p, req in rows:
        line = f'{name} {bits} {p} {req}'
        if not c.cached(name, 'diff', c.key(common_d, name, line)):
            diffs.append(name)
        harness = next(h for pre, h in RANDOM2 if name.startswith(pre))
        k = c.key(common_c, name, f'{line} {npairs} {file_hash("tests/" + harness)}')
        if c.cached(name, 'c', k):
            say(f'{name}: passed before')
            continue

        # Against MPFR: bit for bit (p = cr), else within 2^p ulp.
        say(f'{name}: ', end='')
        c.link(f'random_{name}', f'-DFN={c.impl(name)}', f'-DP={-1 if p == "cr" else p}', c.mpfr_inc,
               f'tests/{harness}', c.o('mathri.o'), c.mpfr_lib, '-lm')
        c.run_exe(f'random_{name}', npairs)

        # SPMD: every version against the scalar function, with every layer.
        for o, _ in LAYERS:
            for L in lanes:
                c.link(f'vec2_{name}', POSIX, f'-DFN={c.impl(name)}', f'-DLANES={L}', f'-I{c.out}',
                       'tests/vec2.c', c.o(f'{o}.o'))
                say(f'{o}: ', end='')
                c.run_exe(f'vec2_{name}', npairs)

        # Rounding modes, as for one argument.
        c.link(f'rmode_{name}', '-frounding-math', '-DMATHRI_TEST_ARGS2', f'-DFN={c.impl(name)}',
               f'-I{c.out}', 'tests/rmode.c', c.o('mathri.o'))
        c.run_exe(f'rmode_{name}', 1048576)
        c.passed(name, 'c', k)

    if not diffs:
        say('differential test (two arguments): passed before')
        return
    n = 20000
    with open(c.o('diff2_c.txt'), 'wb') as f:
        for name in diffs:
            c.link(f'diff2_{name}', f'-DFN={c.impl(name)}', f'-I{c.out}', 'tests/diff2.c', c.o('mathri.o'))
            c.run_exe(f'diff2_{name}', n, stdout=f)
    c.differential('diff2_c.txt', 'diff2_lean.txt',
                   ['tests/DiffEval2.lean', n, 'nofma' if c.nofma else 'all', diffs])
    for name, bits, p, req in rows:
        if name in diffs:
            c.passed(name, 'diff', c.key(common_d, name, f'{name} {bits} {p} {req}'))


if __name__ == '__main__':
    main()
