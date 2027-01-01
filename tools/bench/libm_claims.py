#!/usr/bin/env python3
"""What each library itself says of its functions' accuracy: writes docs/timings/claims.tsv.

    tools/bench/libm_claims.py GLIBC_ULPS LLVM_MATH_RST PXFM

GLIBC_ULPS is sysdeps/aarch64/libm-test-ulps of glibc 2.39, LLVM_MATH_RST is libc/docs/headers/math/index.rst
of LLVM 23.1.8, PXFM is a checkout of pxfm 0.2.4 (build/bench-libs/dl/pxfm-0.2.4); what musl's and Cephes' sources,
GSL's manual and Metallic's README say is below. There is a row for every function of
docs/timings/libm.tsv, in each mode, but not for CORE-MATH, all of whose functions are correctly rounded.

Columns: library, arch (`*` for any), function, name, mode, part (`re`, `im`, or `-`), ulp, kind, source. Kinds:
  cr      said to be correctly rounded: at most 0.5 ulp in RN, 1 in the other modes
  stated  a bound or worst case that the documentation or the source states
  tested  the largest error the library's authors recorded in their tests, which bounds nothing. glibc's
          are whole numbers, and 0 stands for a function without an entry there; Cephes' are relative errors e,
          here e·2^53 or e·2^24, the most ulps they can be; pxfm's are the "Max ULP" of the comments on its
          functions, which its README calls the measured maximum error
  none    nothing is said"""
import os, re, sys

MODES = ['RN', 'RD', 'RU', 'RZ']
ROOT = os.path.abspath(os.path.join(__file__, '../../..'))
T = ROOT + '/docs/timings/'
# musl 1.2.6: function: ulps in RN, in the other modes (None: nothing said), file and line under src/math.
# Where it tells apart builds with FMA, exp and exp2 count as built without (nothing contracts there), and
# log, log2 and pow, which ask for the instruction, with. That of log is computed from its formula (N = 128).
MUSL = {'exp': ('0.511', None, 'exp_data.c:27'), 'exp2': ('0.511', None, 'exp_data.c:40'), 'expf': ('0.502', '1', 'expf.c:17'),
        'exp2f': ('0.502', '1', 'exp2f.c:17'), 'log': ('0.519', None, 'log.c:108'), 'logf': ('0.818', None, 'logf.c:17'),
        'log2': ('0.547', None, 'log2.c:117'), 'log2f': ('0.752', None, 'log2f.c:17'), 'pow': ('0.54', None, 'pow.c:15'),
        'powf': ('0.82', None, 'powf.c:16'), 'cbrt': ('0.667', None, 'cbrt.c:96'), 'erf': ('1', None, 'erf.c:43'),
        'expm1': ('1', None, 'expm1.c:94'), 'log1p': ('1', None, 'log1p.c:38')}
# GSL: "a relative accuracy of approximately 2e-16", at most 2e-16·2^53 ulp
GSL = {f: ('1.8', None, 'manual, Special Functions, Modes') for f in ('comp_ellint_1', 'comp_ellint_2', 'comp_ellint_3', 'ellint_1', 'ellint_2', 'ellint_3')}
# Cephes, by its own names: the "peak" relative error of its tests in IEEE arithmetic, the largest of the rows, and
# where it is. Not lgam, psi, Ci, Chi, J and Y, whose error is absolute where the value is below 1, nor the complex
# functions, whose error is relative to the modulus: neither bounds the error of a part.
CEPHES = {'acos': ('2.2e-16', 'cmath/asin.c:75'), 'acosh': ('4.6e-16', 'cmath/acosh.c:34'),
          'asin': ('1.9e-16', 'cmath/asin.c:31'), 'asinh': ('3.7e-16', 'cmath/asinh.c:31'),
          'atan': ('1.8e-16', 'cmath/atan.c:32'), 'atan2': ('2.5e-16', 'cmath/atan.c:62'),
          'atanh': ('1.9e-16', 'cmath/atanh.c:31'), 'cbrt': ('1.5e-16', 'cmath/cbrt.c:33'),
          'cos': ('2.1e-16', 'cmath/sin.c:77'), 'cosdg': ('2.1e-16', 'cmath/sindg.c:71'),
          'cosh': ('2.6e-16', 'cmath/cosh.c:29'), 'cot': ('2.9e-16', 'cmath/tan.c:66'),
          'dawsn': ('6.9e-16', 'misc/dawsn.c:35'), 'ellpe': ('2.1e-16', 'ellf/ellpe.c:43'),
          'ellpk': ('2.5e-16', 'ellf/ellpk.c:46'), 'erf': ('3.7e-16', 'cprob/ndtr.c:87'),
          'erfc': ('1.3e-15', 'cprob/ndtr.c:129'), 'exp': ('2.0e-16', 'cmath/exp.c:35'),
          'exp10': ('2.2e-16', 'cmath/exp10.c:34'), 'exp2': ('1.8e-16', 'cmath/exp2.c:35'),
          'expx2': ('3.9e-16', 'cprob/expx2.c:29'), 'gamma': ('2.3e-15', 'cprob/gamma.c:36'),
          'hypot': ('2.7e-16', 'c9x-complex/cmplx.c:178'), 'log': ('1.44e-16', 'cmath/log.c:35'),
          'log10': ('1.5e-16', 'cmath/log10.c:30'), 'log2': ('2.0e-16', 'cmath/log2.c:35'),
          'ndtr': ('1.3e-15', 'cprob/ndtr.c:39'), 'ndtri': ('7.2e-16', 'cprob/ndtri.c:36'),
          'pow': ('1.5e-14', 'cmath/pow.c:36'), 'powi': ('8.6e-14', 'cmath/powi.c:33'),
          'rgamma': ('1.1e-15', 'misc/rgamma.c:37'), 'sin': ('2.1e-16', 'cmath/sin.c:33'),
          'sindg': ('2.3e-16', 'cmath/sindg.c:32'), 'sinh': ('2.6e-16', 'cmath/sinh.c:31'),
          'tan': ('2.9e-16', 'cmath/tan.c:30'), 'tandg': ('3.2e-16', 'cmath/tandg.c:30'),
          'tanh': ('2.5e-16', 'cmath/tanh.c:32'), 'acosf': ('1.4e-7', 'single/asinf.c:73'),
          'acoshf': ('1.8e-7', 'single/acoshf.c:33'), 'asinf': ('2.5e-7', 'single/asinf.c:30'),
          'asinhf': ('2.4e-7', 'single/asinhf.c:30'), 'atanf': ('1.9e-7', 'single/atanf.c:31'),
          'atan2f': ('1.9e-7', 'single/atanf.c:61'), 'atanhf': ('1.4e-7', 'single/atanhf.c:30'),
          'betaf': ('4.0e-5', 'single/betaf.c:32'), 'cabsf': ('1.2e-7', 'c9x-complex/cmplxf.c:179'),
          'cbrtf': ('7.6e-8', 'single/cbrtf.c:31'), 'cosf': ('3.0e-7', 'single/sinf.c:77'),
          'cosdgf': ('3.0e-7', 'single/sindgf.c:68'), 'coshf': ('1.2e-7', 'single/coshf.c:28'),
          'cotf': ('3.0e-7', 'single/tanf.c:61'), 'dawsnf': ('4.4e-7', 'single/dawsnf.c:35'),
          'ellpef': ('1.1e-7', 'single/ellpef.c:42'), 'ellpkf': ('1.3e-7', 'single/ellpkf.c:45'),
          'erff': ('1.7e-7', 'single/ndtrf.c:85'), 'erfcf': ('3.9e-6', 'single/ndtrf.c:125'),
          'expf': ('1.7e-7', 'single/expf.c:33'), 'exp10f': ('9.8e-8', 'single/exp10f.c:30'),
          'exp2f': ('1.7e-7', 'single/exp2f.c:31'), 'expnf': ('5.6e-7', 'single/expnf.c:41'),
          'expx2f': ('1.7e-7', 'single/expx2f.c:25'), 'fresnlf': ('1.1e-6', 'single/fresnlf.c:50'),
          'gammaf': ('6.1e-7', 'single/gammaf.c:36'), 'i0f': ('4.0e-7', 'single/i0f.c:32'),
          'i1f': ('1.5e-6', 'single/i1f.c:32'), 'logf': ('7.6e-8', 'single/logf.c:31'),
          'log10f': ('1.3e-7', 'single/log10f.c:30'), 'log2f': ('1.1e-7', 'single/log2f.c:35'),
          'ndtrf': ('1.5e-5', 'single/ndtrf.c:39'), 'ndtrif': ('3.6e-7', 'single/ndtrif.c:34'),
          'powf': ('1.4e-7', 'single/powf.c:32'), 'powif': ('1.1e-5', 'single/powif.c:32'),
          'rgammaf': ('8.9e-7', 'single/rgammaf.c:34'), 'shichif': ('3.5e-7', 'single/shichif.c:46'),
          'sinf': ('3.0e-7', 'single/sinf.c:33'), 'sindgf': ('1.2e-7', 'single/sindgf.c:30'),
          'sinhf': ('1.1e-7', 'single/sinhf.c:30'), 'tanf': ('3.3e-7', 'single/tanf.c:28'),
          'tandgf': ('2.4e-7', 'single/tandgf.c:28'), 'tanhf': ('1.3e-7', 'single/tanhf.c:31'),
          'zetaf': ('6.9e-7', 'single/zetaf.c:50'),
          'beta': ('8.1e-14', 'misc/beta.c:33'), 'ellie': ('3.3e-15', 'ellf/ellie.c:42'),
          'ellik': ('7.4e-16', 'ellf/ellik.c:43'), 'expn': ('1.7e-15', 'misc/expn.c:42'),
          'fresnl': ('2.0e-15', 'misc/fresnl.c:50'), 'i0': ('5.8e-16', 'bessel/i0.c:33'),
          'i0e': ('5.4e-16', 'bessel/i0.c:64'), 'i1': ('1.9e-15', 'bessel/i1.c:33'),
          'i1e': ('2.0e-15', 'bessel/i1.c:65'), 'igam': ('9.9e-14', 'cprob/igam.c:36'),
          'igamc': ('1.4e-13', 'cprob/igam.c:77'), 'incbet': ('8.7e-10', 'cprob/incbet.c:46'),
          'iv': ('1.7e-14', 'bessel/iv.c:37'), 'k0': ('1.2e-15', 'bessel/k0.c:33'),
          'k0e': ('1.4e-15', 'bessel/k0.c:67'), 'k1': ('1.2e-15', 'bessel/k1.c:31'),
          'k1e': ('7.8e-16', 'bessel/k1.c:67'), 'kn': ('1.8e-8', 'bessel/kn.c:32'),
          'shichi': ('6.9e-16', 'misc/shichi.c:47'), 'zetac': ('9.8e-16', 'misc/zetac.c:41'),
          'ellief': ('4.5e-7', 'single/ellief.c:41'), 'ellikf': ('2.9e-7', 'single/ellikf.c:43'),
          'i0ef': ('3.7e-7', 'single/i0f.c:63'), 'i1ef': ('1.5e-6', 'single/i1f.c:64'),
          'igamf': ('7.8e-6', 'single/igamf.c:39'), 'igamcf': ('7.8e-6', 'single/igamf.c:83'),
          'incbetf': ('1.7e-4', 'single/incbetf.c:45'), 'k0f': ('7.8e-7', 'single/k0f.c:32'),
          'k0ef': ('8.1e-7', 'single/k0f.c:66'), 'k1f': ('4.6e-7', 'single/k1f.c:30'),
          'k1ef': ('4.9e-7', 'single/k1f.c:66'), 'zetacf': ('5.5e-7', 'single/zetacf.c:41')}

def glibc(path):
    d = {}; key = None
    for l in open(path):
        if m := re.match(r'Function: (?:(Real|Imaginary) part of )?"(\w+)":', l):
            key = (m[2], {'Real': 're', 'Imaginary': 'im'}.get(m[1], '-'))
        elif key and (m := re.match(r'(double|float): (\d+)', l)): d[(*key, m[1])] = m[2]
    return d

def llvm(path):
    d = {}; head = None
    for l in open(path):
        c = [x.strip() for x in l.replace('|check|', 'CHECK').strip().strip('|').split('|')]
        if c[0] == '<Func>': head = c
        elif head and len(c) == len(head) and re.fullmatch(r'\w+', c[0]):
            for i, f in ((1, 'f'), (2, '')): d.setdefault(c[0] + f, c[i])
        elif l.startswith('Legend'): break
    if not d: sys.exit(f'{path}: no table')
    return d

def pxfm(path):
    """The comment on each function: cr where it says that the result is correctly rounded, or rounded to nearest,
    else the error in ulps that it gives. All of it is about round-to-nearest."""
    d = {}; doc = []
    for root, _, files in os.walk(path + '/src'):
        for f in files:
            if not f.endswith('.rs'): continue
            src = os.path.relpath(os.path.join(root, f), path)
            for i, l in enumerate(open(os.path.join(root, f)), 1):
                if l.startswith('///'): doc.append((i, l[3:].strip()))
                elif not l.startswith('#['):
                    if (m := re.match(r'pub (?:const )?fn (f_\w+)\(', l)) and m[1] not in d:
                        for k, t in doc:
                            if re.search(r'[Cc]orrectly rounded|[Rr]ounded to nearest', t): d[m[1]] = ('0.5', 'cr', f'{src}:{k}'); break
                            if u := re.search(r'\bulp\b.*?(\d+\.\d+)|(\d+\.\d+) ulp', t, re.I): d.setdefault(m[1], (u[1] or u[2], 'tested', f'{src}:{k}'))
                    doc = []
    if not d: sys.exit(f'{path}: no functions')
    return d

def main():
    gl, ll, px = glibc(sys.argv[1]), llvm(sys.argv[2]), pxfm(sys.argv[3])
    seen = []
    for l in open(T + 'libm.tsv').read().splitlines()[1:]:
        r = l.split('\t')
        if r[1:4] not in seen and r[1] != 'core-math': seen.append(r[1:4])
    cx = {l.split('\t')[1] for l in open(T + 'mathri-complex.tsv')}
    out = []
    for lib, f, name in seen:
        for part in ('re', 'im') if f in cx else ('-',):
            for m in MODES:
                arch, v = '*', ('-', 'none', '-')
                if lib in ('musl', 'gsl'):
                    if e := (MUSL if lib == 'musl' else GSL).get(f):
                        u = e[0] if m == 'RN' else e[1]
                        if u: v = (u, 'stated', ('src/math/' if lib == 'musl' else '') + e[2])
                elif lib == 'cephes':
                    if m == 'RN' and f not in cx and f not in ('chi', 'chif') and (e := CEPHES.get(name)):
                        v = (f'{float(e[0]) * 2 ** (24 if name.endswith("f") and name != "erf" else 53):.2g}', 'tested', e[1])
                elif lib == 'llvm-libc':
                    c = ll.get(f, ''); src = 'libc/docs/headers/math/index.rst'
                    if c == 'CHECK' or c == 'CR' and m == 'RN': v = ('0.5' if m == 'RN' else '1', 'cr', src)
                    elif x := re.fullmatch(r'([\d.]+) ULPs?', c): v = (x[1], 'tested', src)
                elif lib == 'metallic':    # "correctly rounded (round-to-nearest, ties-to-even)"
                    if m == 'RN': v = ('0.5', 'cr', 'README.md:79')
                elif lib == 'pxfm':
                    if m == 'RN': v = px.get(name, v)
                elif lib == 'glibc':
                    b, t = (f[:-1], 'float') if f.endswith('f') and f != 'erf' else (f, 'double')
                    s = {'RN': '', 'RD': '_downward', 'RU': '_upward', 'RZ': '_towardzero'}[m]
                    arch = 'aarch64'; v = (gl.get((b + s, part, t), '0'), 'tested', 'sysdeps/aarch64/libm-test-ulps')
                out.append([lib, arch, f, name, m, part, *v])
    with open(T + 'claims.tsv', 'w') as g:
        for r in [['library', 'arch', 'function', 'name', 'mode', 'part', 'ulp', 'kind', 'source']] + out: g.write('\t'.join(r) + '\n')

if __name__ == '__main__': main()
