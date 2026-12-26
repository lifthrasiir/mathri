#!/usr/bin/env python3
"""What each library itself says of its functions' accuracy: writes docs/timings/claims.tsv.

    tools/libm_claims.py GLIBC_ULPS LLVM_MATH_RST

GLIBC_ULPS is sysdeps/aarch64/libm-test-ulps of glibc 2.39, LLVM_MATH_RST is libc/docs/headers/math/index.rst
of LLVM 23.1.8; what musl's sources and GSL's manual say is below. There is a row for every function of
docs/timings/libm.tsv, in each mode, but not for CORE-MATH, all of whose functions are correctly rounded.

Columns: library, arch (`*` for any), function, name, mode, part (`re`, `im`, or `-`), ulp, kind, source. Kinds:
  cr      said to be correctly rounded: at most 0.5 ulp in RN, 1 in the other modes
  stated  a bound or worst case that the documentation or the source states
  tested  the largest error the library's authors recorded in their tests, which bounds nothing. glibc's
          are whole numbers, and 0 stands for a function without an entry there
  none    nothing is said"""
import os, re, sys

MODES = ['RN', 'RD', 'RU', 'RZ']
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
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
GSL = {f: ('1.8', None, 'manual, Special Functions, Modes') for f in ('comp_ellint_1', 'comp_ellint_2')}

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

def main():
    gl, ll = glibc(sys.argv[1]), llvm(sys.argv[2])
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
                elif lib == 'llvm-libc':
                    c = ll.get(f, ''); src = 'libc/docs/headers/math/index.rst'
                    if c == 'CHECK' or c == 'CR' and m == 'RN': v = ('0.5' if m == 'RN' else '1', 'cr', src)
                    elif x := re.fullmatch(r'([\d.]+) ULPs?', c): v = (x[1], 'tested', src)
                elif lib == 'glibc':
                    b, t = (f[:-1], 'float') if f.endswith('f') and f != 'erf' else (f, 'double')
                    s = {'RN': '', 'RD': '_downward', 'RU': '_upward', 'RZ': '_towardzero'}[m]
                    arch = 'aarch64'; v = (gl.get((b + s, part, t), '0'), 'tested', 'sysdeps/aarch64/libm-test-ulps')
                out.append([lib, arch, f, name, m, part, *v])
    with open(T + 'claims.tsv', 'w') as g:
        for r in [['library', 'arch', 'function', 'name', 'mode', 'part', 'ulp', 'kind', 'source']] + out: g.write('\t'.join(r) + '\n')

if __name__ == '__main__': main()
