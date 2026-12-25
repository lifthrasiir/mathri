#!/usr/bin/env python3
"""Test the printed complex functions (c/mathri_complex.h) against mpmath and the C library.

Accuracy: at random and at hard arguments (near the cuts, the unit circle, multiples of pi, the ends
of the range), each part must be within 2^p ulp of the part of the exact value, p the least accuracy
the header declares. Special values: for the functions of complex.h, every pair of 0, 1, huge, inf
and NaN (with signs) must give NaN, an infinity or a zero with the sign that the C library's
function gives (glibc follows C's Annex G), except where Annex G leaves the sign open.

Usage: tools/check_complex.py [--n N] [--lib libmathri.a] [--cc CC] [--rm] [function...]
Needs mpmath (in a virtual environment). --rm runs the functions in the other rounding modes, too.
"""
import argparse, math, os, random, re, struct, subprocess, sys, tempfile
from mpmath import mp, mpf, mpc

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HDR = os.path.join(ROOT, 'c', 'mathri_complex.h')

mp.prec = 1400
PI = mp.pi

def cexp(x, y):
    e = mp.exp(x)
    return e * mp.cos(y), e * mp.sin(y)
def csinh(x, y): return mp.sinh(x) * mp.cos(y), mp.cosh(x) * mp.sin(y)
def ccosh(x, y): return mp.cosh(x) * mp.cos(y), mp.sinh(x) * mp.sin(y)
def ctanh(x, y):
    # sinh 2x / (cosh 2x + cos 2y), as |cosh z|^2 to avoid the cancellation
    d = mp.sinh(x) ** 2 + mp.cos(y) ** 2
    return mp.sinh(x) * mp.cosh(x) / d, mp.sin(y) * mp.cos(y) / d
def clog(x, y): return mp.log(x * x + y * y) / 2, mp.atan2(y, x)
def csqrt(x, y):
    m = mp.sqrt(x * x + y * y)
    t = mp.sqrt((m + abs(x)) / 2)
    if t == 0: return mpf(0), mpf(0)
    s = -1 if y < 0 or y == 0 and NEG[0] else 1
    return (t, y / (2 * t)) if x >= 0 else (abs(y) / (2 * t), s * t)
def catanh(x, y):
    a = abs(x); s = -1 if x < 0 else 1
    r = mp.log1p(4 * a / ((1 - a) ** 2 + y * y)) / 4
    yy = y
    i = mp.atan2(2 * abs(y), (1 - a) * (1 + a) - y * y) / 2
    return s * r, -i if y < 0 or y == 0 and NEG[0] else i
def cdiv(a, b):
    d = b[0] ** 2 + b[1] ** 2
    return (a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d
def casinh_(x, y):
    # casinh z = log(z + sqrt(z^2 + 1)); odd, taken at x >= 0
    r, i = casin_(y, x)
    return i, r
def casin_(x, y):
    # by the parts of sqrt(1 - z), sqrt(1 + z) at y >= 0 (its sign restored)
    s = -1 if y < 0 or y == 0 and NEG[0] else 1
    y = abs(y)
    m1, m2 = mp.hypot(1 - x, y), mp.hypot(1 + x, y)
    def root(u, v, m):    # v >= 0
        t = mp.sqrt((m + abs(u)) / 2)
        if t == 0: return mpf(0), mpf(0)
        return (t, v / (2 * t)) if u >= 0 else (v / (2 * t), t)
    a, b = root(1 - x, y, m1); b = -b
    c, d = root(1 + x, y, m2)
    return mp.atan2(x, a * c - b * d), s * mp.asinh(a * d - b * c)
def cacos_(x, y):
    s = -1 if y < 0 or y == 0 and NEG[0] else 1
    y = abs(y)
    r, i = casin_(x, y) if not (y == 0 and NEG[0]) else (casin_(x, y)[0], abs(casin_(x, y)[1]))
    def re(u):    # the real part of sqrt(u + iy)
        m = mp.hypot(u, y)
        return mp.sqrt((m + u) / 2) if u >= 0 else y / mp.sqrt(2 * (m - u)) if y else mpf(0)
    a, c = re(1 - x), re(1 + x)
    return 2 * mp.atan2(a, c), -s * abs(i)
def cacosh_(x, y):
    r, i = cacos_(x, y)
    return abs(i), (-1 if y < 0 or y == 0 and NEG[0] else 1) * r
def rot(f):    # f(z) = -i g(iz)
    def h(x, y):
        global NEG
        n = NEG
        NEG = (n[1], n[0])      # iz = -y + ix; use oddness: -i g(iz) with parts swapped
        r, i = f(y, x)
        NEG = n
        return i, r
    return h
NEG = (False, False)   # the signs of (y, x) when zero

def expb(l):
    def f(x, y): return cexp(x * l, y * l)
    return f
def scale(f, k):
    def g(x, y):
        r, i = f(x, y); return r * k, i * k
    return g
def m1(f):
    def g(x, y):
        r, i = f(x, y); return r - 1, i
    return g
def p1(f): return lambda x, y: f(1 + x, y)
def ccos(x, y): return mp.cosh(y) * mp.cos(x), -mp.sinh(y) * mp.sin(x)
# mpmath's sinpi and cospi are exact at their zeros
def csinpi(x, y): return mp.sinpi(x) * mp.cosh(y * PI), mp.cospi(x) * mp.sinh(y * PI)
def ccospi(x, y): return mp.cospi(x) * mp.cosh(y * PI), -mp.sinpi(x) * mp.sinh(y * PI)
def ctanpi(x, y):
    s, c = mp.sinpi(x), mp.cospi(x); h = mp.sinh(y * PI); d = h ** 2 + c ** 2
    return s * c / d, h * mp.cosh(y * PI) / d
def crsqrt(x, y):
    r, i = csqrt(x, y); m = mp.hypot(x, y)
    return r / m, -i / m
L2, L10 = mp.log(2), mp.log(10)
REF = {
    'cexp': cexp, 'csinh': csinh, 'ccosh': ccosh, 'ctanh': ctanh, 'csin': rot(csinh), 'ccos': ccos,
    'ctan': rot(ctanh), 'csinpi': csinpi, 'ccospi': ccospi, 'ctanpi': ctanpi,
    'clog': clog, 'clog2': scale(clog, 1 / L2), 'clog10': scale(clog, 1 / L10),
    'clog1p': p1(clog), 'clogp1': p1(clog), 'clog2p1': scale(p1(clog), 1 / L2),
    'clog10p1': scale(p1(clog), 1 / L10),
    'cexp2': expb(L2), 'cexp10': expb(L10), 'cexpm1': m1(cexp), 'cexp2m1': m1(expb(L2)),
    'cexp10m1': m1(expb(L10)),
    'csqrt': csqrt, 'crsqrt': crsqrt, 'catanh': catanh, 'catan': rot(catanh),
    'catanpi': scale(rot(catanh), 1 / PI), 'casin': casin_, 'cacos': cacos_, 'casinh': rot(casin_),
    'cacosh': cacosh_, 'casinpi': scale(casin_, 1 / PI), 'cacospi': scale(cacos_, 1 / PI),
}
def rootn(x, y, n):
    if n == 0: return None
    # where t / n can come near pi/2, by formulas without it
    if n == 1: return x, y
    if n == -1: return x / (x * x + y * y), -y / (x * x + y * y)
    if abs(n) == 2: return (csqrt if n == 2 else crsqrt)(x, y)
    r = mp.exp(mp.log(x * x + y * y) / 2 / n); t = mp.atan2(y, x)
    if y == 0 and NEG[0] and x < 0: t = -t
    return r * mp.cos(t / n), r * mp.sin(t / n)

class Fmt:
    def __init__(s, is64):
        s.is64 = is64
        s.prec, s.emin, s.emax = (53, -1074, 1023) if is64 else (24, -149, 127)
        s.pack, s.word = ('<d', '<Q') if is64 else ('<f', '<I')
        s.bits = 64 if is64 else 32
    def of_word(s, w): return struct.unpack(s.pack, struct.pack(s.word, w))[0]
    def ulp(s, v):
        if v == 0: return mpf(2) ** s.emin
        return mpf(2) ** max(mp.frexp(v)[1] - s.prec, s.emin)
    def rnd(s, v):
        try: return struct.unpack(s.pack, struct.pack(s.pack, float(v)))[0]
        except OverflowError: return math.copysign(math.inf, v)
    def rand(s, rng):
        k = rng.randrange(8)
        sg = rng.choice((-1, 1))
        if k == 0: return s.of_word(rng.randrange(1 << s.bits)) # any word
        if k == 1: return s.rnd(sg * rng.uniform(0, 2))
        if k == 2: return s.rnd(sg * rng.uniform(0, 120 if not s.is64 else 760))
        if k == 3: return s.rnd(sg * (1 + rng.uniform(-1, 1) * 2.0 ** -rng.randrange(1, s.prec)))
        if k == 4: return s.rnd(sg * math.pi / 2 * rng.randrange(1, 60))
        if k == 5: return s.rnd(sg * rng.randrange(0, 40) / 4)
        if k == 6: return s.rnd(sg * 2.0 ** rng.uniform(s.emin, 0))
        return s.rnd(sg * 2.0 ** rng.uniform(-8, 8))
    def pair(s, rng):
        k = rng.randrange(5)
        if k == 0:   # near the unit circle, or that of 1 + z
            t = rng.uniform(-math.pi, math.pi); r = 1 + rng.uniform(-1, 1) * 2.0 ** -rng.randrange(2, s.prec + 2)
            c = rng.choice((0, 0, 1))
            return s.rnd(r * math.cos(t) - c), s.rnd(r * math.sin(t))
        return s.rand(rng), s.rand(rng)

def header():
    out = []
    for m in re.finditer(r'^MATHRI_CGRID(32|64)_p(\d+)\(MATHRI_CDECL\d\d(_2|_n)?, (\w+)\)', open(HDR).read(), re.M):
        out.append((m[4], m[1] == '64', int(m[2]), m[3] or ''))
    return out

def driver(fs):
    L = ['#include <stdio.h>', '#include <stdlib.h>', '#include <string.h>', '#include <complex.h>',
         '#include <fenv.h>', '#include "mathri_complex.h"',
         'typedef union { float _Complex z; float p[2]; uint32_t w[2]; } U32;',
         'typedef union { double _Complex z; double p[2]; uint64_t w[2]; } U64;',
         'int main(int argc, char **argv) { int id, rm; unsigned long long a, b; long long n;',
         ' static const int rms[4] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};',
         ' while (scanf("%d %d %llx %llx %lld", &id, &rm, &a, &b, &n) == 5) { U32 x, y; U64 u, v;',
         ' memset(&y, 0, sizeof y); memset(&v, 0, sizeof v);',
         ' x.w[0] = (uint32_t)a; x.w[1] = (uint32_t)b; u.w[0] = a; u.w[1] = b; fesetround(rms[rm]);',
         ' feclearexcept(FE_ALL_EXCEPT);', ' switch (id) {']
    for i, call, is64 in fs:
        a, r = ('u', 'v') if is64 else ('x', 'y')
        L.append(f'  case {i}: {r}.z = {call.replace("@", a + ".z")}; break;')
    L += [' }', ' int fl = (fetestexcept(FE_INVALID) ? 1 : 0) | (fetestexcept(FE_DIVBYZERO) ? 2 : 0);',
          ' if (fegetround() != rms[rm]) { puts("rounding mode changed"); return 1; }',
          ' fesetround(FE_TONEAREST);',
          ' printf("%llx %llx %d\\n", (unsigned long long)(y.w[0] | v.w[0]), (unsigned long long)(y.w[1] | v.w[1]), fl);',
          ' } return 0; }']
    return '\n'.join(L) + '\n'

def cls(f, v):
    if v != v: return 'nan'
    s = '-' if math.copysign(1, v) < 0 else '+'
    if v in (math.inf, -math.inf): return s + 'inf'
    if v == 0: return s + '0'
    return s + 'fin'

TRIG = 'cexp csinh ccosh ctanh csin ccos ctan'.split()

def close_cls(a, b, x, y):
    """The same class. Annex G leaves the signs open where a part of the result or of the argument is
    NaN, or for the functions of e^z where both parts are infinite: the caller passes NaN then."""
    if a == b: return True
    return any(v != v for v in (x, y)) and 'nan' not in (a, b) and a[1:] == b[1:]

def main():
    global NEG
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--n', type=int, default=3000)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--lib', default=os.path.join(ROOT, 'c', 'build', 'libmathri.a'))
    ap.add_argument('--cc', default='cc')
    ap.add_argument('--rm', action='store_true')
    ap.add_argument('names', nargs='*')
    a = ap.parse_args()
    hs = [h for h in header() if not a.names or h[0] in a.names]
    iso = {'cacos casin catan ccos csin ctan cacosh casinh catanh ccosh csinh ctanh cexp clog csqrt'.split()[i] for i in range(15)}
    calls = []
    for i, (f, is64, p, sfx) in enumerate(hs):
        calls.append((2 * i, f'mathri_{f}_p{p}(@{", n" if sfx == "_n" else ""})', is64))
        if (f if is64 else f[:-1]) in iso: calls.append((2 * i + 1, f'{f}(@)', is64))
    tmp = tempfile.mkdtemp()
    src, exe = os.path.join(tmp, 'd.c'), os.path.join(tmp, 'd')
    open(src, 'w').write(driver(calls))
    subprocess.run([a.cc, '-O1', '-std=c99', '-I', os.path.join(ROOT, 'c'), src, a.lib, '-lm', '-o', exe], check=True)
    bad = 0
    for i, (f, is64, p, sfx) in enumerate(hs):
        rng = random.Random(a.seed)
        F = Fmt(is64); base = f if is64 else f[:-1]
        pts = [F.pair(rng) for _ in range(a.n)]
        ns = [rng.choice((1, 2, 3, -1, -2, -3, 5, 7, -8, 100, 2 ** 62)) for _ in pts]
        sp = [0.0, 1.0, 0.5, 2.0 ** 100, math.inf, math.nan]
        sp = [s * v for v in sp for s in (1, -1)]
        spec = [(x, y) for x in sp for y in sp]
        W = lambda v: '%x' % struct.unpack(F.word, struct.pack(F.pack, v))[0]
        rms = range(4) if a.rm else (0,)
        inp = [(2 * i, r, x, y, n) for r in rms for (x, y), n in zip(pts, ns)]
        if base in iso: inp += [(2 * i + k, 0, x, y, 0) for x, y in spec for k in (0, 1)]
        res = subprocess.run([exe], input='\n'.join(f'{j} {r} {W(x)} {W(y)} {n}' for j, r, x, y, n in inp) + '\n',
                             capture_output=True, text=True, check=True).stdout.split('\n')
        out = [(F.of_word(int(l.split()[0], 16)), F.of_word(int(l.split()[1], 16)), int(l.split()[2])) for l in res if l]
        assert len(out) == len(inp), res[-3:]
        worst = [mpf(0), mpf(0)]; at = [None, None]; nbad = 0; cnt = 0
        k = len(rms) * len(pts)
        for (j, r, x, y, n), o in zip(inp[:k], out[:k]):
            if not (math.isfinite(x) and math.isfinite(y)): continue
            NEG = (math.copysign(1, y) < 0, math.copysign(1, x) < 0)
            # arguments whose exact value is out of reach of mpmath: past every overflow
            lim = {'cexp': 0, 'csinh': 0, 'ccosh': 0, 'ctanh': 0, 'csin': 1, 'ccos': 1, 'ctan': 1, 'csinpi': 1,
                   'ccospi': 1, 'ctanpi': 1, 'cexp2': 0, 'cexp10': 0, 'cexpm1': 0, 'cexp2m1': 0, 'cexp10m1': 0}.get(base)
            v = [mpf(x), mpf(y)]
            if lim is not None and abs(v[lim]) > 5000: v[lim] = mp.sign(v[lim]) * 5000
            try: w = rootn(v[0], v[1], n) if sfx == '_n' else REF[base](*v)
            except (ValueError, ZeroDivisionError): continue
            if w is None or any(mp.isinf(t) or mp.isnan(t) for t in w): continue
            cnt += 1
            for q in (0, 1):
                t, g = w[q], o[q]
                u = F.ulp(t); mx = (mpf(2) - mpf(2) ** (1 - F.prec)) * mpf(2) ** F.emax
                if g != g: e = mpf('inf')
                elif math.isinf(g): e = mpf(0) if (g > 0) == (t > 0) and abs(t) + 2 ** p * u > mx else mpf('inf')
                else: e = abs(mpf(g) - t) / u
                if e > worst[q]: worst[q] = e; at[q] = (r, x.hex(), y.hex(), n if sfx else '', o[:2], [mp.nstr(z, 20) for z in w])
                if e > 2 ** p:
                    nbad += 1
        sb = []
        for (j1, _, x, y, _), o1, o2 in list(zip(inp[k:], out[k:], out[k + 1:]))[::2]:
            for q in (0, 1):
                other = o1[1 - q]
                if not close_cls(cls(F, o1[q]), cls(F, o2[q]), 
                                 x if other == other and not (base in TRIG and math.isinf(x) and math.isinf(y))
                                 else math.nan, y): sb.append((x, y, o1[:2], o2[:2])); break
            else:
                if (o1[2] & 2) != (o2[2] & 2) or \
                        (o1[2] & 1) != (o2[2] & 1) and x == x and y == y: sb.append((x, y, 'flags', o1[2], o2[2]))
        ok = not nbad and not sb
        bad += not ok
        print(f'{f:10} p{p}: {cnt:6} points, max ulp {mp.nstr(worst[0], 5)}, {mp.nstr(worst[1], 5)}'
              + (f'; {len(spec)} special' if base in iso else '') + ('' if ok else '  FAIL'), flush=True)
        if nbad: print('   ', nbad, 'beyond the bound, worst:', at)
        for s in sb[:12]: print('    special', s)
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
