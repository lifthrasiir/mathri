#!/usr/bin/env python3
"""Write the generated modules of the binary32 `asinf_p1`, `acosf_p1` and `atanf_p1`
(`Mathri.Atan.F32.P1`): the constants (`Data`), the kernel checks of their polynomials (`Cert`) and
the pieces of their inputs with the rounding checks on each (`Pcs`).

The polynomials:
* `asin`: `arcsin z ≈ z + z³·P(z²)` on `[0, 1/2]`, `P` of degree 5 in binary32 (a fit of the
  derivative). With `T(z) = z·A(z²)`, `A = 1, c₀, …, c₅`, `T'(z) = R(z²)`, and the checks give
  `(R - ε)²·(1 - v) ≤ 1 ≤ (R + ε)²·(1 - v)`, `R + ε ≥ 0` on `[0, 1/4]`, `ε = 2^-27`, as
  `tools/gen/atrig/synth_asinf_p0.py`.
* `atan`: `arctan q ≈ q + q³·Q(q² - S0)` on `[0, 1]`, `Q` of degree 10 in binary32 around
  `S0 = 0x1.fe8p-2`. Expanded in `s = q²`, `T(q) = q·A(q²)` and the checks give
  `|(1 + s)·R(s) - 1| ≤ ε·(1 + s)` on `[0, 1]`, `ε = 2^-28`.

The pieces: for each branch of the three programs (`Mathri.Atan.P1.Kind`), intervals of the reduced
argument on which `Mathri.Atan.P1.kindOK` holds, found by bisection with a copy of that check
(`check` below, exact rationals); the kernel reruns it in `Pcs`.

    tools/gen/atrig/synth_atanf_p1.py      # writes Mathri/Atan/F32/P1/{Data,Cert,PcsA,PcsB,PcsC}.lean
"""
import math
import os
import struct
from fractions import Fraction as F
from math import comb

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module
from synth_asin64 import zadd, zmul, zboxes, qlit

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
DIR = os.path.join(ROOT, 'Mathri', 'Atan', 'F32', 'P1')


def hx(s):
    return F(float.fromhex(s))


def w32(q):
    f = float(q)
    w = struct.unpack('<I', struct.pack('<f', f))[0]
    assert F(struct.unpack('<f', struct.pack('<I', w))[0]) == F(q), q
    return w


def gexp(q):
    if q == 0:
        return 0
    n, d, e = abs(q.numerator), q.denominator, 0
    while n % 2 == 0:
        n //= 2
        e += 1
    while d % 2 == 0:
        d //= 2
        e -= 1
    assert d == 1
    return e


A_ = [hx(x) for x in '0x1.555522p-3 0x1.33454p-4 0x1.6b37d4p-5 0x1.0eae18p-5 0x1.550522p-7 '
      '0x1.5c862p-5'.split()]
B_ = [hx(x) for x in '-0x1.098bf4p-2 0x1.c68e5ap-4 -0x1.c217fap-5 0x1.deeb9ep-6 -0x1.0a1aep-6 '
      '0x1.305cb2p-7 -0x1.62899ap-8 0x1.a60e94p-9 -0x1.0d45e6p-9 0x1.57019ap-10 '
      '-0x1.0a5cfap-11'.split()]
S0 = hx('0x1.fe8p-2')
PI2h = hx('0x1.921fb6p+0')
PI2l = hx('-0x1.777a5cp-25')
PIh, PIl = 2 * PI2h, 2 * PI2l
CK = hx('0x1.821fb6p+0')        # PI2h - 1/16
DK = hx('0x1.ffffe8p-5')        # RN(1/16 + PI2l)
CONSTS = {'NS0': -S0, 'PI2h': PI2h, 'PI2l': PI2l, 'PIh': PIh, 'PIl': PIl, 'CK': CK, 'DK': DK,
          'One32': F(1), 'MOne32': F(-1), 'Two32': F(2), 'MTwo32': F(-2), 'Zero32': F(0),
          'Half32': F(1, 2)}

EA = F(1, 2 ** 27)
ET = F(1, 2 ** 28)
PM = F(1, 5)
R_PI2 = F(1, 2 ** 48)
R_PI = F(1, 2 ** 47)
R_CK = F(1, 2 ** 29)
RQ = 90

# ---------------------------------------------------------------- the checker (Ana.lean)


def p2(k):
    return F(2) ** k


def rdn(x):
    return F(math.floor(x * 2 ** RQ), 2 ** RQ)


def rup(x):
    return F(math.ceil(x * 2 ** RQ), 2 ** RQ)


def bk(n, k, M):
    while n > 0:
        if M <= p2(k):
            return p2(k - 25)
        n -= 1
        k += 1
    return M / 2 ** 24 + F(1, 2 ** 150)


def lg(x):
    return abs(x.numerator).bit_length() - 1 - (x.denominator.bit_length() - 1) if x.numerator else \
        -(x.denominator.bit_length() - 1)


def rb(M):
    return min(M / 2 ** 24 + F(1, 2 ** 150), bk(4, max(lg(M) - 1, -100), M))


def lowE(n, k, x):
    while n > 0 and p2(k + 1) <= x:
        n -= 1
        k += 1
    return k


def gOf(lo):
    E = lowE(4, max(lg(lo) - 2, -160), lo)
    return max(E - 23, -149) if p2(E) <= lo else -149


class Ab:
    def __init__(s, lo, hi, e, g):
        s.lo, s.hi, s.e, s.g = lo, hi, e, g

    def mag(s):
        return max(abs(s.lo), abs(s.hi))


def rnd(lo, hi, X, g):
    M = max(abs(lo), abs(hi)) + X
    if M > p2(127):
        return None
    if g is not None and -149 <= g and M <= p2(24 + g):
        return Ab(rdn(lo), rup(hi), rup(X), g)
    return Ab(rdn(lo), rup(hi), rup(X + rb(M)), None)


def corners(A, B):
    ps = [A.lo * B.lo, A.lo * B.hi, A.hi * B.lo, A.hi * B.hi]
    return min(ps), max(ps)


def mErr(A, B):
    return A.mag() * B.e + A.e * B.mag() + A.e * B.e


def an(t, G):
    if t[0] == 'v':
        return G[t[1]]
    if t[0] == 'c':
        return Ab(t[1], t[1], F(0), gexp(t[1]))
    xs = [an(a, G) for a in t[1:]]
    if any(x is None for x in xs):
        return None
    if t[0] == 'a':  # `Mathri.Atan.P1.addAb`
        A, B = xs
        g = None if None in (A.g, B.g) else min(A.g, B.g)
        return rnd(A.lo + B.lo, A.hi + B.hi, A.e + B.e, g)
    if t[0] == 'm':
        A, B = xs
        lo, hi = corners(A, B)
        return rnd(lo, hi, mErr(A, B), None if None in (A.g, B.g) else A.g + B.g)
    A, B, C = xs
    lo, hi = corners(A, B)
    g = None if None in (A.g, B.g, C.g) else min(A.g + B.g, C.g)
    return rnd(lo + C.lo, hi + C.hi, mErr(A, B) + C.e, g)


def V(i):
    return ('v', i)


def K(q):
    return ('c', F(q))


def M_(a, b):
    return ('m', a, b)


def F_(a, b, c):
    return ('f', a, b, c)


def polyA(w):
    w2 = M_(w, w)
    return F_(M_(w2, w2), F_(w, K(A_[5]), K(A_[4])),
              F_(w2, F_(w, K(A_[3]), K(A_[2])), F_(w, K(A_[1]), K(A_[0]))))


def polyT(t):
    B = B_
    t2 = M_(t, t)
    t4 = M_(t2, t2)
    t8 = M_(t4, t4)
    return F_(t, F_(t8, F_(t, K(B[10]), K(B[9])),
                    F_(t4, F_(t2, F_(t, K(B[8]), K(B[7])), F_(t, K(B[6]), K(B[5]))),
                       F_(t2, F_(t, K(B[4]), K(B[3])), F_(t, K(B[2]), K(B[1]))))), K(B[0]))


cT = F_(V(2), V(0), V(3))


def dT(w, P):
    return F_(M_(V(0), M_(V(2), w)), P, V(4))


wLo = M_(V(0), V(0))
dLo = dT(wLo, polyA(wLo))
dHi = dT(V(1), polyA(V(1)))
dAt = dT(wLo, polyT(F_(V(0), V(0), K(-S0))))

KCD = {'asinLo': (F(1), F(0), F(0)), 'acosLoPos': (F(-1), PI2h, PI2l),
       'acosLoNeg': (F(1), PI2h, PI2l), 'asinHi': (F(-2), CK, DK),
       'acosHiPos': (F(2), F(0), F(0)), 'acosHiNeg': (F(-2), PIh, PIl),
       'atanLo': (F(1), F(0), F(0)), 'atanHi': (F(-1), PI2h, PI2l)}
HI = ('asinHi', 'acosHiPos', 'acosHiNeg')
RES = {'asinLo': 0, 'acosLoPos': R_PI2, 'acosLoNeg': R_PI2, 'asinHi': R_CK, 'acosHiPos': 0,
       'acosHiNeg': R_PI}


def cAb(q):
    return Ab(q, q, F(0), gexp(q))


def finOK(C, D, A):
    Flo = C.lo + D.lo - A
    Fhi = C.hi + D.hi + A
    E = C.e + D.e + A
    e = lowE(4, max(lg(Flo) - 2, -100), Flo)
    zM = max(abs(C.lo + D.lo - (C.e + D.e)), abs(C.hi + D.hi + (C.e + D.e)))
    return (p2(e) <= Flo and zM <= 4 and
            (E + rb(zM) <= p2(e - 22) or (Fhi <= p2(e + 1) and E <= p2(e - 23))))


def f32step(f, d):
    return struct.unpack('<f', struct.pack('<I', struct.unpack('<I', struct.pack('<f', f))[0] + d))[0]


def f32dn(x):
    f = struct.unpack('<f', struct.pack('<f', float(x)))[0]
    while F(f) > x:
        f = f32step(f, -1)
    return F(f)


def f32up(x):
    f = struct.unpack('<f', struct.pack('<f', float(x)))[0]
    while F(f) < x:
        f = f32step(f, 1)
    return F(f)


def isqrt_dn(x):
    return F(math.isqrt(math.floor(x * 2 ** 80)), 2 ** 40)


def hiU(lo, hi):
    zlo = isqrt_dn((1 - hi) / 2)
    zhi = isqrt_dn((1 - lo) / 2)
    if zhi * zhi < (1 - lo) / 2:
        zhi += F(1, 2 ** 40)
    return f32dn(zlo), f32up(zhi)


def check(kind, lo, hi):
    k, c, d = KCD[kind]
    KK, CC, DD = cAb(k), cAb(c), cAb(d)
    ulo = uhi = F(0)
    if kind in HI:
        ulo, uhi = hiU(lo, hi)
        G = [Ab(ulo, uhi, F(0), gOf(max(ulo, F(1, 2 ** 13)))),
             Ab((1 - hi) / 2, (1 - lo) / 2, F(0), -25), KK, CC, DD]
        dt = dHi
        A = abs(k) * (EA * uhi + rb(uhi) * (1 + (1 - lo) / 2 * PM)) + RES[kind]
    else:
        G = [Ab(lo, hi, F(0), gOf(lo)), Ab(F(0), F(0), F(0), None), KK, CC, DD]
        if kind == 'atanLo':
            dt, A = dAt, ET * hi
        elif kind == 'atanHi':
            dt = dAt
            qb = min(F(1), (hi + F(1, 2 ** 150)) * (1 + F(1, 2 ** 23)))
            eq = rb(qb)
            m0 = max(lo - eq, F(0))
            A = ET * hi + R_PI2 + eq / (1 + m0 * m0)
        else:
            dt, A = dLo, EA * hi + RES[kind]
    C, D = an(cT, G), an(dt, G)
    if C is None or D is None or not finOK(C, D, A):
        return None
    return (lo, hi, ulo, uhi)


DOMS = {
    'asinLo': [F(1, 2 ** 12)] + [F(1, 2 ** j) for j in range(11, 0, -1)],
    'acosLoPos': [F(0), F(1, 2)], 'acosLoNeg': [F(0), F(1, 2)],
    'asinHi': [F(1, 2), F(1)], 'acosHiNeg': [F(1, 2), F(1)],
    'acosHiPos': [F(1, 2)] + [1 - F(1, 2 ** j) for j in range(2, 25)],
    'atanLo': [F(1, 2 ** 12)] + [F(1, 2 ** j) for j in range(11, -1, -1)],
    'atanHi': [F(0), F(1)],
}
# Pieces of the branches on `[1/2, 1]` are runs of binary32 inputs, multiples of `2^-24`, and
# may leave a gap of one step between them; the others are contiguous.
STEP = {k: (F(1, 2 ** 24) if k in HI else F(0)) for k in DOMS}


def pieces(kind):
    out = []
    D = F(1, 2 ** 24)

    def go(lo, hi, dpt):
        r = check(kind, lo, hi)
        if r:
            out.append(r)
            return
        assert dpt > 0, f'{kind} fails on [{float(lo)}, {float(hi)}]'
        if kind in HI:
            m = math.floor((lo + hi) / 2 / D) * D
            go(lo, m, dpt - 1)
            go(m + D, hi, dpt - 1)
        else:
            m = (lo + hi) / 2
            go(lo, m, dpt - 1)
            go(m, hi, dpt - 1)

    init = DOMS[kind]
    for i, (a, b) in enumerate(zip(init, init[1:])):
        if kind in HI and i + 2 < len(init):
            b = b - D
        go(a, b, 14)
    return out

# ---------------------------------------------------------------- the polynomials


def ints(R, RS):
    L = [x * 2 ** RS for x in R]
    assert all(x.denominator == 1 for x in L), 'raise RS'
    return [int(x) for x in L]


def boxes(p, total_log2):
    for m in range(1, 24):
        if m - 1 + total_log2 < 0:
            continue
        n = 2 ** (m - 1 + total_log2)
        if zboxes(p, m, n):
            return m, n
    raise AssertionError('no boxes')


def expand_t(B, s0):
    out = [F(0)] * len(B)
    for k, b in enumerate(B):
        for j in range(k + 1):
            out[j] += b * comb(k, j) * (-s0) ** (k - j)
    return out


def write(mod, out, private=None):
    os.makedirs(DIR, exist_ok=True)
    path = os.path.join(DIR, mod + '.lean')
    text = as_module('\n'.join(out) + '\n', lean=True, private=private)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)
    print('wrote', path)


def ql(q):
    return f'({qlit(F(q))} : ℚ)'


def cst(q):
    q = F(q)
    return f'.cst 0x{w32(q):08x} {ql(q)} ({gexp(q)})'


def main():
    # asin
    asA = [F(1)] + A_
    asRS = 64
    asR = ints([(2 * k + 1) * a for k, a in enumerate(asA)], asRS)
    asE = 2 ** (asRS - 27)
    one = 2 ** (2 * asRS)
    rm, rp = zadd(asR, [-asE]), zadd(asR, [asE])
    asPA = zadd([one], zmul(zmul(rm, rm), [-1, 1]))
    asPB = zadd(zmul(zmul(rp, rp), [1, -1]), [-one])
    asBx = [boxes(asPA, -2), boxes(asPB, -2), boxes(rp, -2)]
    # atan
    atP = expand_t(B_, S0)
    atA = [F(1)] + atP
    atRaw = [(2 * k + 1) * a for k, a in enumerate(atA)]
    atRS = max(x.denominator.bit_length() - 1 for x in atRaw)
    atR = ints(atRaw, atRS)
    atE = 2 ** (atRS - 28)
    t = zadd(zmul([1, 1], atR), [-(2 ** atRS)])
    atG1 = zadd([atE, atE], zmul([-1], t))
    atG2 = zadd([atE, atE], t)
    atBx = [boxes(atG1, 0), boxes(atG2, 0)]

    out = []
    w = out.append
    w('/-')
    w('Generated by `tools/gen/atrig/synth_atanf_p1.py`.')
    w('Do not edit: rerun the script.')
    w('')
    w('The constants of the binary32 `asinf_p1`, `acosf_p1` and `atanf_p1` (`Mathri.Atan.F32.P1.Fn`):')
    w('their words, as constants of the checker (`kA0 …`, `kB0 …`, `kPI2h …`); the polynomials as')
    w('rationals (`asA`: `1, c₀ … c₅` of `arcsin`, `atB` of `Q` in `t = s - S0`, `atA`: `1` and `Q`')
    w('expanded in `s`), the derivatives `R` times `2^RS` (`asR`, `atR`), and the polynomials whose')
    w('nonnegativity the kernel checks in `Mathri.Atan.F32.P1.Cert`.')
    w('-/')
    w('import Mathri.Atan.F32.P1.Ana')
    w('import Mathri.Atan.F64.P0.SqPos')
    w('')
    w('namespace Mathri.Atan.F32.P1.Data')
    w('')
    w('open Mathri.Atan Mathri.Atan.P1')
    w('')
    for nm, cs in (('A', A_), ('B', B_)):
        for i, a in enumerate(cs):
            w(f'def w{nm}{i} : Nat := 0x{w32(a):08x}')
            w(f'def q{nm}{i} : ℚ := {qlit(a)}')
            w(f'def g{nm}{i} : ℤ := {gexp(a)}')
            w(f'def k{nm}{i} : AE := .cst w{nm}{i} q{nm}{i} g{nm}{i}')
    for nm, q in CONSTS.items():
        w(f'/-- `{float(q).hex()}`. -/')
        w(f'def w{nm} : Nat := 0x{w32(q):08x}')
        w(f'def q{nm} : ℚ := {qlit(q)}')
        w(f'def g{nm} : ℤ := {gexp(q)}')
        w(f'def k{nm} : AE := .cst w{nm} q{nm} g{nm}')
    w('')
    w('def asA : List ℚ := [' + ', '.join(qlit(q) for q in asA) + ']')
    w('def atB : List ℚ := [' + ', '.join(qlit(q) for q in B_) + ']')
    w('def atA : List ℚ := [' + ',\n  '.join(qlit(q) for q in atA) + ']')
    w('')
    w(f'/-- `2^{asRS}·(2k+1)·aₖ`. -/')
    w('def asR : List ℤ := [' + ',\n  '.join(str(z) for z in asR) + ']')
    w(f'def asE : ℤ := {asE}')
    w(f'def asPA : List ℤ := zadd [2 ^ {2 * asRS}] (zmul (zmul (zadd asR [-asE]) (zadd asR [-asE])) [-1, 1])')
    w(f'def asPB : List ℤ := zadd (zmul (zmul (zadd asR [asE]) (zadd asR [asE])) [1, -1]) [-(2 ^ {2 * asRS})]')
    w('def asPC : List ℤ := zadd asR [asE]')
    w('')
    w(f'/-- `2^{atRS}·(2k+1)·aₖ`. -/')
    w('def atR : List ℤ := [' + ',\n  '.join(str(z) for z in atR) + ']')
    w(f'def atE : ℤ := {atE}')
    w(f'def atPA : List ℤ := zadd [atE, atE] (zmul [-1] (zadd (zmul [1, 1] atR) [-(2 ^ {atRS})]))')
    w(f'def atPB : List ℤ := zadd [atE, atE] (zadd (zmul [1, 1] atR) [-(2 ^ {atRS})])')
    w('')
    w('end Mathri.Atan.F32.P1.Data')
    write('Data', out)

    out = []
    w = out.append
    w('/-')
    w('Generated by `tools/gen/atrig/synth_atanf_p1.py`.')
    w('Do not edit: rerun the script.')
    w('')
    w('The kernel checks of the polynomials of `Mathri.Atan.F32.P1.Data` on boxes')
    w('(`Mathri.Atan.zboxes`): `asin` on `[0, 1/4]`, `atan` on `[0, 1]`.')
    w('-/')
    w('import Mathri.Atan.F32.P1.Data')
    w('')
    w('namespace Mathri.Atan.F32.P1.Cert')
    w('')
    w('open Mathri.Atan Mathri.Atan.F32.P1.Data')
    w('')
    for nm, (m, n) in zip(('asPA', 'asPB', 'asPC'), asBx):
        w(f'theorem {nm}_ok : zboxes (zscale {m} {nm}) {n} = true := by decide +kernel')
    for nm, (m, n) in zip(('atPA', 'atPB'), atBx):
        w(f'theorem {nm}_ok : zboxes (zscale {m} {nm}) {n} = true := by decide +kernel')
    w('')
    w('end Mathri.Atan.F32.P1.Cert')
    write('Cert', out)

    groups = [('PcsA', ['asinLo', 'acosLoPos', 'acosLoNeg']), ('PcsB', ['asinHi', 'acosHiPos', 'acosHiNeg']),
              ('PcsC', ['atanLo', 'atanHi'])]
    for mod, kinds in groups:
        out = []
        w = out.append
        w('/-')
        w('Generated by `tools/gen/atrig/synth_atanf_p1.py`.')
        w('Do not edit: rerun the script.')
        w('')
        w('Pieces of the inputs of branches of `Mathri.Atan.F32.P1.Fn`, each checked by the kernel')
        w('(`Mathri.Atan.P1.kindOK`), and their cover of the branch (`Mathri.Atan.P1.Kind.cover`).')
        w('-/')
        w('import Mathri.Atan.F32.P1.Br')
        w('')
        w(f'namespace Mathri.Atan.F32.P1.{mod}')
        w('')
        w('open Mathri.Atan.P1')
        w('')
        for kind in kinds:
            ps = pieces(kind)
            print(kind, len(ps))
            w(f'def {kind} : List Piece := [')
            w(',\n'.join(f'  ⟨{ql(a)}, {ql(b)}, {ql(c)}, {ql(d)}⟩' for a, b, c, d in ps) + ']')
            w('')
            w('set_option maxRecDepth 100000 in')
            w(f'theorem {kind}_ok : Kind.allOK .{kind} {kind} = true := by decide +kernel')
            w('')
        w(f'end Mathri.Atan.F32.P1.{mod}')
        write(mod, out)


if __name__ == '__main__':
    main()
