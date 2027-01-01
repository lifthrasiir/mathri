#!/usr/bin/env python3
"""Write the data and the certificates of the Bessel functions of the first and the second kind (docs/besselj.md):

    f32: Mathri/Special/BesselJ/F32/{Data,CData}.lean, Mathri/Special/BesselJ/F32/Cert/*.lean

A row about `c` interpolates `(f(c + z) - f(c))/z` at Chebyshev nodes; `c` is the binary64 number next to the zero of the row, if
it has one. The certificate of a row holds the window of `z`, the bounds of the residual of the Taylor polynomial in Bessel's
equation and of its distance from the row, and a lower bound of the function (`Cell`); that of an interval of the far path the
blocks of zeros of the descent (`Iv`). Lean checks them.

    .venv-win/Scripts/python.exe -X utf8 tools/gen/bessel/gen_bessel_j.py f32
"""
import math
import os
import struct
import sys
from fractions import Fraction as Q

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

mp.mp.prec = 400
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../..', 'Mathri', 'Special', 'BesselJ')
PI = mp.pi
FN = {'J0': lambda x: mp.besselj(0, x), 'J1': lambda x: mp.besselj(1, x),
      'Y0': lambda x: mp.bessely(0, x), 'Y1': lambda x: mp.bessely(1, x)}


def w64(x):
    return struct.unpack('<Q', struct.pack('<d', float(x)))[0]


def dq(x, k):
    """The binary64 next to `x` among the multiples of `2^-k`, and that multiple."""
    n = int(mp.nint(mp.mpf(x) * mp.mpf(2) ** k))
    f = float(mp.mpf(n) / mp.mpf(2) ** k)
    n2 = mp.mpf(f) * mp.mpf(2) ** k
    if n2 != int(n2):
        raise ValueError('not on the grid')
    return f, int(n2)


# integer polynomials, as Mathri.Poly

def add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def smul(c, p):
    return [c * x for x in p]


def mulLin(b, a, p):
    return add(smul(b, p), [0] + smul(a, p))


def mul(p, q):
    r = [0] * (len(p) + len(q) - 1) if p and q else []
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def comp(s, b, a, p):
    r = []
    for i in range(len(p) - 1, -1, -1):
        r = add([p[i] << (s * (len(p) - 1 - i))], mulLin(b, a, r)) if r else [p[i]]
    return r


def cheb(p):
    q = []
    n = len(p)
    for i in range(n - 1, -1, -1):
        a = p[i] << (n - i)
        q = [a] if not q else add(q[1:], [a, 2 * q[0]] + q[1:])
    return q


def l1(p):
    return sum(map(abs, p))


def lwt(t, p):
    r = 0
    for c in reversed(p):
        r = abs(c) + r // 2 ** t + 1
    return r


def supE(s, b, a, p):
    """The least bound of `p` on `[(b - a)/2^s, (b + a)/2^s]` that `supIv` accepts."""
    if not p:
        return 0
    q = comp(s, b, a, p)
    v = l1(cheb(q))
    d = 1 << (len(q) + s * (len(p) - 1))
    return -(-v // d)


def deriv(p):
    return [i * c for i, c in enumerate(p)][1:]


def ab(q, p):
    r = 0
    for a in reversed(p):
        r = abs(a) + r // 2 ** q + 1
    return r


# balls (m, r) in units of 2^-P, as Mathri.Special.Ball

def lin(a, b, d, X, Y):
    return (a * X[0] + b * Y[0]) // d, (abs(a) * X[1] + abs(b) * Y[1]) // d + 2


def mulB(P, X, Y):
    return X[0] * Y[0] >> P, (abs(X[0]) * Y[1] + abs(Y[0]) * X[1] + X[1] * Y[1] >> P) + 2


def ofZ(P, n):
    return n << P, 0


def pad(X, e):
    return X[0], X[1] + e


def sumsJ(P, N, p, q):
    T, H = ofZ(P, 1), ofZ(P, 0)
    a = b = c = d = ofZ(P, 0)
    for k in range(N):
        a = lin(1, 1, 1, a, T)
        b = lin(k + 1, 1, k + 1, b, T)
        c = lin(1, 1, 1, c, mulB(P, H, T))
        H = lin(k + 1, 1, k + 1, H, ofZ(P, 1))
        d = lin(k + 1, 1, k + 1, d, mulB(P, H, T))
        T = lin(-p, 0, q * (k + 1) ** 2, T, T)
    e = 2 * (abs(T[0]) + T[1])
    return pad(a, e), pad(b, e), pad(c, N * e), pad(d, e)


def cenJ(P, N, j, a):
    S = sumsJ(P, N, a * a, 4 * 4 ** j)
    return S[0], lin(a, 0, 2 * 2 ** j, S[1], S[1])


def logB(P, n, p, q):
    T, S = lin(p, 0, q, ofZ(P, 1), ofZ(P, 0)), ofZ(P, 0)
    for k in range(n):
        S = lin(2 * k + 1, 1, 2 * k + 1, S, T)
        T = lin(p * p, 0, q * q, T, T)
    S = pad(S, 2 * (abs(T[0]) + T[1]))
    return lin(2, 0, 1, S, S)


def cenY(P, N, Nl, e, j, a, G, T):
    S = sumsJ(P, N, a * a, 4 * 4 ** j)
    L = lin(1, e - j, 1, logB(P, Nl, a - 2 ** e, a + 2 ** e), logB(P, Nl, 1, 3))
    L = lin(1, -1, 1, L, G)
    J1 = lin(a, 0, 2 * 2 ** j, S[1], S[1])
    return (mulB(P, T, lin(1, -1, 1, mulB(P, L, S[0]), S[2])),
            mulB(P, T, lin(1, -1, 1, lin(1, -2 ** j, 1, mulB(P, L, J1), lin(1, 0, a, S[0], S[0])), lin(a, 0, 2 * 2 ** j, S[3], S[3]))))


# rows

def interp(g, nodes):
    co = [g(t) for t in nodes]
    n = len(nodes)
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            co[i] = (co[i] - co[i - 1]) / (nodes[i] - nodes[i - j])
    p = [co[-1]]
    for i in range(n - 2, -1, -1):
        q = [mp.mpf(0)] + p
        for t in range(len(p)):
            q[t] -= nodes[i] * p[t]
        q[0] += co[i]
        p = q
    return p


def nodes(lo, hi, n):
    return [(lo + hi) / 2 + (hi - lo) / 2 * mp.cos(PI * (2 * i + 1) / (2 * n)) for i in range(n)]


def zeros(name, hi):
    z, k = [], 1
    while True:
        t = (mp.besseljzero if name[0] == 'J' else mp.besselyzero)(int(name[1]), k)
        if t > hi:
            return z
        z.append(t)
        k += 1


KC, NS, NL, DEG = 140, 60, 90, 11


def d1(name, c):
    """The derivative at `c`."""
    a, b = FN[name[0] + '0'](c), FN[name[0] + '1'](c)
    return a - b / c if name[1] == '1' else -b


class Row:
    """The row `[lo/2^g, hi/2^g]` of a function, its words and its `Cell`."""

    def __init__(self, name, zs, lo, hi, g, s=10):
        f = FN[name]
        o = name[1] == '1'
        a, b = mp.mpf(lo) / 2 ** g, mp.mpf(hi) / 2 ** g
        z = [t for t in zs if a <= t <= b]
        c = mp.mpf(float(z[0])) if z else (a + b) / 2
        fr = Q(*float(c).as_integer_ratio())
        j = max(fr.denominator.bit_length() - 1, 24 if z else 0)
        ca = int(fr * 2 ** j)
        f0 = f(c)
        p = interp(lambda t: (f(c + t) - f0) / t if abs(t) > 1e-20 else d1(name, c), nodes(a - c, b - c, DEG))
        fw, fi = dq(f0, KC)
        W = [dq(v, KC) for v in p]
        P = [n for _, n in W]
        self.words = [w64(c), w64(fw)] + [w64(v) for v, _ in W]
        self.P, self.fi, self.z = P, fi, bool(z)
        self.check(name, lo, hi, g, s, fr, j, ca)

    def check(self, name, lo, hi, g, s, fr, j, ca, mu=None, Emin=0):
        """The `Cell` between `lo/2^g` and `hi/2^g`, as cellOK, or as cellL below 1/2."""
        low = name[0] == 'Y' and 2 * lo < 2 ** g
        if low:
            k = (lo // 4).bit_length() - 1
            Ml, tl = 2 ** (7 - k), 10 - k
        P, fi, z = self.P, self.fi, self.z
        o = name[1] == '1'
        self.at = fr, j, ca
        if name[0] == 'J':
            F0, F1 = cenJ(KC, NS, j, ca)
        else:
            F0, F1 = cenY(KC, NS, NL, ca.bit_length() - 1, j, ca, GB, T2)
        u0, u1 = Q(lo, 2 ** g) - fr, Q(hi, 2 ** g) - fr
        lw, hw = math.ceil(u0 * 2 ** s) - 1, math.ceil(u1 * 2 ** s)
        if (lw + hw) % 2:
            hw += 1
        bb, ww = (lw + hw) // 2, (hw - lw) // 2
        M = 2 ** j
        n = 16
        best = None
        while True:
            t = [F0[0], -F1[0]]
            for k in range(n):
                sk = t[k - 1] if k else 0
                t.append(-((M * ((k + 1) ** 2 * t[k + 1] + sk) + ca * t[k]) // (ca * (k + 1) * (k + 2))))
            q = smul(-1, deriv(t)) if o else t
            p1 = deriv(t)
            res = add(mulLin(ca, M, add(deriv(p1), t)), smul(M, p1))
            R = supE(s, bb, ww, res)
            if R // M < 2 ** (KC - 60) or n > 40:
                break
            n += 2
        E = max(Emin, supE(s, bb, ww, add(q[1:], smul(-1, P))))
        r = max(F0[1], F1[1])
        B = (Ml + 1) * (21 * r + 7 * (Ml * (R // M + 1))) + Ml * (R // M + 1) if low else 63 * r + 44 * (R // M + 1)
        d = abs(fi - q[0]) + r
        e = d + abs(fi) // 2 ** 51 + 3
        S = E + B + ((lwt(tl, P) if low else l1(P)) + 2 ** KC) // 2 ** 44 + 1
        if z:
            if mu is None:
                mu = 0
                u = 2 ** (j - 24)
                t = min(ca % u, u - ca % u)
                assert t > 0
                while 2 ** j > t << mu:
                    mu += 1
            need = (e * 2 ** mu + S) * 2 ** 26 + B + (abs(fi) + d) * 2 ** mu
            qq = q[1:]
        else:
            mu = 0
            need = -(-((e * 2 ** s + (abs(bb) + abs(ww)) * S) * 2 ** 26 + (r + B) * 2 ** s) // 2 ** s)
            qq = q
        need += 1
        pieces = []
        todo = [(lw, hw)]
        while todo:
            x, y = todo.pop()
            if (x + y) % 2:
                y += 1
            pb, pa = (x + y) // 2, (y - x) // 2
            v = sum(cf * Q(pb, 2 ** s) ** i for i, cf in enumerate(qq))
            Mv = int(v)
            er = supE(s, pb, pa, add(qq, [-Mv]))
            if abs(Mv) - er >= need:
                pieces.append((pb, pa, Mv))
            else:
                if y - x <= 3:
                    raise ValueError((name, lo, hi, g, 'no lower bound', float(mp.log(need / abs(v), 2))))
                h = (x + y) // 2
                todo += [(h, y), (x, h)]
        self.margin = float(mp.log(mp.mpf(need) / min(abs(Mv) for _, _, Mv in pieces), 2))
        self.cell = (f'⟨{ca}, {j}, {lo}, {hi}, {g}, {s}, {bb}, {ww}, {n}, {R}, {E}, {need}, '
                     f'[{", ".join(f"({x}, {y}, {v})" for x, y, v in pieces)}], {"true" if z else "false"}, {mu}⟩')


def row(name, zs, lo, hi, g):
    for s in (16, 20, 24, 28) if name[0] == 'Y' and 2 * lo < 2 ** g else (10, 14, 18, 22):
        try:
            return Row(name, zs, lo, hi, g, s)
        except ValueError as e:
            print(e, flush=True)


G280 = (225216549098177875729986693269671367283685613751388234819840936561245585309305498908, 16777216)
GB = lin(1, 0, 2 ** (280 - KC), G280, G280)
T2 = (int(mp.nint(2 / PI * mp.mpf(2) ** KC)), 2)


def endY(i):
    if i < 40:
        u = 2 ** (i // 4)
        return (4 + i % 4) * u, (4 + i % 4) * u + u, 9
    return 2 * (i - 32) - 1, 2 * (i - 32) + 1, 1


NY, LOW = 57, 24  # the rows of `Y`, and those below 1/2, by `cellL`


def row0(n):
    """`f`, `h` of the row 0 of `J_n`, by the series."""
    h = [mp.mpf(0)] * DEG
    for k in range(DEG):
        i = 2 * k + n
        if 1 <= i <= DEG:
            h[i - 1] = mp.mpf((-1) ** k) / (mp.factorial(k) * mp.factorial(k + n)) / mp.mpf(2) ** i
    return [w64(0), w64(1 - n)] + [w64(v) for v in h]


# the far path

KF, SF = 100, 160


def pha(nu, x):
    H = mp.mpc(mp.besselj(nu, x), mp.bessely(nu, x)) * mp.sqrt(PI * x / 2) * mp.expj(-(x - (mp.mpf(nu) / 2 + mp.mpf(1) / 4) * PI))
    return abs(H), mp.arg(H)


def far_words(nu, X0=24, na=6, nb=3):
    T = 1 / mp.mpf(X0) ** 2
    p0 = (-mp.mpf(1) / 8, mp.mpf(3) / 8)[nu]
    A = [p0] + interp(lambda t: (pha(nu, 1 / mp.sqrt(t))[1] * mp.sqrt(1 / t) - p0) / t, nodes(T / 200, T, na - 1))
    B = interp(lambda t: pha(nu, 1 / mp.sqrt(t))[0], nodes(T / 1000, T, nb))
    kap = mp.sqrt(2 / PI)
    return [dq(c / 2 ** (5 + 8 * i), KF) for i, c in enumerate(A)], [dq(c * kap / 4 / 2 ** (8 * i), KF) for i, c in enumerate(B)]


F17 = math.factorial(17)
TSIN = [(-1) ** j * 2 ** (2 * j + 1) * F17 // math.factorial(2 * j + 1) for j in range(9)]


def sin_words():
    f = lambda h: mp.sin(2 * mp.sqrt(h)) / mp.sqrt(h)  # noqa: E731
    ws = [dq(c, KF) for c in interp(f, nodes(mp.mpf(0), mp.mpf(16) / 25, 6))]
    return ws, supE(7, 41, 41, add(smul(F17, [n for _, n in ws]), smul(-2 ** KF, TSIN)))


def bQ(k):
    r = Q(1)
    for i in range(k):
        r = r * Q((2 * i + 1) ** 2, 8 * (i + 1))
    return r


def rQ(nu, k):
    return bQ(k) if nu == 0 else bQ(k) * Q(2 * k + 1, 1 - 2 * k)


def eQ(nu, N):
    return bQ(N) if nu == 0 else bQ(N) * (1 + Q(4 * N, 2 * N - 1))


def ser(S, nu, c, N):
    o = []
    a = (1, 0)
    for k in range(N):
        v = 2 ** S * rQ(nu, k)
        assert v.denominator == 1
        o.append(v.numerator * a[c])
        a = (-a[1], a[0])
    return o


def tailE(s, q, a, p):
    """The least `E` of `supTail`."""
    return supE(s, a, a, p[:14]) + ab(q, p[14:]) // 2 ** (14 * q) + 1


def asy(S, N, D, Db, nu, p, b, s, h, q):
    """`f`, `Ev`, `Eu`, `E1`, `E2` of `asyOK`."""
    P, R = ser(S, nu, 0, N), ser(S, nu, 1, N)
    F = [x for c in p for x in (0, c)]
    f = 0
    while ab(q, F) * 2 ** (f + 1) <= 2 ** D:
        f += 1
    F2 = [0] + mul(p, p)
    P2, R2 = P[::2], R[1::2]
    M = 2 ** D
    sn = mul(p, add([5040 * M ** 6], mul(F2, add([-840 * M ** 4], mul(F2, add([42 * M ** 2], smul(-1, F2)))))))
    cs = add([5040 * M ** 6], mul(F2, add([-2520 * M ** 4], mul(F2, add([210 * M ** 2], smul(-7, F2))))))
    assert ab(q, P) <= 2 * 2 ** S
    w = 2 * h * h
    Ev = tailE(2 * s, 2 * q, w, add(mul(P2, sn), smul(M, mul(R2, cs))))
    Eu = tailE(2 * s, 2 * q, w, add(smul(M, mul(P2, cs)), add(smul(-1, [0] + mul(R2, sn)), smul(-5040 * 2 ** (7 * D + S - Db), b))))
    den = 5040 * 2 ** (7 * D) * 2 ** S
    fi, aq = Q(1, 2 ** f), Q(ab(q, R), 2 ** S)
    E1 = Q(Eu, den) + 2 * fi ** 8 / 40320 + aq * fi ** 9 / 362880
    E2 = Ev * Q(2 * h, 2 ** s) / den + 2 * fi ** 9 / 362880 + aq * fi ** 8 / 40320 + eQ(nu, N) * Q(2 * h, 2 ** s) ** N
    return f, Ev, Eu, E1, E2


def up(x, k):
    return Q(math.ceil(x * 2 ** k), 2 ** k)


# the descent, as Mathri.Special.BesselJ.blockOK

def ball(X, Qb, D, p):
    one, z = (1 << Qb, 0), (0, 0)
    Y = lin(1 << Qb, 0, X, one, z)
    T = mulB(Qb, Y, Y)
    V = z
    for c in reversed(p):
        V = lin(1, 1, 1, (c << Qb, 0), mulB(Qb, T, V))
    V = mulB(Qb, Y, V)
    return lin(1, 0, 1 << D, V, V)


def end(Qb, D, p, z, E, H):
    X = z
    for _ in range(3):
        X = max(z - ball(X, Qb, D, p)[0], 0)
    F = ball(X, Qb, D, p)
    sl = abs(X + F[0] - z) + F[1] + E + H
    if X < 18 << Qb or sl > 1 << Qb:
        return None
    t = sl // 128 + 1
    return F[0] - F[1] - t, F[0] + F[1] + t


def miss(M, a, b, n, w):
    for _ in range(400):
        e = a * (n - 1) + b
        if e + 1 <= M and w <= b:
            return True
        if M + 1 <= 2 * a and a <= M:
            a, b = M - a, e % M
        elif w <= a and a >= 1:
            M, a, b, n = a, (a - M % a) % a, b % a, e // M + 1
        else:
            return False
    return False


def block(Qb, D, p, A, o, m, H, k, n):
    E = 4 * (k + n) + o
    z = (4 * k + o) * A
    a = end(Qb, D, p, z, E, H)
    b = a if n == 1 else end(Qb, D, p, z + 4 * (n - 1) * A, E, H)
    if a is None or b is None:
        return False
    L = min(a[0], b[0]) - H - E
    w = max(a[1], b[1]) + H + E - L
    M = 1 << m
    return miss(M, 4 * A % M, (z - L) % M, n, w)


def iv(D, p, o, lo, hi, E, eta):
    """`Iv` for `lo ≤ x ≤ hi`, multiples of `2^(E - 23)`."""
    Qb = max(128, E + 100)
    with mp.workprec(Qb + 100):
        A = int(mp.floor(PI * mp.mpf(2) ** Qb / 4))
    m = Qb + E - 23
    H = math.ceil(eta * 2 ** Qb)
    k0 = ((lo - 2) * 2 ** Qb // A - o) // 4 + 2
    while (4 * k0 + o - 4) * A + 4 * k0 + o + 4 + 2 * 2 ** Qb > lo * 2 ** Qb:
        k0 -= 1
    k1 = ((hi + 2) * 2 ** Qb // A - o) // 4 - 1
    while hi * 2 ** Qb + 2 * 2 ** Qb + 4 * k1 + o > (4 * k1 + o) * A:
        k1 += 1
    k, n, l = k0, k1 - k0, []
    while k < k1:
        n = min(n, k1 - k)
        if block(Qb, D, p, A, o, m, H, k, n):
            l.append(n)
            k += n
            n *= 2
        elif n == 1:
            raise ValueError(('zero too near', E, k))
        else:
            n = max(1, n * 2 // 3 if n > 2 else 1)
    return len(l), f'⟨{hi}, {E}, {Qb}, {A}, {H}, {k0}, {k1}, [{", ".join(map(str, l))}]⟩'


# lo, hi, s, h, q, eta = 2^-(tenths/10)
RNG = [(24, 64, 14, 2 ** 13 // 24 + 1, 4, 240), (64, 256, 8, 2, 5, 260), (256, 2 ** 17, 10, 2, 7, 280),
       (2 ** 17, 2 ** 128, 19, 2, 16, 363)]


def write(path, text):
    path = os.path.join(ROOT, path)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    text = as_module(text, lean=True)
    if os.path.exists(path) and open(path, encoding='utf-8').read() == text:
        return
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)
    print('wrote', os.path.relpath(path, ROOT), flush=True)


def wrap(items, ind='   ', width=120):
    lines, cur = [], ''
    for i, t in enumerate(items):
        t += ', ' if i + 1 < len(items) else ''
        if len(ind) + len(cur) + len(t) > width and cur:
            lines.append(cur.rstrip())
            cur = ''
        cur += t
    lines.append(cur)
    return ('\n' + ind).join(lines)


HEAD = '/-\nGenerated by `tools/gen/bessel/gen_bessel_j.py`; do not edit.\n\n%s\n-/\n\n'


def size(name):
    return 1024 if name[0] == 'Y' else 512


def f32():
    mp.mp.prec = 260
    sw, sE = sin_words()
    rows, facts = {}, {}
    for name in FN:
        zs = zeros(name, 26)
        ends = [(2 * i - 1, 2 * i + 1, 1) for i in range(1, 25)] if name[0] == 'J' else [endY(i) for i in range(NY)]
        rows[name] = [row(name, zs, *e) for e in ends]
        print(name, 'margins', max(r.margin for r in rows[name]), flush=True)
    far = {nu: far_words(nu) for nu in (0, 1)}
    offD = {'Y0': 1, 'Y1': 7, 'J0': 3, 'J1': 1}
    t = HEAD % ('The rows of the binary32 `j0`, `j1`, `y0`, `y1` below 49/2, the polynomials in `1/x` of the phase and the amplitude, that '
                'of the sine\nand those of `Y_n` in `x²` below 1/2.')
    t += ('import Mathri.Special.BesselJ.F32.Fn\n\nnamespace Mathri.Special.BesselJ.F32.Data\n\n')
    wl = lambda l: '[' + ', '.join('0x%016x' % w64(f) for f, _ in l) + ']'  # noqa: E731
    small = {}
    for nu in (0, 1):
        p2 = 2 / PI
        S = mp.mpf(1) / 4
        rt = mp.sqrt
        if nu == 0:
            a = lambda s: p2 * mp.besselj(0, rt(s))  # noqa: E731
            b = lambda s: mp.bessely(0, rt(s)) - mp.log(s) / 2 * a(s)  # noqa: E731
        else:
            a = lambda s: p2 * mp.besselj(1, rt(s)) / rt(s)  # noqa: E731
            b = lambda s: (mp.bessely(1, rt(s)) + p2 / rt(s)) / rt(s) - mp.log(s) / 2 * a(s)  # noqa: E731
        small[nu] = [[dq(c, 120) for c in interp(g, nodes(mp.mpf(0), S, 5))] for g in (a, b)]
    for name in FN:
        nu = int(name[1])
        ws = ([row0(nu)] if name[0] == 'J' else []) + [r.words for r in rows[name]]
        t += (f'/-- The centre, the value there and the 11 coefficients of each row of `{name[0]}_{nu}`,\nand zeros up to {size(name)} words. -/\n'
              f'def {name}T : List (BitVec 64) :=\n  [' + ',\n   '.join(wrap(['0x%016x#64' % w for w in r]) for r in ws) + f'] ++ List.replicate {size(name) - 13 * len(ws)} 0#64\n\n')
        A, B = small[nu] if name[0] == 'Y' else ([], [])
        t += (f'def {name} : Dt where\n  nm := "{name.lower()}f_rows"\n  T := {name}T\n  W := ⟨0x{offD[name] << 61:016x}#64,\n    {wl(far[nu][0])},\n'
              f'    {wl(far[nu][1])},\n    {wl(sw)}⟩\n  A := {wl(A)}\n  B := {wl(B)}\n\n')
    write('F32/Data.lean', t + 'end Mathri.Special.BesselJ.F32.Data\n')
    # the far path
    kap = mp.sqrt(2 / PI)
    t = HEAD % 'What the checks of the far path of the binary32 `j0`, `j1`, `y0`, `y1` need: the polynomials in `2^-100` and the intervals.'
    t += 'import Mathri.Special.BesselJ.F32.Facts\n\nnamespace Mathri.Special.BesselJ.F32.CData\n\n'
    il = lambda l: '[' + ', '.join(map(str, l)) + ']'  # noqa: E731
    pol = {}
    for nu in (0, 1):
        P, B = [n for _, n in far[nu][0]], [n for _, n in far[nu][1]]
        c = [n * 2 ** (5 + 8 * i) for i, n in enumerate(P)]
        d = [int(mp.nint(mp.mpf(n) * 4 * 256 ** i / kap)) for i, n in enumerate(B)]
        pol[nu] = c
        t += f'def Z{nu} : FarZ :=\n  ⟨{KF}, {il(P)},\n   {il(B)},\n   {il([n for _, n in sw])},\n   {il(c)},\n   {il(d)}, {sE + 1}⟩\n\n'
        rs = []
        for lo, hi, s, h, q, m10 in RNG:
            Hq = math.ceil(2 ** 140 * mp.mpf(2) ** (-mp.mpf(m10) / 10))
            eta = Q(Hq, 2 ** 140)
            assert Q(1585, 1000 * 2 ** 63) + Q(66, lo * 2 ** 53) <= Q(13, 10 * 2 ** 26) * eta, (lo, 'eta')
            for N in range(4, 40):
                f, Ev, Eu, E1, E2 = asy(SF, N, KF, KF, nu, c, d, s, h, q)
                a1, a2 = up(E1, 60), up(E2, 120)
                if a1 + 2 * a2 / eta <= Q(1, 2 ** 29):
                    break
            else:
                raise ValueError((nu, lo, float(a1 * 2 ** 29), float(2 * a2 / eta * 2 ** 29)))
            print(nu, lo, 'N', N, flush=True)
            fq = lambda x: f'{x.numerator} / {x.denominator}'  # noqa: E731
            rs.append(f'⟨{lo}, {hi}, {SF}, {N}, {s}, {h}, {q}, {f},\n    {Ev},\n    {Eu},\n    {fq(a1)}, {fq(a2)}, 140, {Hq}⟩')
        for i, r in enumerate(rs):
            t += f'def R{nu}{i} : Rng := {r}\n\n'
    write('F32/CData.lean', t + 'end Mathri.Special.BesselJ.F32.CData\n')
    for nu in (0, 1):
        t = HEAD % f'The far path of the binary32 `j{nu}` and `y{nu}`: the constants and the asymptotic form on each interval.'
        t += (f'import Mathri.Special.BesselJ.F32.CData\nimport Mathri.Special.BesselJ.F32.Data\n\nnamespace Mathri.Special.BesselJ.F32.Cert.Asy{nu}\n\nset_option maxRecDepth 100000\n'
              'set_option exponentiation.threshold 3000\n\n'
              f'theorem w_ok : wOK Data.J{nu}.W CData.Z{nu} = true := by decide +kernel\n\n')
        for i in range(len(RNG)):
            t += f'theorem r{i} : rgOK CData.Z{nu} {nu} CData.R{nu}{i} = true := by decide +kernel\n\n'
        t += (f'theorem rs : rngs CData.Z{nu} {nu} [' + ', '.join(f'CData.R{nu}{i}' for i in range(len(RNG))) + '] 24 = true := by\n'
              '  simp only [rngs, ' + ', '.join(f'r{i}' for i in range(len(RNG))) + ', Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]\n'
              '  decide +kernel\n\n')
        write(f'F32/Cert/Asy{nu}.lean', t + f'end Mathri.Special.BesselJ.F32.Cert.Asy{nu}\n')
    tot = 0
    for name in FN:
        nu = int(name[1])
        y = name[0] == 'Y'
        yb = 'true' if y else 'false'
        o = 2 * nu + 1 if y else 2 * nu + 3
        t = HEAD % f'The zeros of `{name[0]}_{nu}` are away from the binary32 numbers of each interval of the far path.'
        t += (f'import Mathri.Special.BesselJ.F32.Cert.Asy{nu}\n\nnamespace Mathri.Special.BesselJ.F32.Cert.Far{name}\n\n'
              'set_option maxRecDepth 100000\nset_option exponentiation.threshold 3000\n\n')
        for i, (lo, hi, *_, m10) in enumerate(RNG):
            eta = Q(math.ceil(2 ** 140 * mp.mpf(2) ** (-mp.mpf(m10) / 10)), 2 ** 140)
            # the pieces, a binade each, in groups
            pcs = []
            x = lo
            while x < hi:
                E = x.bit_length() - 1
                pcs.append((x, min(hi, 2 ** (E + 1)), E))
                x = min(hi, 2 ** (E + 1))
            done = [(a,) + iv(KF, pol[nu], o, a, b, E, eta) for a, b, E in pcs]
            nb = sum(d[1] for d in done)
            tot += nb
            print(name, lo, hi, 'blocks', nb, flush=True)
            gs, cur, cnt = [], [], 0
            for d in done:
                cur.append(d)
                cnt += d[1]
                if cnt >= 60:
                    gs.append(cur)
                    cur, cnt = [], 0
            if cur:
                gs.append(cur)
            for g, G in enumerate(gs):
                b = G[-1][2][1:].split(',')[0]
                t += (f'theorem a{i}_{g} : AwIn CData.Z{nu} {yb} {nu} {G[0][0]} {b} (CData.R{nu}{i}.H / 2 ^ CData.R{nu}{i}.Q) :=\n'
                      f'  ivs_ok (by decide +kernel) (l :=\n    [' + ',\n     '.join(d[2] for d in G) + f']) (by decide +kernel)\n\n')
            t += f'theorem a{i} : Away CData.Z{nu} {yb} {nu} CData.R{nu}{i} :=\n  away_in (' + ' |>.trans '.join(f'a{i}_{g}' for g in range(len(gs))) + ')\n\n'
        t += (f'/-- The far path of `{name[0]}_{nu}`. -/\ntheorem ok : FarOK {yb} {nu} Data.{name}.W :=\n  far_ok (Z := CData.Z{nu}) (by have := Asy{nu}.w_ok; exact this) (by norm_num) '
              f'(by decide +kernel) Asy{nu}.rs (by\n    intro R hR\n    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR\n    rcases hR with '
              + ' | '.join(['rfl'] * len(RNG)) + '\n' + ''.join(f'    · exact a{i}\n' for i in range(len(RNG))).rstrip('\n') + ')\n\n')
        write(f'F32/Cert/Far{name}.lean', t + f'end Mathri.Special.BesselJ.F32.Cert.Far{name}\n')
        # the rows
        t = HEAD % f'The rows of the binary32 `{name.lower()}`.'
        t += (f'import Mathri.Special.BesselJ.F32.Facts\nimport Mathri.Special.BesselJ.F32.Data\n\nnamespace Mathri.Special.BesselJ.F32.Cert.Row{name}\n\n'
              'set_option maxRecDepth 100000\nset_option exponentiation.threshold 3000\n\n')
        R = rows[name]
        M = len(R) + (0 if y else 1)
        ob = 'true' if nu else 'false'
        fn = (f'chkY {KC} {NS} {NL} ⟨{T2[0]}, {T2[1]}⟩ {ob} Data.{name}T' if y else f'chkJ {KC} {NS} {ob} Data.{name}T')
        i0 = 0 if y else 1
        step = 5
        cuts = [LOW * k // 4 for k in range(4)] + list(range(LOW, len(R), step)) if y else list(range(0, len(R), step))
        cuts.append(len(R))
        for k, g in enumerate(cuts[:-1]):
            f = fn.replace('chkY', 'chkYL') if y and g < LOW else fn
            t += (f'theorem c{k} : allI ({f})\n    [' + ',\n     '.join(r.cell for r in R[g:cuts[k + 1]]) + f'] {i0 + g} = true := by decide +kernel\n\n')
        lem = 'chkY_ok' if y else 'chkJ_ok'
        ends = ('((endY i).1 / 2 ^ (endY i).2.2) ((endY i).2.1 / 2 ^ (endY i).2.2)' if y else '(i - 1 / 2) (i + 1 / 2)')
        fr = 'yR' if y else 'jR'
        fl = fn.replace('chkY', 'chkYL')
        pre = (f'  have goL := fun (i : ℕ) (hi : i < {M}) (C : Cell) (h : {fl} i C = true) => chkYL_ok len (by norm_num) hi h\n'
               f'  have PL : ∀ i C, {fl} i C = true → (i < {M} → RowOK ({fr} {nu}) Data.{name}T i {ends}) := fun i C h hi => goL i hi C h\n' if y else '')
        t += (f'theorem len : 13 * {M} ≤ Data.{name}T.length := by decide +kernel\n\n'
              f'theorem ok : ∀ i, {i0} ≤ i → i < {M} → RowOK ({fr} {nu}) Data.{name}T i {ends} := by\n  intro i h0 h1\n'
              f'  have go := fun (i : ℕ) (hi : i < {M}) (C : Cell) (h : {fn} i C = true) => {lem} len (by norm_num) hi h\n'
              f'  have P : ∀ i C, {fn} i C = true → (i < {M} → RowOK ({fr} {nu}) Data.{name}T i {ends}) := fun i C h hi => go i hi C h\n' + pre)
        for g, u in enumerate(cuts[:-1]):
            hi = i0 + cuts[g + 1]
            t += f'  by_cases h{g + 2} : i < {hi}\n  · exact allI_ok {"PL" if y and u < LOW else "P"} _ {i0 + u} c{g} i (by omega) (by simp only [List.length_cons, List.length_nil]; omega) h1\n'
        t += '  omega\n\n'
        if not y:
            t += f'theorem zero : zeroOK {nu} Data.{name}T = true := by decide +kernel\n\n'
        else:
            t += f'theorem small : yOK {nu} Data.{name}.A Data.{name}.B = true := by decide +kernel\n\n'
        write(f'F32/Cert/Row{name}.lean', t + f'end Mathri.Special.BesselJ.F32.Cert.Row{name}\n')
    print('blocks', tot)


def jinc32():
    """What the binary32 `jincpi` needs of the rows of `j1f` and of the distances of `πx` from the zeros."""
    mp.mp.prec = 260
    zs = zeros('J1', 26)
    cells = []
    for i in range(1, 25):
        r = row('J1', zs, 2 * i - 1, 2 * i + 1, 1)
        fr, j, ca = r.at
        n, mu = 0, 0
        if r.z:
            t = mp.mpf(ca) / 2 ** j / PI * 2 ** 23
            n = int(t)
            d = min(t - n, n + 1 - t) * PI / 2 ** 23 * (1 - mp.mpf(1) / 2 ** 20)
            while mp.mpf(2) / 2 ** mu > d:
                mu += 1
            assert mu <= 31 and i >= 4, (i, mu)
        for s in (10, 14, 18, 22):
            try:
                r.check('J1', (2 * i - 1) * 2 ** 39 - (i != 1), (2 * i + 1) * 2 ** 39 + 1, 40, s, fr, j, ca, mu, 2 ** 100)
                break
            except ValueError as e:
                print(e, flush=True)
        else:
            raise ValueError(i)
        cells.append(f'({r.cell}, {n})')
    print('jincpi margins', r.margin, flush=True)
    t = HEAD % 'The rows of `j1f` at `πx`, for the binary32 `jincpi`.'
    t += ('import Mathri.Special.Jincpi.F32.Row\nimport Mathri.Special.BesselJ.F32.Data\nimport Mathri.Special.BesselJ.F32.Cert.RowJ1\n\n'
          'namespace Mathri.Special.Jincpi.F32.Cert.Row\n\nopen Mathri.Special.BesselJ Mathri.Special.BesselJ.F32\n\n'
          'set_option maxRecDepth 100000\nset_option exponentiation.threshold 3000\n\n')
    for g in range(0, 24, 6):
        t += (f'theorem c{g // 6} : allI (rChk Data.J1T)\n    [' + ',\n     '.join(cells[g:g + 6]) + f'] {g + 1} = true := by decide +kernel\n\n')
    t += ('theorem ok : RowsOK Data.J1T := by\n  refine ⟨BesselJ.F32.Cert.RowJ1.len, BesselJ.F32.Cert.RowJ1.zero, fun i h0 h1 => ?_⟩\n'
          '  have P : ∀ i C, rChk Data.J1T i C = true → ∃ C, rChk Data.J1T i C = true := fun i C h => ⟨C, h⟩\n')
    for g in range(4):
        t += f'  by_cases h{g + 2} : i < {6 * g + 7}\n  · exact allI_ok P _ {6 * g + 1} c{g} i (by omega) (by simp only [List.length_cons, List.length_nil]; omega)\n'
    write('../Jincpi/F32/Cert/Row.lean', t + '  omega\n\nend Mathri.Special.Jincpi.F32.Cert.Row\n')
    # the distances
    P = far_words(1)[0]
    c = [n * 2 ** (5 + 8 * i) for i, (_, n) in enumerate(P)]
    ph = lambda X: sum(mp.mpf(a) / X ** (2 * i + 1) for i, a in enumerate(c)) / 2 ** KF  # noqa: E731
    A = int(mp.nint(PI * mp.mpf(2) ** 140))
    ms = []
    for m in range(7, 1024):
        e = 24 - m.bit_length()
        a = m + mp.mpf(1) / 4
        for _ in range(8):
            a = m + mp.mpf(1) / 4 - ph(PI * a) / PI
        ms.append(int(a * 2 ** e))
    t = HEAD % 'The binary32 numbers next to the solutions of `πx + φ(πx) = (m + 1/4)π`, `7 ≤ m < 1024`, are not too near (`dChk`).'
    t += ('import Mathri.Special.Jincpi.F32.Far\nimport Mathri.Special.BesselJ.F32.Data\nimport Mathri.Special.BesselJ.F32.CData\n'
          'import Mathri.Special.BesselJ.F32.Cert.Asy1\nimport Mathri.Real.PiBounds\n\n'
          'namespace Mathri.Special.Jincpi.F32.Cert.Dist\n\nopen Mathri.Special.BesselJ Mathri.Special.BesselJ.F32\n\n'
          'set_option maxRecDepth 100000\nset_option exponentiation.threshold 3000\n\n'
          f'/-- Near `2^140·π`. -/\ndef A : ℕ := {A}\n\n')
    step = 128
    k = 0
    for g in range(0, len(ms), step):
        t += (f'theorem d{k} : allD A CData.Z1.K CData.Z1.c\n    [' + wrap(list(map(str, ms[g:g + step])), '     ') + f'] {g + 7} = true := by decide +kernel\n\n')
        k += 1
    t += 'theorem all : ∀ m, 7 ≤ m → m < 1024 → ∃ M, dChk 140 A CData.Z1.K CData.Z1.c (hD m) m M = true := by\n  intro m h0 h1\n'
    for g in range(k):
        t += (f'  by_cases h{g + 2} : m < {min(1024, 7 + (g + 1) * step)}\n  · exact allD_ok _ {7 + g * step} d{g} m (by omega) '
              '(by simp only [List.length_cons, List.length_nil]; omega)\n')
    t += '  omega\n\n'
    write('../Jincpi/F32/Cert/Dist.lean', t + 'end Mathri.Special.Jincpi.F32.Cert.Dist\n')


if __name__ == '__main__':
    {'f32': f32, 'jinc32': jinc32}[sys.argv[1]]()
