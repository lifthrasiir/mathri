"""The numbers behind the certificates of the binary64 jn and yn (Mathri.Special.BesselN.F64): Bessel functions by the trapezoidal rule, fits in one
and two variables, and integer mirrors of the Lean checkers, for tools/gen/bessel/gen_bessel_n64_*.py. Slow samples are kept in build/bessel_n64."""

import math
import multiprocessing
import pickle
from fractions import Fraction as Fr
from pathlib import Path

import mpmath as mp
from mpmath import mpc, mpf

import gen_bessel_n_form as G

ROOT = Path(__file__).resolve().parents[3]
CACHE = ROOT / 'build/bessel_n64'
P = 100
mp.mp.dps = 60


def cached(name, fn):
    f = CACHE / name
    if not f.exists():
        CACHE.mkdir(parents=True, exist_ok=True)
        v = fn()
        t = f.with_suffix('.tmp')
        t.write_bytes(pickle.dumps(v))
        t.replace(f)
    return pickle.loads(f.read_bytes())


def pmap(f, l, n):
    with multiprocessing.Pool(4) as p:
        return p.map(f, l, n)


# ---- the Bessel functions


def hosc(v, x, dps=34):
    """e^(-i th0) H / sqrt(2/(pi r)), th0 = r - v atan(r/v) - pi/4, and x H' likewise."""
    v = mpf(v)
    x = mpf(x)
    r = mp.sqrt((x - v) * (x + v))
    b = mp.atan2(r, v)
    c = (mp.pi - b) / b
    a = (1 + c) ** 2 / (mp.pi * c)
    th = r - v * b

    def f(s):
        E = c * mp.exp(-a * s)
        y = mp.pi / (1 + E)
        y1 = mp.pi * a * E / (1 + E) ** 2
        t = mpc(s, y)
        sh = mp.sinh(t)
        e = x * sh - v * t - mpc(0, th)
        if e.real < -82:
            return None
        e = mp.exp(e) * mpc(1, y1)
        return (e, e * sh)

    h = min(1 / mp.sqrt(r), 1 / a) / 3
    old = None

    def tot(h, o):
        S = [mpc(0), mpc(0)]
        for sg in (1, -1):
            k = 0 if sg == 1 else -1
            while True:
                z = f((k + o) * h)
                if z is None:
                    break
                S[0] += z[0]
                S[1] += z[1]
                k += sg
        return S

    S = [h * z for z in tot(h, mpf(0))]
    for _ in range(7):
        N = [(p + h * z) / 2 for p, z in zip(S, tot(h, mpf(1) / 2))]
        h /= 2
        if all((abs(p - z) <= mpf(10) ** (-27) * abs(z) for p, z in zip(S, N))):
            break
        S = N
    else:
        raise ArithmeticError((v, x))
    m = mp.sqrt(mp.pi * r / 2) / mpc(0, mp.pi) * mp.expj(mp.pi / 4)
    return (N[0] * m, x * N[1] * m)


# ---- fits


def ch(n):
    return [(1 + mp.cos(mp.pi * (2 * i + 1) / (2 * n))) / 2 for i in range(n)]


def cheb01(n):
    T = [[1], [-1, 2]]
    for j in range(2, n):
        p = [0] * (j + 1)
        for i, c in enumerate(T[-1]):
            p[i] -= 2 * c
            p[i + 1] += 4 * c
        for i, c in enumerate(T[-2]):
            p[i] -= c
        T.append(p)
    return T


def fit2(V, I, J, tol, P):
    """values V[i][j] at ch(I) x ch(J) -> integer matrix in units 2^-P, Chebyshev terms below 2^tol dropped (triangular)"""
    M = lambda n: mp.matrix([[(2 if i else 1) * mp.cos(mp.pi * i * (2 * m + 1) / (2 * n)) / n for m in range(n)] for i in range(n)])
    C = M(I) * mp.matrix(V) * M(J).T
    e = mpf(2) ** tol
    T = []
    for i in range(I):
        T.append(max([j + 1 for j in range(J) if abs(C[i, j]) > e], default=0))
    for i in range(I - 2, -1, -1):
        T[i] = max(T[i], T[i + 1])
    while T and T[-1] == 0:
        T.pop()
    full = T[-1] > 0 and len(T) == I or T[0] == J
    TI, TJ = (cheb01(max(I, 2)), cheb01(max(J, 2)))
    H = [[mpf(0)] * T[0] for _ in T]
    for i, n in enumerate(T):
        for j in range(n):
            for a, u in enumerate(TI[i]):
                for b, v in enumerate(TJ[j]):
                    H[a][b] += C[i, j] * u * v
    return ([[int(mp.nint(v * mpf(2) ** P)) for v in r] for r in H], T, full)


def ev2(M, a, b):
    return mp.fsum((mp.polyval(r[::-1], b) * a**i for i, r in enumerate(M)))


# ---- the region near x = n: Z = zeta(sigma), zeta'^2 zeta = sigma (1-zeta)^3 (1+zeta)^2, zeta ~ sigma; t = (2 n^2)^(1/3) sigma


def w_of(Z):
    X = mp.sqrt((1 + Z) / (1 - Z))
    return mp.sqrt(X * X - 1) - mp.acos(1 / X) if Z > 0 else mp.acosh(1 / X) - mp.sqrt(1 - X * X)


def sig(Z):
    if abs(Z) < mpf(10) ** (-14):
        return Z
    return mp.sign(Z) * (mpf(3) / 2 * w_of(Z)) ** (mpf(2) / 3) / mp.cbrt(2)


def zeta(s):
    if abs(s) < mpf(10) ** (-14):
        return s
    return mp.findroot(lambda Z: sig(Z) - s, (mpf('.9') * mp.tanh(s), mp.tanh(s) * mpf('.97')), tol=mpf(10) ** (-90))


def mono(C, c, h):
    T = [[mpf(1)], [-c / h, 1 / h]]
    for j in range(2, len(C)):
        p = [mpf(0)] * (j + 1)
        for i, v in enumerate(T[-1]):
            p[i] -= 2 * c / h * v
            p[i + 1] += 2 / h * v
        for i, v in enumerate(T[-2]):
            p[i] -= v
        T.append(p)
    R = [mpf(0)] * len(C)
    for v, p in zip(C, T):
        for i, q in enumerate(p):
            R[i] += v * q
    return R


def pol(p, x):
    return mp.polyval(p[::-1], x)


def der(p):
    return [i * v for i, v in enumerate(p)][1:]


def S_L(z, x):
    z1, z2, z3 = (der(z), der(der(z)), der(der(der(z))))
    Z, A, B, D = (pol(z, x), pol(z1, x), pol(z2, x), pol(z3, x))
    o = 1 - Z * Z
    S = A / o
    L = B / A + 2 * Z * A / o
    L1 = D / A - (B / A) ** 2 + 2 * (A * A + Z * B) / o + (2 * Z * A / o) ** 2
    return (Z, S, L * L / 4 - L1 / 2, A)


def SLof(s):
    """S and L from the exact equation S^2 Z/(1-Z) = sigma"""
    s = s if abs(s) > mpf(10) ** (-8) else mpf(10) ** (-8)
    Z = zeta(s)
    S = mp.sqrt(s * (1 - Z) / Z)
    Z1 = S * (1 - Z * Z)
    return (Z, S, 1 / s / 2 - Z1 / (2 * Z * (1 - Z)))


# ---- T: A, B on cells of sigma; nu = n^-2 <= 1/256


def ab_s(z):
    mp.mp.dps = 50
    s, nu = z
    n = 1 / mp.sqrt(nu)
    th = mp.cbrt(2 / nu)
    t = th * s
    Z, S, L = SLof(s)
    x = n * mp.sqrt((1 + Z) / (1 - Z))
    q = mp.sqrt(mp.pi)
    aJ, aJ1, aY, aY1 = (q * mp.airyai(-t), -q * mp.airyai(-t, 1), -q * mp.airybi(-t), q * mp.airybi(-t, 1))
    if t > 2:
        r = mp.sqrt((x - n) * (x + n))
        H = hosc(n, x, 50)[0] * mp.expj(r - n * mp.atan2(r, n) - mp.pi / 4) * mp.sqrt(2 / (mp.pi * r))
        J, Y = (H.real, H.imag)
        k = 1
    else:
        e0 = n * mp.acosh(n / x) - mp.sqrt(n * n - x * x) if x < n else mpf(0)
        h = G.hankel(n, x, e0)[0]
        Y = h.imag * mp.exp(e0)
        J = G.bessel_j(n, x) * mp.exp(-e0) if t < -1 else h.real * mp.exp(e0)
    c = mp.sqrt(mp.pi / 2 * th / S)
    J *= c
    Y *= c
    W = aJ * aY1 - aJ1 * aY
    return (mp.nstr((J * aY1 - Y * aJ1) / W, 45), mp.nstr((Y * aJ - J * aY) / W * th**2, 45))


# ---- the oscillating region


def osc_s(z):
    mp.mp.dps = 50
    u, g = z
    r = 1 / u
    v = mp.sqrt(g * r**3)
    x = mp.sqrt(v * v + r * r)
    H = hosc(v, x, 50)[0]
    return (mp.nstr(H.real, 45), mp.nstr(H.imag, 45))


def osc_pol(CU, CG, I, J, tol, XX=10000):
    with mp.mp.workdps(50):
        Z = [(a * CU / XX, b * CG / XX) for a in ch(I) for b in ch(J)]
    V = cached('o5_%d_%d_%d_%d' % (CU, CG, I, J), lambda: pmap(osc_s, Z, 8))
    R = []
    for f in (0, 1):
        M, T, full = fit2([[mpf(V[i * J + j][f]) for j in range(J)] for i in range(I)], I, J, tol, P)
        M[0][0] = 2**P * (1 - f)
        R.append(M)
    return R


def zM(P, Q, s, cu, cg, X=10000):
    I = max(len(P), len(Q)) + 1
    J = max(len(P[0]), len(Q[0])) + 1
    R = [[0] * J for _ in range(I)]
    for i, r in enumerate(P):
        for j, c in enumerate(r):
            e = i + 3 * j
            R[i + 1][j] += (4 * cu * e * e + 4 * cu * e + cu) * c
            R[i][j + 1] += (4 * cg * e * e + 12 * cg * e + 5 * cg) * c
    for i, r in enumerate(Q):
        for j, c in enumerate(r):
            R[i][j] += 4 * X * s * (i + 3 * j) * c
    return R


# ---- Mathri.Special.BesselN.Tay in integers


def add(p, q):
    if len(p) < len(q):
        p, q = (q, p)
    return [c + (q[i] if i < len(q) else 0) for i, c in enumerate(p)]


def l1(p):
    return sum((abs(c) for c in p))


class T:
    P = 100
    N = 26

    def __init__(s, p, e=0):
        s.p = list(p)
        s.e = e

    def __add__(s, t):
        return T(add(s.p, t.p), s.e + t.e)

    def sm(s, c):
        return T([c * v for v in s.p], abs(c) * s.e)

    def __sub__(s, t):
        return s + t.sm(-1)

    def __mul__(s, t):
        r = [0] * (len(s.p) + len(t.p)) if s.p else []
        for i, a in enumerate(s.p):
            for j, b in enumerate(t.p):
                r[i + j] += a * b
        r = r[:-1] if r else r
        return T([c >> T.P for c in r[: T.N]], l1(r[T.N :]) // 2**T.P + T.N + 1 + (l1(s.p) * t.e + l1(t.p) * s.e + s.e * t.e) // 2**T.P + 1)

    def ev(s, p):
        r = T([])
        for c in reversed(p):
            r = T([c]) + s * r
        return r

    def bd(s):
        return l1(s.p) + s.e


def con(a, b=1):
    return T([a * 2**T.P // b], 1)


def deriv(p):
    return [i * c for i, c in enumerate(p)][1:]


# ---- the least constant that Mathri.Special.BesselN.BoxAbs.absT passes


def mulL(p, q, c, l):
    o = []
    for h in l:
        o.append(c + p * h)
        c = q * h
    return o + [c]


def bern(lo, hi, D, p):
    h, s = ([], [1])
    for c in reversed(p):
        h = [c * x + y for x, y in zip(s, mulL(lo, hi, 0, h))]
        s = mulL(D, D, 0, s)
    return (h, s)


def need(M, m, D, E, l2, h2, kb=lambda b: [1]):
    """least K with |f| <= K (constant), per cell of a"""
    M = [r + [0] * (m - len(r)) for r in M]
    R = [bern(l2, h2, D, r)[0] for r in M]
    k = bern(l2, h2, D, [1] + [0] * (m - 1))[0]
    C = list(zip(*R))
    o = []
    l = 0
    for h in E:
        U = bern(l, h, D, [1] + [0] * (len(M) - 1))[0]
        w = 0
        for c, kk in zip(C, k):
            x = bern(l, h, D, list(c))[0]
            w = max(w, max((-(-abs(v) // (kk * u)) for v, u in zip(x, U))))
        o.append(w)
        l = h
    return o


# ---- the data of the region near x = n
S0, SW = (mpf('-.645'), mpf('1.31'))


def zfit(n, a=mpf('-.69'), b=mpf('.70')):
    N = n + 6
    c, h = ((a + b) / 2, (b - a) / 2)
    xs = [c + h * mp.cos(mp.pi * (2 * i + 1) / (2 * N)) for i in range(N)]
    ks = [zeta(x) / x for x in xs]
    C = [(2 if j else 1) * mp.fsum((ks[i] * mp.cos(mp.pi * j * (2 * i + 1) / (2 * N)) for i in range(N))) / N for j in range(n)]
    return mono(C, c, h)


ei = lambda c: int(mp.nint(c * mpf(2) ** P))


def data(I=30, J=9, tol=-72, n=50, m=28):

    def f():
        k = zfit(n)
        K = [ei(c) for c in k]
        z = [mpf(0)] + [mpf(c) / 2**P for c in K]
        xs = [S0 + SW * a for a in ch(m)]
        ps = [S_L(z, x)[2] for x in xs]
        C = [(2 if j else 1) * mp.fsum((ps[i] * mp.cos(mp.pi * j * (2 * i + 1) / (2 * m)) for i in range(m))) / m for j in range(m)]
        psa = [ei(c) for c in mono(C, mpf(1) / 2, mpf(1) / 2)]
        V = cached('t6_%d_%d' % (I, J), lambda: pmap(ab_s, [(S0 + SW * a, b / 256) for a in ch(I) for b in ch(J)], 4))
        A, B = [fit2([[mpf(V[i * J + j][f]) for j in range(J)] for i in range(I)], I, J, tol, P) for f in (0, 1)]
        return (K, psa, A, B)

    return cached('tdat_%d_%d_%d_%d_%d.pkl' % (I, J, -tol, n, m), f)


def pad(M):
    J = max((len(r) for r in M))
    return [r + [0] * (J - len(r)) for r in M]


def madd(*T):
    I = max((len(M) for c, M in T))
    J = max((len(M[0]) for c, M in T))
    R = [[0] * J for _ in range(I)]
    for c, M in T:
        for i, r in enumerate(M):
            for j, v in enumerate(r):
                R[i][j] += c * v
    return R


def dA(M):
    return [[i * c for c in r] for i, r in enumerate(M)][1:] or [[0]]


def mulA(p, M):
    R = [[0] * len(M[0]) for _ in range(len(M) + len(p) - 1)]
    for i, c in enumerate(p):
        for k, r in enumerate(M):
            for j, v in enumerate(r):
                R[i + k][j] += c * v
    return R


def resid(A, B, psa):
    """131^2 2^(2P) r1 and 512 131^2 2^(2P) r2"""
    q = 2**P
    A1, B1 = (dA(A), dA(B))
    r1 = madd((10000 * q, dA(A1)), (-17161 * q, B), (-131 * q, mulA([-129, 262], B1)), (-17161, mulA(psa, A)))
    r2 = madd((2 * 13100 * 512 * q, A1), (1, [[0] + r for r in madd((10000 * q, dA(B1)), (-17161, mulA(psa, B)))]))
    return (r1, r2)


def zcell(k, h, s0, s1, N):
    """numbers a b w d1 d2 e d of zCell"""
    T.P = P
    T.N = N
    s = T([s0, s1])
    z = [0] + k
    z1 = deriv(z)
    z2 = deriv(z1)
    z3 = deriv(z2)
    Z, Z1, Z2, Z3, K = [s.ev(p) for p in (z, z1, z2, z3, k)]
    H = (con(1, 262) * (s.sm(200) + con(129))).ev(h)
    u = con(1) - Z
    q = Z * Z
    o = con(1) - q
    A = Z1 * Z1
    oo = o * o
    W = u * oo
    ZA = Z * A
    N1 = Z2 * o + ZA.sm(2)
    D = Z3 * Z1 - Z2 * Z2
    M = (A + Z * Z2) * o + (q * A).sm(2)
    V = A * oo
    lo = lambda t: t.p[0] - l1(t.p[1:]) - t.e
    b, a, w = (Z.bd(), lo(Z1), lo(W))
    d1 = (A * K - W).bd()
    d2 = ((V * H).sm(4) - (N1 * N1 - (D * oo + (M * A).sm(2)).sm(2))).bd()
    e = int(math.floor(mp.log(mpf(w) / d1, 2)))
    d = int(math.floor(mp.log(mpf(4 * (a * (4**P - b * b)) ** 2) / (d2 * 2 ** (5 * P)), 2)))
    return (a, b, w, d1, d2, e, d)


# ---- Mathri.Special.BesselN.TransTa: evalT and edgeK


def cut(p, N):
    return [c >> T.P for c in p[:N]]


def shr(t):
    return T(cut(t.p, T.N), l1(t.p[T.N :]) // 2**T.P + T.N + 1 + t.e // 2**T.P + 1)


def pows(V, n):
    W = con(1)
    o = []
    for _ in range(n):
        o.append(W)
        W = W * V
    return o


def lin(L, r):
    X = T([])
    for V, c in reversed(list(zip(L, r))):
        X = V.sm(c) + X
    return X


def tev2(U, L, M):
    X = T([])
    for r in reversed(M):
        X = shr(lin(L, r)) + U * X
    return X


def quo(S, D):
    """guess of S/D: power series, and the numbers of divOK"""
    n = T.N
    a = (S.p + [0] * n)[:n]
    b = (D.p + [0] * n)[:n]
    G = []
    for i in range(n):
        G.append((a[i] * 2**T.P - sum((b[i - j] * G[j] for j in range(i)))) // b[0])
    d = (S - D * T(G)).bd()
    m = D.p[0] - l1(D.p[1:]) - D.e
    assert m > 0
    e = -(-d * 2**T.P // m)
    return (G, e, d, m)


def OE(M):
    return [[(i + 3 * j) * c for j, c in enumerate(r)] for i, r in enumerate(M)]


def cell(K, psa, A, B, OP, cu, cg, X, R, D, er, s0, s1, consts, N=26):
    T.P = P
    T.N = N
    s = T([s0, s1])
    z = [0] + K
    Z = s.ev(z)
    Z1 = s.ev(deriv(z))
    Z2 = s.ev(deriv(deriv(z)))
    o = con(1) - Z * Z
    qS = quo(Z1, o)
    qL = quo(Z2, Z1)
    S = T(qS[0], qS[1])
    L = T(qL[0], qL[1]) + (Z * S).sm(2)
    one = T([2**P], er)
    Sk = S * one
    u = Sk * s * con(D**6, R**6)
    g = Sk * Sk * Sk * con(D**6, 2 * R**6)
    a = con(X, cu) * u
    W = pows(con(X, cg) * g, max((len(r) for M in OP for r in M)))
    p, q, p1, q1 = [tev2(a, W, M) for M in OP]
    a = con(1, 262) * (s.sm(200) + con(129))
    W2 = pows(s * s * s * con(512 * D**12, R**12), max(len(A[0]), len(B[0])))
    dM = lambda M: [[i * c for c in r] for i, r in enumerate(M)][1:]
    A0, B0 = (tev2(a, W2, A), tev2(a, W2, B))
    A1, B1 = (con(100, 131) * tev2(a, W2, dM(A)), con(100, 131) * tev2(a, W2, dM(B)))
    out = []
    for c, sn, Q, Q1 in consts:
        X0 = (p * c - q * sn) * one
        s2 = s * s
        F = A0 * Q + B0 * Q1 * s2 * con(D**8, R**8)
        F1 = (A1 - s * B0) * Q * s * con(D**4, R**4) + (A0 + B1 * (s2 * s) * con(D**12, R**12)) * Q1
        ph = con(1, 2) * p + p1
        qh = con(1, 2) * q + q1
        M = (u + g) * (ph * c - qh * sn)
        Wn = p * sn + q * c
        out.append(((X0 - con(R, D) * F).bd(), (one * (M.sm(-1) - Wn) - L * s * con(D**6, 2 * R**6) * X0 - con(D, R) * F1).bd()))
    return (qS, qL, out)


def constsT(R, D, ec, er):
    T.P = P
    T.N = 2
    r = mpf(R) / D
    ph = mpf(2) / 3 * r**6 - mp.pi / 4
    c, s = [int(mp.nint(v * 2**P)) for v in (mp.cos(ph), mp.sin(ph))]
    o = []
    for f in (0, 1):
        a = airy(f)
        x = con(R**4, 8 * D**4)
        Q = x.ev(a)
        Q1 = con(1, 8) * x.ev(deriv(a))
        Q = Q
        o.append(((T([c], ec), T([s], ec)), (T([s], ec), T([-c], ec)))[f] + (Q, Q1))
    return o


# ---- Q(t) = sqrt(pi) Ai(-t), -sqrt(pi) Bi(-t) in t/8


def airy(o, N=129):
    q = mp.sqrt(mp.pi)
    a = (q * mp.airyai(0), -q * mp.airybi(0))[o]
    b = (-q * mp.airyai(0, 1), q * mp.airybi(0, 1))[o]
    c = [a, b * 8, mpf(0)]
    for k in range(N - 3):
        c.append(-512 * c[k] / ((k + 2) * (k + 3)))
    return [int(mp.nint(v * mpf(2) ** P)) for v in c]


def aval(p, t):
    return mp.polyval(p[::-1], mpf(t) / 8) / mpf(2) ** P


def adval(p, t):
    return mp.polyval(deriv(p)[::-1], mpf(t) / 8) / 8 / mpf(2) ** P
