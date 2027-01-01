#!/usr/bin/env python3
"""
J_v and Y_v of real order to 40 digits, and the polynomials whose residuals are certified in Mathri/Special/BesselJV/, fitted to their own
differential equations and to such values:
  O   P + iQ of the oscillating form on u <= 343/2000, g <= 1/5
  T   J and Y about x = v, on cells of S and of q
  EJ  J below that, one polynomial on g <= (27/34)^3
  EY  Y there, 7 cells of g, from the right to the left, each tied to its right neighbour
`load` returns a fit from build/bessel_jv/, or makes it. The last digits depend on the machine's least squares: the modules of
gen_bessel_jv_form.py are to be written again after new fits.

Usage: gen_bessel_jv_fit.py [O|T|EJ|EY]...   About 10 minutes in all. Needs numpy and mpmath.
"""
import os
import pickle
import sys
from fractions import Fraction as F
from math import comb, log2
from multiprocessing import Pool

import mpmath as mp
import numpy as np
from mpmath import mpf
from numpy.polynomial import chebyshev as Ch

CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../build/bessel_jv/")

# ---- J_v and Y_v


def hor(c, h):
    r = mpf(0)
    for t in reversed(c):
        r = r * h + t
    return r


def debye(K):
    "u_k(p) as lists of coefficients (DLMF 10.41.9)"
    U = [[F(1)]]
    for _ in range(K):
        u = U[-1]
        r = [F(0)] * (len(u) + 3)
        for i, c in enumerate(u):
            r[i + 1] += c * i / 2 + c / 8 / (i + 1)
            r[i + 3] -= c * i / 2 + 5 * c / 8 / (i + 3)
        U.append(r)
    return U


DEB = debye(44)


def deb_sum(p, v, sg):
    s, last = mpf(1), mpf(9)
    for k, u in enumerate(DEB[1:], 1):
        t = mp.mpc(0) if isinstance(p, mp.mpc) else mpf(0)
        for c in reversed(u):
            t = t * p + mpf(c.numerator) / c.denominator
        t = t * sg**k / v**k
        if k > 10 and t and abs(t) > last:
            break
        s, last = s + t, abs(t)
        if last < mpf(10)**(-mp.mp.dps):
            break
    return s


def osc(v, x):
    "J + iY for x > v by Debye's expansion"
    r = mp.sqrt(x * x - v * v)
    if v == 0:
        v = mpf(10)**-40
    return mp.sqrt(2 / (mp.pi * r)) * mp.expj(r - v * mp.acos(v / x) - mp.pi / 4) * deb_sum(mp.mpc(0, v / r), v, -1)


def deb(v, x):
    "the same for x < v"
    s = mp.sqrt(v * v - x * x)
    eta = v * mp.acosh(v / x) - s
    return mp.mpc(mp.exp(-eta) / mp.sqrt(2 * mp.pi * s) * deb_sum(v / s, v, 1), -mp.exp(eta) * mp.sqrt(2 / (mp.pi * s)) * deb_sum(v / s, v, -1))


class Trans:
    "v^(1/3) (J + iY)(v + a v^(1/3)), q = v^(-2/3), from a = 30 down by Taylor steps of (1+aq)^2 F'' + q(1+aq) F' + (2a + a^2 q) F = 0"
    def __init__(self, q, bot, top=30, N=70):
        self.q, self.N = mpf(q), N
        v = self.q**(-mpf(3) / 2)
        c = mp.cbrt(v)
        x = v + top * c
        f = osc(v, x)
        y, self.seg = (c * f, c * c * (v / x * f - osc(v + 1, x))), {}
        for a in range(top, bot, -1):
            co = self.tay(mpf(a), *y)
            self.seg[a] = co
            y = hor(co, mpf(-1)), hor([k * z for k, z in enumerate(co)][1:], mpf(-1))

    def tay(self, a, f, d):
        q = self.q
        A = [(1 + a * q)**2, 2 * q * (1 + a * q), q * q]
        B = [q * (1 + a * q), q * q]
        C = [2 * a + a * a * q, 2 + 2 * a * q, q]
        c = [f, d]
        for n in range(self.N):
            t = B[0] * (n + 1) * c[n + 1] + A[1] * (n + 1) * n * c[n + 1] + (A[2] * n * (n - 1) + B[1] * n + C[0]) * c[n]
            if n >= 1:
                t += C[1] * c[n - 1]
            if n >= 2:
                t += C[2] * c[n - 2]
            c.append(-t / (A[0] * (n + 2) * (n + 1)))
        return c

    def at(self, a):
        k = min(max(int(mp.ceil(a)), min(self.seg)), max(self.seg))
        return hor(self.seg[k], mpf(a) - k)


def small(v, x):
    "J + iY of a small order v by Taylor steps of Bessel's equation from 90 down to x"
    X = mpf(90)
    f = osc(v, X)
    d = v / X * f - osc(v + 1, X)
    while True:
        c = [f, d]
        for n in range(90):
            k = (X * X - v * v + n * n) * c[n] + X * (2 * n + 1) * (n + 1) * c[n + 1]
            if n >= 1:
                k += 2 * X * c[n - 1]
            if n >= 2:
                k += c[n - 2]
            c.append(-k / (X * X * (n + 2) * (n + 1)))
        h = min(mpf(1), X / 8, X - x)
        f, d = hor(c, -h), hor([k * e for k, e in enumerate(c)][1:], -h)
        X -= h
        if X <= x:
            return f


def ser(v, x):
    "J_v by its series, any v"
    S, k, t, h = mpf(0), 0, mpf(1), -x * x / 4
    while k < 12 or abs(t) > mpf(10)**-mp.mp.dps:
        S += t * mp.rgamma(v + k + 1)
        k += 1
        t = t * h / k
    return S * (x / 2)**v


def pair(v, x):
    "J_v(x), Y_v(x), v >= 0"
    v, x = mpf(v), mpf(x)
    if v < 30 and x <= 60:
        with mp.workdps(90 + int(x)):
            if abs(v - mp.nint(v)) < mpf(10)**-25:
                v += mpf(10)**-28
            j = ser(v, x)
            return j, (mp.cospi(v) * j - ser(-v, x)) / mp.sinpi(v)
    with mp.workdps(45 + max(0, int(mp.log10(x)))):
        if v < 30:
            z = osc(v, x) if x >= 90 else small(v, x)
        else:
            c = mp.cbrt(v)
            a = (x - v) / c
            if a >= 30:
                z = osc(v, x)
            elif x < v and v * mp.acosh(v / x) - mp.sqrt(v * v - x * x) >= 25:
                z = deb(v, x)
            else:
                z = Trans(v**(-mpf(2) / 3), int(mp.floor(a))).at(a) / c
        return z.real, z.imag


# ---- polynomials in (a, b) as dictionaries; bounds by Bernstein coefficients


def nodes(n):
    return (1 - np.cos(np.pi * (np.arange(n) + .5) / n)) / 2


def basis(n, x):
    "T_k(2x - 1) and the first two derivatives: [d][k]"
    c = np.eye(n + 1)
    return [np.array([Ch.chebval(2 * x - 1, Ch.chebder(c[i], d) if d else c[i]) * 2**d for i in range(n + 1)]) for d in range(3)]


def mono(IJ, c, D):
    "sum of c T_i(2a - 1) T_j(2b - 1) in powers, rounded to 2^-D"
    T = [[1], [-1, 2]]
    for k in range(2, max(max(z) for z in IJ) + 1):
        T.append([(4 * T[k - 1][i - 1] if i else 0) - (2 * T[k - 1][i] if i < k else 0) - (T[k - 2][i] if i < k - 1 else 0) for i in range(k + 1)])
    R = {}
    for (i, j), x in zip(IJ, c):
        x = F(float(x))
        for p, u in enumerate(T[i]):
            for q, v in enumerate(T[j]):
                R[p, q] = R.get((p, q), 0) + x * u * v
    return {z: F(round(v * 2**D), 2**D) for z, v in R.items() if round(v * 2**D)}


def add(*P):
    R = {}
    for c, p in P:
        for z, v in p.items():
            R[z] = R.get(z, 0) + c * v
    return {z: v for z, v in R.items() if v}


def mul(p, k, c=1):
    "c a^k[0] b^k[1] p"
    return {(i + k[0], j + k[1]): c * v for (i, j), v in p.items()}


def ea(p):
    "a d/da"
    return {(i, j): v * i for (i, j), v in p.items() if i}


def db(p):
    return {(i, j - 1): v * j for (i, j), v in p.items() if j}


def da(p):
    return {(i - 1, j): v * i for (i, j), v in p.items() if i}


def bern(Z, A, B):
    "the largest |Bernstein coefficient| on each cell"
    da_, db_ = max(i for i, _ in Z), max(j for _, j in Z)
    M = [[Z.get((i, j), F(0)) for j in range(db_ + 1)] for i in range(da_ + 1)]

    def part(v, lo, w):
        v, n = list(v), len(v)
        for i in range(n):
            for k in range(n - 2, i - 1, -1):
                v[k] += lo * v[k + 1]
        v = [c * w**k for k, c in enumerate(v)]
        return [sum(F(comb(i, k), comb(n - 1, k)) * v[k] for k in range(i + 1)) for i in range(n)]
    res = []
    for lo, hi in zip(A, A[1:]):
        R = list(zip(*[part(c, lo, hi - lo) for c in zip(*M)]))
        for l2, h2 in zip(B, B[1:]):
            res.append(max(abs(x) for r in R for x in part(r, l2, h2 - l2)))
    return res


def ls(M, b):
    n = np.linalg.norm(M, axis=0)
    return np.linalg.lstsq(M / n, b, rcond=1e-17)[0] / n


C15 = [F(z, 15) for z in (0, 2, 7, 13, 15)]


def stair(I, J, p=1.3):
    return [(i, j) for i in range(I + 1) for j in range(J + 1) if (i / (I + 1e-9))**p + (j / (J + 1e-9))**p <= 1.0001]


# ---- O: W = P + iQ, u = u0 a, g = g0 b, with E = a d/da + 3 b d/db: (u + g) E^2 W + (u + 3g) E W + (u + 5g)/4 W - 2i E W = 0, W(0, 0) = 1


def fit_o(_):
    u0, g0, I, J = .1715, .2, 12, 20
    a, b = [z.ravel() for z in np.meshgrid(nodes(44), nodes(52), indexing="ij")]
    u, g, A, B = u0 * a, g0 * b, basis(I, a), basis(J, b)
    IJ = [(i, j) for i in range(I + 1) for j in range(J + 1) if i / (I + 1e-9) + j / (J + 1e-9) <= 1.35]
    n, K = len(IJ), len(a)
    M, rhs = np.zeros((2 * K + 2, 2 * n)), np.zeros(2 * K + 2)
    for k, (i, j) in enumerate(IJ):
        f, fa, fb = A[0][i] * B[0][j], a * A[1][i] * B[0][j], b * A[0][i] * B[1][j]
        faa, fbb, fab = a * a * A[2][i] * B[0][j] + fa, b * b * A[0][i] * B[2][j] + fb, a * b * A[1][i] * B[1][j]
        e = fa + 3 * fb
        r = ((u + g) * (faa + 6 * fab + 9 * fbb) + (u + 3 * g) * e + (u + 5 * g) / 4 * f) / (u + g)
        e = 2 * e / (u + g)
        M[:K, k], M[:K, n + k], M[K:2 * K, n + k], M[K:2 * K, k] = r, e, r, -e
        M[-2, k] = M[-1, n + k] = (-1.)**(i + j) * 1e3
    rhs[-2] = 1e3
    c = np.linalg.lstsq(M, rhs, rcond=None)[0]
    P, Q = [{k: int(v * 2**54) for k, v in mono(IJ, x, 54).items()} for x in (c[:n], c[n:])]
    P[0, 0], Q[0, 0] = 2**54, 0
    return P, Q


# ---- T: Phi(S, q) = (J or Y)/sqrt(q), v = q^(-3/2), x^2 = v^2 + S/q^2, S = 81/200 (L + W a), q = (A + B b)/132: with z = 1 + S q,
#      4 z^2 Phi_SS + 4 q z Phi_S + S Phi = 0

QP = [(0, 22), (22, 9), (31, 9)]
DEG = [(8, 9), (8, 11), (9, 10), (9, 12), (10, 12), (10, 14), (11, 13), (11, 15), (12, 14), (13, 15)]
NQ, NX = 22, 26


def cells(h):
    return [(i - 4, 1) for i in range(4)] + [(2 * c - 4, 2) for c in range(2, 6)] if h else [(2 * c - 4, 2) for c in range(6)]


def t_ref(t):
    (L, W), (A, B), x, y = t
    mp.mp.dps = 40
    S, q = mpf(81) / 200 * (L + W * mpf(float(x))), (A + B * mpf(float(y))) / 132
    v = q**mpf(-1.5)
    j, z = pair(v, mp.sqrt(v * v + S / q**2))
    return float(j / mp.sqrt(q)), float(z / mp.sqrt(q))


def t_res(M, L, W, A, B):
    s0, w, q0, qw = F(81 * L, 200), F(81 * W, 200), F(A, 132), F(B, 132)
    z = lambda p: add((1 + q0 * s0, p), (1, mul(p, (1, 0), q0 * w)), (1, mul(p, (0, 1), qw * s0)), (1, mul(p, (1, 1), qw * w)))  # noqa: E731
    p1 = mul(da(M), (0, 0), 1 / w)
    p2 = mul(da(p1), (0, 0), 1 / w)
    return add((4, z(z(p2))), (4 * q0, z(p1)), (4, mul(z(p1), (0, 1), qw)), (s0, M), (1, mul(M, (1, 0), w)))


def fit_t(t):
    h, (L, W), (A, B), R = t
    x, y, w = nodes(NX), nodes(NQ), 81 * W / 200
    R = R / np.sqrt(10 / 9 / np.pi)
    f = R[:, :, h]
    tol = (np.hypot(R[:, :, 0], R[:, :, 1]) if L >= 0 else np.abs(f)).min()
    y, x = [z.ravel() for z in np.meshgrid(y, x, indexing="ij")]
    S, q = 81 * L / 200 + w * x, (A + B * y) / 132
    z = 1 + S * q
    for I, J in DEG:
        X, Y, M, V = basis(I, x), basis(J, y)[0], [], []
        IJ = stair(I, J)
        for i, j in IJ:
            M.append((4 * z * z * X[2][i] / w / w + 4 * q * z * X[1][i] / w + S * X[0][i]) * Y[j] / tol)
            V.append(X[0][i] * Y[j] / tol * 10)
        c = ls(np.vstack([np.array(M).T, np.array(V).T]), np.concatenate([0 * x, f.ravel() / tol * 10]))
        P = mono(IJ, c, 54)
        e = float(max(bern(t_res(P, L, W, A, B), C15, C15)))
        if e < 2**-32.5:
            break
    return {k: int(v * 2**54) for k, v in P.items()}, e


def do_t(p):
    ref = {}
    for h in (0, 1):
        for c in cells(h):
            for l in QP:  # noqa: E741
                if (c, l) not in ref:
                    ref[c, l] = np.array(p.map(t_ref, [(c, l, x, y) for y in nodes(NQ) for x in nodes(NX)], chunksize=20)).reshape(NQ, NX, 2)
                    print("T: values", c, l, flush=True)
    jobs = [(h, k, m) for h in (0, 1) for m in range(3) for k in range(len(cells(h)))]
    out = {}
    for z, (P, e) in zip(jobs, p.imap(fit_t, [(h, cells(h)[k], QP[m], ref[cells(h)[k], QP[m]]) for h, k, m in jobs])):
        out[z] = P
        print("T: %s cell %d, part %d of q: %d x %d, residual 2^%.1f" % ("JY"[z[0]], z[1], z[2], max(i for i, _ in P) + 1, max(j for _, j in P) + 1, log2(e)), flush=True)
    return out


# ---- E: r = sqrt(v^2 - x^2), u = 1/r = w g, g = v^2 u^3, W = sqrt(2 pi r) e^eta J (s = -1) or -sqrt(pi r/2) e^-eta Y (s = 1), w = wm a,
#      E = 3 g d/dg - 2 w d/dw: g (E^2 + 3E + 5/4) W - w g (E^2 + E + 1/4) W - 2 s E W = 0

G1 = F(27, 34)**3
EDGES = [F(z, 72) for z in (0, 4, 8, 11, 13, 16, 22)] + [G1]
EDEG = [(18, 12), (21, 14), (26, 14), (30, 14), (28, 14), (22, 13), (20, 14)]


def e_ref(t):
    mp.mp.dps = 40
    u, g = map(mpf, t)
    r = 1 / u
    v = mp.sqrt(g * r**3)
    x = mp.sqrt((v - r) * (v + r))
    e = v * mp.log((v + r) / x) - r
    j, y = pair(v, x)
    return float(j * mp.sqrt(2 * mp.pi * r) * mp.exp(e)), float(-y * mp.sqrt(mp.pi * r / 2) * mp.exp(-e))


def e_pts(p, g0, g1, wmax):
    "values at u, g with v >= 6"
    pt = [(w * wmax(g) * g * .9999, g) for g in float(g0) + float(g1 - g0) * (nodes(24) * .98 + .01) for w in nodes(24)]
    return np.array([z[0] for z in pt]), np.array([z[1] for z in pt]), np.array(p.map(e_ref, pt, chunksize=8))


def fit_e(s, g0, g1, I, J, D, wv, nb=None, tie=None):
    "a cell; W = 1 + g P where g0 = 0; nb: the right neighbour (W, E W, wm), tied to with the weights `tie`"
    wm = min(F(1), F(int(np.ceil(4000 * float(1 / (36 * g0 * g0))**(1 / 3))), 4000)) if g0 else F(1)
    first, d, IJ = g0 == 0, float(g1 - g0), stair(I, J)
    S, T = [z.ravel() for z in np.meshgrid(nodes(I + 12), nodes(J + 12), indexing="ij")]
    ia, ib = np.array([i for i, _ in IJ]), np.array([j for _, j in IJ])

    def forms(S, T):
        "W, E W, E^2 W, E W/g for the coefficients"
        G = float(g0) + d * T
        p, q = [x[ia] for x in basis(I, S)], [x[ib] for x in basis(J, T)]
        w0, a1, b1 = p[0] * q[0], S * p[1] * q[0], G / d * p[0] * q[1]
        a2, b2, ab = S * S * p[2] * q[0] + a1, (G / d)**2 * p[0] * q[2] + b1, S * p[1] * G / d * q[1]
        e1, e2 = 3 * b1 - 2 * a1, 9 * b2 - 12 * ab + 4 * a2
        if first:
            return G * w0, G * (e1 + 3 * w0), G * (e2 + 6 * e1 + 9 * w0), e1 + 3 * w0
        return w0, e1, e2, e1 / G
    w0, e1, e2, eg = forms(S, T)
    ww, c0 = float(wm) * S, 1 if first else 0
    M = [(e2 + 3 * e1 + 1.25 * w0) - ww * (e2 + e1 + .25 * w0) - 2 * s * eg]
    b = [-(1.25 - ww * .25) if first else 0 * S]
    pu, pg, f = D
    M.append(forms(pu / pg / float(wm), (pg - float(g0)) / d)[0] * wv)
    b.append((f - c0) * wv)
    if nb:
        W2, E2, wm2 = nb
        x = nodes(I + 20) * min(float(wm), float(wm2))
        r = forms(x / float(wm), np.ones_like(x))
        ev = lambda Z: np.array([float(sum(v * F(float(t))**i for (i, j), v in Z.items() if j == 0)) for t in x / float(wm2)])  # noqa: E731
        M += [r[0] * tie[0], r[1] * tie[1]]
        b += [(ev(W2) - c0) * tie[0], ev(E2) * tie[1]]
    p = mono(IJ, ls(np.hstack(M).T, np.concatenate(b)), 56)
    E = lambda p: add((-2, ea(p)), (3 * g0 / (g1 - g0), db(p)), (3, mul(db(p), (0, 1))))  # noqa: E731
    mg = lambda p: add((g0, p), (g1 - g0, mul(p, (0, 1))))  # noqa: E731
    W = add((1, {(0, 0): F(1)}), (1, mg(p))) if first else p
    E1 = E(W)
    E2 = E(E1)
    x, y = add((1, E2), (3, E1), (F(5, 4), W)), mul(add((1, E2), (1, E1), (F(1, 4), W)), (1, 0), wm)
    r = add((1, x), (-1, y), (-2 * s, add((1, E(p)), (3, p)))) if first else add((1, mg(x)), (-1, mg(y)), (-2 * s, E1))
    print("E: %s g in [%.4f, %.4f], %d coefficients, residual/g 2^%.2f" % ("JY"[s > 0], g0, g1, len(IJ), log2(float(max(bern(r, C15, C15))) / float(g0 or 1))), flush=True)
    return W, E1, wm


def do_ej(p):
    u, g, f = e_pts(p, F(0), G1, lambda g: min(1, (1 / (36 * g * g))**(1 / 3)))
    W, _, wm = fit_e(-1, F(0), G1, 12, 22, (u, g, f[:, 0]), 30.)
    return W, wm


def do_ey(p):
    out, nb = [], None
    for k in reversed(range(7)):
        g0, g1 = EDGES[k:k + 2]
        u, g, f = e_pts(p, g0, g1, lambda _: min(1, (1 / (36 * float(g0)**2))**(1 / 3)) if g0 else 1)
        nb = fit_e(1, g0, g1, *EDEG[k], (u, g, f[:, 1]), 300., nb if k < 6 and g1 > F(14, 72) else None, (60., 10.))
        out.append((nb[0], nb[2]))
    return EDGES, out[::-1]


FITS = {"O": fit_o, "T": do_t, "EJ": do_ej, "EY": do_ey}


def load(name, new=False):
    f = CACHE + "fit%s.pkl" % name
    if new or not os.path.exists(f):
        os.makedirs(CACHE, exist_ok=True)
        with Pool(4) as p:
            r = FITS[name](p)
        with open(f, "wb") as o:
            pickle.dump(r, o)
    with open(f, "rb") as i:
        return pickle.load(i)


if __name__ == "__main__":
    for n in sys.argv[1:] or FITS:
        load(n, True)
