#!/usr/bin/env python3
"""The certificates of the binary64 jn and yn below x = n: writes Mathri/Special/BesselN/F64/ExpData.lean and the Cert/Exp* and Cert/ChainJd, Cert/Rel* modules there.

    gen_bessel_n64_exp.py [--check] [data] [res] [join] [edge] [start] [chain] [rel]

writes all of them, or the parts named; --check compares them with the files instead. The samples and the cells of the certificates are kept in
build/bessel_n64. It needs mpmath; the samples take minutes, the rest less than one."""
import argparse
import math
import sys
from fractions import Fraction as Fr

import gen_bessel_n64_trans as gt

from bessel_n64 import *

# function -> cells of omega, N, sign of eta, (samples in omega and g, tolerance)
FIT = {'J': (1, 10, -1, (44, 56, -82)), 'Y': (4, 30, 1, (42, 46, -83))}


def exp_s(z):
    mp.mp.dps = 50
    w, g, f = z
    u = w * g
    r = 1 / u
    v = mp.sqrt(g * r**3)
    x = v * mp.sqrt(1 - w)
    eta = v * mp.acosh(v / x) - r
    if f == 0:
        return mp.nstr(G.bessel_j(v, x) / mp.sqrt(u) * mp.sqrt(2 * mp.pi), 45)
    return mp.nstr(-G.hankel(v, x, eta)[0].imag / mp.sqrt(u) * mp.sqrt(mp.pi / 2), 45)


def exp_pol(nm, j, k):
    """W for a = c omega - j, b = N g - k in [0, 1], in units of 2^-P; W = 1 + g V where k = 0"""
    c, N, _, (I, J, tol) = FIT[nm]

    def f():
        with mp.mp.workdps(50):
            Z = [((j + a) / c, (k + b) / N, 'JY'.index(nm)) for a in ch(I) for b in ch(J)]
        V = cached('e_%s%d%d_%d_%d' % (nm, j, k, I, J), lambda: pmap(exp_s, Z, 8))
        b = ch(J)
        M, T, full = fit2([[mpf(V[i * J + q]) if k else (mpf(V[i * J + q]) - 1) / b[q] for q in range(J)] for i in range(I)], I, J, tol, P)
        if full:
            print('all terms used', nm, j, k, file=sys.stderr)
        return M if k else [[2**P if i == 0 else 0] + r for i, r in enumerate(M)]

    return cached('ep_%s%d%d_%d_%d_%d.pkl' % (nm, j, k, I, J, -tol), f)


def Eop(M, j, k):
    """E W = (-2 w d/dw + 3 g d/dg) W"""
    J = len(M[0])
    R = [[(-2 * i + 3 * q) * r[q] + (3 * k * (q + 1) * r[q + 1] if q + 1 < J else 0) for q in range(J)] for i, r in enumerate(M)]
    for i, r in enumerate(M[1:]):
        for q in range(J):
            R[i][q] -= 2 * j * (i + 1) * r[q]
    return R


def mAB(c, d, e, f, M):
    R = [[0] * (len(M[0]) + 1) for _ in range(len(M) + 1)]
    for i, r in enumerate(M):
        for j, v in enumerate(r):
            R[i][j] += c * v
            R[i + 1][j] += d * v
            R[i][j + 1] += e * v
            R[i + 1][j + 1] += f * v
    return R


def rmat(M, c, j, N, k, s):
    """4 c (k + b) 2^P times the residual"""
    M1 = Eop(M, j, k)
    m = lambda p, q, X: (1, mAB(p * k, q * k, p, q, X))
    return madd(m(4 * (c - j), -4, Eop(M1, j, k)), m(4 * (3 * c - j), -4, M1), m(5 * c - j, -1, M), (-8 * s * N * c, M1))


def needK(R, k, D, E, l, h, kb):
    """least K with |R| <= K kb(b) on the strip, per cell of omega"""
    m = len(R[0])
    q = bern(l, h, D, kb + [0] * (m - len(kb)))[0]
    C = list(zip(*[bern(l, h, D, r)[0] for r in R]))
    o = []
    a = 0
    for e in E:
        U = bern(a, e, D, [1] + [0] * (len(R) - 1))[0]
        w = 0
        for c, kk in zip(C, q):
            for v, u in zip(bern(a, e, D, list(c))[0], U):
                w = max(w, -(-abs(v) // (kk * u)) if kk else 0)
        o.append(w)
        a = e
    return o


# ---- Mathri.Special.BesselN.TransTaE

EPS = 2**30
NE = 22
# function, r = R/D, orders
EDGES = [('J', 3, 2, 16, None), ('Y', 37, 25, 16, 16), ('Y', 73, 50, 17, 20), ('Y', 36, 25, 21, 33), ('Y', 139, 100, 34, None)]


def negs(p):
    return sum(-c for c in p if c < 0)


def consts(nm, R, D):
    """gamma and Q, Q' at -(R/D)^4"""
    T.P = P
    T.N = 2
    s = FIT[nm][2]
    g = (2 if nm == 'J' else -1) * mp.exp(-s * mpf(2) / 3 * (mpf(R) / D) ** 6)
    a = airy('JY'.index(nm))
    x = con(-(R**4), 8 * D**4)
    m = 2 if nm == 'J' else -1
    return T([m * int(mp.nint(g / m * 2**P))], abs(m) * 2**10), x.ev(a), con(1, 8) * x.ev(deriv(a))


def ecell(dat, nm, j, k, R, D, s0, s1, cst, N=NE):
    """the numbers of edgeTE on sigma in [s0, s0 + s1]/2^P: quotients, K1, K2, Kv, bounds of a and b"""
    K, A, B = dat
    c, Ng, s, _ = FIT[nm]
    g0, Q, Q1 = cst
    M = exp_pol(nm, j, k)
    M1 = Eop(M, j, k)
    T.P = P
    T.N = N
    z = T([s0, s1])
    p = [0] + K
    Z, Z1, Z2 = z.ev(p), z.ev(deriv(p)), z.ev(deriv(deriv(p)))
    o = con(1) - Z * Z
    qS, qL = quo(Z1, o), quo(Z2, Z1)
    S = T(qS[0], qS[1])
    L = T(qL[0], qL[1]) + (Z * S).sm(2)
    one = T([2**P], EPS)
    Sk = S * one
    g = Sk * Sk * Sk * con(D**6, 2 * R**6)
    S2 = S * S
    qw = quo((z * one).sm(-2), S2)
    w = T(qw[0], qw[1])
    a = w.sm(c) - con(j)
    b = g.sm(Ng) - con(k)
    lo = lambda t: (t.p[0] - negs(t.p[1:]) - t.e)
    a0, a1, b0, b1 = lo(a), lo(con(1) - a), lo(b), lo(con(1) - b)
    X = pows(b, max(len(M[0]), len(M1[0])))
    W, W1 = tev2(a, X, M), tev2(a, X, M1)
    a = con(1, 262) * (z.sm(200) + con(129))
    z2 = z * z
    z3 = z2 * z
    X = pows(z3 * con(-512 * D**12, R**12), max(len(A[0]), len(B[0])))
    dm = lambda M: [[i * c for c in r] for i, r in enumerate(M)][1:]
    A0, B0 = tev2(a, X, A), tev2(a, X, B)
    A1, B1 = con(100, 131) * tev2(a, X, dm(A)), con(100, 131) * tev2(a, X, dm(B))
    F = A0 * Q + B0 * Q1 * z2 * con(D**8, R**8)
    F1 = (A1 - z * B0) * Q * z * con(-(D**4), R**4) + (A0 + B1 * z3 * con(-(D**12), R**12)) * Q1
    v = (con(1) - w) * g * (con(1, 2) * W + W1) - W.sm(s) + L * z * one * con(D**6, 2 * R**6) * W
    return (qS, qL, qw), ((F * g0 * con(R, D) - W).bd(), (F1 * g0 * one * con(D, R) - v).bd(), v.bd()), (a0, a1, b0, b1)


# ---- the cells of the residual

KR = 2**46
CD = 25


def rcells(R, l, h, kb):
    m = len(R[0])
    q = bern(l, h, CD, kb + [0] * (m - len(kb)))[0]
    C = list(zip(*[bern(l, h, CD, r)[0] for r in R]))

    def ok(a, e):
        U = bern(a, e, CD, [1] + [0] * (len(R) - 1))[0]
        return all(abs(v) <= KR * kk * u for c, kk in zip(C, q) for v, u in zip(bern(a, e, CD, list(c))[0], U))

    a = 0
    E = []
    while a < CD:
        e = next((e for e in range(CD, a, -1) if ok(a, e)), None)
        if e is None:
            return None
        E.append(e)
        a = e
    return E


def strips(R, kb, mx=3):
    l = 0
    o = []
    while l < CD:
        for h in range(CD, l, -1):
            E = rcells(R, l, h, kb)
            if E and len(E) <= mx:
                break
        else:
            raise ValueError('no strip')
        o.append((l, h, E))
        l = h
    return o


CELLS = [('Y', j, k) for k in range(3) for j in range(4)] + [('J', 0, 0)]
nmW = lambda nm, j, k: f'w{nm}{j}{k}' if nm == 'Y' else 'wJ'
XP = 'Mathri.Special.BesselN Mathri.Special.BesselN.F64'


def strip0(r):
    while r and r[-1] == 0:
        r = r[:-1]
    return r


def rstr(nm, j, k):
    c, N, s, F = FIT[nm]
    M = exp_pol(nm, j, k)
    return cached('es_%s%d%d_%s_%d.pkl' % (nm, j, k, '_'.join(map(str, F)), KR.bit_length()), lambda: strips(pad(rmat(M, c, j, N, k, s)), [4 * c * k, 4 * c]))


def part_data():
    b = ''
    for c in CELLS:
        M = [strip0(r) for r in exp_pol(*c)]
        g = [M[i : i + 12] for i in range(0, len(M), 12)]
        n = nmW(*c)
        for i, r in enumerate(g):
            b += f'def {n}_{i} : List (List ℤ) :=\n  {gt.mat(r)}\n\n'
        b += f'def {n} : List (List ℤ) := ' + ' ++ '.join(f'{n}_{i}' for i in range(len(g))) + '\n\n'
    b += "/-- `W_Y` on the cell `j ≤ 4ω ≤ j + 1`, `k ≤ 30g ≤ k + 1`. -/\ndef wY : ℕ → ℕ → List (List ℤ)\n"
    for nm, j, k in CELLS[:-1]:
        b += f'  | {j}, {k} => {nmW(nm, j, k)}\n'
    b += '  | _, _ => []\n'
    gt.write('ExpData', 'The forms below `x = n` on their cells, in units of `2^-100`: `W_Y`, and `W_J` in `ω` and `10g`.', ['Mathri.Real.PolyBound'], b)


def fold(ts):
    """a chain of theorems as List.IsChain"""
    return 'by\n    ' + ''.join(f'refine .cons_cons ⟨_, _, {t}⟩ ?_\n    ' for t in ts) + 'exact .singleton _'


def part_res():
    for nm, j, k in CELLS:
        c, N, s, _ = FIT[nm]
        M = exp_pol(nm, j, k)
        n = nmW(nm, j, k)
        m = len(M[0]) + 1
        S = rstr(nm, j, k)
        b = ''
        for i, (l, h, E) in enumerate(S):
            b += f'private theorem r{i} : resQ {m} {CD} 0 {CD} {gt.lst(E)} {c} {j} {N} {k} ({s}) {KR} {n} {l} {h} = true := by decide +kernel\n\n'
        M0 = [list(r) for r in M]
        M0[0][0] -= 2**P
        M1 = Eop(M, j, k)
        fac = lambda M, lim: next(E for E in ([25], [12, 25], [6, 12, 18, 25]) if max(need(M, m, CD, E, 0, CD)) <= lim)
        E0, E1 = fac(M0, 2**P // 32), fac(M1, 2**P // 8)
        b += f'private theorem w0 : bdQ {m} {CD} 0 {CD} {gt.lst(E0)} (2 ^ {P}) {2**P // 32} {n} 0 {CD} = true := by decide +kernel\n\n'
        b += f'private theorem w1 : bdQ {m} {CD} 0 {CD} {gt.lst(E1)} 0 {2**P // 8} (eMQ {j} {k} {n}) 0 {CD} = true := by decide +kernel\n\n'
        b += f'theorem ok : CellOK {P} {c} {j} {N} {k} ({s}) {KR} {n} :=\n'
        b += f'  cell_of (D := {CD}) (K₀ := {2**P // 32}) (K₁ := {2**P // 8}) (by norm_num) (by norm_num) (by norm_num) (L₀ := {gt.lst([h for _, h, _ in S])}) (L₁ := [{CD}]) (L₂ := [{CD}])\n'
        f1 = lambda ts: fold(ts)
        b += f'    ({f1(["r%d" % i for i in range(len(S))])})\n    (by simp) (by simp)\n    ({f1(["w0"])})\n    (by simp) (by simp)\n    ({f1(["w1"])})\n    (by simp) (by simp) (by norm_num) (by norm_num)\n'
        gt.write(f'Cert.ExpR{nm}{j}{k}', f'The residual and the size of `{n}`.', ['Mathri.Special.BesselN.ExpCell', gt.NS + '.ExpData'], b, XP + f' {gt.NS}.ExpData')


# ---- the borders


def jn(p, q):
    """the least constant of jnB"""
    m = max(len(p), len(q))
    p, q = [x + [0] * (m - len(x)) for x in (p, q)]
    return max(need([[a - b] for a, b in zip(p, q)], 1, 25, list(range(1, 26)), 0, 25))


vb0 = lambda M: [r[0] if r else 0 for r in M]
vb1 = lambda M: [sum(r) for r in M]
va0 = lambda M: strip0(list(M[0]))
va1 = lambda M: strip0([sum(r) for r in zip(*pad(M))])
KJ = 2**38


def part_join():
    W = {(j, k): [strip0(r) for r in exp_pol('Y', j, k)] for _, j, k in CELLS[:-1]}
    E = lambda j, k: Eop(pad(W[j, k]), j, k)
    b = ''
    mx = 0
    G = [(j, k, j, k + 1) for j in range(4) for k in range(2)]
    H = [(j, k, j + 1, k) for j in range(3) for k in range(3)]
    for nm, L in (('g', G), ('w', H)):
        for j, k, j2, k2 in L:
            for t, X, Y in (('', W[j, k], W[j2, k2]), ('e', E(j, k), E(j2, k2))):
                p, q = (vb0(Y), vb1(X)) if nm == 'g' else (va0(Y), va1(X))
                w = jn(p, q)
                mx = max(mx, w)
                a, c = nmW('Y', j2, k2), nmW('Y', j, k)
                if t:
                    u = lambda a, b: f'({a} + 1 : ℕ)' if b > a else f'({a} : ℕ)'
                    a, c = f'(eMQ {u(j, j2)} {u(k, k2)} {a})', f'(eMQ {u(j, j)} {u(k, k)} {c})'
                f0, f1 = ('vb0', 'vb1') if nm == 'g' else ('va0', 'va1')
                b += f'private theorem {nm}{t}{j}{k} : jnB {KJ} ({f0} {a}) ({f1} {c}) = true := by decide +kernel\n\n'
    print('borders 2^%.1f' % float(mp.log(mpf(mx) / 2**P, 2)))
    assert mx <= KJ
    b += f'theorem grid : Grid {P} wY {KR} {KJ} where\n  κ0 := by norm_num\n  ok := fun j k hj hk => by\n    interval_cases j <;> interval_cases k\n'
    for j in range(4):
        for k in range(3):
            b += f'    · exact ExpRY{j}{k}.ok\n'
    b += '  w := fun j k hj hk => by\n    interval_cases j <;> interval_cases k\n'
    for j in range(3):
        for k in range(3):
            b += f"    · exact of_w (j := {j}) (k := {k}) (M := wY{j}{k}) (M' := wY{j + 1}{k}) rfl rfl w{j}{k} we{j}{k}\n"
    b += '  g := fun j k hj hk => by\n    interval_cases j <;> interval_cases k\n'
    for j in range(4):
        for k in range(2):
            b += f"    · exact of_g (j := {j}) (k := {k}) (M := wY{j}{k}) (M' := wY{j}{k + 1}) rfl rfl g{j}{k} ge{j}{k}\n"
    gt.write(
        'Cert.ExpJoin',
        'The cells of `W_Y` with their differences at the borders.',
        [gt.NS + '.ExpWalk', gt.NS + '.ExpData'] + [f'{gt.NS}.Cert.ExpRY{j}{k}' for j in range(4) for k in range(3)],
        b,
        XP + f' {gt.NS}.ExpData {gt.NS}.ExpWalk',
    )


# ---- the edge

TG = {'J': (2**P * mpf(2) ** mpf('-58.4')), 'Y': (2**P * mpf(2) ** mpf('-60.4'))}
KV = 11 * 2**P // 10


def om(x):
    if x <= 0:
        return mpf(0)
    Z = zeta(-x)
    return 1 - (1 + Z) / (1 - Z)


def edges():
    """per edge: R, D, n0, n1, gamma, [(j, lo, hi, s0, s1, quotients, K1, K2)] from the large end of r^4/theta"""

    def f():
        K, _, (A, _, _), (B, _, _) = data()
        dat = (K, pad(A), pad(B))
        out = []
        for nm, R, D, n0, n1 in EDGES:
            cst = consts(nm, R, D)
            r = mpf(R) / D
            sg = lambda n: r**4 / mp.cbrt(2 * mpf(n) ** 2)
            g = 2 ** (P - 40)
            up = int(mp.ceil(sg(n0) * 2**40))
            dn = int(mp.floor(sg(n1) * 2**40)) if n1 else 0
            c, N, s, _ = FIT[nm]
            k = 0 if nm == 'J' else 2
            br = []
            for j in range(1, c):
                if om(mpf(up) / 2**40) > mpf(j) / c > om(mpf(dn) / 2**40):
                    x = mp.findroot(lambda x: om(x) - mpf(j) / c, (mpf(dn) / 2**40, mpf(up) / 2**40), solver='anderson')
                    br.append((j, int(mp.floor(x * 2**40)) - 2**14, int(mp.ceil(x * 2**40)) + 2**14))
            C = []
            v = up
            while v > dn:
                b = [x for x in br if x[1] < v]
                if b and b[-1][2] >= v:
                    j, u, _ = b[-1]
                    todo = [(j, False, True), (j - 1, True, False)]
                else:
                    u = max([dn, v - int(mpf('.09') * 2**40)] + [x[2] for x in b])
                    j = min(c - 1, int(om(mpf(u + v) / 2**41) * c))
                    todo = [(j, j > 0, j < c - 1)]
                while 1:
                    o = []
                    for j, lo, hi in todo:
                        q, Ks, ab = ecell(dat, nm, j, k, R, D, -v * g, (v - u) * g, cst)
                        ok = max(Ks[:2]) <= TG[nm] and Ks[2] <= KV and (ab[0] >= 0 or not lo) and (ab[1] >= 0 or not hi) and min(ab[2:]) >= 0
                        o.append((j, lo, hi, -v * g, (v - u) * g, q, Ks[0], Ks[1], ok))
                    if all(x[-1] for x in o):
                        break
                    assert len(todo) == 1 and v - u > 2**20, (nm, R, D, j, float(mpf(u) / 2**40), float(mpf(v) / 2**40), Ks, ab)
                    u = v - (v - u) * 17 // 20
                C.append([x[:-1] for x in o])
                v = u
            out.append((nm, R, D, n0, n1, cst[0].p[0], C))
        return out

    return cached('ee_%d.pkl' % NE, f)


def part_edge():
    quo = lambda q: f'⟨{gt.lst(q[0])}, {q[1]}, {q[2]}, {q[3]}⟩'
    tf = lambda b: 'true' if b else 'false'
    nA = max(len(r) for M in (data()[2][0], data()[3][0]) for r in M)
    i = 0
    for nm, R, D, n0, n1, g, C in edges():
        c, N, s, _ = FIT[nm]
        k = 0 if nm == 'J' else 2
        m = 2 if nm == 'J' else -1
        for o in C:
            for j, lo, hi, s0, s1, q, K1, K2 in o:
                M = exp_pol(nm, j, k)
                b = f'theorem c : chkE ⟨{c}, {j}, {N}, {k}, {nmW(nm, j, k)}⟩ {nA} {len(M[0])} {R} {D} ({s0}) {s1}\n    ' + '\n    '.join(map(quo, q))
                b += f'\n    a{nm} ({m}) ({s}) ({g // m}) {tf(lo)} {tf(hi)} {K1} {K2} {KV} = true := by decide +kernel\n'
                gt.write(f'Cert.ExpE{i}', 'The match at the edge between the form below the transition and the one near `x = n`, on a cell.', [gt.NS + '.ExpEdge', gt.NS + '.ExpData'], b, XP + f' {gt.NS}.TransForm {gt.NS}.ExpData {gt.NS}.ExpEdge')
                i += 1
    print(i, 'cells')


# ---- the two sides of the edges

uf = lambda v, q: Fr(math.ceil(v * q), q)
sq = lambda v, q: uf(Fr(math.isqrt(math.floor(v * 2**80)) + 1, 2**40), q)
rt = lambda v: str(v.numerator) if v.denominator == 1 else f'{v.numerator} / {v.denominator}'
KD = 2**35 + 2**32  # of the constant at x = 0


def mu10():
    """D mu(b/10), Mathri.Special.Beta.mu"""
    c = [Fr(1, 12), Fr(-1, 360), Fr(1, 1260), Fr(-1, 1680), Fr(1, 1188), Fr(-691, 360360), Fr(1, 156), Fr(-3617, 122400)]
    p = [Fr(0)] * 16
    for i, v in enumerate(c):
        p[2 * i + 1] = v / 10 ** (2 * i + 1)
    D = math.lcm(*(v.denominator for v in p))
    return D, [int(v * D) for v in p]


def num_y(r, g, e0, e1, K1, K2):
    g = Fr(abs(g) + 2**10, 2**100)
    U = Fr(32, 31) * (r * g * e0 / 2**62 + Fr(K1, 2**100))
    return Fr(101, 100) * U + Fr(1, 2**64), Fr(104, 100) * (g * Fr(101, 100) / r * e1 / 2**62 + U * Fr(KV, 2**100) + Fr(K2, 2**100))


def num_j(r, g, K1, K2, d, mu):
    g = Fr(2 * (g - 2**10), 2**100)
    k = Fr(KR, 2**100)
    E = Fr(101, 100) * (Fr(21, 20) * (Fr(2, 2**63) + d + k / 25)) + Fr(1, 2**64)
    A = Fr(33, 32) * E + Fr(K1, 2**100)
    B = Fr(101, 100) * r * (Fr(104, 100) * Fr(11, 1000) * k + E * Fr(KV, 2**100) + Fr(K2, 2**100))
    return ((mu * A / (r * g)) ** 2 + (B / g) ** 2) * 2**124


def walked(E, z):
    """the bounds after all steps of Mathri.Special.BesselN.F64.ExpWalk.walk: e, z a step"""
    k, x = Fr(KR, 2**P), Fr(KJ, 2**P)
    dz = k / 125 + x / 6
    de = k / 25 + Fr(23, 20) * x
    return de, dz


def part_start():
    Y = gt.cdata(1, Fr(-81, 16))
    JL = jdata()[0]
    i = 0
    b = ''
    E0 = Z0 = Fr(0)
    ye = []
    for nm, R, D, n0, n1, g, C in edges():
        r = Fr(R, D)
        if nm == 'J':
            wj = max(x[6] for o in C for x in o), max(x[7] for o in C for x in o)
        else:
            q = [c for c in Y if c[0] <= -(r**4) <= c[1]]
            e0, e1 = max(sq(c[7], 64) / c[2] for c in q), max(sq(c[7], 64) for c in q)
            e0 = uf(e0, 64)
            ye.append((e0, e1))
            for o in C:
                for x in o:
                    u, v = num_y(r, g, e0, e1, x[6], x[7])
                    E0, Z0 = max(E0, u), max(Z0, v)
    E0, Z0 = [uf(v * 2**53, 1000) for v in (E0, Z0)]
    de, dz = walked(E0 / 2**53, Z0 / 2**53)
    print('E at the edges %.3f, %.3f, over all cells %.3f 2^-53' % (float(E0), float(Z0), float(E0 + Z0 * Fr(57, 100) + 7 * de * 2**53)))
    ye = iter(ye)
    for nm, R, D, n0, n1, g, C in edges():
        r = Fr(R, D)
        rr = f'((({R} : ℕ) : ℝ) / (({D} : ℕ) : ℝ))'
        sg = f'-{rr} ^ 4 / θn n'
        m = 2 if nm == 'J' else -1
        T0 = [(o[0][3], o[0][3] + o[0][4]) for o in C]
        sgn = '' if nm == 'J' else '-'
        b += f'private theorem g{nm}{R} : expK ({sgn}(2 / 3 * ((({R} : ℕ) : ℚ) / (({D} : ℕ) : ℚ)) ^ 6)) {g // m} (2 ^ 10) = true := by decide +kernel\n\n'
        if nm == 'Y':
            e0, e1 = next(ye)
            b += f'private theorem t{R} : tabY ChainY.t (({R} : ℕ) / ({D} : ℕ)) ({rt(e0)}) ({rt(e1)}) = true := by decide +kernel\n\n'
            b += f'theorem y{R} {{n : ℕ}} (hn : {n0} ≤ n)' + (f" (hn' : n ≤ {n1})" if n1 else '') + f' : AtY wY n {rr} (({rt(E0)} / 2 ^ 53 : ℚ) : ℝ) (({rt(Z0)} / 2 ^ 53 : ℚ) : ℝ) := by\n'
            b += f'  obtain ⟨e₀, e₁⟩ := tabY_ok rfl t{R} ChainY.ok (by norm_num) (by norm_num) (Trans.trans_y (n := n) (by omega) (t := -{rr} ^ 4) (by norm_num) ((by norm_num : -{rr} ^ 4 ≤ ((0 : ℚ) : ℝ)).trans (by\n    rw [Trans.top]; ' + ('split_ifs; norm_num' if (R, D) == (73, 50) else 'split_ifs <;> norm_num') + ')))\n'
        else:
            b += f'theorem j{R} {{n : ℕ}} (hn : {n0} ≤ n) : TSt (tE (jR 0) (jR 1) aJ n) (tV (jR 0) (jR 1) aJ n) (({rt(JL[2])} : ℚ) : ℝ) ((({rt(JL[6])} : ℚ) : ℝ) / 2 ^ 124) (-{rr} ^ 4) := by\n'
        s0, s1 = T0[0][0], T0[-1][1]
        b += f'  have h0 : (({s0} : ℤ) : ℝ) / 2 ^ 100 ≤ {sg} := sig_lo (by omega) hn (by norm_num) (by norm_num)\n'
        b += f'  have z1 : -129 / 200 ≤ {sg} := le_trans (by norm_num) h0\n'
        b += f'  have h1 : {sg} ≤ (({s1} : ℤ) : ℝ) / 2 ^ 100 := ' + (f"sig_hi (by omega) hn' (by norm_num) (by norm_num) (by norm_num)\n" if n1 else 'sig_zero (by omega) _\n')

        def fin(x, i, h, ind):
            j, lo, hi = x[:3]
            if nm == 'J':
                return f'{ind}exact one_j ExpRJ00.ok (δ := {KD} / 2 ^ 100) (by norm_num) near (by norm_num) (by omega) ExpE{i}.c (by norm_num) (by norm_num) (by norm_num) g{nm}{R} (by norm_num) (by norm_num) (by decide +kernel) h0 {h} z1\n'
            a = '(.inl rfl)' if lo else '(.inr (w_nn (by omega) (by norm_num) z1))' if h != 'S' and j == 0 else '(.inr (by push_cast; linarith only [k]))'
            c = '(.inl rfl)' if hi else '(.inr (by push_cast; linarith only [k]))'
            return f'{ind}exact one_y ExpJoin.grid (by omega) (j := {j}) (by norm_num) ExpE{i}.c (by norm_num) (by norm_num) (by norm_num) g{nm}{R} (by norm_num) (by decide +kernel) e₀ e₁ {a} {c} h0 {h} z1\n'

        for n, o in enumerate(C):
            last = n == len(C) - 1
            ind = '  ' if last else '    '
            h = '(h1.trans (by norm_num))' if last else '(h.trans (by norm_num))'
            if not last:
                b += f'  rcases le_total ({sg}) ((({T0[n][1]} : ℤ) : ℝ) / 2 ^ 100) with h | h\n'
            if len(o) == 1:
                t = fin(o[0], i, h, ind)
            else:
                t = f'{ind}rcases le_total (4 * wE n (xe n {rr})) {o[0][0]} with k | k\n'
                t += f'{ind}· ' + fin(o[1], i + 1, h, '') + f'{ind}· ' + fin(o[0], i, h, '')
            i += len(o)
            b += t if last else '  · ' + t[4:] + '  replace h0 := h\n  clear h\n'
        b += '\n'
    D, mm = mu10()
    w = strip0(va1([strip0(r) for r in exp_pol('J', 0, 0)]))
    p = [D * i * c for i, c in enumerate(w)][1:]
    q = [0] * (len(mm) + len(w))
    for x, u in enumerate([i * c for i, c in enumerate(mm)][1:]):
        for y, v in enumerate(w):
            q[x + y] += u * v
    q = [u + v for u, v in zip(q, p + [0] * len(q))]
    n = len(q)
    KK = KD * D
    S = [(0, 4), (4, 8), (8, 12), (12, 16)]
    w = max(max(need([q], n, 25, [25], l, h)) for l, h in S)
    print('at x = 0: 2^%.1f' % float(mp.log(mpf(w) / D / 2**P, 2)))
    assert w <= KK
    c = ''.join(f'private theorem m{l} : ExpLim.stirB {n} {D} {KK} mm wJ {l} {h} = true := by decide +kernel\n\n' for l, h in S)
    a = f'/-- `{D}·μ(b/10)`, `μ` Stirling\'s corrections. -/\ndef mm : List ℤ :=\n  {gt.lst(mm)}\n\n{c}'
    a += f'private theorem near (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 5 / 8) : |ev1 b (va1 wJ) / 2 ^ 100 * Real.exp (Beta.mu (b / 10)) - 1| ≤ (({KD} / 2 ^ 100 : ℚ) : ℝ) := by\n'
    a += f'  refine ExpLim.stir_near (D := {D}) (m := mm) (by norm_num) (fun b => ?_) (by decide +kernel) (fun b b0 b1 => ?_) b0 b1 fun g h0 h1 => (abs_le.1 (ExpLim.mu_le h0 h1)).2\n'
    a += '  · simp only [mm, ev1, Beta.mu]; push_cast; ring\n'
    a += f'  have key : |(({D} : ℤ) : ℝ) * ev1 b (Mathri.Poly.deriv (va1 wJ)) + ev1 b (Mathri.Poly.deriv mm) * ev1 b (va1 wJ)| ≤ (({KK} : ℤ) : ℝ) := by\n'
    for l, h in S[:-1]:
        a += f'    rcases le_total b ({h} / 25) with h | h\n    · exact ExpLim.stirB_ok (l := {l}) (h := {h}) m{l} (by push_cast; linarith only [b0]) (by push_cast; linarith only [h])\n    replace b0 := h\n    clear h\n'
    a += f'    exact ExpLim.stirB_ok (l := {S[-1][0]}) (h := {S[-1][1]}) m{S[-1][0]} (by push_cast; linarith only [b0]) (by push_cast; linarith only [b1])\n'
    a += '  push_cast at key ⊢\n  refine key.trans (le_of_eq (by norm_num))\n\n'
    a += f'/-- The quotient of `J` by its form. -/\ntheorem quot_j {{n : ℕ}} (hn : 16 ≤ n) {{x : ℝ}} (x0 : 0 < x) (xn : x < n) (hg : gE n x ≤ 1 / 10) :\n    |sN (jR 0) (jR 1) n x / (1 / √(2 * Real.pi)) / (aE (-1) n x * wQ {P} 1 0 10 0 wJ n x) - 1| ≤ 21 / 20 * (2 / 1 / 2 ^ 63 + (({KD} / 2 ^ 100 : ℚ) : ℝ) + 4 / 100 * ((({KR} : ℤ) : ℝ) / 2 ^ {P})) :=\n'
    a += '  (ExpLim.j_near ExpRJ00.ok (by norm_num) near (by norm_num) hn x0 xn hg).1\n\n'
    gt.write(
        'Cert.ExpStart',
        'The two sides of the edges `t = -r⁴`: `Y` below, `r = 37/25` for the order 16, `73/50` from 17 to 20, `36/25` from 21 to 33 and `139/100` from 34 on; `J` above, `r = 3/2`.',
        [gt.NS + '.ExpStart', gt.NS + '.Trans', gt.NS + '.Cert.ExpJoin', gt.NS + '.Cert.ExpRJ00'] + [f'{gt.NS}.Cert.ExpE{x}' for x in range(i)],
        a + b,
        'Mathri.Special Mathri.Special.BesselJ ' + XP + ''.join(f' {gt.NS}.{x}' for x in ('ExpData', 'ExpWalk', 'ExpConst', 'ExpEdge', 'ExpStart', 'TransForm', 'TransErr', 'Cert')),
    )


def jdata(show=False):
    """the intervals of t from -81/16 up to 0 for J, as gen_bessel_n64_trans.cdata"""
    T.P = P
    T.N = 7
    a = airy(0)
    da = deriv(a)
    nm, R, D, n0, n1, g, C = edges()[0]
    K1, K2 = [max(x[q] for o in C for x in o) for q in (6, 7)]
    G = [Fr(-81, 16)] + [Fr(k, 8) for k in range(-40, 1)]
    L = []
    for l, h in zip(G, G[1:]):
        m = abs(h + l) / 2
        mu = max(Fr(round(float(m) ** 0.5 * 64), 64), Fr(4, 5))
        ka = uf(max(mu * mu - l, h - mu * mu) + Fr(1, 800), 2**16) / mu
        ka = uf(ka, 2**16)
        s0 = math.floor(l / 8 * 2**100) - 10**12 | 1
        s1 = math.ceil(h / 8 * 2**100) - s0 + 10**12 | 1
        x = T([s0, s1])
        m0 = x.ev(a).bd()
        m1 = -(-x.ev(da).bd() // 8)
        M = uf(Fr(11, 10) * Fr(m0, 2**100) + Fr(3, 5) * Fr(m1, 2**100) + Fr(1, 2**15), 2**20)
        if L:
            pm, ps = L[-1][2], L[-1][7]
            i = ps if mu <= pm else ps * mu**2 / pm**2
        else:
            i = num_j(Fr(R, D), g // 2, K1, K2, Fr(KD, 2**100), mu)
        i = uf(i, 2**40)
        best = None
        for j in range(1, 200):
            et = Fr(j, 40)
            X = (ka + et) * (h - l)
            if X >= 6:
                break
            q = uf(Fr(8) ** 8 / (8 - X) ** 8, 2**12)
            v = uf((i + M * M / (et * (ka + et))) * q, 2**40)
            if best is None or v < best[0]:
                best = (v, et, q)
        L.append((l, h, mu, ka, best[1], best[2], i, best[0], M, s0, s1, m0, m1))
        if show:
            v = [abs(float(gt.aval(a, l + (h - l) * q / 8))) + 8 * abs(float(gt.adval(a, l + (h - l) * q / 8))) for q in range(9)]
            e = float(best[0]) ** 0.5 / float(mu) / 4
            print('t %.3f..%.3f mu %.3f |E|<=%.4f 2^-60, start %.4f, /(|Q|+8|Q1|) %.3f 2^-53' % (float(l), float(h), float(mu), e, float(i) ** 0.5 / float(mu) / 4, e / min(v) / 128))
    return L


def part_chain():
    gt.chain_module('ChainJd', 'J', jdata(), rt, links='linksUp', doc='The intervals of `t` along which the error of the form near `x = n` is carried up to `t = 0`, for `J`.')


RHO = {'J': Fr(9, 100), 'Y': Fr(11, 200)}  # the error over 2^-53 (|Q| + 8|Q'|)


def part_rel():
    for name, nm, L in (('J', 'J', gt.cdata(0, Fr(0))), ('Jd', 'J', jdata()), ('Y', 'Y', gt.cdata(1, Fr(-81, 16)))):
        T.P, T.N = P, 7
        a = airy(int(nm == 'Y'))
        da = deriv(a)
        rho = RHO[nm]
        rows = []
        cnt = 0
        for c in L:
            mu, s, s0, s1 = c[2], c[7], c[9], c[10]
            m = math.isqrt(math.ceil(s * 2**200 / (rho * mu * 512) ** 2)) + 1
            for N in (1, 2, 4, 8):
                d = s1 // N + 1
                sg = []
                for i in range(N):
                    x = T([s0 + i * d, d])
                    q, q1 = x.ev(a), x.ev(da)
                    best = None
                    for u in (1, 0, -1):
                        for v in (1, 0, -1):
                            z = [u * g + v * h for g, h in zip(q.p + [0] * 8, q1.p + [0] * 8)]
                            w = z[0] - sum(map(abs, z[1:])) - q.e - q1.e - 2**10
                            if best is None or w > best[0]:
                                best = (w, u, v)
                    if best[0] < m:
                        break
                    sg.append(best[1:])
                if len(sg) == N:
                    break
            assert len(sg) == N, (name, float(c[0]), best[0] / m)
            cnt += N
            rows.append(f'({m}, [' + ', '.join(f'({u}, {v})' for u, v in sg) + '])')
        k = -(-len(rows) // 4)
        b = ''
        for i in range(k):
            b += f'private theorem r{i} : relAll a{nm} ({rt(rho)}) ((Chain{name}.t.drop {4 * i}).take 4)\n    [' + ',\n     '.join(rows[4 * i : 4 * i + 4]) + '] = true := by decide +kernel\n\n'
        b += f'theorem ok : ∀ p ∈ Chain{name}.t, ∃ m L, rel a{nm} ({rt(rho)}) p m L = true := by\n  have e : Chain{name}.t = ' + ' ++ '.join(f'(Chain{name}.t.drop {4 * i}).take 4' for i in range(k)) + ' := by rfl\n'
        b += '  intro p h\n  rw [e] at h\n  simp only [List.mem_append] at h\n  rcases h with ' + '(' * (k - 2) + 'h' + ''.join(' | h)' for _ in range(k - 2)) + ' | h\n'
        b += ''.join(f'  · exact relAll_mem r{i} p h\n' for i in range(k))
        print(name, len(rows), 'intervals', cnt, 'pieces')
        gt.write('Cert.Rel' + name, f'The size of the form near `x = n` against its error, on the intervals of `Chain{name}`.', [gt.NS + '.TransRel', gt.NS + '.Cert.Chain' + name], b, XP + f' {gt.NS}.TransForm {gt.NS}.TransRel {gt.NS}.Cert')


PARTS = dict(data=part_data, res=part_res, join=part_join, edge=part_edge, chain=part_chain, start=part_start, rel=part_rel)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--check', action='store_true')
    p.add_argument('part', nargs='*')
    a = p.parse_args()
    gt.CHECK = a.check
    gt.GEN = 'gen_bessel_n64_exp'
    for n in a.part or PARTS:
        PARTS[n]()
    if a.check:
        print('differ: ' + ', '.join(gt.BAD) if gt.BAD else 'all the same')
        raise SystemExit(bool(gt.BAD))


if __name__ == '__main__':
    main()
