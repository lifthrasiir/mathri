#!/usr/bin/env python3
"""Write the data of `riemann_zetaf` (docs/riemann_zeta.md):

* `Mathri/Special/RiemannZeta/Data.lean`: `log n` for `n ≤ 16` and `B_{j+2}/(j+2)!`, for the kernel's
  Euler–Maclaurin formula (`Mathri.Special.RiemannZeta.Cell`);
* `Mathri/Special/RiemannZeta/F32/Data.lean`: the table, a row for each even `c` from -80 to 32: `c` and
  the 15 coefficients in `h`, `|h| ≤ 1`, of `ζ(c+h)/h` (`c < 0`) or `ζ(c+h) - 1/(c+h-1)`, minimax with the
  weight of the relative error of `ζ`, by Remez' algorithm, each rounded to nearest;
* `Mathri/Special/RiemannZeta/F32/Cert/Rows<i>.lean`: the certificates (`cellOK`), whose integers are
  computed here as the kernel computes them;
* `Mathri/Special/RiemannZeta/Ref.lean` and `RefOK.lean`: the models of `χ` (`Mathri.Special.RiemannZeta.Chain`)
  from which the certificates of the rows far below 0 start, in binary32 and in binary64.

Needs mpmath:

    .venv/bin/python tools/gen/gamma/gen_riemann_zeta.py
"""
import math
import os
import struct
import sys
from fractions import Fraction as F

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../..')
DIR = os.path.join(ROOT, 'Mathri', 'Special', 'RiemannZeta')
mp.mp.prec = 400
BITS, LOGS, BETAS = 400, 16, 160
ROWS, NEG, NC, PER = 57, 40, 15, 8


def write(name, text):
    path = os.path.join(DIR, *name.split('/'))
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)
    print('wrote', os.path.normpath(path), len(text))


# ---- the integer models of Fix.lean, Diff.lean and Cell.lean

def data():
    with mp.workprec(BITS + 100):
        logs = [0] + [int(mp.floor(mp.log(n) * mp.mpf(2) ** BITS)) for n in range(1, LOGS + 1)]
    b = [F(1)]
    for n in range(1, BETAS + 2):
        b.append(F(0) if n > 1 and n % 2 else
                 -sum(math.comb(n + 1, k) * b[k] for k in range(n)) / (n + 1))
    return logs, [b[j + 2] / math.factorial(j + 2) for j in range(BETAS)]


LZ, BET = data()


def add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def iadd(a, b):
    return add(a[0], b[0]), a[1] + b[1]


def iscale(a, b, m):
    return [a * x // b for x in m[0]], abs(a) * m[1] // b + 1 + len(m[0])


def mul_lin(b, a, p):
    return add([b * x for x in p], [0] + [a * x for x in p])


def dlin(b, a, m):
    return mul_lin(b, a, m[0]), (abs(b) + 2 * abs(a)) * m[1]


def itake(d, m):
    return m[0][:d], m[1] + sum(map(abs, m[0][d:]))


def iexp(K, L, n):
    c, e, p, s = 1 << K, 0, [], 0
    for k in range(n):
        p.append(c)
        s += e
        d = (k + 1) << K
        c, e = -(c * L) // d, (e * (abs(L) + 1) + abs(c)) // d + 2
    return p, s + (2 ** K * 3 ** n * 2 // math.factorial(n) + 1)


def pow_t(K, m, n, c):
    t = iexp(K, LZ[n] >> (BITS - K), m + 1)
    return iscale(1, n ** c, t) if c >= 0 else iscale(n ** -c, 1, t)


def em_f(Z, c):
    K, N, k, m, D = Z
    w = pow_t(K, m, N, c)
    t = [], 0
    for j in reversed(range(2 * k - 1)):
        b = BET[j]
        u = iadd(iscale(b.numerator, b.denominator, w), t) if b else t
        t = itake(D + 1, iscale(1, N, dlin(c + j, 1, u)))
    s = [], 0
    for i in range(1, N):
        s = iadd(s, pow_t(K, m, i, c))
    return iadd(dlin(c - 1, 1, iadd(s, iadd(iscale(1, 2, w), t))), iscale(N, 1, w))


def cheb(p):
    if not p:
        return []
    q, a = cheb(p[1:]), p[0] * 2 ** len(p)
    return add(q[1:], [a, 2 * q[0]] + q[1:]) if q else [a]


def sup(p):
    return -(-sum(map(abs, cheb(p))) // 2 ** len(p))


def l1(p):
    return sum(map(abs, p))


def mul(p, q):
    r = [0] * (len(p) + len(q))
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def shift(t, p):
    r = []
    for a in reversed(p):
        r = add([a], mul_lin(t, 1, r))
    return r


def rem_r(Z, c):
    K, N, k, _, _ = Z
    p = 4 * 2 ** K * (abs(c - 1) + 1)
    for i in range(2 * k):
        p *= 1 if c + i == 0 and c < 0 else abs(c + i) + 1
    n = c - 2 + 2 * k
    return p // (6 ** (2 * k) * n * N ** n) + 1


# ---- the polynomials

def neg(c, h):
    h = h or mp.mpf(2) ** -150
    return mp.zeta(c + h) / h


def pos(c, h):
    s = c + h
    return mp.euler if abs(s - 1) < mp.mpf(2) ** -150 else mp.zeta(s) - 1 / (s - 1)


def solve(f, w, xs, n):
    N = n + 1
    a, b = mp.matrix(N, N), mp.matrix(N, 1)
    for i, x in enumerate(xs):
        for k in range(n):
            a[i, k] = x ** k
        a[i, n] = (-1) ** i / w(x)
        b[i] = f(x)
    return list(mp.lu_solve(a, b))[:n]


def remez(f, w, n):
    """The minimax polynomial of `n` coefficients on [-1, 1] for the weight `w`, on a grid."""
    grid = [mp.mpf(-1) + mp.mpf(2) * i / 400 for i in range(401)]
    val = {g: (f(g), w(g)) for g in grid}
    near = lambda x: min(grid, key=lambda g: abs(g - x))
    xs = sorted({near(mp.cos(mp.pi * i / n)) for i in range(n + 1)})
    for _ in range(10):
        co = solve(lambda x: val[x][0], lambda x: val[x][1], xs, n)
        ext = []
        for g in grid:
            e = (mp.polyval(co[::-1], g) - val[g][0]) * val[g][1]
            if ext and (e > 0) == (ext[-1][0] > 0):
                if abs(e) > abs(ext[-1][0]):
                    ext[-1] = e, g
            else:
                ext.append((e, g))
        if len(ext) < n + 1:
            break
        while len(ext) > n + 1:
            ext.pop(0 if abs(ext[0][0]) < abs(ext[-1][0]) else -1)
        new = [g for _, g in ext]
        if new == xs:
            break
        xs = new
    return co


def interp(f, n):
    """The coefficients of the polynomial of degree `n` that interpolates `f` at Chebyshev's points."""
    N = n + 1
    th = [mp.pi * (2 * i + 1) / (2 * N) for i in range(N)]
    v = [f(mp.cos(t)) for t in th]
    a = [2 * mp.fsum(v[i] * mp.cos(j * th[i]) for i in range(N)) / N for j in range(N)]
    a[0] /= 2
    t0, t1, r = [mp.mpf(1)], [mp.mpf(0), mp.mpf(1)], [mp.mpf(0)] * N
    for j in range(N):
        for i, c in enumerate(t0):
            r[i] += a[j] * c
        t2 = [mp.mpf(0)] + [2 * c for c in t1]
        for i, c in enumerate(t0):
            t2[i] -= c
        t0, t1 = t1, t2
    return r


def imul(K, a, b):
    p = mul(a[0], b[0])
    return [x // 2 ** K for x in p], (a[1] * (l1(b[0]) + b[1]) + l1(a[0]) * b[1]) // 2 ** K + 1 + len(p)


def terms(c, K, small):
    """The least number of terms of the formula with a remainder below `small`."""
    k = max(2, (3 - c) // 2 + 1)
    while True:
        r = rem_r((K, LOGS, k, 0, 0), c)
        if r < small:
            return k, r
        k += 1
        assert 2 * k - 1 <= BETAS, c


# ---- the cells far below 0: `ζ(s) = χ(s)·ζ(1-s)` and the recurrence of `χ` (Chain.lean)

KC, DC, MC, NMIN = 180, 40, 44, 13
NMAX, STEP = 134, 6
PIA = int(mp.nint(mp.mpf(2) ** KC / (4 * mp.pi ** 2)))


def ilin(b, a, m):
    return mul_lin(b, a, m[0]), (abs(b) + abs(a)) * m[1]


def step_t(n, T):
    return itake(DC, imul(KC, ([-PIA], 1), ilin(2 * n + 2, -1, ilin(2 * n + 1, -1, T))))


def iter_t(r, n, T):
    for j in range(r):
        T = step_t(n + j, T)
    return T


def z_w(n, J):
    e = 2 ** KC * (J + 1) ** 2 // (J + 1) ** (2 * n) + 1
    if J == 1:
        return [2 ** KC], e
    t = [], 0
    for i in range(1, J + 1):
        t = iadd(t, pow_t(KC, MC, i, 2 * n + 1))
    return [(-1) ** i * x for i, x in enumerate(t[0])], 2 * t[1] + e


def base():
    """The model of `χ(-2n + x)/x` at `n = NMIN`, and its certificate against the Euler–Maclaurin formula."""
    n, c, J = NMIN, -2 * NMIN, 15
    chi = lambda s: 2 * (2 * mp.pi) ** (s - 1) * mp.gamma(1 - s) * mp.sin(mp.pi * s / 2)
    p = [int(mp.nint(x * mp.mpf(2) ** KC)) for x in interp(lambda h: chi(c + h) / h, DC - 1)]
    k, r = terms(c, KC, int(abs(neg(c, 0)) * mp.mpf(2) ** (KC - 96)))
    Z = KC, LOGS, k, 60, 60
    f, e = em_f(Z, c)
    U = imul(KC, (p, 0), z_w(n, J))
    B = sup(add(mul_lin(c - 1, 1, U[0]), [-x for x in f[1:]]))
    E = -(-(B + (2 * n + 2) * U[1] + e + r) // (2 * n))
    return (0, p, E), f'emData 16 ⟨{KC}, {LOGS}, {k}, 60, 60⟩ {MC} {J} {n}', f'{r} {B}'


def rounded(T):
    """`T` with coefficients of about 130 bits, `2^m·q`."""
    m = max(0, max(abs(x) for x in T[0]).bit_length() - 130)
    q = [(x + (1 << m >> 1)) >> m for x in T[0]]
    return m, q, T[1] + sum(abs(x - (y << m)) for x, y in zip(T[0], q))


def value(R):
    return [x << R[0] for x in R[1]], R[2]


def refs():
    """The models from which the certificates of a module start: `{n: (m, q, e)}`, and the least one's certificate."""
    R, *cert = base()
    r = {NMIN: R}
    for n in range(NMIN, NMAX, STEP):
        if n > NMIN:
            m = max(r)
            r[n] = rounded(iter_t(n - m, m, value(r[m])))
    return r, cert


def sup_t(p, slack):
    """The least `d` for which `supT` loses at most `slack` against `supLe`, and the bound."""
    top = sup(p) + slack
    d = next(d for d in range(len(p) + 1) if l1(p[d:]) <= slack and sup(p[:d]) + l1(p[d:]) <= top)
    return d, sup(p[:d]) + l1(p[d:])


def compare(P, d, G, n):
    """The certificate of `relI`: `(P, d)` against `χ(-2n + x)/x·ζ(1 + 2n - x)` with the model `G` of the first factor."""
    J = next(J for J in range(1, 16) if (J + 1) ** (2 * n - 2) >= 2 ** 66)
    B, e = imul(KC, G, z_w(n, J))
    top = mp.mpf(abs(B[0]))
    f = lambda h: mp.polyval([mp.mpf(x) for x in reversed(B)], h) / top
    V = [x / top for x in remez(lambda h: 1 / f(h), lambda h: abs(f(h)), 9)]
    Q = 24 - mp.frexp(max(abs(x) for x in V))[1]
    V = [int(mp.nint(x * mp.mpf(2) ** Q)) for x in V]
    d1, B1 = sup_t(mul(V, add(P, [-x for x in B])), 2 ** (Q - 63))
    d2, B2 = sup_t(add(mul(V, B), [-2 ** Q]), 2 ** (Q - 6))
    t = B2 + l1(V) * e
    assert t < 2 ** Q
    return F(B1 + l1(V) * (d + e), 2 ** Q - t), J, f'{V}, {Q}, {d1}, {d2}, {B1}, {B2}'


def word(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def ints(cs, K):
    r = [F(x) * 2 ** K for x in cs]
    assert all(x.denominator == 1 for x in r)
    return [int(x) for x in r]


def far(j, cs, rs):
    """The certificate of `farOK`: `ζ(s) = χ(s)·ζ(1-s)`, from the nearest model of `χ`."""
    n = NEG - j
    m = max(k for k in rs if k <= n)
    P = ints(cs, KC)
    d = -(-(l1(P) + 2 ** 46) // 2 ** 46)
    err, J, V = compare(P, d, iter_t(n - m, m, value(rs[m])), n)
    print(f'{-2 * n:4d}: from n = {m}, error 2^{math.log2(err):.2f}', flush=True)
    assert err * 2 ** 41 <= 1400
    return f'farOK emData {DC} piA {m} {n - m} ref{m} {j} (coefs {j}) ⟨{KC}, {MC}, {J}, {V}, {d}⟩', f'by refine far_ok emData_ok ?_ ?_ Cert.row{j} <;> [exact piA_ok; exact ref{m}_ok]'


def row(j, rs):
    """The coefficients of the row, its certificate, and the lemma that uses it."""
    c = 2 * j - 80
    if c < 0:
        co = remez(lambda h: neg(c, h), lambda h: 1 / abs(neg(c, h)), NC)
    else:
        co = remez(lambda h: pos(c, h), lambda h: mp.mpf(1), NC)
    cs = [float(x) for x in co]
    if NEG - j >= NMIN:
        return cs, *far(j, cs, rs)
    # units: every coefficient is an integer, and 60 bits below the smallest value
    K = max(1074 - 1022, max(52 - math.frexp(x)[1] + 1 for x in cs), 90)
    k = 2
    while True:
        k += 1
        if c + 2 * k <= 3:
            continue
        r = rem_r((K, LOGS, k, 0, 0), c)
        if r < 2 ** (K - 50) or (c < 0 and r < abs(neg(c, 0)) * 2 ** K / 2 ** 50):
            break
        assert k < BETAS // 2
    big = 1 if c >= 0 else abs(neg(c, 0))
    # the bits that cancel at negative c, and the terms of the exponentials
    for K, m in ((K + a, m) for a in range(0, 300, 20) for m in range(24, 120, 6)):
        Z = K, LOGS, k, m, m
        f, e = em_f(Z, c)
        if e < big * 2 ** K / 2 ** 45:
            break
    else:
        raise ValueError(c)
    r = rem_r(Z, c)
    P = ints(cs, K)
    d = -(-(l1(P) + 2 ** 46) // 2 ** 46)
    if c < 0:
        g = f[1:]
        G = lambda h: abs((c - 1 + h) * neg(c, h))
        V = remez(lambda h: 1 / ((c - 1 + h) * neg(c, h)), lambda h: G(h), 9)
        # V has integers of 24 bits: V·g is near 2^(K+Q)
        Q = max(0, 24 - math.frexp(max(abs(x) for x in V))[1])
        V = [int(mp.nint(x * mp.mpf(2) ** Q)) for x in V]
        B1 = sup(mul(V, add(mul_lin(c - 1, 1, P), [-x for x in g])))
        B2 = sup(add(mul(V, g), [-2 ** (K + Q)]))
        t = B2 + l1(V) * (e + r)
        err = F(B1 + l1(V) * (e + r + (2 * (39 - j) + 4) * d), 2 ** (K + Q) - t)
        assert t < 2 ** (K + Q) and err * 2 ** 41 <= 1400, (c, float(err * 2 ** 41))
    else:
        V, Q, B2 = [], 0, 0
        if c in (0, 2):
            t = 1 - c
            f1, e1 = em_f(Z, 1)
            r = max(r, rem_r(Z, 1))
            B1 = sup(add(shift(t, P), [-x for x in f1[1:]]))
            B2 = sup(add(add(mul_lin(-t, 1, P), [2 ** K]), [-x for x in f]))
            err = F(max(B1 + e1 + r, B2 + 2 * e + r), 2 ** K)
        else:
            B1 = sup(add(add(mul_lin(c - 1, 1, P), [2 ** K]), [-x for x in f]))
            err = F(B1 + 2 * e + r, 2 ** K)
        assert err * 2 ** 41 <= 16 and l1(P) <= 2 * 2 ** K, (c, float(err * 2 ** 41))
    print(f'{c:4d}: K {K} k {k} m {m}, error 2^{math.log2(err):.2f}', flush=True)
    C = f'⟨⟨{K}, {LOGS}, {k}, {m}, {m}⟩, {V}, {Q}, {r}, {d}, {B1}, {B2}⟩'
    return cs, f'cellOK emData {j} (coefs {j}) {C}', f'cell_neg emData_ok (by norm_num) Cert.row{j}'


def low():
    """The certificate of `lowOK`: `(s-1)·ζ(s) ≥ 1/14` on [-1, 1)."""
    Z = 100, LOGS, 10, 40, 40
    f, e = em_f(Z, 0)
    m = 13 * 2 ** 100 // 24
    B, r = sup(add(f, [-m])), rem_r(Z, 0)
    assert 2 ** 100 + 14 * (B + 2 * e + r) <= 14 * m
    return f'lowOK emData 16 ⟨100, {LOGS}, 10, 40, 40⟩ {r} {B} {m}'


HEAD = 'Generated by `tools/gen/gamma/gen_riemann_zeta.py`; do not edit.'


def ref_module(rs, cert):
    ns = sorted(rs)
    lits = '\n\n'.join(f'def ref{n} : IMod :=\n  ⟨smul (2 ^ {m}) {q}, {e}⟩' for n, (m, q, e) in sorted(rs.items()))
    write('Ref.lean', as_module(f'''/-
{HEAD}

Models of `χ(-2n + x)/x` (`Mathri.Special.RiemannZeta.Chain`) for every sixth `n`: the certificates of the rows
start from the nearest one.
-/
import Mathri.Special.RiemannZeta.Chain

namespace Mathri.Special.RiemannZeta

open Mathri.Poly

/-- `2^{KC}/(4π²)`. -/
def piA : ℤ := {PIA}

{lits}

end Mathri.Special.RiemannZeta
'''))
    steps = '\n\n'.join(f"""theorem ref{n}_ok : GOk {KC} {n} ref{n} :=
  GOk.mono (by decide +kernel : leI (iterT {KC} {DC} piA {n - m} {m} ref{m}) ref{n} = true)
    (iterT_ok piA_ok {n - m} {m} _ (by norm_num) ref{m}_ok)""" for m, n in zip(ns, ns[1:]))
    write('RefOK.lean', as_module(f'''/-
{HEAD}

The models of `Mathri.Special.RiemannZeta.Ref` are what they stand for: the first by the Euler–Maclaurin formula,
each of the others by the recurrence from the one before.
-/
import Mathri.Special.RiemannZeta.Ref
import Mathri.Special.RiemannZeta.Data
import FloatLib.Numerics.Enclosure.Trigonometric.AtanProof

namespace Mathri.Special.RiemannZeta

open FloatLib.Numerics

private theorem bounds : 0 ≤ (Enclosure.piQuarter 120).lo ∧ (piA - 1 : ℚ) * (64 * (Enclosure.piQuarter 120).hi ^ 2) ≤ 2 ^ {KC} ∧
    2 ^ {KC} ≤ (piA + 1 : ℚ) * (64 * (Enclosure.piQuarter 120).lo ^ 2) := by
  decide +kernel

theorem piA_ok : |2 ^ {KC} * (1 / (4 * Real.pi ^ 2)) - (piA : ℤ)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := Enclosure.contains_piQuarter 120
  obtain ⟨c0, c1, c2⟩ := bounds
  have c0 := (Rat.cast_le (K := ℝ)).2 c0
  have c1 := (Rat.cast_le (K := ℝ)).2 c1
  have c2 := (Rat.cast_le (K := ℝ)).2 c2
  have a0 : (0 : ℝ) ≤ piA - 1 := by unfold piA; norm_num
  push_cast at c0 c1 c2
  generalize (((Enclosure.piQuarter 120).lo : ℚ) : ℝ) = lo at *
  generalize (((Enclosure.piQuarter 120).hi : ℚ) : ℝ) = hi at *
  generalize ((piA : ℤ) : ℝ) = A at *
  have p0 : 0 < 4 * Real.pi ^ 2 := by positivity
  have s1 := pow_le_pow_left₀ c0 h1 2
  have s2 := pow_le_pow_left₀ (by positivity) h2 2
  have d1 := mul_le_mul_of_nonneg_left s2 a0
  have d2 := mul_le_mul_of_nonneg_left s1 (by linarith only [a0] : 0 ≤ A + 1)
  rw [mul_one_div, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ p0, div_le_iff₀ p0]
  constructor
  · linarith only [d1, c1]
  · linarith only [d2, c2]

theorem ref{NMIN}_ok : GOk {KC} {NMIN} ref{NMIN} :=
  baseOK_ok emData_ok (by decide +kernel : baseOK {cert[0]} ref{NMIN} {cert[1]} = true)

{steps}

end Mathri.Special.RiemannZeta
''', private_imports='RiemannZeta.Data|AtanProof'))


def main():
    pairs = ',\n    '.join(f'({b.numerator}, {b.denominator})' for b in BET)
    write('Data.lean', as_module(f'''/-
{HEAD}

The logarithms and Bernoulli numbers of the kernel's Euler–Maclaurin formula, and the lower bound of
`|ζ|` on `[-1, 1)`.
-/
import Mathri.Special.RiemannZeta.DataOK
import Mathri.Special.RiemannZeta.Check

namespace Mathri.Special.RiemannZeta

def emData : EmData where
  bits := {BITS}
  logs := [{', '.join(map(str, LZ))}]
  betas := [
    {pairs}]

private theorem logs_ok : logOK emData {LOGS} = true := by decide +kernel

private theorem betas_ok : betaOK emData = true := by decide +kernel

theorem emData_ok : emData.Ok {LOGS} := EmData.ok_of logs_ok betas_ok

theorem low_ok : {low()} = true := by
  decide +kernel

end Mathri.Special.RiemannZeta
'''))
    rs, cert = refs()
    ref_module(rs, cert)
    rows = [row(j, rs) for j in range(ROWS)]
    ws = [[word(float(2 * j - 80))] + [word(x) for x in cs] for j, (cs, *_) in enumerate(rows)]
    fmt = lambda w: ', '.join(f'0x{x:016x}' for x in w)
    lines = ',\n   '.join(f'[{fmt(w)}]' for w in ws)
    write('F32/Data.lean', as_module(f'''/-
{HEAD}

The rows of the binary32 `riemann_zeta`, `c = 2j - 80` and 15 coefficients, and the table: the rows one
after another, then zeros.
-/
import Mathri.F64.Ops

namespace Mathri.Special.RiemannZeta.F32.Data

def rows : List (List ℕ) :=
  [{lines}]

/-- The coefficients of the row `j`. -/
def coefs (j : ℕ) : List ℕ := (rows.getD j []).drop 1

def tab : List (BitVec 64) := rows.flatten.map (BitVec.ofNat 64) ++ List.replicate {1024 - 16 * ROWS} 0#64

end Mathri.Special.RiemannZeta.F32.Data
'''))
    n = -(-ROWS // PER)
    for i in range(n):
        js = range(PER * i, min(PER * (i + 1), ROWS))
        thms = '\n'.join(f'''
theorem row{j} : {rows[j][1]} = true := by
  decide +kernel''' for j in js)
        ref = 'import Mathri.Special.RiemannZeta.Ref\n' if ' ref' in thms else ''
        write(f'F32/Cert/Rows{i}.lean', as_module(f'''/-
{HEAD}

The certificates of the rows {js[0]} to {js[-1]}.
-/
import Mathri.Special.RiemannZeta.F32.Row
import Mathri.Special.RiemannZeta.F32.Data
import Mathri.Special.RiemannZeta.Data
{ref}
namespace Mathri.Special.RiemannZeta.F32.Cert

open Mathri.Special.RiemannZeta.F32.Data
{thms}

end Mathri.Special.RiemannZeta.F32.Cert
'''))
    steps = '\n'.join(f'  replace h := step h neg{j}' for j in range(NEG))
    facts = '\n\n'.join(f'private theorem neg{j} : NegRow {j} (Data.coefs {j}) :=\n  {rows[j][2]}' for j in range(NEG))
    psteps = '\n'.join(f'  replace h := step h ⟨_, Cert.row{j}⟩' for j in range(NEG, ROWS))
    imps = '\n'.join(f'import Mathri.Special.RiemannZeta.F32.Cert.Rows{i}' for i in range(n))
    write('F32/Cert.lean', as_module(f'''/-
{HEAD}

Every row has its certificate.
-/
import Mathri.Special.RiemannZeta.F32.Row
import Mathri.Special.RiemannZeta.F32.Data
import Mathri.Special.RiemannZeta.Data
import Mathri.Special.RiemannZeta.RefOK
{imps}

namespace Mathri.Special.RiemannZeta.F32

private theorem step {{P : ℕ → Prop}} {{n : ℕ}} (h : ∀ i < n, P i) (hn : P n) : ∀ i < n + 1, P i := fun i hi =>
  (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h i) fun e => e ▸ hn

{facts}

theorem neg_cells : ∀ j < {NEG}, NegRow j (Data.coefs j) := by
  have h : ∀ j < 0, NegRow j (Data.coefs j) := fun j h => absurd h (Nat.not_lt_zero j)
{steps}
  exact h

theorem pos_cells : ∀ i < {ROWS - NEG}, ∃ C : Crt, cellOK emData ({NEG} + i) (Data.coefs ({NEG} + i)) C = true := by
  have h : ∀ i < 0, ∃ C : Crt, cellOK emData ({NEG} + i) (Data.coefs ({NEG} + i)) C = true := fun i h =>
    absurd h (Nat.not_lt_zero i)
{psteps}
  exact h

end Mathri.Special.RiemannZeta.F32
''', private_imports='Cert|RefOK'))


if __name__ == "__main__":
    main()
