#!/usr/bin/env python3
"""Write the data of the binary64 `riemann_zeta` (docs/riemann_zeta.md): the table, a row for each even `c`
from -268 to 54, and the certificates of its rows.

* `c < 0`: `ζ(c+h) = h·R(h)·e^(λh - 4)·2^k`: the words of `2^k`, `λ`, `R0` (two), `R1`, `R2` (two), `R3, …, R21`;
* `c ≥ 0`: `ζ(c+h) = 1/(c+h-1) + P(h)`: the words of `P0` (two), `P1` (two), `P2, …, P14`.

`R` and `P` interpolate at Chebyshev's points of [-1, 1]. Needs mpmath:

    .venv/bin/python tools/gen/gamma/gen_riemann_zeta64.py
"""
import hashlib
import math
import os
import struct
import sys

from fractions import Fraction

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_riemann_zeta as g  # noqa: E402

LO, HI = -268, 54
DN, DP = 21, 14
NEXP = 38


def word(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def pair(x):
    h = float(x)
    l = float(x - mp.mpf(h))
    return h, l if abs(l) > abs(h) * 2.0 ** -110 else 0.0


def neg_row(c):
    z = lambda h: g.neg(c, h if abs(h) > mp.mpf(2) ** -100 else mp.mpf(2) ** -100)
    e = mp.mpf(2) ** -80
    lam = float((mp.log(abs(z(e))) - mp.log(abs(z(-e)))) / (2 * e))
    assert 2.0 ** -10 <= abs(lam) <= 63 / 16, c  # the bounds of `nCell`
    p0 = z(mp.mpf(0)) * mp.exp(4)
    k = mp.frexp(abs(p0))[1] - 1
    k = max(0, min(int(k), 1023))
    r = g.interp(lambda h: z(h) * mp.exp(4 - mp.mpf(lam) * h) / mp.mpf(2) ** k, DN)
    return [2.0 ** k, lam, *pair(r[0]), float(r[1]), *pair(r[2]), *map(float, r[3:])]


def pos_row(c):
    p = g.interp(lambda h: g.pos(c, h), DP)
    return [*pair(p[0]), *pair(p[1]), *map(float, p[2:])]


# ---- the certificates (Mathri/Special/RiemannZeta/F64/Row.lean)

def wz(K, w):
    e = w >> 52 & 2047
    a = ((1 << 52) + (w & (1 << 52) - 1) << (e + K - 1075)) if 1075 <= e + K else 0
    return a if w < 1 << 63 else -a


def exact(K, w):
    return Fraction(wz(K, w), 1 << K) == Fraction(struct.unpack('<d', struct.pack('<Q', w))[0])


def exp_m(K, L, n, D):
    a, c = g.iexp(K, -(L // 2), n), g.iexp(K, 2 << K, n)
    b = g.itake(D, g.imul(K, a, ([sum(c[0])], c[1])))
    return g.itake(D, g.imul(K, b, b))


def comb_n(z):
    return [z[0] + z[1], z[2], z[3] + z[4], *z[5:]]


def comb_p(z):
    return [z[0] + z[1], z[2] + z[3], *z[4:]]


def fit(c, K0, small):
    """Sizes for which the model of `(s-1)·ζ(s)` has an error below `2^-64` of `small(K)`."""
    for K, m in ((K0 + a, m) for a in range(0, 300, 20) for m in range(36, 130, 6)):
        if K > g.BITS:
            break
        k, _ = g.terms(c, K, small(K) >> 66)
        Z = K, g.LOGS, k, m, m
        f, e = g.em_f(Z, c)
        if e < small(K) >> 64:
            return Z, f, e
    raise ValueError(c)


def cached(f, i, ws):
    """`f(i, ws)`, kept in `build/` from one run to the next (a certificate takes seconds)."""
    path = os.path.join(g.ROOT, 'build', 'riemann_zeta64.cache')
    key = f'{f.__name__} {i} {hashlib.sha256(repr(ws).encode()).hexdigest()} '
    if os.path.exists(path):
        with open(path, encoding='utf-8') as fh:
            for line in fh:
                if line.startswith(key):
                    return line[len(key):].rstrip('\n')
    r = f(i, ws)
    with open(path, 'a', encoding='utf-8', newline='\n') as fh:
        fh.write(key + r + '\n')
    return r


def neg_cert(i, ws):
    c = LO + 2 * i
    s = (ws[0] >> 52) - 1023
    low = abs(g.neg(c, 0)) / 2
    K0 = 100
    while not all(exact(K0, w) for w in ws[1:]):
        K0 += 10
    Z, f, e = fit(c, K0, lambda K: int(low * mp.mpf(2) ** K))
    K = Z[0]
    r = g.rem_r(Z, c)
    n, D = 40, 56
    z = [wz(K, w) for w in ws[2:]]
    P, d = g.itake(D, g.imul(K, ([2 ** s * x for x in comb_n(z)], 0), exp_m(K, wz(K, ws[1]), n, D)))
    top = abs(g.neg(c, 0))
    G = lambda h: (c - 1 + h) * g.neg(c, h) / top
    V = [x / top for x in g.remez(lambda h: 1 / G(h), lambda h: abs(G(h)), 9)]
    Q = 24 - mp.frexp(max(abs(x) for x in V))[1]
    V = [int(mp.nint(x * mp.mpf(2) ** Q)) for x in V]
    gg = f[1:]
    B1 = g.sup(g.mul(V, g.add(g.mul_lin(c - 1, 1, P), [-x for x in gg])))
    B2 = g.sup(g.add(g.mul(V, gg), [-2 ** (K + Q)]))
    t = B2 + g.l1(V) * (e + r)
    assert t < 2 ** (K + Q)
    err = Fraction(B1 + g.l1(V) * (e + r + (2 * (133 - i) + 4) * d), 2 ** (K + Q) - t) * 2 ** 60
    eps = math.ceil(err)
    kap = 14 if c == -2 else 28
    print(f'{c}: K {K} k {Z[2]} m {Z[3]}, error {float(err):.2f}/2^60', flush=True)
    assert kap + eps <= 44, c
    return f'⟨⟨{K}, {Z[1]}, {Z[2]}, {Z[3]}, {Z[4]}⟩, {s}, {n}, {D}, {V}, {Q}, {r}, {B1}, {B2}, {kap}, {eps}⟩'


# ---- the cells far below 0: `ζ(s) = χ(s)·ζ(1-s)` and the recurrence of `χ` (Chain.lean)

def far_cert(i, ws, n, G):
    r = NEG - i - n
    G = g.iter_t(r, n, G)
    s, K = (ws[0] >> 52) - 1023, g.KC
    assert all(exact(K, w) for w in ws[1:])
    z = [wz(K, w) for w in ws[2:]]
    P, d = g.itake(g.DC, g.imul(K, ([2 ** s * x for x in comb_n(z)], 0), exp_m(K, wz(K, ws[1]), NEXP, g.DC)))
    err, J, V = g.compare(P, d, G, n + r)
    err *= 2 ** 60
    eps, kap = math.ceil(err), 28
    print(f'{LO + 2 * i}: from n = {n}, error {float(err):.2f}/2^60', flush=True)
    assert kap + eps <= 44, i
    return f'⟨{K}, {s}, {NEXP}, {g.DC}, {g.MC}, {J}, {V}, {kap}, {eps}⟩'


def halve(t, p):
    r = []
    for n, a in enumerate(reversed(p)):
        r = g.add([a * 2 ** (n + 1)], g.mul_lin(-t, 1, r))
    return r


def pos_cert(i, ws):
    c = 2 * i
    K = 100
    while not all(exact(K, w) for w in ws):
        K += 10
    Z, f, e = fit(c, K, lambda K: 2 ** K)
    K = Z[0]
    r = g.rem_r(Z, c)
    P = comb_p([wz(K, w) for w in ws])
    B2 = 0
    if c in (0, 2):
        t = 1 - c
        f1, e1 = g.em_f(Z, 1)
        r = max(r, g.rem_r(Z, 1))
        D1 = g.add(g.shift(t, P), [-x for x in f1[1:]])
        B1 = g.sup(halve(t, D1))
        B2 = g.sup(g.add(g.add(g.mul_lin(-t, 1, P), [2 ** K]), [-x for x in f]))
        err = max(Fraction(B1, 2 ** (K + len(D1))) + Fraction(e1 + r, 2 ** K), Fraction(B2 + 2 * e + r, 2 ** K))
    else:
        B1 = g.sup(g.add(g.add(g.mul_lin(c - 1, 1, P), [2 ** K]), [-x for x in f]))
        err = Fraction(B1 + 2 * e + r, 2 ** K)
    print(f'{c}: K {K} k {Z[2]} m {Z[3]}, error {float(err * 2 ** 62):.2f}/2^62', flush=True)
    assert err * 2 ** 62 <= (2 if c in (0, 2) else 8), c
    return f'⟨⟨{K}, {Z[1]}, {Z[2]}, {Z[3]}, {Z[4]}⟩, {r}, {B1}, {B2}⟩'


def rows():
    return [neg_row(c) if c < 0 else pos_row(c) for c in range(LO, HI + 1, 2)]


HEAD = 'Generated by `tools/gen/gamma/gen_riemann_zeta64.py`; do not edit.'
NEG, POS, PER = 134, 28, 6


def low():
    """The certificate of `lowOK16`: `(s-1)·ζ(s)` is near `1/2 + 21/50·s + 21/250·s²` on [-1, 1)."""
    K = 100
    f, e = g.em_f((K, g.LOGS, 10, 40, 40), 0)
    q = [2 ** K // 2, 21 * 2 ** K // 50, 21 * 2 ** K // 250]
    B, r = g.sup(g.add(f, [-x for x in q])), g.rem_r((K, g.LOGS, 10, 40, 40), 0)
    assert 100 * (B + 2 * e + r + 3) <= 2 ** K, float(Fraction(B, 2 ** K))
    return f'lowOK16 emData ⟨{K}, {g.LOGS}, 10, 40, 40⟩ {r} {B}'


def cert_module(kind, n, thms):
    names = []
    for j in range(-(-n // PER)):
        js = range(PER * j, min(PER * (j + 1), n))
        name = f'{kind}{j}'
        names.append(name)
        body = '\n'.join(f'\ntheorem {kind.lower()}{i} : {thms[i]} = true := by\n  decide +kernel' for i in js)
        ref = 'import Mathri.Special.RiemannZeta.Ref\n' if 'ref' in body else ''
        g.write(f'F64/Cert/{name}.lean', g.as_module(f"""/-
{HEAD}

The certificates of the rows {js[0]} to {js[-1]} for `c {'<' if kind == 'Neg' else '≥'} 0`.
-/
import Mathri.Special.RiemannZeta.F64.Row
import Mathri.Special.RiemannZeta.F64.Data
import Mathri.Special.RiemannZeta.Data
{ref}
namespace Mathri.Special.RiemannZeta.F64.Cert
{body}

end Mathri.Special.RiemannZeta.F64.Cert
"""))
    return names


def main():
    g.write('F64/LowOK.lean', g.as_module(f"""/-
{HEAD}

The lower bound of `|ζ|` on `[-1, 1)`.
-/
import Mathri.Special.RiemannZeta.Data
import Mathri.Special.RiemannZeta.F64.Low

namespace Mathri.Special.RiemannZeta.F64

theorem low_ok : {low()} = true := by
  decide +kernel

end Mathri.Special.RiemannZeta.F64
"""))
    ws = [[word(x) for x in w] for w in rows()]
    fmt = lambda rs: ',\n   '.join('[' + ', '.join(f'0x{x:016x}' for x in w) + ']' for w in rs)
    pad = 4096 - 26 * NEG - 17 * POS
    g.write('F64/Data.lean', g.as_module(f"""/-
{HEAD}

The rows of the binary64 `riemann_zeta`, 26 words for each `c = 2i - 268 < 0` and 17 for each `c = 2i`, and the
table: the rows one after another, then zeros.
-/
import Mathri.F64.Ops

namespace Mathri.Special.RiemannZeta.F64

set_option maxRecDepth 20000 in
def negRows : List (List ℕ) :=
  [{fmt(ws[:NEG])}]

def posRows : List (List ℕ) :=
  [{fmt(ws[NEG:])}]

def negRow (i : ℕ) : List ℕ := negRows.getD i []
def posRow (i : ℕ) : List ℕ := posRows.getD i []

def tab : List (BitVec 64) :=
  (negRows.flatten ++ posRows.flatten).map (BitVec.ofNat 64) ++ List.replicate {pad} 0#64

end Mathri.Special.RiemannZeta.F64
"""))
    rs, _ = g.refs()
    neg, good = [], []
    for i in range(NEG):
        if NEG - i < g.NMIN:
            neg.append(f'nCell emData {i} (negRow {i}) {cached(neg_cert, i, ws[i])}')
            good.append(f'nCell_good emData_ok Cert.neg{i}')
        else:
            n = max(k for k in rs if k <= NEG - i)
            neg.append(f'rCell emData {g.DC} piA {n} {NEG - i - n} ref{n} {i} (negRow {i}) {far_cert(i, ws[i], n, g.value(rs[n]))}')
            good.append(f'by refine rCell_good emData_ok ?_ ?_ Cert.neg{i} <;> [exact piA_ok; exact ref{n}_ok]')
    pos = [f'pCell emData {i} (posRow {i}) {cached(pos_cert, i, ws[NEG + i])}' for i in range(POS)]
    names = cert_module('Neg', NEG, neg) + cert_module('Pos', POS, pos)
    imps = '\n'.join(f'import Mathri.Special.RiemannZeta.F64.Cert.{n}' for n in names)
    facts = '\n\n'.join(f'private theorem neg{i} : NegGood {i} (negRow {i}) :=\n  {t}' for i, t in enumerate(good))
    steps = lambda ts: '\n'.join(f'  replace h := step h {t}' for t in ts)
    g.write('F64/Cert.lean', g.as_module(f"""/-
{HEAD}

Every row has its certificate.
-/
import Mathri.Special.RiemannZeta.F64.Row
import Mathri.Special.RiemannZeta.F64.Data
import Mathri.Special.RiemannZeta.Data
import Mathri.Special.RiemannZeta.RefOK
{imps}

namespace Mathri.Special.RiemannZeta.F64

private theorem step {{P : ℕ → Prop}} {{n : ℕ}} (h : ∀ i < n, P i) (hn : P n) : ∀ i < n + 1, P i := fun i hi =>
  (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h i) fun e => e ▸ hn

{facts}

theorem neg_cells : ∀ i < {NEG}, NegGood i (negRow i) := by
  have h : ∀ i < 0, NegGood i (negRow i) := fun i h => absurd h (Nat.not_lt_zero i)
{steps(f'neg{i}' for i in range(NEG))}
  exact h

theorem pos_cells : ∀ i < {POS}, ∃ C : PCrt, pCell emData i (posRow i) C = true := by
  have h : ∀ i < 0, ∃ C : PCrt, pCell emData i (posRow i) C = true := fun i h => absurd h (Nat.not_lt_zero i)
{steps(f'⟨_, Cert.pos{i}⟩' for i in range(POS))}
  exact h

end Mathri.Special.RiemannZeta.F64
""", private_imports='Cert|RefOK'))


if __name__ == '__main__':
    main()
