#!/usr/bin/env python3
"""The rows of `jnf` and `ynf` for the orders 2 to 15 near and below x = n: `Mathri/Special/BesselN/F32/RowsData.lean`
(the table) and `RowsCert.lean` (the certificate, checked by `Mathri.Special.BesselN.F32.rowOK`).

For each order n, with y = x^2 <= Y and t = 2y/Y - 1, two polynomials in t with binary64 coefficients,

    J_n(x) ~ x^n G(t),   Y_n(x) ~ H(t)/x^n + (2/pi) ln(x) J_n(x),

fitted by Lawson's algorithm to the weights |J_n| + |x J_n'| and, by the Wronskian, 1/max(|J_n|, |x J_n'|). The cells of the
certificate are found with the integers of the kernel's check. About 20 s. Needs mpmath; run with `python -X utf8`.
"""
import struct
import sys
from fractions import Fraction
from math import factorial
from multiprocessing import Pool
from pathlib import Path

from mpmath import cos, euler, fdot, floor, fsum, harmonic, log, lu_solve, matrix, mp, mpf, nint, pi

ROOT = Path(__file__).resolve().parents[3]
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

mp.prec = 260
NG, NH, ORDERS = 15, 21, range(2, 16)
P, S = 150, 11
GZ, PZ = int(nint((log(2) - euler) * 2**64)), int(nint(pi * 2**64))


def word(v):
    return struct.unpack('<Q', struct.pack('<d', float(v)))[0]


def exact(w):
    return Fraction(*struct.unpack('<d', struct.pack('<Q', w))[0].as_integer_ratio())


def end(n):
    """An integer above n^2 + max(64, (100 n^4)^(1/3)) whose 2/Y rounds down."""
    Y = n * n + 65 if n <= 7 else int(floor(n * n + (100 * mpf(n)**4)**(mpf(1) / 3))) + 1
    while exact(word(2.0 / Y)) * Y > 2:
        Y += 1
    return Y


# ---- the functions and the fit

def g_e(n, y):
    s, e, t, k = mpf(0), mpf(0), 1 / (mpf(2)**n * factorial(n)), 0
    while k < 6 or abs(t) > mpf(10)**-60 * mpf(2)**-n:
        s, e, k = s + t, e + (n + 2 * k) * t, k + 1
        t *= -y / 4 / (k * (k + n))
    return s, e


def h_fun(n, y):
    f = fsum(factorial(n - k - 1) / mpf(factorial(k)) * (y / 4)**k for k in range(n)) * mpf(2)**n
    s, k, t, hk, hn = mpf(0), 0, 1 / mpf(factorial(n)), mpf(0), harmonic(n)
    while k < 6 or abs(t * (hk + hn)) > mpf(10)**-60:
        s, k = s + t * (hk + hn), k + 1
        t *= -y / 4 / (k * (k + n))
        hk, hn = hk + mpf(1) / k, hn + mpf(1) / (k + n)
    return -(log(2) - euler) * 2 / pi * y**n * g_e(n, y)[0] - f / pi - (y / 2)**n * s / pi


def lawson(rows, d, it=16):
    """The coefficients in the Chebyshev basis for the points (t, f, weight)."""
    m, w, best = len(rows), [mpf(1)] * len(rows), None
    B = []
    for t, _, wt in rows:
        c = [mpf(1), t]
        while len(c) < d:
            c.append(2 * t * c[-1] - c[-2])
        B.append([x / wt for x in c])
    b = [f / wt for _, f, wt in rows]
    for _ in range(it):
        A, v = matrix(d, d), matrix(d, 1)
        for wi, Bi, bi in zip(w, B, b):
            for p in range(d):
                x = wi * Bi[p]
                v[p] += x * bi
                for q in range(p, d):
                    A[p, q] += x * Bi[q]
        for p in range(d):
            for q in range(p):
                A[p, q] = A[q, p]
        c = list(lu_solve(A, v))
        e = [abs(bi - fdot(Bi, c)) for Bi, bi in zip(B, b)]
        if best is None or max(e) < best[0]:
            best = max(e), c
        s = fsum(x * y for x, y in zip(w, e))
        w = [x * y / s * m for x, y in zip(w, e)]
    return best[1]


def monomials(c):
    a, p0, p1 = [mpf(0)] * len(c), [1], [0, 1]
    for k, ck in enumerate(c):
        q = p0 if k == 0 else p1
        if k >= 2:
            q = [0] + [2 * v for v in p1]
            for i, v in enumerate(p0):
                q[i] -= v
            p0, p1 = p1, q
        for i, v in enumerate(q):
            a[i] += ck * v
    return a


def fit(n):
    Y, J, H = mpf(end(n)), [], []
    for i in range(70):
        t = cos(pi * (2 * i + 1) / 140)
        y = Y * (1 + t) / 2
        g, e = g_e(n, y)
        J.append((t, g, abs(g) + abs(e)))
        H.append((t, h_fun(n, y), 1 / max(abs(g), abs(e))))
    return [[word(v) for v in monomials(lawson(R, d))] for R, d in ((J, NG), (H, NH))]


# ---- the kernel's integers

def add(a, b):
    if len(a) < len(b):
        a, b = b, a
    return [x + (b[i] if i < len(b) else 0) for i, x in enumerate(a)]


def smul(c, p):
    return [c * x for x in p]


def comp(s, b, a, p):
    q = []
    for d, c in enumerate(reversed(p)):
        q = add([c << (s * d)], add(smul(b, q), [0] + smul(a, q)))
    return q


def sup(u, v, p):
    return -(-l1(comp(S, u, v, p)) // 2**(S * (len(p) - 1)))


def l1(p):
    return sum(map(abs, p))


def dl(p):
    return sum(i * abs(c) for i, c in enumerate(p))


def aN(k):
    a = 0
    for j in range(k):
        a = (j + 1) * a + factorial(j)
    return a


def ser(Y, n, N):
    return [(-1)**k * (2**P * Y**k // (4**k * 2**n * factorial(k) * factorial(k + n))) for k in range(N)]


def ser_b(Y, n, N):
    F = factorial
    return [(-1)**k * (2**P * Y**k * (aN(k) * F(k + n) + aN(k + n) * F(k)) // (4**k * 2**n * (F(k) * F(k + n))**2))
            for k in range(N)]


def row(a):
    """The record of the certificate, as Lean."""
    n, G, H = a
    Y, F = end(n), factorial
    iG, iH = ([int(exact(w) * 2**P) for w in W] for W in (G, H))
    assert all((exact(w) * 2**P).denominator == 1 for w in G + H)

    def tail(m, N):
        return Y <= 2 * N * N and 4 * 2**P * Y**N <= 4**N * 2**m * F(N) * F(N + m - 1)
    N = next(N for N in range(1, 200) if tail(n, N) and tail(n + 1, N))
    A = ser(Y, n, N)
    E = add(smul(n, A), [0] + smul(-Y, ser(Y, n + 1, N)))
    K = add(smul(2**64, [2**P * 2**n * F(n - k - 1) * Y**k // (F(k) * 4**k) for k in range(n)]),
            [0] * n + smul(Y**n, add(smul(2 * GZ, A), smul(2**64, ser_b(Y, n, N)))))
    dG, dH = add(comp(0, -1, 2, iG), smul(-1, A)), add(smul(PZ, comp(0, -1, 2, iH)), K)
    eK = 2**64 * n + Y**n * (2 * (l1(A) + N + 1) + (2 * GZ + 2**64) * (N + 1))
    rG = 4 * l1(iG) // 2**48 + 6 * dl(iG) // 2**53 + 3
    rH = 8 * l1(iH) // 2**48 + 6 * dl(iH) // 2**53 + 3
    dA, dE, eH = N + 1, (n + Y) * (N + 1), l1(iH) + eK
    ms = [max(map(abs, g_e(n, mpf(Y) * i / 200))) * 2**P for i in range(201)]
    S1 = int(log(min(ms), 2)) - 18
    Sa, Sb = S1 - 25, int(2 * P + 38 - log(max(ms), 2)) - 10

    def up(x, s):
        return -(-x >> s)

    def cell(lo, v):
        u = lo + v

        def mid(p):
            return int(nint(mpf(sum(c * u**i << (S * (len(p) - 1 - i)) for i, c in enumerate(p))) / 2**(S * (len(p) - 1)) / 2**S1))
        cg, ce = mid(A), mid(E)
        rg, re = up(sup(u, v, add(A, [-cg << S1])), S1), up(sup(u, v, add(E, [-ce << S1])), S1)
        c = v, cg, rg, ce, re, up(sup(u, v, dG), Sa), up(sup(u, v, dH), Sb)
        xg, xe, yg, ye = abs(cg) << S1, abs(ce) << S1, (rg << S1) + dA, (re << S1) + dE
        mg, al = xg + yg, (c[5] << Sa) + dA + rG
        m, sn = max(mg, xe + ye), 2**(S * n)
        ok = 2**27 * (al + (mg + al) // 2**46 + 1) <= max(0, xg - yg) + max(0, xe - ye) and \
            2**27 * (3 * max((lo + 2 * v)**n * Y**n, sn) * (m * (al + 17 * (mg + al) // 2**36 + 1)) +
                     sn * (m * (((c[6] << Sb) + eH) // 2**65 + 1) + (11 * (m * rH) // 7 + 1))) <= 2**(2 * P) * sn
        return c if ok else None
    C, lo, v = [], 0, 128
    while lo < 2**S:
        v = min(2 * v, (2**S - lo) // 2)
        # an odd v makes the middle lo + v odd; an even one gives integers with equal low words, which the kernel hashes alike
        while not (c := cell(lo, v - 1 + v % 2)):
            v //= 2
            assert v > 0, f'order {n}: no cell at {lo}/{2**S}'
        C.append(c)
        lo += 2 * c[0]
    v = 1
    u = 2**(P + 60)
    ck = K[0] // u
    rk = up(sup(v, v, add(K, [-ck * u])), P + 60)
    bk = up(sup(v, v, dH), P + 40)
    lo = ck * u - rk * u - eK
    assert 8 * ((bk << P + 40) + eH) <= lo and 8 * 2**64 * rH <= lo, n
    assert rk * u + eK + 2 * 2**(P + 64) <= ck * u and 2**S <= 2 * v * 2**20, n
    h = max((2 * l1(p) * 2**(S * (len(p) - 1))).bit_length() for p in (A, E, dG, dH, K)) + 1
    cells = ',\n    '.join('⟨' + ', '.join(map(str, c)) + '⟩' for c in C)
    text = f'''def R{n} : RowC := ⟨{Y}, {P}, {N}, {S}, {h}, {S1}, {Sa}, {Sb}, {v}, {ck} * 2 ^ {P + 60}, {rk} * 2 ^ {P + 60},
    {bk} * 2 ^ {P + 40}, [
    {cells}]⟩

theorem ok{n} : rowOK {n} R{n} (gwT T {n - 2}) (hwT T {n - 2}) = true := by decide +kernel

theorem sc{n} : scOK {n} R{n}.Y (S.getD {n - 2} 0).toNat = true := by decide +kernel
'''
    return n, len(C), text


def main():
    with Pool(4) as pool:
        W = pool.map(fit, ORDERS)
        R = pool.map(row, [(n, *w) for n, w in zip(ORDERS, W)])
    T = [x for G, H in W for x in G + H]
    T += [0] * (512 - len(T))
    SC = [word(2.0 / end(n)) for n in ORDERS] + [0] * 2
    out = ROOT / 'Mathri/Special/BesselN/F32'

    def table(name, L):
        rows = [', '.join(f'0x{x:016x}#64' for x in L[i:i + 6]) for i in range(0, len(L), 6)]
        return f'def {name} : List (BitVec 64) :=\n  [' + ',\n   '.join(rows) + ']\n'
    data = f'''/-
Generated by `tools/gen/bessel/gen_bessel_n_rows.py`; do not edit.

The rows of `J_n` and `Y_n`, `2 ≤ n ≤ 15`, in binary32: `T` has the {NG} coefficients of `G` and the {NH} of `H` for each order, from
the entry `{NG + NH}·(n - 2)`; `S` has `2/Y`.
-/

namespace Mathri.Special.BesselN.F32.RowsData

{table('T', T)}
{table('S', SC)}
end Mathri.Special.BesselN.F32.RowsData
'''
    (out / 'RowsData.lean').write_text(as_module(data, lean=True), encoding='utf-8', newline='\n')
    cert = '''/-
Generated by `tools/gen/bessel/gen_bessel_n_rows.py`; do not edit.

The certificate of the rows of `Mathri.Special.BesselN.F32.RowsData` (`Mathri.Special.BesselN.F32.rowOK`).
-/
import Mathri.Special.BesselN.F32.RowsCell
import Mathri.Special.BesselN.F32.RowsData

namespace Mathri.Special.BesselN.F32.RowsCert

open Mathri.Special.BesselN.F32.RowsData

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

''' + '\n'.join(t for _, _, t in R) + '''
/-- **Every row.** -/
theorem rows : ∀ n, 2 ≤ n → n ≤ 15 → ∃ R, rowOK n R (gwT T (n - 2)) (hwT T (n - 2)) = true ∧
    scOK n R.Y (S.getD (n - 2) 0).toNat = true := by
  intro n h1 h2
  interval_cases n
''' + ''.join(f'  · exact ⟨R{n}, ok{n}, sc{n}⟩\n' for n in ORDERS) + '''
end Mathri.Special.BesselN.F32.RowsCert
'''
    (out / 'RowsCert.lean').write_text(as_module(cert), encoding='utf-8', newline='\n')
    print('cells:', ', '.join(f'{n}: {c}' for n, c, _ in R), '; Y:', [end(n) for n in ORDERS])


if __name__ == '__main__':
    main()
