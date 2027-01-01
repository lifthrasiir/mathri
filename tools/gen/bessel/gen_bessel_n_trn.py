#!/usr/bin/env python3
"""The tables of `jnf` and `ynf` in the transition region: `Mathri/Special/BesselN/F32/TrnData.lean` (the words, and the table of the
cube root) and `Trn[JY][0-7]Cert.lean` (the errors of the tables, checked by `Mathri.Special.BesselN.F32.tCellOK`).

With q = n^(-2/3), S = (x^2 - n^2) q^2 (-2.5344 <= S <= 4.6656), the function over K0*sqrt(q) is within 2^-28 A of the polynomial p in
a = (1250 S - L)/1125 and b = 25q/4 of `Mathri/Special/BesselN/TransData.lean`, 8 cells of S, A = |f| + 2|x f'| over the same factor.
Here p is cut to 64 terms t^i u^j, u = 2b - 1, i < 9, j < ROWS[i], on 4 cells (t = a - 1 or a) for J and 8 (t = 2a - 1) for Y, by
weighted least squares with Lawson's weights in binary64 (numpy).

The certificate: in a box of a grid of a and b, A >= w1 p + w2 (2/q') v for |w1|, |w2| <= 1, v = 2(1 + qS) dp/dS and q' the largest q
of the box; and EPS/2^40 times this form, less a reserve for the argument u and the rounding, exceeds the error of the 64 terms, in the
Bernstein coefficients of the box. Exact, in integers, as `tCellOK` does it.

Usage: gen_bessel_n_trn.py [HEADER]   (HEADER: also the tables for a C prototype). About a minute.
"""
import re
import struct
import sys
from fractions import Fraction as Fr
from math import comb
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from mpmath import mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

ROOT = Path(__file__).resolve().parents[3]
ROWS = [10, 10, 9, 8, 8, 7, 6, 4, 2]
CELLS = {'J': 4, 'Y': 8}
EPS = 5000     # in 2^-40
W4 = [(x, y) for x in range(-4, 5) for y in range(-4, 5) if max(abs(x), abs(y)) == 4]
PV = np.polynomial.polynomial
CV = np.polynomial.chebyshev


def matrices():
    s = (ROOT / 'Mathri/Special/BesselN/TransData.lean').read_text(encoding='utf-8')
    M = {}
    for y in 'JY':
        for c in range(8):
            m = re.search(rf'def t{y}{c} : List \(List ℤ\) :=\s*(\[\[.*?\]\])', s, re.S)
            M[y, c] = [[int(v) for v in r.split(',')] for r in re.findall(r'\[([^\[\]]*)\]', m.group(1))]
    return M


MAT = matrices()


def left(c):
    return 1125 * c - 3168


# ---- polynomials in a, b with integer coefficients, as lists of rows
def d_a(M):
    return [[i * x for x in r] for i, r in enumerate(M)][1:]


def mul_ab(M, A, B, C, D):
    """(A + B a + C b + D a b) M"""
    n, m = len(M), len(M[0])
    R = [[0] * (m + 1) for _ in range(n + 1)]
    for i, r in enumerate(M):
        for j, x in enumerate(r):
            R[i][j] += A * x
            R[i + 1][j] += B * x
            R[i][j + 1] += C * x
            R[i + 1][j + 1] += D * x
    return R


def v_mat(c):
    """140625 v, v = 2(1 + qS) dp/dS, as `vM`"""
    return mul_ab(d_a(MAT[c]), 312500, 0, 40 * left(c[1]), 45000)


def bern1(p, lo, hi, D):
    """((hi - lo) D)^(len p) p(x)/((hi-lo) D) on [lo, hi]/D as a form in hi - D x and D x - lo: `bern`"""
    h, s = [], [1]
    for c in reversed(p):
        q = [0]
        for x in h:
            q[-1] += lo * x
            q.append(hi * x)
        h = [c * x + y for x, y in zip(s, q)]
        t = [0]
        for x in s:
            t[-1] += D * x
            t.append(D * x)
        s = t
    return h


def box(M, a0, a1, Da, b0, b1, Db):
    R = [bern1(r, b0, b1, Db) for r in M]
    return [bern1([r[j] for r in R], a0, a1, Da) for j in range(len(R[0]))]


def pad(M, n, m):
    return [(M[i] if i < len(M) else []) + [0] * (m - (len(M[i]) if i < len(M) else 0)) for i in range(n)]


# ---- the fit
def place(y, c):
    """the cell of the program with the cell c of p, and t = (k a + l): k, l"""
    return (c // 2, 1, -1 if c % 2 == 0 else 0) if y == 'J' else (c, 2, -1)


def val(M, a, b):
    return PV.polyval2d(a, b, np.array([[float(x) for x in r] for r in M]) / 2**50)


def cheb(l, h, n):
    return (l + h) / 2 + (h - l) / 2 * np.cos(np.pi * (np.arange(n) + .5) / n)


def weights(y, c, nS, nq, pts):
    """for each box the weights with the largest least value of the form"""
    out = []
    V = v_mat((y, c))
    for s in range(nS):
        for r in range(nq):
            a, b = [v.ravel() for v in np.meshgrid(cheb(s / nS, (s + 1) / nS, pts[0]), cheb(r / nq, (r + 1) / nq, pts[1]))]
            f, v = val(MAT[y, c], a, b), val(V, a, b) / 140625
            F = [x1 / 4 * f + x2 / 4 * 12.5 * nq / (r + 1) * v for x1, x2 in W4]
            j = max(range(len(W4)), key=lambda j: F[j].min())
            out.append((W4[j], a, b, f, F[j]))
    return out


def fit(args):
    y, i = args
    T, U, F, A = [], [], [], []
    for c in range(8):
        k, m, l = place(y, c)
        if k == i:
            for _, a, b, f, w in weights(y, c, 4, 4, (10, 8)):
                T.append(m * a + l), U.append(2 * b - 1), F.append(f), A.append(w)
    t, u, f, A = map(np.concatenate, (T, U, F, A))
    assert A.min() > 0
    idx = [(m, j) for m, r in enumerate(ROWS) for j in range(r)]
    ct, cu = CV.chebvander(t, len(ROWS)), CV.chebvander(u, max(ROWS))
    B, z = np.stack([ct[:, m] * cu[:, j] for m, j in idx], 1) / A[:, None], f / A
    w, best = np.ones_like(z), 9.0
    for _ in range(40):
        c = np.linalg.lstsq(B * np.sqrt(w)[:, None], z * np.sqrt(w), rcond=None)[0]
        e = np.abs(B @ c - z)
        if e.max() < best:
            best, bc = e.max(), c
        w = w * (e / e.max() + 1e-3)
        w /= w.mean()
    C = np.zeros((len(ROWS), max(ROWS)))
    for (m, j), x in zip(idx, bc):
        C[m, j] = x
    # to powers
    C = np.array([CV.cheb2poly(np.append(r, 0.))[:1].tolist() + CV.cheb2poly(np.append(r, 1e-300))[1:max(ROWS)].tolist() for r in C])
    C = np.array([(CV.cheb2poly(np.append(r, 1e-300)).tolist() + [0.] * 9)[:len(ROWS)] for r in C.T]).T
    return best, [float(C[m, j]) * 2.0**m for m, j in idx]     # in t/2


def bits(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def ints(ws, e):
    """the rows of the 64 numbers times 2^e, exact"""
    out, k = [], 0
    for r in ROWS:
        row = []
        for x in ws[k:k + r]:
            n, d = x.as_integer_ratio()
            assert (n << e) % d == 0, x
            row.append((n << e) // d)
        out.append(row)
        k += r
    return out


def diff(ws, y, c):
    """2^78 (P - p) in a, b, each coefficient rounded down (`flM (dfM ..)`), and the reserve (as in `tCellOK`)"""
    _, k, l = place(y, c)
    N = ints(ws, 120)
    m = max(ROWS)
    lip = 0
    for r in reversed(N):
        lip = sum(j * abs(x) for j, x in enumerate(r)) + lip // 2 + 1
    N = pad(N, len(N), m)
    # u = 2b - 1, t = (k a + l)/2; times 2^8
    R = [[sum(r[j] * comb(j, i) * 2**i * (-1)**(j - i) for j in range(i, m)) for i in range(m)] for r in N]
    n = len(R)
    C = [[sum(R[j][h] * 2**(n - 1 - j) * comb(j, i) * k**i * l**(j - i) for j in range(i, n)) for h in range(m)] for i in range(n)]
    Z = MAT[y, c]
    n, mm = max(len(C), len(Z)), max(m, max(map(len, Z)))
    C, Z = pad(C, n, mm), pad(Z, n, mm)
    return [[(x - (z << 78)) >> 50 for x, z in zip(p, q)] for p, q in zip(C, Z)], lip // 2**63 + 1 + 2**51


def size(y, c):
    """the shape of the matrices of the check"""
    Z = MAT[y, c]
    return max(len(Z) + 1, len(ROWS)), max(max(map(len, Z)) + 1, max(ROWS))


def forms(y, c, r, nq, x1, x2, kap):
    """`fmM`"""
    Z, V = MAT[y, c], v_mat((y, c))
    n, m = size(y, c)
    Z, V = pad(Z, n, m), pad(V, n, m)
    F = [[EPS * (11250 * (r + 1) * x1 * z + nq * x2 * v) for z, v in zip(p, q)] for p, q in zip(Z, V)]
    F[0][0] -= 45000 * (r + 1) * kap
    return F


def certify(args):
    y, c, ws = args
    D0, kap = diff(ws, y, c)
    n, m = size(y, c)
    D0 = pad(D0, n, m)
    for nS, nq in ((1, 1), (3, 1), (3, 3), (5, 3), (5, 5), (7, 5), (7, 7), (9, 7), (11, 7), (13, 7)):   # odd: the kernel is slow with multiples of 2^64
        W = [w[0] for w in weights(y, c, nS, nq, (12, 9))]
        if all(45000 * (r + 1) * 4096 * abs(d) <= f for s in range(nS) for r in range(nq)
               for p, q in zip(box(forms(y, c, r, nq, *W[s * nq + r], kap), s, s + 1, nS, r, r + 1, nq), box(D0, s, s + 1, nS, r, r + 1, nq))
               for f, d in zip(p, q)):
            return nS, nq, W
    raise SystemExit(f'no certificate for {y} {c}')


def cbrt_table():
    """n^(-1/3) = C p(n R - 1): R and C by the exponent and two more bits, |n R - 1| <= 1/9, and p, degree 7, relatively"""
    x = np.cos(np.pi * (np.arange(300) + .5) / 300) / 9
    f = (1 + x)**(-1 / 3)
    B, w, b = CV.chebvander(9 * x, 7) / f[:, None], np.ones(300), 9
    for _ in range(80):
        c = np.linalg.lstsq(B * np.sqrt(w)[:, None], np.sqrt(w), rcond=None)[0]
        e = abs(B @ c - 1)
        if e.max() < b:
            b, bc = e.max(), c
        w *= e / e.max() + 1e-4
        w /= w.mean()
    T = []
    for k in range(128):        # the exponent field modulo 32, two bits
        e, m = (k // 4 + 1) % 32, 1 + (k % 4) / 4
        r = Fr(8) / Fr(int(8 * m) + 1) / 2**e
        T += [r.numerator / r.denominator, float(mp.cbrt(mp.mpf(r.numerator / r.denominator)))]
    return b, T, [float(v * 9.0**i) for i, v in enumerate(CV.cheb2poly(bc))]


def main():
    with Pool(4) as pool:
        keys = [(y, i) for y in 'JY' for i in range(CELLS[y])]
        T = dict(zip(keys, pool.map(fit, keys, 1)))
        for k in keys:
            print(*k, '%.2f' % np.log2(T[k][0]), flush=True)
        jobs = [(y, c, T[y, place(y, c)[0]][1]) for y in 'JY' for c in range(8)]
        C = {}
        for (y, c, _), r in zip(jobs, pool.imap(certify, jobs, 1)):
            print(y, c, r and r[:2], flush=True)
            C[y, c] = r
    b, root, cb = cbrt_table()
    print('cube root %.2f' % np.log2(b))
    tab = {y: [x for i in range(CELLS[y]) for x in T[y, i][1]] for y in 'JY'}
    if len(sys.argv) > 1:
        f = lambda L: '{' + ','.join(float(x).hex() for x in L) + '}'
        Path(sys.argv[1]).write_text(''.join(f'static const double {n}[]={f(L)};\n' for n, L in
                                             (('TNJ', tab['J']), ('TNY', tab['Y']), ('TNR', root), ('TNC', cb))))
    out = ROOT / 'Mathri/Special/BesselN/F32'

    def table(name, doc, L):
        rows = [', '.join(f'0x{bits(x):016x}#64' for x in L[i:i + 6]) for i in range(0, len(L), 6)]
        return f'/-- {doc} -/\ndef {name} : List (BitVec 64) :=\n  [' + ',\n   '.join(rows) + ']\n'
    data = f'''/-
Generated by `tools/gen/bessel/gen_bessel_n_trn.py`; do not edit.

The binary32 `J_n` and `Y_n` in the transition region: 64 coefficients for each cell of `S` (10, 10, 9, 8, 8, 7, 6, 4 and 2 for the powers
of the place in the cell), and the cube root.
-/

namespace Mathri.Special.BesselN.F32.TrnData

{table('NJ', 'For `J_n`, 4 cells.', tab['J'])}
{table('NY', 'For `Y_n`, 8 cells.', tab['Y'])}
{table('CB', '`R` near `1/n` and `R^(1/3)`, by the last 5 bits of the exponent field of `n` and the next two bits.', root)}
/-- `(1 + t)^(-1/3)`, `|t| ≤ 1/9`. -/
def cbW : List Nat :=
  [{', '.join(f'0x{bits(x):016x}' for x in cb)}]

end Mathri.Special.BesselN.F32.TrnData
'''
    (out / 'TrnData.lean').write_text(as_module(data, lean=True), encoding='utf-8', newline='\n')
    for y in 'JY':
        for c in range(8):
            i, k, l = place(y, c)
            nS, nq, W = C[y, c]
            n, m = size(y, c)
            G = ',\n    '.join('[' + ', '.join(f'({a}, {b})' for a, b in W[s * nq:(s + 1) * nq]) + ']' for s in range(nS))
            text = f'''/-
Generated by `tools/gen/bessel/gen_bessel_n_trn.py`; do not edit.

The certificate of the cell {i} of the table of `{y}_n` against the cell {c} of `Mathri.Special.BesselN.trans_{y.lower()}`
(`Mathri.Special.BesselN.F32.tCellOK`), on {nS} x {nq} boxes.
-/
import Mathri.Special.BesselN.TransData
import Mathri.Special.BesselN.F32.TrnCell
import Mathri.Special.BesselN.F32.TrnData

namespace Mathri.Special.BesselN.F32.Trn{y}{c}Cert

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem ok : tCellOK {n} {m} ({l}) {k} ({left(c)}) t{y}{c} (cw64 TrnData.N{y} {i}) {nq}
   [{G}] = true := by decide +kernel

end Mathri.Special.BesselN.F32.Trn{y}{c}Cert
'''
            (out / f'Trn{y}{c}Cert.lean').write_text(as_module(text), encoding='utf-8', newline='\n')


if __name__ == '__main__':
    main()
