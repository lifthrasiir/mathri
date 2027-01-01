#!/usr/bin/env python3
"""
Mathri/Special/BesselJV/RowCmp<k>.lean: the program's tables of G and H (F32/Data.lean) against row k of J_v and Y_v, with bounds of the functions on a grid of
a = 16y/N, s = 2|mu| (Mathri.Special.BesselJV.SmallCmp). Reads BaseData.lean, Row*.lean and F32/Data.lean, exact arithmetic.
Usage: gen_bessel_jv_cmp.py [k...]
"""
import os
import re
import struct
import sys
from fractions import Fraction as F
from math import comb, exp, factorial, lcm, log

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from gen_bessel_jv_base import OUT as BASE, fmt  # noqa: E402
from gen_bessel_jv_tab import cell  # noqa: E402
from leanmod import as_module  # noqa: E402

DIR = os.path.dirname(BASE)
GRID_S = [0, 4, 8, 11, 13, 15]
GRID_E = [0, 1, 3, 6, 8, 10, 12, 13, 14, 15]
EPS = F(19, 20) / 2**25


def rd(name):
    with open(os.path.join(DIR, name), encoding="utf-8") as f:
        return f.read()


def ceil(q):
    return -((-q.numerator) // q.denominator)


def lists(text):
    return {t[1]: [int(x) for x in t[2].split(",")] for t in re.finditer(r"def (\w+) : List ℤ := \[(.*?)\]\n", text)}


def row(k):
    t = rd("Row%d.lean" % k)
    h = lists(t)
    e = [int(x) for x in re.findall(r"\(h\d+, (\d+)\)", re.search(r"def row : .*", t).group(0))]
    return [(h["h%d" % j], e[j]) for j in range(len(e))]


def dyad(w):
    "the word of a binary64 times 2^120"
    v = F(struct.unpack("<d", struct.pack("<Q", w))[0]) * 2**120
    assert v.denominator == 1
    return int(v)


def table(name, i):
    return [[dyad(w) for w in r] for r in cell(name, i)]


def m_lin(M, c0, c1, c2):
    "(c0 + c1 a + c2 b) M, rows by a"
    R = {}
    for i, r in enumerate(M):
        for j, x in enumerate(r):
            for (p, q), c in (((i, j), c0), ((i + 1, j), c1), ((i, j + 1), c2)):
                if c * x:
                    R[p, q] = R.get((p, q), 0) + c * x
    return R


def m_add(*Rs):
    R = {}
    for s, A in Rs:
        for key, x in (A.items() if isinstance(A, dict) else (((i, j), x) for i, r in enumerate(A) for j, x in enumerate(r))):
            R[key] = R.get(key, 0) + s * x
    return R


def shp(R, n=26, k=21):
    assert all(i < n and j < k for i, j in R)
    return [[R.get((i, j), 0) for j in range(k)] for i in range(n)]


def comp(N, w0, w1, A, t0, t1, B, m):
    "A^(n-1) B^(m-1) N((w0 + w1 a)/A, (t0 + t1 b)/B), n the rows of N"
    def cmpl(p, q0, q1, D, n):
        r = [0] * n
        pw = [1]
        for i in range(n):
            c = p[i] if i < len(p) else 0
            for j, x in enumerate(pw):
                r[j] += c * x * D**(n - 1 - i)
            pw = [(pw[j] if j < len(pw) else 0) * q0 + (pw[j - 1] if j else 0) * q1 for j in range(len(pw) + 1)]
        return r
    rows = [cmpl(r, t0, t1, B, m) for r in N]
    cols = [cmpl(list(c), w0, w1, A, len(N)) for c in zip(*rows)]
    return [list(r) for r in zip(*cols)]


def bern_rows(M, lo, hi, D):
    "Bernstein coefficients in the row variable, times D^n L"
    n = len(M[0]) - 1
    L = lcm(*[comb(n, i) for i in range(n + 1)])
    T = [[0] * (n + 1) for _ in range(n + 1)]
    for i in range(n + 1):           # b^i = ((lo + (hi - lo) t)/D)^i
        for j in range(i + 1):
            T[i][j] = comb(i, j) * lo**(i - j) * (hi - lo)**j * D**(n - i)
    V = [[sum(T[i][j] * (comb(q, j) * L // comb(n, j)) for j in range(min(i, q) + 1)) for q in range(n + 1)] for i in range(n + 1)]
    return [[sum(r[i] * V[i][q] for i in range(n + 1)) for q in range(n + 1)] for r in M], D**n * L


def bounds(M, S, E, D):
    out = []
    for l2, h2 in zip(S, S[1:]):
        B, d2 = bern_rows(M, l2, h2, D)
        C = [list(c) for c in zip(*B)]
        row_ = []
        for l1, h1 in zip(E, E[1:]):
            X, d1 = bern_rows(C, l1, h1, D)
            row_.append(-(-max(abs(x) for r in X for x in r) // (d1 * d2)))
        out.append(row_)
    return out


def ln_u(z, n=9):
    if n == 0:
        return z
    if z > F(3, 2):
        return F(6932, 10000) + ln_u(z / 2, n - 1)
    return (z - 1 / z) / 2 if z >= 1 else F(0)


def q_of(m, p, nu, y0, y1):
    q = [F(0)]
    if y1 > 1:
        q.append(y1**m * ln_u(y1) * (1 / (1 - nu * ln_u(y1) / 32))**32)
    if y0 < 1:
        c = []
        if p > 0:
            c.append(F(368, 1000) / p)
        if y0 > 0:
            c.append(ln_u(1 / y0))
        q.append(min(c))
    return F(ceil(max(q) * 1024), 1024)


def j_e(m, Y, I):
    return sum(F(2 * (m + i) + 1, 2**48 * factorial(i) * factorial(m + i)) * Y**i for i in range(I)) + F(4 * (m + I + 1), factorial(I) * factorial(m + I)) * Y**I


def row_e(m, Y, L):
    s = F(0)
    for j, (h, e) in enumerate(L):
        if j >= m:
            c = (F(2**e, 2**144 * 16**j) + F(8, 2**50) + F(2 * j + 1, 2**48) + F(2 * (j - m) + 1, 2**48)) / (factorial(j - m) * factorial(j))
        else:
            c = (F(2**e, 2**144 * 16**j * 2**(m - j)) + F(factorial(m - j), 2**48)) / factorial(j)
        s += (c + F(sum(map(abs, h)), 2**48 * 16**j * 2**53)) * Y**j
    n = len(L)
    return s + F(16 * (n + 1), factorial(n - m) * factorial(n)) * Y**n


def up(q, bits):
    "a short rational above q"
    k = 0
    while q * 2**k < 2**bits:
        k += 1
    return F(ceil(q * 2**k), 2**k)


def rnd(n, d):
    return (2 * n + d) // (2 * d)


def make(k, grid_s=None, grid_e=None, D=15):
    base = lists(rd("BaseData.lean"))
    m, sg = (k + 1) // 2, 1 if k % 2 == 0 else -1
    N = (k + 1)**2 + 136
    Y = F(N, 16)
    gp = [base["gam%s%d" % ("P" if sg > 0 else "M", j)] for j in range(41)]
    S = grid_s or GRID_S
    E = grid_e or GRID_E
    if k == 0:
        D, S, E = 315, [21 * x for x in S], [1, 3] + [21 * x for x in E[1:]]
    L = row(k)
    k1 = k + 2 if k < 2 else k - 2
    m1 = m + 1 if k < 2 else m - 1
    L1 = row(k1)
    I = 24

    def jm(m):
        out = []
        for j in range(I):
            c = 16**j * 2**8 * factorial(j) * factorial(m + j)
            out.append([rnd((-N)**j * x, c) for x in gp[m + j]])
        return out

    def hm(L):
        return [[rnd((-N)**j * x, 256**j) for x in h] for j, (h, e) in enumerate(L)]
    J, J1, H, H1 = jm(m), jm(m + 1), hm(L), hm(L1)
    ys = [Y * x / D for x in E[1:]]
    er = [[up(f(y), 12) for y in ys] for f in (
        lambda y: F(10 * I, 2**64) + j_e(m, y, I), lambda y: F(10 * I, 2**64) + j_e(m + 1, y, I),
        lambda y: F(10 * len(L), 2**48) + row_e(m, y, L), lambda y: F(10 * len(L1), 2**48) + row_e(m1, y, L1))]
    jd = m_add((1, m_lin(J, 8 * m, 0, 4 * sg)), (-1, m_lin(J1, 0, N, 0)))
    hd = m_add((1, m_lin(H, 8 * m, 0, 4 * sg)), (1, m_lin(H1, 16, 0, 0) if k < 2 else m_lin(H1, 0, N, 0)))
    gi, gd = (0, 43) if k < 6 else (1, 70)
    NG, NH = table("G", gi), table("H", k)
    tr = lambda M: [[M[i][j] if j < len(M[i]) else 0 for i in range(len(M))] for j in range(16)]  # noqa: E731
    fg = (2 * gd)**15 * 3**(len(NG) - 1)
    dg = m_add((1, comp(tr(NG), -2 * gd, N, 2 * gd, 2 * m - 3 * (2 * gi + 1), sg, 3, len(NG))), (-fg * 2**56, J))
    dh = m_add((1, comp(tr(NH), -1, 2, 1, 4 * m - 2 * k - 1, 2 * sg, 1, len(NH))), (-(-1)**m * 2**72, H))
    # the comparisons without their common power of 2
    tw = [min((x & -x).bit_length() - 1 for x in d.values() if x) for d in (dg, dh)]
    dg, dh = [{key: x >> t for key, x in d.items()} for d, t in zip((dg, dh), tw)]
    R = [bounds(shp(x if isinstance(x, dict) else m_add((1, x))), S, E, D) for x in (J, jd, H, hd, dg, dh)]
    bg, bh = [F(ceil(F(sum(abs(x) for r in T for x in r), 2**120)), 2**44) for T in (NG, NH)]
    QT, worst, big = [], (0,), 0
    half = m + F(1, 2)
    for i in range(len(S) - 1):
        qs = []
        for j in range(len(E) - 1):
            p = F(m) if sg > 0 else m - F(S[i + 1], 2 * D)
            Q = q_of(m, p, F(S[i + 1], 2 * D) if sg > 0 else F(0), Y * E[j] / D, Y * E[j + 1] / D)
            assert Q >= F(1, 16)
            qs.append(Q)
            q = F(31831, 100000) * Q
            e = [x[j] for x in er]
            rj = F(R[0][i][j], 2**64) + e[0]
            rjd = F(R[1][i][j], 2**67) + half * e[0] + 2 * ys[j] * e[1]
            rh = F(R[2][i][j], 2**48) + e[2] + q * rj
            rhd = F(R[3][i][j], 2**51) + half * e[2] + (2 if k < 2 else 2 * ys[j]) * e[3] + q * rjd
            mj, my = max(rjd, rj / 2), max(rhd, rh / 2)
            dG = F(R[4][i][j] * 2**tw[0], fg * 2**120) + e[0]
            dH = F(R[5][i][j] * 2**tw[1], 2**120) + e[2]
            tG, tY = dG + bg, dH + bh + q * (dG + bg) + F(3, 2) * Q * rj / 2**33
            w = F(15708, 10000) * max(mj * tY + my * tG + 7 * mj * my / 2**35, ((mj + rj) * tY + (my + rh) * tG + 21 * mj * my / 2**35) / 2)
            worst = max(worst, (w, i, j, float(mj), float(my), log(dH, 2), log(dG, 2)))
            big = max(big, mj * my)
        QT.append(qs)
    print("row %2d: worst 2^%.2f (%.1f%%) at s cell %d, y cell %d: m_J %.3g m_Y %.3g dH 2^%.1f dG 2^%.1f" % (
        k, log(worst[0], 2), 100 * float(worst[0]) * 2**25, *worst[1:]), flush=True)
    print("        m_J*m_Y at most %.4g" % big, flush=True)
    if worst[0] > EPS:
        raise SystemExit("row %d: too much" % k)
    q = lambda x: str(x.numerator) if x.denominator == 1 else "%d / %d" % (x.numerator, x.denominator)  # noqa: E731
    # the bounds need not be sharp: 24 bits. They are odd, as the kernel is slow with many multiples of 2^64 (they seem to share a hash)
    R = [[[((x >> max(0, x.bit_length() - 24)) + 1 << max(0, x.bit_length() - 24)) | 1 for x in r] for r in T] for T in R]
    s = "/-\nGenerated by `tools/gen/bessel/gen_bessel_jv_cmp.py`; do not edit.\n\nThe tables of `G` and `H` against `J_v` and `Y_v`, row %d: `v = %d %s s/2`.\n-/\n" % (k, m, "+" if sg > 0 else "-")
    s += "import Mathri.Special.BesselJV.SmallCmp\nimport Mathri.Special.BesselJV.F32.Tab\nimport Mathri.Special.BesselJV.Row%d\nimport Mathri.Special.BesselJV.Row%d\nimport Mathri.Special.BesselJV.Base\n\n" % (k, k1)
    s += "namespace Mathri.Special.BesselJV.RowCmp%d\n\n" % k
    mat = lambda M: "[" + ",\n  ".join(fmt(r) for r in M) + "]"  # noqa: E731
    tabn = lambda T: "[" + ", ".join("[" + ", ".join(map(str, r)) + "]" for r in T) + "]"  # noqa: E731
    s += "set_option maxRecDepth 100000 in\ndef c : RowC where\n  k := %d\n  m := %d\n  σ := %d\n  D := %d\n  S := %s\n  E := %s\n" % (k, m, sg, D, fmt(S), fmt(E))
    for nm, M in (("JM", J), ("J1", J1), ("HM", H), ("H1", H1)):
        s += "  %s := %s\n" % (nm, mat(M))
    for nm, T in zip(("RJ", "RJD", "RH", "RHD", "RG", "RP"), R):
        if nm in ("RG", "RP"):
            s += "  %s := %d\n" % (("tG", tw[0]) if nm == "RG" else ("tH", tw[1]))
        s += "  %s := %s\n" % (nm, tabn(T))
    s += "  QT := %s\n" % ("[" + ", ".join("[" + ", ".join(q(x) for x in r) + "]" for r in QT) + "]")
    for nm, x in zip(("eJ", "eJ1", "eH", "eH1"), er):
        s += "  %s := [%s]\n" % (nm, ", ".join(map(q, x)))
    s += "  bG := %s\n  bH := %s\n" % (q(bg), q(bh))
    for nm, M in (("NG", NG), ("NH", NH)):
        s += "\ndef %s : List (List ℤ) := %s\n" % (nm, mat(M))
    P = "gamP" if sg > 0 else "gamM"
    ck = [("eG", "F32.nG %d = NG" % gi), ("eH", "F32.nH %d = NH" % k), ("A", "c.okA %s Row%d.row Row%d.row NG NH = true" % (P, k, k1)), ("B", "c.okB %d Row%d.row = true" % (m1, k1)),
          ("k1", "jOKm %s c.m c.N c.JM = true" % P), ("k2", "jOKm %s (c.m + 1) c.N c.J1 = true" % P), ("k3", "hOKm c.N Row%d.row c.HM = true" % k),
          ("k4", "hOKm c.N Row%d.row c.H1 = true" % k1)] + [
              ("b%d" % (n + 1), "%s 20 c.D c.S c.E c.%s %s = true" % ("bxS c.t%s" % "GH"[n - 4] if n > 3 else "bxG", r, x)) for n, (r, x) in enumerate((
                  ("RJ", "(shp 26 21 c.JM)"), ("RJD", "c.jd"), ("RH", "(shp 26 21 c.HM)"), ("RHD", "c.hd"), ("RG", "(c.dg NG)"), ("RP", "(c.dh NH)")))] + [
              ("F", "c.finOK NG (%s) = true" % q(EPS))]
    s += "\n"
    for nm, x in ck:
        s += "private theorem %s : %s := by decide +kernel\n" % (nm, x)
    side = "fun s h0 h1 => by rw [show ((c.σ : ℤ) : ℝ) * s / 2 = %ss / 2%s by rw [show c.σ = %d from rfl]; push_cast; ring]; exact %s h0 h1" % (
        ("", "", 1, "side_pos") if sg > 0 else ("-(", ")", -1, "side_neg"))
    s += """
theorem out {s x : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hx : 0 < x) (y0 : %s ≤ x ^ 2 / 4) (y1 : x ^ 2 / 4 ≤ %s) :
    RowAt %d %d %d %d (F32.nG %d) (F32.nH %d) (%s : ℚ) (%s : ℚ) (%s : ℚ) (%ss / 2%s) x := by
  rw [eG, eH]
  have h := row_out (c := c) (%s) (%s) A B Row%d.row_ok Row%d.row_ok k1 k2 k3 k4 b1 b2 b3 b4 b5 b6 F s0 s1 hx
    (le_trans (le_of_eq (by rw [show c.yE 0 = %s by decide +kernel]; push_cast; ring)) y0)
    (le_trans y1 (le_of_eq (by rw [show c.Y = %s by decide +kernel]; push_cast; ring)))
  rwa [show ((c.σ : ℤ) : ℝ) * s / 2 = %ss / 2%s by rw [show c.σ = %d from rfl]; push_cast; ring] at h

end Mathri.Special.BesselJV.RowCmp%d
""" % (q(Y * E[0] / D), q(Y), m, k, gi, gd, gi, k, q(bg), q(bh), q(EPS), "" if sg > 0 else "-(", "" if sg > 0 else ")", side, ".inl rfl" if sg > 0 else ".inr rfl", k, k1,
       q(Y * E[0] / D), q(Y), "" if sg > 0 else "-(", "" if sg > 0 else ")", sg, k)
    with open(os.path.join(DIR, "RowCmp%d.lean" % k), "w", encoding="utf-8", newline="\n") as f:
        f.write(as_module(s))


def low():
    "RowLow: row 0 at x^2/4 <= 137/5040 (the first edge of RowCmp0)"
    base = lists(rd("BaseData.lean"))
    k, m, N, D, E, I = 0, 0, 137, 315, [0, 1], 24
    S = [21 * x for x in range(16)]
    y = F(N, 16 * D)
    L = row(0)
    J = [[rnd((-N)**j * x, 16**j * 2**8 * factorial(j)**2) for x in base["gamP%d" % j]] for j in range(I)]
    H = [[rnd((-N)**j * x, 256**j) for x in h] for j, (h, e) in enumerate(L)]
    eJ, eH = up(F(10 * I, 2**64) + j_e(0, y, I), 12), up(F(10 * len(L), 2**48) + row_e(0, y, L), 12)
    NG, NH = table("G", 0), table("H", 0)
    tr = lambda M: [[M[i][j] if j < len(M[i]) else 0 for i in range(len(M))] for j in range(16)]  # noqa: E731
    fg = 86**15 * 3**(len(NG) - 1)
    d = [m_add((1, comp(tr(NG), -86, N, 86, -3, 1, 3, len(NG))), (-fg * 2**56, J)), m_add((1, comp(tr(NH), -1, 2, 1, -1, 2, 1, len(NH))), (-2**72, H))]
    tw = [min((x & -x).bit_length() - 1 for x in t.values() if x) for t in d]
    R = [bounds(shp({key: x >> t for key, x in M.items()}), S, E, D) for M, t in zip(d, tw)]
    R = [[[((x >> max(0, x.bit_length() - 24)) + 1 << max(0, x.bit_length() - 24)) | 1 for x in r] for r in T] for T in R]
    g = up(max(F(r[0] * 2**tw[0], fg * 2**120) for r in R[0]) + eJ, 12)
    h = up(max(F(r[0] * 2**tw[1], 2**120) for r in R[1]) + eH, 12)
    e = up(max(g * F(25, 23), (h + F(77, 100) * g) * F(25, 6) + F(6, 5) * g), 12)
    print("low: dG 2^%.2f dH 2^%.2f, relative 2^%.2f; four times it is %.1f%% of 2^-25" % (log(g, 2), log(h, 2), log(e, 2), 400 * float(e) * 2**25))
    if 4 * e > F(3, 5) / 2**25:
        raise SystemExit("low: too much")
    q = lambda x: str(x.numerator) if x.denominator == 1 else "%d / %d" % (x.numerator, x.denominator)  # noqa: E731
    mat = lambda M: "[" + ",\n  ".join(fmt(r) for r in M) + "]"  # noqa: E731
    tabn = lambda T: "[" + ", ".join("[" + ", ".join(map(str, r)) + "]" for r in T) + "]"  # noqa: E731
    s = "/-\nGenerated by `tools/gen/bessel/gen_bessel_jv_cmp.py`; do not edit.\n\nThe tables of `G` and `H`, row 0, against `J_v` and `Y_v` down to `x = 0`: `v = s/2`, `x²/4 ≤ 137/5040`.\n-/\n"
    s += "import Mathri.Special.BesselJV.LowAt\nimport Mathri.Special.BesselJV.F32.Tab\nimport Mathri.Special.BesselJV.Row0\nimport Mathri.Special.BesselJV.Base\n\n"
    s += "namespace Mathri.Special.BesselJV.RowLow\n\nopen Mathri.Special.BesselN Mathri.Special.BesselV\n\nset_option maxRecDepth 100000 in\ndef c : RowC where\n  k := 0\n  m := 0\n  σ := 1\n  D := %d\n  S := %s\n  E := %s\n" % (D, fmt(S), fmt(E))
    s += "  JM := %s\n  HM := %s\n" % (mat(J), mat(H))
    for nm in "J1 H1 RJ RJD RH RHD QT eJ1 eH1".split():
        s += "  %s := []\n" % nm
    s += "  tG := %d\n  RG := %s\n  tH := %d\n  RP := %s\n  eJ := [%s]\n  eH := [%s]\n  bG := 0\n  bH := 0\n" % (tw[0], tabn(R[0]), tw[1], tabn(R[1]), q(eJ), q(eH))
    for nm, M in (("NG", NG), ("NH", NH)):
        s += "\ndef %s : List (List ℤ) := %s\n" % (nm, mat(M))
    s += "\n"
    for nm, x in (("eG", "F32.nG 0 = NG"), ("eH", "F32.nH 0 = NH"), ("A", "c.lowOK gamP Row0.row NG NH (%s) (%s) = true" % (q(g), q(h))),
                  ("k1", "jOKm gamP c.m c.N c.JM = true"), ("k3", "hOKm c.N Row0.row c.HM = true"),
                  ("b5", "bxS c.tG 20 c.D c.S c.E c.RG (c.dg NG) = true"), ("b6", "bxS c.tH 20 c.D c.S c.E c.RP (c.dh NH) = true")):
        s += "private theorem %s : %s := by decide +kernel\n" % (nm, x)
    s += """
theorem out {s x : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hx : 0 < x) (y1 : x ^ 2 / 4 ≤ 137 / 5040) :
    |ev2 (2 / 3 * (s / 2) - 1) (8 / 43 * (x ^ 2 / 4) - 1) (F32.nG 0) / 2 ^ 120 - jh 0 (s / 2) x| ≤ %s * jh 0 (s / 2) x ∧
      |ev2 (4 * (s / 2) - 1) (32 / 137 * (x ^ 2 / 4) - 1) (F32.nH 0) / 2 ^ 120 +
          qh 0 (s / 2) (x / 2) * (ev2 (2 / 3 * (s / 2) - 1) (8 / 43 * (x ^ 2 / 4) - 1) (F32.nG 0) / 2 ^ 120) - yh 0 (s / 2) x| ≤ %s * -yh 0 (s / 2) x := by
  rw [eG, eH]
  have h := tab_low (c := c) (fun s h0 h1 => by rw [show ((c.σ : ℤ) : ℝ) * s / 2 = s / 2 by rw [show c.σ = 1 from rfl]; push_cast; ring]; exact side_pos h0 h1)
    (.inl rfl) A Row0.row_ok k1 k3 b5 b6 s0 s1 hx (y1.trans (le_of_eq (by rw [show c.yU 0 = 137 / 5040 by decide +kernel]; push_cast; ring)))
  rw [show ((c.σ : ℤ) : ℝ) * s / 2 = s / 2 by rw [show c.σ = 1 from rfl]; push_cast; ring, show c.m = 0 from rfl, show c.k = 0 from rfl,
    show c.gi = 0 from rfl, show c.gd = 43 from rfl, Nat.cast_zero, zero_add, show (0 + 1 : ℝ) ^ 2 + 136 = 137 by norm_num, mul_zero, zero_add,
    Nat.cast_ofNat] at h
  exact low_rel (by linarith only [s0]) (by linarith only [s1]) hx y1 h.1 h.2 (by norm_num) (by norm_num) (by norm_num)

end Mathri.Special.BesselJV.RowLow
""" % (("(%s)" % q(e),) * 2)
    with open(os.path.join(DIR, "RowLow.lean"), "w", encoding="utf-8", newline="\n") as f:
        f.write(as_module(s))


if __name__ == "__main__":
    for k in sys.argv[1:] or ["low", *range(12)]:
        low() if k == "low" else make(int(k))
