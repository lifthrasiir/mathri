#!/usr/bin/env python3
"""Write the data and the certificates of the accurate path of the binary64 `erfc_cr` above 7/16
(`docs/erfc.md`, `Mathri.Erfc.ecuN`):

    .venv/bin/python tools/gen/erf/gen_erfc64acc.py fit       # the cells, their margins, a simulation
    .venv/bin/python tools/gen/erf/gen_erfc64acc.py probe I…  # a Lean file that evaluates the checks of cells I
    .venv/bin/python tools/gen/erf/gen_erfc64acc.py gen       # Mathri/Erfc/F64/CR/AccData.lean, AccCert*.lean

The cells: 16 a binade, `x = 2^(E-1023)·(j/16 + v)`, `0 ≤ v < 1/16`, `E = 1021 … 1027`,
`j = 16 … 31`, from `7/16` (`E = 1021`, `j = 28`) to `28` (`E = 1027`, `j = 27`); the cell index is
`i = 16E + j - 16364` (`= ⌊|x|/2^48⌋ - 16348` on the word). Each cell holds the integer coefficients
`A_k` of `erfcx(x)·2^S ≈ Σ A_k·v^k` (`S = 127` below 2, `E - 896` from 2 on), the rounded Taylor
polynomial of `erfcx` at the cell's centre, of degree `N`, all padded to `DEG` coefficients. Its
check (`Mathri.Erfc.XACell.ok`) is `Mathri.Real.erfcxChk` on `|h| ≤ r` around the centre `c`,
`h = b(v - 1/32)`, at `32/2^S`.
"""
import sys, os
import mpmath as mp
from fractions import Fraction as Fr
from math import comb

mp.mp.prec = 1400
ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
TOL = 8          # remainder ≤ TOL units of 2^-S
ERR = 32         # the checked bound, units of 2^-S
PER = 16         # cells per binade


def cell_list():
    out = []
    for E in range(1021, 1028):
        for j in range(16, 32):
            if E == 1021 and j < 28:
                continue
            if E == 1027 and j > 27:
                continue
            out.append((E, j))
    return out


def scale(E):
    return 127 if E <= 1023 else E - 896


def geom(E, j):
    b = Fr(2) ** (E - 1023)
    return b, b * (2 * j + 1) / 32, b / 32


def erfcx(x):
    return mp.exp(x * x) * mp.erfc(x)


def taylor(c, N):
    cm = mp.mpf(c.numerator) / c.denominator
    a = [erfcx(cm), 2 * cm * erfcx(cm) - 2 / mp.sqrt(mp.pi)]
    for j in range(1, N):
        a.append((2 * cm * a[j] + 2 * a[j - 1]) / (j + 1))
    return a[:N + 1]


def degree(c, r, S):
    N = 1
    while (r / (c - r)) ** (N + 1) * Fr(5643, 10000) / (c - r) * 2 ** S > TOL:
        N += 1
    return N


def precision(c, r, N, S):
    cf = mp.mpf(c.numerator) / c.denominator
    rf = mp.mpf(r.numerator) / r.denominator
    e0, e1, G, Rj = mp.mpf(1), 2 * cf, 1 + 2 * cf * rf, rf
    for j in range(1, N):
        e0, e1 = e1, (2 * cf * e1 + 2 * e0) / (j + 1)
        Rj *= rf
        G += e1 * Rj
    need = S + 12 + int(mp.ceil(mp.log(G, 2)))
    na = 5 * int(c * c) // 4 - 7
    return need if na >= need else need + int(mp.ceil(float(c * c) / float(mp.log(2)))) + 4


def coeffs(E, j, N):
    """`A_m`: `Σ_k a_k·(2b)^k·(v - 1/32)^k·2^S` expanded in `v`, rounded."""
    b, c, r = geom(E, j)
    S = scale(E)
    a = taylor(c, N)
    t = [a[k] * (mp.mpf(b.numerator) / b.denominator) ** k for k in range(N + 1)]
    A = []
    for m in range(N + 1):
        s = mp.mpf(0)
        for k in range(m, N + 1):
            s += t[k] * comb(k, m) * (mp.mpf(-1) / 32) ** (k - m)
        A.append(int(mp.nint(s * mp.mpf(2) ** S)))
    return A


def hB(A):
    if not A:
        return 0
    if len(A) == 1:
        return abs(A[0])
    return abs(A[0]) + hB(A[1:]) // 16 + 1


def horOK(A):
    return all(hB(A[i:]) < 2 ** 127 for i in range(len(A)))


def build():
    cells = []
    for (E, j) in cell_list():
        b, c, r = geom(E, j)
        S = scale(E)
        N = degree(c, r, S)
        n = precision(c, r, N, S)
        A = coeffs(E, j, N)
        cells.append(dict(E=E, j=j, S=S, N=N, n=n, A=A))
    deg = max(e['N'] for e in cells) + 1
    for e in cells:
        e['A'] = e['A'] + [0] * (deg - len(e['A']))
        assert horOK(e['A']), (e['E'], e['j'])
        lo = e['A'][0] - hB(e['A'][1:]) // 16 - 2
        assert lo >= 2 ** 125, (e['E'], e['j'], lo / 2 ** 125)
    return cells, deg


# ------------------------------------------------------------------ the model, in Python

LN2I = None


def hor(Zt, A):
    if len(A) == 1:
        return A[0]
    H = hor(Zt, A[1:])
    return A[0] + (Zt * H) // 2 ** 68


def model(cells, w):
    """`ecuN` on the word `w` of `x`, `7/16 ≤ x < 27.25`: the cell `n` of `erfc x`, or None."""
    E = w >> 52
    M = (w & (2 ** 52 - 1)) + 2 ** 52
    Mp = M << (E - 1021)
    A2 = Mp * Mp
    I = 514770792096775867724064983651286502627699439
    Y = 2 ** 139 - 2 - A2 * I // 2 ** 128
    J = Y >> 128
    f = mp.mpf(Y % 2 ** 128) / mp.mpf(2) ** 128
    R = int(mp.floor(mp.mpf(2) ** 128 * (mp.mpf(2) ** f - 1))) - 6   # the kernel: within 11 below
    i = (w >> 48) - 16348
    e = cells[i]
    assert e['E'] == E and e["j"] == (M >> 48), (i, E, M >> 49)
    Zt = (w % 2 ** 48) << 16
    Q = hor(Zt, e['A'])
    T = Q * (2 ** 128 + R)
    Th = T >> 128
    hi = Th >> 64
    q = (1 if hi < 2 ** 63 else 0) + (1 if hi < 2 ** 62 else 0)
    assert 2 ** 61 <= hi
    G = (Th << q) >> 10
    t, g = G >> 64, G % 2 ** 64
    assert 2 ** 53 <= t < 2 ** 54
    S = scale(E)
    c1 = 899 + S + q
    a = c1 - J if J < c1 else 0
    eb1 = J - c1 if J >= c1 else 0
    tm = t % 2 ** a
    ok = (g != 0 or tm != 0) and (g != 2 ** 64 - 1 or tm != 2 ** a - 1)
    n = (t >> a) + eb1 * 2 ** 53
    return n if ok else None


def g54(n):
    if n < 2 ** 53:
        return mp.mpf(n) * mp.mpf(2) ** -1075
    return mp.mpf(2 ** 53 + n % 2 ** 53) * mp.mpf(2) ** (n // 2 ** 53 - 1076)


def sim(cells, count=3000):
    import random, struct
    rnd = random.Random(1)
    fails = 0
    lo = struct.unpack('<Q', struct.pack('<d', 7 / 16))[0]
    hi = struct.unpack('<Q', struct.pack('<d', 27.25))[0]
    pts = [rnd.randrange(lo, hi) for _ in range(count)] + [lo, hi - 1]
    for w in pts:
        x = mp.mpf(struct.unpack('<d', struct.pack('<Q', w))[0])
        v = mp.erfc(x)
        n = model(cells, w)
        if n is None:
            fails += 1
            continue
        if not (g54(n) < v < g54(n + 1)):
            print("WRONG", hex(w), n)
            return False
    print(f"sim: {len(pts)} inputs, {fails} undecided")
    return True


# ------------------------------------------------------------------ Lean output

def lean_cell(e):
    return f"⟨{e['E']}, {e['j']}, [{', '.join(str(a) for a in e['A'])}], {e['n']}, {e['N']}⟩"


HDR = "/-\nGenerated by `tools/gen/erf/gen_erfc64acc.py`; do not edit.\n\n"


def gen(cells, deg):
    d = os.path.join(ROOT, 'Mathri/Erfc/F64/CR')
    with open(os.path.join(d, 'AccData.lean'), 'w') as f:
        f.write(HDR + f"""The cells of the accurate path of the binary64 `erfc_cr` above `7/16` (`Mathri.Erfc.ecuN`):
the cell `i = 0 … {len(cells) - 1}` covers `2^(E-1023)·[j/8, (j+1)/8)` with `{deg}` coefficients `A_k`,
`erfcx(x)·2^S ≈ Σ A_k·v^k` (`Mathri.Erfc.XACell`).
-/
module

public import Mathri.Erfc.F64.CR.Acc

@[expose] public section

namespace Mathri.Erfc.F64.CR.AccData

open Mathri.Erfc

set_option maxRecDepth 100000 in
/-- The cells. -/
def cells : List XACell := [
""")
        f.write(",\n".join("  " + lean_cell(e) for e in cells))
        f.write("\n]\n\nend Mathri.Erfc.F64.CR.AccData\n")
    groups = [list(range(k, min(k + 6, len(cells)))) for k in range(0, len(cells), 6)]
    os.makedirs(os.path.join(d, 'AccCert'), exist_ok=True)
    for g, idx in enumerate(groups):
        with open(os.path.join(d, f'AccCert/Cells{g}.lean'), 'w') as f:
            f.write(HDR + f"""The checks of the cells {idx[0]} … {idx[-1]} of the accurate path of the binary64 `erfc_cr`
(`Mathri.Erfc.XACell.ok`).
-/
module

public import Mathri.Erfc.F64.CR.AccData

@[expose] public section

namespace Mathri.Erfc.F64.CR.AccCert.Cells{g}

open Mathri.Erfc Mathri.Erfc.F64.CR.AccData

set_option maxRecDepth 100000 in
theorem ok : ((List.range' {idx[0]} {len(idx)}).all fun i =>
    (cells.getD i XACell.dflt).ok) = true := by
  decide +kernel

end Mathri.Erfc.F64.CR.AccCert.Cells{g}
""")
    with open(os.path.join(d, 'AccCert.lean'), 'w') as f:
        f.write(HDR + """The checks of the cells of the accurate path of the binary64 `erfc_cr` above `7/16`: every cell
(`Mathri.Erfc.XACell.ok`, from `AccCert/Cells<k>`) at its index (`Mathri.Erfc.XACellsOK`).
-/
module

public import Mathri.Erfc.F64.CR.AccData
""")
        for g in range(len(groups)):
            f.write(f"import Mathri.Erfc.F64.CR.AccCert.Cells{g}\n")
        f.write(f"""
@[expose] public section

namespace Mathri.Erfc.F64.CR.AccCert

open Mathri.Erfc Mathri.Erfc.F64.CR.AccData

set_option maxRecDepth 100000 in
/-- The layout: `{len(cells)}` cells, the cell `i` at `16E + j = i + 16364`, `{deg}` coefficients each. -/
theorem layout : XALayout cells = true := by decide +kernel

theorem cells_ok : XACellsOK cells := by
  refine xaCellsOK_of layout fun i hi => ?_
""")
        for g, idx in enumerate(groups):
            f.write(f"  have h{g} := Cells{g}.ok\n")
        f.write("  rw [List.all_eq_true] at " + " ".join(f"h{g}" for g in range(len(groups))) + "\n")
        for g, idx in enumerate(groups):
            hi = idx[-1] + 1
            kw = "if" if g == 0 else "else if"
            f.write(f"  {kw} hi{g} : i < {hi} then exact h{g} i (List.mem_range'_1.2 ⟨by omega, by omega⟩)\n")
        f.write("  else omega\n\nend Mathri.Erfc.F64.CR.AccCert\n")


def probe(cells, idx):
    print("import Mathri.Erfc.F64.CR.Acc\nopen Mathri.Erfc\nset_option maxRecDepth 100000")
    for i in idx:
        e = cells[i]
        print(f"-- cell {i}: E = {e['E']}, j = {e['j']}, N = {e['N']}, n = {e['n']}")
        print(f"#eval let e : XACell := {lean_cell(e)}; (e.chk.num.natAbs.log2 : Int) - e.chk.den.log2 + {e['S']}")
        print(f"#eval let e : XACell := {lean_cell(e)}; e.ok")


if __name__ == '__main__':
    cells, deg = build()
    if sys.argv[1] == 'fit':
        for i, e in enumerate(cells):
            print(i, e['E'], e['j'], 'S', e['S'], 'N', e['N'], 'n', e['n'],
                  'A0/2^125 %.3f' % (e['A'][0] / 2 ** 125))
        print('DEG', deg)
        sim(cells, int(sys.argv[2]) if len(sys.argv) > 2 else 2000)
    elif sys.argv[1] == 'probe':
        probe(cells, [int(a) for a in sys.argv[2:]])
    elif sys.argv[1] == 'gen':
        gen(cells, deg)
