#!/usr/bin/env python3
"""The tables of the binary32 `asin`, `acos`, `asinpi` and `acospi` by one polynomial for each cell
(docs/atanf.md, "Rows"; `Mathri.Atan.ArcRow`): 96 rows of 8 words.

    .venv/bin/python tools/gen_asinf_row.py [--check]     (needs mpmath)

Row `i` covers `2^e·(1 + j/16) ≤ a < 2^e·(1 + (j+1)/16)`, `e = -6 + i/16`, `j = i mod 16`, and holds
the coefficients `c_0 … c_5` of a polynomial `p` in `a`, a constant `D` and a mask `M`:

    form 1 (i < 66):  p ≈ -κ·arcsin(a)/a,                  D = 0,  M = all ones
    form 2:           p ≈ (D* - κ·arcsin a)/√(1 - a),      M = the sign bit

`κ` is 1 or 1/π; both forms are interpolants at 6 Chebyshev nodes. `D* = κ·π/2` and `D` is the
binary64 nearest to it, but `D* = D` in the rows 80 to 83, where it is moved so that the sixth derivative of the interpolated
function vanishes at the centre: the error of the interpolant drops from 5.5 to under 1 unit of
`2^-52·arcsin a`.

Every input that the axioms list is then evaluated with exact arithmetic; where a result leaves its
cell, the row's `c_0` moves by the fewest units in its last place that bring every listed input of
the row into its cell. Nothing here is trusted: the kernel checks the rows and the listed inputs.
"""
import os
import re
import struct
import sys
from fractions import Fraction as F
from math import isqrt

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
mp.mp.prec = 400
FORM1 = 66


def word(d):
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def flt(w):
    return struct.unpack('<d', struct.pack('<Q', w))[0]


def rn(q):
    return F(q.numerator / q.denominator)


def fma(a, b, c):
    return rn(a * b + c)


def rsqrt(q):
    """The binary64 nearest to the square root of the rational q > 0."""
    s = isqrt(q.numerator * q.denominator << 400)
    r = F(s, q.denominator << 200)
    lo = rn(r)
    # r is below the root by less than 2^-200: the rounding is decided unless it is a tie
    assert rn(r + F(1, 1 << 190)) == lo
    return lo


def interp(f, lo, hi, n):
    m, h = (mp.mpf(lo) + hi) / 2, (mp.mpf(hi) - lo) / 2
    xs = [m + h * mp.cos(mp.pi * (2 * k + 1) / (2 * n)) for k in range(n)]
    d = [f(x) for x in xs]
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            d[i] = (d[i] - d[i - 1]) / (xs[i] - xs[i - j])
    p = [d[n - 1]]
    for i in range(n - 2, -1, -1):
        q = [mp.mpf(0)] + p
        for k, c in enumerate(p):
            q[k] -= xs[i] * c
        q[0] += d[i]
        p = q
    return p


def rows(kappa):
    H = float(kappa * mp.pi / 2)
    R = []
    for i in range(96):
        e, j = -6 + i // 16, i % 16
        lo, hi = mp.ldexp(1 + mp.mpf(j) / 16, e), mp.ldexp(1 + mp.mpf(j + 1) / 16, e)
        if i < FORM1:
            R.append([float(t) for t in interp(lambda a: -kappa * mp.asin(a) / a, lo, hi, 6)] + [0.0, 2**64 - 1])
            continue
        D = H
        if 80 <= i < 84:
            m = (lo + hi) / 2
            g = mp.taylor(lambda a: kappa * mp.acos(a) / mp.sqrt(1 - a), m, 6)[6]
            r = mp.taylor(lambda a: 1 / mp.sqrt(1 - a), m, 6)[6]
            D = float(mp.mpf(H) - g / r)
        c = mp.mpf(D) if D != H else kappa * mp.pi / 2
        R.append([float(t) for t in interp(lambda a: (c - kappa * mp.asin(a)) / mp.sqrt(1 - a), lo, hi, 6)]
                 + [D, 2**63])
    return R, H


def g25(n):
    if n < 2**24:
        return F(n) / 2**150
    return (2**24 + n % 2**24) * F(2)**(n // 2**24 - 151)


def kernel(t, H, w, acos):
    """The program's result before the last conversion, at the word w of x, exactly."""
    c = [F(x) for x in t[:6]]
    aw = w % 2**31
    a = (2**23 + aw % 2**23) * F(2)**((aw >> 23) - 150)
    s = -1 if w >> 31 else 1
    u = s * (a if t[7] == 2**64 - 1 else rsqrt(1 - a))
    a2 = rn(a * a)
    p = fma(a2, fma(a2, fma(a, c[5], c[4]), fma(a, c[3], c[2])), fma(a, c[1], c[0]))
    d = s * F(t[6])
    return fma(u, p, rn(F(H) - d)) if acos else fma(-u, p, d)


def near(path, name):
    s = open(os.path.join(ROOT, path)).read()
    m = re.search(rf'^-- BEGIN {name}$(.*?)^-- END {name}$', s, re.S | re.M)
    return [(int(a, 16), int(b)) for a, b in re.findall(r'\((0x[0-9a-f]+), (\d+)\)', m.group(1))]


def adjust(R, H, asin, acos):
    by = {}
    for l, ac in ((asin, False), (acos, True)):
        for w, n in l:
            if 0x3c800000 <= w % 2**31 < 0x3f800000:
                by.setdefault((w % 2**31 >> 19) - 1936, []).append((w, n, ac))
    moved = []
    for i, l in sorted(by.items()):
        def good(t):
            return all(g25(n) < kernel(t, H, w, ac) < g25(n + 1) for w, n, ac in l)
        for s in sorted(range(-12, 13), key=abs):
            t = [flt(word(R[i][0]) + s)] + R[i][1:]
            if good(t):
                break
        else:
            sys.exit(f'row {i}: no c0 for {[(hex(w), ac) for w, _, ac in l]}')
        if s:
            moved.append((i, s))
            R[i] = t
    return moved, sum(map(len, by.values()))


def certs():
    """`Mathri.Atan.ArcRow.Cert` of every cell."""
    out = []
    for i in range(96):
        c = F(33 + 2 * (i % 16), 32) * F(2)**(i // 16 - 6)
        mc = mp.mpf(c.numerator) / c.denominator
        th = int(mp.floor(mp.asin(mc) * 2**110))
        s = isqrt((c.denominator - c.numerator) * 2**220 // c.denominator)
        w = int(mp.floor(2**256 / mp.sqrt(1 - mc**2 if i < FORM1 else 1 + mc)))
        out.append((th, s, w))
    return out


def put(path, text):
    out = os.path.join(ROOT, path)
    if '--check' in sys.argv:
        assert open(out).read() == text, path
    else:
        os.makedirs(os.path.dirname(out), exist_ok=True)
        open(out, 'w').write(text)


GEN = 'Generated by `tools/gen_asinf_row.py`; do not edit.'


def data(fam, R):
    ws = [w if isinstance(w, int) else word(w) for r in R for w in r]
    ws += [0] * (1024 - len(ws))
    t = ',\n'.join('  ' + ', '.join(f'0x{w:016x}#64' if w else '0#64' for w in ws[k:k + 4])
                   for k in range(0, 1024, 4))
    put(f'Mathri/{fam}/F32/CR/ArcRow/Data.lean', f'''/-
{GEN}

The rows of `{'arcsin' if fam == 'Atan' else 'arcsin/π'}` (`Mathri.Atan.ArcRow.ker`), 8 words each: `c_0, …, c_5`, `D`, `M`.
-/
module

public import Mathlib.Data.Int.Notation

@[expose] public section

namespace Mathri.{fam}.F32.CR.ArcRow.Data

/-- The rows; those past the 96th are never read. -/
def T : List (BitVec 64) := [
{t}]

end Mathri.{fam}.F32.CR.ArcRow.Data
''')


def cert_module():
    t = ',\n'.join(f'  ⟨0x{a:x}, 0x{b:x},\n   0x{c:x}⟩' for a, b, c in certs())
    put('Mathri/Atan/F32/CR/ArcRow/Certs.lean', f'''/-
{GEN}

The certificates of the 96 cells of `Mathri.Atan.ArcRow`, for every function of the group.
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Check

@[expose] public section

namespace Mathri.Atan.ArcRow

def certs : List Cert := [
{t}]

end Mathri.Atan.ArcRow
''')


def main():
    A, P = 'Mathri/Atan/F32/CR/CellPoly/TMD.lean', 'Mathri/Atanpi/F32/CR/'
    for fam, kappa, asin, acos in (
            ('Atan', mp.mpf(1), near(A, 'asinfCellNear'), near(A, 'acosfCellNear')),
            ('Atanpi', 1 / mp.pi, near(P + 'AsinTMD.lean', 'asinpifCellNear'),
             near(P + 'AcosTMD.lean', 'acospifCellNear'))):
        R, H = rows(kappa)
        moved, n = adjust(R, H, asin, acos)
        data(fam, R)
        print(fam, n, 'listed inputs in range; c0 moved (row, ulp):', moved)
    cert_module()


if __name__ == '__main__':
    main()
