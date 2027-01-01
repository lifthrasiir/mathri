#!/usr/bin/env python3
"""The tables of the binary32 `asin`, `acos`, `asinpi` and `acospi` by one polynomial for each cell
(docs/atanf.md, "Rows"; `Mathri.Atan.ArcRow`): 96 rows of 8 words.

    .venv/bin/python tools/gen/atrig/gen_asinf_row.py [--check]     (needs mpmath)

writes `Data.lean` (the rows), `Consts.lean`, and `Rows0.lean` … `Rows3.lean`, `Rows.lean` (the
checks) in `Mathri/Atan/F32/CR/ArcRow/` and `Mathri/Atanpi/F32/CR/ArcRow/`, and
`Mathri/Atan/F32/CR/ArcRow/Certs.lean`.

Row `i` covers `2^e·(1 + j/16) ≤ a < 2^e·(1 + (j+1)/16)`, `e = -6 + i/16`, `j = i mod 16`, and holds
the coefficients `c_0 … c_5` of a polynomial `p` in `a`, a constant `D` and a mask `M`:

    form 1 (i < 66):  p ≈ -κ·arcsin(a)/a,                  D = 0,  M = all ones
    form 2:           p ≈ (D* - κ·arcsin a)/√(1 - a),      M = the sign bit

`κ` is 1 or 1/π; both forms are interpolants at 6 Chebyshev nodes. `D* = κ·π/2` and `D` is the
binary64 nearest to it, but `D* = D` in the rows 66 to 83, where it is moved so that the sixth derivative of the interpolated
function vanishes at the centre: the error of the interpolant drops to under 1 unit of
`2^-52·arcsin a`. There `D` is a multiple of `2^-50`, so that `H ± D` is exact.

Every input that the axioms list is then evaluated with exact arithmetic in every rounding mode; where a
result leaves its cell, the row's `c_0` moves by the fewest units in its last place that bring every listed input of
the row into its cell. Nothing here is trusted: the kernel checks the rows and the listed inputs.
"""
import math
import os
import re
import struct
import sys
from fractions import Fraction as F
from math import isqrt

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
mp.mp.prec = 400
FORM1 = 66


def word(d):
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def flt(w):
    return struct.unpack('<d', struct.pack('<Q', w))[0]


MODES = 'nearest', 'down', 'up', 'zero', 'away'


def rnd(q, mode):
    """The binary64 of the rational q in a rounding mode (no subnormals)."""
    y = q.numerator / q.denominator
    if mode == 'nearest' or F(y) == q:
        return F(y)
    lo, hi = (y, math.nextafter(y, math.inf)) if F(y) < q else (math.nextafter(y, -math.inf), y)
    return F(hi if mode == 'up' or (mode == 'away') == (q > 0) and mode in ('away', 'zero') else lo)


def rsqrt(q, mode):
    """The square root of the rational q > 0 in a rounding mode."""
    s = isqrt(q.numerator * q.denominator << 400)
    r = F(s, q.denominator << 200)
    if r * r == q:
        return rnd(r, mode)
    # the root is between r and r + 2^-200
    y = rnd(r + F(1, 1 << 201), mode)
    assert rnd(r + F(1, 1 << 190), mode) == y
    return y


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
        if FORM1 <= i < 84:
            m = (lo + hi) / 2
            g = mp.taylor(lambda a: kappa * mp.acos(a) / mp.sqrt(1 - a), m, 6)[6]
            r = mp.taylor(lambda a: 1 / mp.sqrt(1 - a), m, 6)[6]
            D = float(mp.nint((H - g / r) * 2**50) / 2**50)
        c = mp.mpf(D) if D != H else kappa * mp.pi / 2
        R.append([float(t) for t in interp(lambda a: (c - kappa * mp.asin(a)) / mp.sqrt(1 - a), lo, hi, 6)]
                 + [D, 2**63])
    return R, H


def g25(n):
    if n < 2**24:
        return F(n) / 2**150
    return (2**24 + n % 2**24) * F(2)**(n // 2**24 - 151)


def kernel(t, H, w, acos, mode):
    """The program's result before the last conversion, at the word w of x, in a rounding mode."""
    def rn(q): return rnd(q, mode)
    def fma(a, b, c): return rn(a * b + c)
    c = [F(x) for x in t[:6]]
    aw = w % 2**31
    a = (2**23 + aw % 2**23) * F(2)**((aw >> 23) - 150)
    s = -1 if w >> 31 else 1
    u = s * (a if t[7] == 2**64 - 1 else rsqrt(1 - a, mode))
    a2 = rn(a * a)
    p = fma(a, fma(a2, fma(a2, c[5], fma(a, c[4], c[3])), fma(a, c[2], c[1])), c[0])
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
            return all(g25(n) < abs(kernel(t, H, w | s, ac, m)) < g25(n + 1)
                       for w, n, ac in l for s in ((0,) if ac else (0, 2**31)) for m in MODES)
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


GEN = 'Generated by `tools/gen/atrig/gen_asinf_row.py`; do not edit.'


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


def checks(fam, kappa):
    d = f'Mathri/{fam}/F32/CR/ArcRow/'
    fn = 'arcsin' if fam == 'Atan' else 'arcsin/π'
    pi = fam == 'Atanpi'
    k0 = int(mp.floor(2**256 * kappa))
    hp = int(mp.floor(2**255 * kappa * mp.pi + mp.mpf(2)**-20))
    M, ek, eh = (48, '2 ^ 130', '0') if pi else (49, '0', '2 ^ 130')
    H = word(float(kappa * mp.pi / 2))
    hq = F(flt(H))
    kap = '(1 / Real.pi)' if pi else '1'
    put(d + 'Consts.lean', f'''/-
{GEN}

The constants of `Mathri.Atan.ArcRow` for `κ = {'1/π' if pi else '1'}`, and that they are what they stand for.
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Acc
public import FloatLib.Numerics.Enclosure.Trigonometric.AtanProof

@[expose] public section

namespace Mathri.{fam}.F32.CR.ArcRow

open Mathri.IR Mathri.F64 Mathri.Atan.ArcRow FloatLib.Numerics

set_option exponentiation.threshold 2000

def φ : Fam where
  M := {M}
  k0 := {'2 ^ 256' if not pi else k0}
  ek := {ek}
  hp := {hp if not pi else '2 ^ 255'}
  eh := {eh}
  H := 0x{H:016x}

private theorem hH : Fin64 (SL.word φ.H) ∧ val (SL.word φ.H) = (({hq.numerator} / {hq.denominator} : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

private theorem bounds : {f"((φ.k0 : ℚ) - φ.ek) * (4 * (Enclosure.piQuarter 80).hi) ≤ 2 ^ 256 ∧ 2 ^ 256 ≤ ((φ.k0 : ℚ) + φ.ek) * (4 * (Enclosure.piQuarter 80).lo) ∧ 0 ≤ (φ.k0 : ℚ) - φ.ek" if pi else "(φ.hp : ℚ) - φ.eh ≤ 2 * (Enclosure.piQuarter 80).lo * 2 ^ 256 ∧ 2 * (Enclosure.piQuarter 80).hi * 2 ^ 256 ≤ (φ.hp : ℚ) + φ.eh"} := by
  decide +kernel

theorem φ_ok : φ.OK {kap} where
''' + ('''  k0 := by
    obtain ⟨h1, h2⟩ := Enclosure.contains_piQuarter 80
    obtain ⟨c1, c2, c3⟩ := bounds
    have c1' := (Rat.cast_le (K := ℝ)).2 c1
    have c2' := (Rat.cast_le (K := ℝ)).2 c2
    have c3' := (Rat.cast_le (K := ℝ)).2 c3
    rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_pow] at c1'
    rw [Rat.cast_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_pow] at c2'
    rw [Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_zero] at c3'
    rw [Rat.cast_ofNat, Rat.cast_ofNat] at c1' c2'
    have hp := Real.pi_pos
    have hek : (0 : ℝ) ≤ φ.ek := Nat.cast_nonneg _
    have d1 := mul_le_mul_of_nonneg_left (by linarith only [h2] :
      Real.pi ≤ 4 * (Enclosure.piQuarter 80).hi) c3'
    have d2 := mul_le_mul_of_nonneg_left (by linarith only [h1] :
      4 * (Enclosure.piQuarter 80).lo ≤ Real.pi) (by linarith only [c3', hek] : 0 ≤ (φ.k0 : ℝ) + φ.ek)
    rw [one_div_mul_eq_div, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> linarith only [c1', c2', d1, d2]
  k1 := by decide +kernel
  nonneg := by positivity
  le_one := (div_le_one Real.pi_pos).2 (by linarith only [Real.pi_gt_three])
  hp := by
    have hp := Real.pi_pos
    have e : 1 / Real.pi * (Real.pi / 2) * 2 ^ 256 = ((2 ^ 255 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 256 = 2 ^ 255 * 2 by rw [← pow_succ]]; field_simp
    rw [e]
    change |((2 ^ 255 : ℕ) : ℝ) - ((2 ^ 255 : ℕ) : ℝ)| ≤ _
    rw [sub_self, abs_zero]; exact Nat.cast_nonneg _
''' if pi else '''  k0 := by
    change |1 * 2 ^ 256 - ((2 ^ 256 : ℕ) : ℝ)| ≤ _
    rw [Nat.cast_pow, Nat.cast_ofNat, one_mul, sub_self, abs_zero]; exact Nat.cast_nonneg _
  k1 := le_rfl
  nonneg := zero_le_one
  le_one := le_rfl
  hp := by
    obtain ⟨h1, h2⟩ := Enclosure.contains_piQuarter 80
    obtain ⟨c1, c2⟩ := bounds
    have c1' := (Rat.cast_le (K := ℝ)).2 c1
    have c2' := (Rat.cast_le (K := ℝ)).2 c2
    rw [Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_ofNat] at c1'
    rw [Rat.cast_add, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_ofNat] at c2'
    have d1 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * 2 ^ 256)
    have d2 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * 2 ^ 256)
    rw [abs_le]
    constructor <;> linarith only [c1', c2', d1, d2]
''') + f'''  H := by decide +kernel
  H2 := by rw [hH.2]; norm_num [abs_le]

end Mathri.{fam}.F32.CR.ArcRow
''')
    for p in range(4):
        th = "\n".join(f'''set_option maxRecDepth 100000 in
theorem rows{p}{'ab'[h]} : ∀ i < 12, rowOK φ T certs ({24 * p + 12 * h} + i) = true := by decide +kernel
''' for h in range(2))
        put(d + f'Rows{p}.lean', f'''/-
{GEN}

The rows {24 * p} to {24 * p + 23} of `{fn}` (`Mathri.{fam}.F32.CR.ArcRow.Data`), checked by the kernel:
within `2^-{M}` relatively, for the arcsine and the arccosine, in every rounding mode.
-/
module

public import Mathri.{fam}.F32.CR.ArcRow.Data
public import Mathri.{fam}.F32.CR.ArcRow.Consts
public import Mathri.Atan.F32.CR.ArcRow.Certs

@[expose] public section

namespace Mathri.{fam}.F32.CR.ArcRow

open Mathri.Atan.ArcRow Data

{th}
end Mathri.{fam}.F32.CR.ArcRow
''')
    cases = "\n".join(f"  · exact rows{a // 2}{'ab'[a % 2]} b h'" for a in range(8))
    imps = "\n".join(f'import Mathri.{fam}.F32.CR.ArcRow.Rows{p}' for p in range(4))
    tmd = (['Mathri.Atanpi.F32.CR.AsinTMD', 'Mathri.Atanpi.F32.CR.AcosTMD'] if pi else
           ['Mathri.Atan.F32.CR.CellPoly.TMD'])
    n = 'pif' if pi else 'f'
    put(d + 'Rows.lean', f'''/-
{GEN}

The checks of the rows of `{fn}` by the kernel (`rows`), and of the inputs that the axioms list: there
the result before the last conversion lies in the listed cell (`near_asin`, `near_acos`).
-/
module

public import Mathri.{fam}.F32.CR.ArcRow.Data
public import Mathri.{fam}.F32.CR.ArcRow.Consts
public import Mathri.Atan.F32.CR.ArcRow.Certs
public import Mathri.Atan.F32.CR.ArcRow.Spec
{chr(10).join('public import ' + t for t in tmd)}
{imps}
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Mathri.{fam}.F32.CR.ArcRow

open Mathri.Atan.ArcRow Data

/-- Every row passes. -/
theorem rows : ∀ i < 96, rowOK φ T certs i = true := by
  intro i hi
  have e : i = 12 * (i / 12) + i % 12 := by omega
  have h : i / 12 < 8 := by omega
  have h' : i % 12 < 12 := Nat.mod_lt _ (by norm_num)
  generalize i / 12 = a at e h
  generalize i % 12 = b at e h'
  subst e
  interval_cases a
{cases}

set_option maxRecDepth 100000 in
theorem near_asin : ∀ m, nearAsin m T Mathri.TMD.asin{n}CellNear = true := by
  intro m; cases m <;> decide +kernel

set_option maxRecDepth 100000 in
theorem near_acos : ∀ m, nearAcos m T φ.H Mathri.TMD.acos{n}CellNear = true := by
  intro m; cases m <;> decide +kernel

end Mathri.{fam}.F32.CR.ArcRow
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
        checks(fam, kappa)
        print(fam, n, 'listed inputs in range; c0 moved (row, ulp):', moved)
    cert_module()


if __name__ == '__main__':
    main()
