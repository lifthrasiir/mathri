/-
The polynomial path of the binary64 `expm1` on `2^-54 ≤ |x| < 1/16` (`Mathri.Expm1.emPolyP`),
around any Horner scheme that keeps `HorGood` and any exact product error `LoGood`: the pair
`(s, l)` lies within `δ` of `e^x - 1`, and the width `w` covers `δ` and the roundings of Ziv's test
(`emPolyP_spec`, from `Mathri.Expm1.em_poly_core`).

`x/2` and `x2h·2^-51` are exact (normal products by powers of two); `s - x` is exact by Sterbenz's
lemma (`s` and `x` of the same sign, within a factor `17/16`); `x2h - (s - x)` is the rounding error
of `s`, a binary64 value.
-/
module

public import Mathri.Expm1.F64.PolyReal
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the polynomial path needs of a Horner scheme. -/
def HorGood (hor : Binary64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → |val x| ≤ 1 / 16 →
    Fin64 (hor x) ∧ |val (hor x) - hR (val x) emTs| ≤ 3 / 2 ^ 55 ∧ |hR (val x) emTs| ≤ 16 / 45

/-- What the polynomial path needs of the exact error of a product. -/
def LoGood (lo : Binary64 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ a b : Binary64, Fin64 a → Fin64 b → 1 / 2 ^ 56 ≤ |val a| → |val a| ≤ 1 → 1 / 2 ^ 56 ≤ |val b| →
    |val b| ≤ 1 → Fin64 (lo a b (a * b)) ∧ val (lo a b (a * b)) = val a * val b - val (a * b)

/-- A product by a power of two, exact in the normal range. -/
theorem mul_pow2 {a c : Binary64} {k : ℤ} (fa : Fin64 a) (fc : Fin64 c) (hc : val c = 2 ^ k)
    (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val a|) (h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val a * 2 ^ k|)
    (h3 : |val a * 2 ^ k| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (a * c) ∧ val (a * c) = val a * 2 ^ k := by
  have f := mul_fin fa fc (by rw [hc]; exact h3)
  refine ⟨f, ?_⟩
  rw [mul_val f, hc, roundAt_mul_two_zpow k h1 h2, roundAt_of_onGrid (onGrid_val fa)]

theorem m1022 {v : ℝ} (h : 1 / 2 ^ 200 ≤ |v|) : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := by
  refine le_trans ?_ h
  rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem le1023 {v : ℝ} (h : |v| ≤ 1) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (one_le_zpow₀ (by norm_num) (by norm_num))

set_option maxRecDepth 10000 in
theorem wHalfE_spec : Fin64 (d64 wHalfE) ∧ val (d64 wHalfE) = 2 ^ (-1 : ℤ) := by
  have := of_decodes (w := wHalfE) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 10000 in
theorem wKp_spec : Fin64 (d64 wKp) ∧ val (d64 wKp) = 2 ^ (-51 : ℤ) := by
  have := of_decodes (w := wKp) (q := 1 / 2 ^ 51) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 10000 in
theorem wCw_spec : Fin64 (d64 wCw) ∧ val (d64 wCw) = 1 / 2 ^ 104 := by
  have := of_decodes (w := wCw) (q := 1 / 2 ^ 104) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem emAbs_eq (x : Binary64) : emAbs x = ExecFloat.Binary.abs x := by
  rw [emAbs, word64_abs_toNat, abs_eq_word]

/-- The width: `w ≈ |x|·(x2h·2^-51 + 2^-104)`, at least `2·2^-53·a³ + 4·2^-106·a` up to
`2^-50` and `2^-195`. -/
theorem emPoly_w {x x2h : Binary64} (hx : Fin64 x) (f2 : Fin64 x2h) {a : ℝ} (ha : |val x| = a)
    (ha0 : 1 / 2 ^ 54 ≤ a) (ha1 : a ≤ 1 / 16)
    (hP : |val x2h - val x ^ 2 / 2| ≤ a ^ 2 / 2 ^ 54 + 1 / 2 ^ 200) :
    Fin64 (emAbs x * (x2h * d64 wKp + d64 wCw)) ∧
      a ^ 3 * 2 / 2 ^ 53 * (1 - 1 / 2 ^ 50) + a * 4 / 2 ^ 106 * (1 - 1 / 2 ^ 50) - 1 / 2 ^ 195 ≤
        val (emAbs x * (x2h * d64 wKp + d64 wCw)) ∧
      0 ≤ val (emAbs x * (x2h * d64 wKp + d64 wCw)) ∧ val (emAbs x * (x2h * d64 wKp + d64 wCw)) ≤ 1 := by
  have hpos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hX2 : val x ^ 2 = a ^ 2 := by rw [← ha, sq_abs]
  rw [hX2] at hP
  have h2 : a ^ 2 ≤ 1 / 256 := by nlinarith only [hpos, ha1]
  have h2' : 1 / 2 ^ 108 ≤ a ^ 2 := by nlinarith only [hpos, ha0]
  have bP := abs_le.1 hP
  have hP0 : 1 / 2 ^ 110 ≤ val x2h := by linarith only [bP.1, h2']
  have hP1 : val x2h ≤ 1 / 256 := by linarith only [bP.2, h2]
  obtain ⟨fK, vK⟩ := wKp_spec
  obtain ⟨fC, vC⟩ := wCw_spec
  have e51 : (2 : ℝ) ^ (-51 : ℤ) = 1 / 2 ^ 51 := by norm_num
  have aP : |val x2h| = val x2h := abs_of_pos (by linarith only [hP0])
  obtain ⟨fm, vm⟩ := mul_pow2 f2 fK vK (m1022 (by rw [aP]; linarith only [hP0]))
    (m1022 (by rw [e51, abs_mul, aP]; norm_num; linarith only [hP0]))
    (le1023 (by rw [e51, abs_mul, aP]; norm_num; linarith only [hP1]))
  rw [e51] at vm
  have am : |val (x2h * d64 wKp)| ≤ 1 := by rw [vm, abs_mul, aP]; norm_num; linarith only [hP1]
  have aC : |val (d64 wCw)| ≤ 1 := by rw [vC]; norm_num
  obtain ⟨fz, ez, -⟩ := rn_add fm fC am aC (by norm_num)
  set Z := val x2h * (1 / 2 ^ 51) + 1 / 2 ^ 104 with hZ
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  rw [vm, vC, ← hZ] at ez
  have ez' := rnb ez (show |Z| ≤ Z from (abs_of_nonneg hZ0).le)
  have bz := abs_le.1 ez'
  have fA := abs_fin hx
  have vA := val_abs hx
  rw [ha] at vA
  rw [emAbs_eq]
  have azz : |val (x2h * d64 wKp + d64 wCw)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [bz.1, bz.2, hZ0, hP1, hZ]
  have aA : |val (ExecFloat.Binary.abs x)| ≤ 1 := by rw [vA, abs_of_pos hpos]; linarith only [ha1]
  obtain ⟨fw, ew, -⟩ := rn_mul fA fz aA azz (by norm_num)
  set Z' := val (x2h * d64 wKp + d64 wCw)
  rw [vA] at ew
  have hZ'0 : 0 ≤ Z' := by linarith only [bz.1, hZ, hP0]
  have ew' := rnb ew (show |a * Z'| ≤ a * Z' from (abs_of_nonneg (mul_nonneg hpos.le hZ'0)).le)
  have bw := abs_le.1 ew'
  refine ⟨fw, ?_, ?_, ?_⟩
  · have k1 : a * (Z * (1 - 1 / 2 ^ 53) - 1 / 2 ^ 200) ≤ a * Z' :=
      mul_le_mul_of_nonneg_left (by linarith only [bz.1]) hpos.le
    have k2 : a * (a ^ 2 / 2 - a ^ 2 / 2 ^ 54 - 1 / 2 ^ 200) ≤ a * val x2h :=
      mul_le_mul_of_nonneg_left (by linarith only [bP.1]) hpos.le
    have k3 : a * Z' ≤ 1 := by
      have : Z' ≤ 1 := by linarith only [bz.2, hZ, hP1]
      nlinarith only [this, hpos, ha1, hZ'0]
    rw [hZ] at k1
    nlinarith only [k1, k2, bw.1, k3, hpos, ha1, ha0]
  · have : 0 ≤ a * Z' := mul_nonneg hpos.le hZ'0
    have hb : a * Z' / 2 ^ 53 + 1 / 2 ^ 200 ≤ a * Z' * (1 / 2 ^ 52) + 1 / 2 ^ 200 := by
      nlinarith only [this]
    -- `a·Z' ≥ 2^-158`
    have hZ1 : 1 / 2 ^ 105 ≤ Z' := by linarith only [bz.1, hZ, hP0]
    have : 1 / 2 ^ 159 ≤ a * Z' := by nlinarith only [hZ1, ha0, hpos]
    linarith only [bw.1, hb, this]
  · have : Z' ≤ 1 := by linarith only [bz.2, hZ, hP1]
    have : a * Z' ≤ 1 / 16 := by nlinarith only [this, hpos, ha1, hZ'0]
    linarith only [bw.2, this]

end Mathri.Expm1
