/-
The slow path of the `hypotf` kernel near a binary32 midpoint `m` above `2^-126`: it returns a
binary64 that rounds to binary32 as `h = √(x² + y²)` does (`slow_round`).

`sl = x² + y² - s` and `d = m² - s` exactly, so `e = RN(sl - d) = RN(x² + y² - m²)`, a multiple of
`2^-300`, has the sign of `h - m`.
-/
module

public import Mathri.Hypot.F32.CR.Core
public import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `sl = (x² + y²) - s`, whichever of the squares the words pick as the larger. -/
theorem sl_spec {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) (cc : Bool)
    (hcc : cc = true ↔ ExecFloat.Binary.toNatBits (sqF x) < ExecFloat.Binary.toNatBits (sqF y)) :
    Fin64 ((if cc = true then sqF x else sqF y) - (sF x y - (if cc = true then sqF y else sqF x))) ∧
      val ((if cc = true then sqF x else sqF y) - (sF x y - (if cc = true then sqF y else sqF x))) =
        F32.val x ^ 2 + F32.val y ^ 2 - val (sF x y) := by
  obtain ⟨fP, vP⟩ := sqF_spec hx
  obtain ⟨fQ, vQ⟩ := sqF_spec hy
  obtain ⟨fs, vs⟩ := sF_spec hx hy
  obtain ⟨bP, bQ, -⟩ := sq_small hx hy
  have ch := f2s_choice fP fQ (sq_zero_or hx) (sq_zero_or hy)
  rw [← vP, ← vQ] at vs ⊢
  cases cc
  · simp only [Bool.false_eq_true, ite_false]
    have hc : ¬ ExecFloat.Binary.toNatBits (sqF x) < ExecFloat.Binary.toNatBits (sqF y) :=
      fun h => Bool.false_ne_true (hcc.2 h)
    exact f2s fP fQ fs vs (vQ ▸ sq_nonneg _) (ch.2 hc) bP bQ
  · simp only [ite_true]
    have vs' : val (sF x y) = Model.roundAt fmt (val (sqF y) + val (sqF x)) := by rw [vs, add_comm]
    obtain ⟨f1, v1⟩ := f2s fQ fP fs vs' (vP ▸ sq_nonneg _) (ch.1 (hcc.1 rfl)) bQ bP
    exact ⟨f1, by rw [v1]; ring⟩

set_option maxRecDepth 8000 in
/-- `e = RN(sl - d) = RN(x² + y² - m²)`, zero or at least `2^-300` in magnitude, given
`d = m·m - s = m² - s` exactly and `m² ≤ 4s`. -/
theorem e_core {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) {sl m : Binary64}
    (fsl : Fin64 sl) (vsl : val sl = F32.val x ^ 2 + F32.val y ^ 2 - val (sF x y))
    {j f : ℤ} (hm : val m = j * 2 ^ f) (hf : -150 ≤ f)
    (fd : Fin64 (m * m - sF x y)) (vd : val (m * m - sF x y) = val m ^ 2 - val (sF x y))
    (hm2 : val m ^ 2 ≤ 4 * val (sF x y)) :
    Fin64 (sl - (m * m - sF x y)) ∧
      val (sl - (m * m - sF x y)) = Model.roundAt fmt (F32.val x ^ 2 + F32.val y ^ 2 - val m ^ 2) ∧
      (F32.val x ^ 2 + F32.val y ^ 2 - val m ^ 2 = 0 ∨
        (2 : ℝ) ^ (-300 : ℤ) ≤ |F32.val x ^ 2 + F32.val y ^ 2 - val m ^ 2|) := by
  obtain ⟨-, -, bs⟩ := sq_small hx hy
  have hN := sq_le hx
  have hN' := sq_le hy
  have e2 : (8 : ℝ) * 2 ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1000 + 23 by norm_num, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have e3 : ((2 : ℝ) ^ (128 : ℤ)) ^ 2 ≤ 2 ^ (1000 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fe : Fin64 (sl - (m * m - sF x y)) := sub_fin fsl fd (by
    rw [vsl, vd, show F32.val x ^ 2 + F32.val y ^ 2 - val (sF x y) - (val m ^ 2 - val (sF x y)) =
      F32.val x ^ 2 + F32.val y ^ 2 - val m ^ 2 by ring, abs_le]
    generalize ((2 : ℝ) ^ (128 : ℤ)) ^ 2 = B at hN hN' e3
    generalize (2 : ℝ) ^ (1000 : ℤ) = T at e2 e3 bs
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at e2 ⊢
    constructor <;> nlinarith only [hN, hN', e2, e3, bs, hm2, sq_nonneg (val m),
      sq_nonneg (F32.val x), sq_nonneg (F32.val y)])
  refine ⟨fe, ?_, ?_⟩
  · rw [sub_val fe, vsl, vd]; ring_nf
  · -- a multiple of `2^-300`
    obtain ⟨a, ha⟩ := F32_onGrid_int (F32.onGrid_val hx)
    obtain ⟨b, hb⟩ := F32_onGrid_int (F32.onGrid_val hy)
    refine int_gap (M := 4 * (a ^ 2 + b ^ 2) - j ^ 2 * 2 ^ (2 * f + 300).toNat) ?_
    rw [ha, hb, hm]
    have e1 : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
      rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    have e5 : ((2 : ℝ) ^ (-150 : ℤ)) ^ 2 = 2 ^ (-300 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    have e4 : ((2 : ℝ) ^ f) ^ 2 = 2 ^ (2 * f + 300).toNat * 2 ^ (-300 : ℤ) := by
      have : (2 : ℝ) ^ (2 * f + 300).toNat = 2 ^ (2 * f + 300) := by
        rw [← zpow_natCast]; congr 1; omega
      rw [this, ← zpow_add₀ (by norm_num), ← zpow_natCast, ← zpow_mul]; congr 1; ring
    rw [e1]
    simp only [mul_pow, e4, e5]
    push_cast; ring

set_option maxRecDepth 8000 in
/-- `e = RN(sl - d) = RN(x² + y² - m²)`, zero or at least `2^-300` in magnitude. -/
theorem e_spec {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) {sl m : Binary64}
    (fsl : Fin64 sl) (vsl : val sl = F32.val x ^ 2 + F32.val y ^ 2 - val (sF x y)) (fm : Fin64 m)
    {j f : ℤ} (hm : val m = j * 2 ^ f) (hj0 : 0 < j) (hj : j < 2 ^ 25) (hf : -150 ≤ f)
    (hs0 : 0 < val (sF x y)) (hms : |val m - Real.sqrt (val (sF x y))| ≤ Real.sqrt (val (sF x y)) / 8) :
    Fin64 (sl - (m * m - sF x y)) ∧
      val (sl - (m * m - sF x y)) = Model.roundAt fmt (F32.val x ^ 2 + F32.val y ^ 2 - val m ^ 2) ∧
      (F32.val x ^ 2 + F32.val y ^ 2 - val m ^ 2 = 0 ∨
        (2 : ℝ) ^ (-300 : ℤ) ≤ |F32.val x ^ 2 + F32.val y ^ 2 - val m ^ 2|) := by
  obtain ⟨-, -, bs⟩ := sq_small hx hy
  obtain ⟨fd, vd⟩ := mm_exact fm (sF_spec hx hy).1 hm hj0 hj hf hs0 hms bs
  -- `m² ≤ 4s`
  have hm2 : val m ^ 2 ≤ 4 * val (sF x y) := by
    have q0 := Real.sqrt_nonneg (val (sF x y))
    have qq := Real.sq_sqrt hs0.le
    have := abs_le.1 hms
    nlinarith only [this.1, this.2, q0, qq, hs0]
  exact e_core hx hy fsl vsl hm hf fd vd hm2

end Mathri.Hypot.F32
