/-
The head of the FMA-free kernel `Mathri.Asinh.ln26N` (`lnRedN_spec`): `Mathri.Asinh.lnHeadN_spec`, and
`w = RN(z·R) - 1` within `2u` of `w* = z·R - 1`, exactly `z - 1` where `R = 1`; the subtraction
is exact.
-/
module

public import Mathri.Asinh.F64.NoFma.LnRed
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `w = RN(z·R) - 1`. -/
def lnWN (P : LQ64Words) (th : Binary64) : Binary64 := lnZ th * lnR P th - d64 wOne64

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **The head without FMA**: on a finite `th ≥ 1` and `off = 1024 - e`, `e ≤ 2`, with
`K = k + e`: `kf = K`, `s = K·CH + Lh` exactly, `w` within `2u` of `w* = z·R - 1` (equal to it
where `R = 1`), and the obligations of the entry `j`. -/
theorem lnRedN_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {th off : Binary64} (fth : Fin64 th)
    (foff : Fin64 off) {e : ℕ} (he : e ≤ 2) (hoff : val off = 1024 - e) (h1 : 1 ≤ val th) :
    ∃ (q : ℕ) (z r lh ll : ℝ),
      7 / 10 ≤ z ∧ z ≤ 141 / 100 ∧ z * 2 ^ ((q : ℤ) - 1024) = val th ∧
      0 < r ∧ |lh| ≤ 52 / 100 ∧ |ll| ≤ 1 / 2 ^ 43 ∧
      |lh + ll - -Real.log r| ≤ 1 / 2 ^ 94 ∧
      |((((q : ℤ) - 1024 + e : ℤ)) : ℝ)| ≤ 1100 ∧
      Fin64 (lnSN P th off) ∧ val (lnSN P th off) = (((q : ℤ) - 1024 + e : ℤ) : ℝ) * ch + lh ∧
      Fin64 (lnWN P th) ∧ |val (lnWN P th) - (z * r - 1)| ≤ 2 / 2 ^ 53 ∧
      -(1 / 69) ≤ val (lnWN P th) ∧ val (lnWN P th) ≤ 1 / 54 ∧ |z * r - 1| ≤ 1 / 54 ∧
      (r = 1 → lh = 0 ∧ ll = 0 ∧ val (lnWN P th) = z * r - 1) ∧
      (r ≠ 1 → |z * r - 1| ≤ 1 / 256 ∧ (z ≤ 1 - 1 / 70 ∨ 1 + 1 / 70 ≤ z)) := by
  obtain ⟨q, z, r, lh, ll, -, -, -, hz7, hz141, hzx, fZ, vZ, hr0, -, hlh, hll, hlam, fR, vR, -, -,
    -, -, hKb, fs, vs, hwsb, hone, hother⟩ := lnHeadN_spec hI fth foff he hoff h1
  -- `w`
  obtain ⟨f1, v1⟩ := F64.of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at v1
  set ws := z * r - 1 with hwsd
  have hzr : |val (lnZ th) * val (lnR P th)| ≤ 2 := by
    rw [vZ, vR, show z * r = ws + 1 by rw [hwsd]; ring]
    have := abs_add_le ws 1; rw [abs_one] at this; linarith only [this, hwsb]
  obtain ⟨fpr, epr, -⟩ := mul_step fZ fR hzr (by norm_num)
  rw [vZ, vR] at epr
  set pr := val (lnZ th * lnR P th) with hprd
  have epr' : |pr - z * r| ≤ 2 / 2 ^ 53 := by
    have h2 : |z * r| ≤ 1 + 1 / 54 := by
      rw [show z * r = ws + 1 by rw [hwsd]; ring]
      have := abs_add_le ws 1; rw [abs_one] at this; linarith only [this, hwsb]
    have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [epr, this]
  -- `pr - 1` is exact
  have hpr1 : |pr - 1| ≤ 1 / 2 := by
    have e1 : pr - 1 = (pr - z * r) + ws := by rw [hwsd]; ring
    rw [e1]
    have := abs_add_le (pr - z * r) ws; linarith only [this, epr', hwsb]
  have hwg : OnGrid (pr - 1) := near1_sub_grid (onGrid_val fpr) hpr1
  have fw : Fin64 (lnWN P th) := by
    unfold lnWN
    exact sub_fin fpr f1 (by rw [v1]; exact (hpr1.trans (by norm_num)))
  have vw : val (lnWN P th) = pr - 1 := by
    have fw' := fw
    unfold lnWN at fw' ⊢
    rw [sub_exact fw' (by rw [v1]; exact hwg), v1]
  have ew : |val (lnWN P th) - ws| ≤ 2 / 2 ^ 53 := by
    rw [vw, show pr - 1 - ws = pr - z * r by rw [hwsd]; ring]; exact epr'
  have hone' : r = 1 → val (lnWN P th) = ws := by
    intro hr1
    have hg : OnGrid (val (lnZ th) * val (lnR P th)) := by
      rw [vR, hr1, mul_one]; exact onGrid_val fZ
    have hpz : pr = z := by
      rw [hprd, mul_exact fpr hg, vZ, vR, hr1, mul_one]
    rw [vw, hpz, hwsd, hr1, mul_one]
  have hwm : -(1 / 69) ≤ val (lnWN P th) ∧ val (lnWN P th) ≤ 1 / 54 := by
    by_cases hr1 : r = 1
    · rw [hone' hr1]
      exact ⟨(hone hr1).2.2.1, (hone hr1).2.2.2⟩
    · have h1 := (hother hr1).1
      have := abs_sub_abs_le_abs_sub (val (lnWN P th)) ws
      have h3 : |val (lnWN P th)| ≤ 1 / 255 := by linarith only [this, ew, h1]
      exact ⟨by linarith only [(abs_le.1 h3).1], by linarith only [(abs_le.1 h3).2]⟩
  refine ⟨q, z, r, lh, ll, hz7, hz141, hzx, hr0, hlh, hll, hlam, hKb, fs, vs, fw, ew,
    hwm.1, hwm.2, hwsb, fun hr1 => ⟨(hone hr1).1, (hone hr1).2.1, hone' hr1⟩, hother⟩
end Mathri.Asinh
