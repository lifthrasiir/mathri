/-
The polynomials of the binary32 `exp2m1` kernel in any rounding mode `m`: `q ≈ 2^r - 1`
(`qM_spec`, within `2·2^-52·|r|`) and the tiny path (`tinyM_spec`, within `2^-51·|2^x - 1|`),
from Horner's `P2` (`Mathri.Exp2m1.p2M_spec`) and the real analyses of `Mathri.Exp2m1.PolyErr`.
-/
module

public import Mathri.Exp2m1.F32.Fn

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## `q ≈ 2^r - 1` -/

set_option maxHeartbeats 1000000 in
/-- **`q` in any mode**: for a finite `r` with `|r| ≤ 1/64`, zero or at least `2^-30`, within
`2·2^-52·|r|` of `2^r - 1`. -/
theorem qM_spec (m : Mode) {r : Binary64} (hr : Fin64 r) (hra : |val r| ≤ 1 / 64)
    (hr0 : val r = 0 ∨ 1 / 2 ^ 30 ≤ |val r|) :
    Fin64 (qM m r) ∧ |val (qM m r) - ((2 : ℝ) ^ val r - 1)| ≤ 2 / 2 ^ 52 * |val r| := by
  obtain ⟨f1, v1⟩ := vC1
  obtain ⟨fp, ep⟩ := p2M_spec m hr hra
  have hP := P2_le hra
  have hpa : |val (p2M m r)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (p2M m r)) (P2 (val r))
    have k : (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54 : ℝ) ≤ 1 := by norm_num
    linarith only [this, ep, hP, k]
  have b1 : |val (f64w wC1)| ≤ 7 / 10 := by rw [v1]; exact bC1
  obtain ⟨gt, et, nt⟩ := rm_mul m hr fp hra hpa (by norm_num)
  obtain ⟨ga, ea, na⟩ := rm_add m f1 gt (b1.trans (by norm_num : (7 / 10 : ℝ) ≤ 1)) nt
    (by norm_num)
  have hpr : |val r * val (ExecFloat.Binary.add (f64w wC1) (ExecFloat.Binary.mul r (p2M m r) m) m)|
      ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    exact (mul_le_mul hra na (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨gq, eq⟩ := mulM_err m hr ga hpr
  refine ⟨gq, ?_⟩
  rcases hr0 with h0 | h30
  · -- `r = 0`: the last product is exactly zero
    have hz : val (qM m r) = 0 := by
      obtain ⟨-, hv⟩ := mulM_exact m hr ga hpr (by rw [h0, zero_mul]; exact onGrid_zero)
      unfold qM; rw [hv, h0, zero_mul]
    rw [hz, h0, Real.rpow_zero]; norm_num
  · have eq' : |val (qM m r) - val r * val (ExecFloat.Binary.add (f64w wC1)
        (ExecFloat.Binary.mul r (p2M m r) m) m)| ≤
        2 * u * |val r * val (ExecFloat.Binary.add (f64w wC1)
          (ExecFloat.Binary.mul r (p2M m r) m) m)| + |val r| / 2 ^ 900 := by
      have k : 2 * η ≤ |val r| / 2 ^ 900 := by
        have : (2 : ℝ) * η ≤ 1 / 2 ^ 30 / 2 ^ 900 := by norm_num
        exact this.trans (div_le_div_of_nonneg_right h30 (by positivity))
      exact eq.trans (add_le_add le_rfl k)
    have h := q_real hra b1 hP ep et ea eq'
    rw [v1] at h
    exact q_err poly_main hra h

/-! ## The tiny path -/

set_option maxHeartbeats 1000000 in
/-- **The tiny path in any mode**: for a nonzero finite binary32 `x` with `|x| ≤ 1/128`, within
`2^-51·|2^x - 1|` of `2^x - 1`. -/
theorem tinyM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0)
    (hxa : |F32.val x| ≤ 1 / 128) :
    Fin64 (tinyM m (extM m x)) ∧
      |val (tinyM m (extM m x)) - ((2 : ℝ) ^ F32.val x - 1)| ≤
        1 / 2 ^ 51 * |(2 : ℝ) ^ F32.val x - 1| := by
  obtain ⟨fd, vd⟩ := extM_spec m hx
  set d := extM m x with hdd
  set X := F32.val x with hXd
  obtain ⟨fH, vH⟩ := vC1H
  obtain ⟨fL, vL⟩ := vC1L
  obtain ⟨M, e, hMe, hM, he⟩ := F32.onGrid_val hx
  rw [← hXd] at hMe
  have hda : |val d| ≤ 1 / 64 := by rw [vd]; exact hxa.trans (by norm_num)
  -- `2η` against `|X|`
  have hX149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |X| := by
    have hM1 : (1 : ℝ) ≤ |(M : ℝ)| := by
      have : M ≠ 0 := by rintro rfl; exact hx0 (by rw [hMe]; simp)
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs this
    rw [hMe, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
    calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
      _ = 1 * 2 ^ e := (one_mul _).symm
      _ ≤ |(M : ℝ)| * 2 ^ e := mul_le_mul_of_nonneg_right hM1 (by positivity)
  have hη : 2 * η ≤ |X| / 2 ^ 900 := by
    have : (2 : ℝ) * η ≤ 2 ^ (-149 : ℤ) / 2 ^ 900 := by norm_num
    exact this.trans (div_le_div_of_nonneg_right hX149 (by positivity))
  -- the exact first product
  have hX1 : X * (qC1H : ℝ) = ((M * 372130558 : ℤ) : ℝ) * 2 ^ (e - 29) := by
    rw [hMe, zpow_sub₀ (by norm_num)]; unfold qC1H; push_cast; ring
  have hg0 : OnGrid (val d * val (f64w wC1H)) := by
    rw [vd, vH, hX1]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [abs_mul]
    have h1 : |(372130558 : ℤ)| = 372130558 := by norm_num
    rw [h1]; omega
  have hp0 : |val d * val (f64w wC1H)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vd, vH, abs_mul]
    exact (mul_le_mul hxa (le_of_eq rfl) (abs_nonneg _) (by norm_num)).trans
      (by unfold qC1H; norm_num [abs_of_pos])
  obtain ⟨g0, v0⟩ := mulM_exact m fd fH hp0 hg0
  -- the rest
  obtain ⟨fp, ep⟩ := p2M_spec m fd hda
  have hP := P2_le hda
  have hpa : |val (p2M m d)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (p2M m d)) (P2 (val d))
    have k : (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54 : ℝ) ≤ 1 := by norm_num
    linarith only [this, ep, hP, k]
  have bL : |val (f64w wC1L)| ≤ 1 := by rw [vL]; exact bC1L.trans (by norm_num)
  obtain ⟨g2, e2, n2⟩ := rm_mul m fd fp hda hpa (by norm_num)
  obtain ⟨ga, ea, na⟩ := rm_add m fL g2 bL n2 (by norm_num)
  obtain ⟨g1, e1, n1⟩ := rm_mul m fd ga hda na (by norm_num)
  have hy : |val (ExecFloat.Binary.mul d (f64w wC1H) m) +
      val (ExecFloat.Binary.mul d (ExecFloat.Binary.add (f64w wC1L)
        (ExecFloat.Binary.mul d (p2M m d) m) m) m)| ≤ 2 ^ (1023 : ℤ) := by
    refine (abs_add_le _ _).trans ?_
    rw [v0]
    have k : (1 / 64 * 1 : ℝ) + (2 * (1 / 64 * (2 * (1 + (2 * (1 / 64 * 1) + 1)) + 1)) + 1) ≤
        2 ^ (1023 : ℤ) := by norm_num
    have k2 : |val d * val (f64w wC1H)| ≤ 1 / 64 * 1 := by
      rw [abs_mul]
      exact mul_le_mul hda (by rw [vH]; unfold qC1H; norm_num [abs_of_pos]) (abs_nonneg _)
        (by norm_num)
    linarith only [k, k2, n1]
  obtain ⟨gy, ey⟩ := addM_err m g0 g1 hy
  refine ⟨gy, ?_⟩
  rw [v0] at ey
  rw [vL] at ea
  have hdx : |val d| ≤ 1 / 128 := by rw [vd]; exact hxa
  have hη' : 2 * η ≤ |val d| / 2 ^ 900 := by rw [vd]; exact hη
  have h := tiny_real poly_tiny bC1L hdx hη' ep hP (m0 := val d * val (f64w wC1H))
    (by rw [vH]) e2 ea e1 ey
  rw [vd] at h
  exact h

end Mathri.Exp2m1
