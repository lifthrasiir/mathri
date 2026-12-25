/-
The programs behind `csinpi` and `ccospi`: `sinh(π(u + iv))` and `cosh(π(u + iv))` in binary64.

* `|u|` is cut to 480: `e^(480π) > 2^2173`, beyond the range with every nonzero `sin πv` and `cos πv`.
* `πu = p + l` (`Mathri.Complex.Pi.F64.Arg`), and `S`, `C`, `B` are `sinh`, `cosh` and `e^(|πu| - 800)` with
  their first-order corrections.
* `sin πv` is subnormal for tiny `v`, and would lose its relative accuracy, which a large `cosh πu` would
  amplify: below `2^-900` it is `sinpi(2^100·v)`, with the factor `k = 2^-100` in the last product.
* For `|u| ≤ 222` a part is `S·c`, `(C·s)·k` and so on; beyond, the four factors of
  `Mathri.Complex.Sinh.F64.Last`.
-/
module

public import Mathri.Complex.Pi.Promise
public import Mathri.Complex.Pi.F64.Arg
public import Mathri.Complex.Sinh.F64.Ends
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Complex.Pi

open Mathri.IR FloatLib.Floats Mathri.Complex.Sinh
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)

/-! ## Constants -/

def c480 : Binary64 := ExecFloat.Binary.ofNatBits 0x407e000000000000
def cm480 : Binary64 := ExecFloat.Binary.ofNatBits 0xc07e000000000000
def c222 : Binary64 := ExecFloat.Binary.ofNatBits 0x406bc00000000000
def c16th : Binary64 := ExecFloat.Binary.ofNatBits 0x3fb0000000000000
def cTiny : Binary64 := ExecFloat.Binary.ofNatBits 0x07b0000000000000
def cUp : Binary64 := ExecFloat.Binary.ofNatBits 0x4630000000000000
def cDown : Binary64 := ExecFloat.Binary.ofNatBits 0x39b0000000000000
def cOne : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

theorem c480_spec : Fin64 c480 ∧ val c480 = 480 := by
  have := F64.of_decodes (w := 0x407e000000000000) (q := 480) (by decide +kernel)
  exact ⟨this.1, by rw [c480, this.2]; norm_num⟩
theorem cm480_spec : Fin64 cm480 ∧ val cm480 = -480 := by
  have := F64.of_decodes (w := 0xc07e000000000000) (q := -480) (by decide +kernel)
  exact ⟨this.1, by rw [cm480, this.2]; norm_num⟩
theorem c222_spec : Fin64 c222 ∧ val c222 = 222 := by
  have := F64.of_decodes (w := 0x406bc00000000000) (q := 222) (by decide +kernel)
  exact ⟨this.1, by rw [c222, this.2]; norm_num⟩
theorem c16th_spec : Fin64 c16th ∧ val c16th = 1 / 16 := by
  have := F64.of_decodes (w := 0x3fb0000000000000) (q := 1 / 16) (by decide +kernel)
  exact ⟨this.1, by rw [c16th, this.2]; norm_num⟩
theorem cUp_spec : Fin64 cUp ∧ val cUp = 2 ^ 100 := by
  have := F64.of_decodes (w := 0x4630000000000000) (q := 2 ^ 100) (by decide +kernel)
  exact ⟨this.1, by rw [cUp, this.2]; norm_num⟩
theorem cDown_spec : Fin64 cDown ∧ val cDown = 1 / 2 ^ 100 := by
  have := F64.of_decodes (w := 0x39b0000000000000) (q := 1 / 2 ^ 100) (by decide +kernel)
  exact ⟨this.1, by rw [cDown, this.2]; norm_num⟩
theorem cOne_spec : Fin64 cOne ∧ val cOne = 1 := by
  have := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [cOne, this.2]; norm_num⟩

set_option exponentiation.threshold 1000 in
theorem cTiny_spec : Fin64 cTiny ∧ val cTiny = 2 ^ (-900 : ℤ) := by
  have := F64.of_decodes (w := 0x07b0000000000000) (q := 1 / 2 ^ 900) (by decide +kernel)
  refine ⟨this.1, ?_⟩
  rw [cTiny, this.2, show (-900 : ℤ) = -((900 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  push_cast; rw [one_div]

/-! ## The factor `sin πv` -/

/-- `v·2^100` for a tiny `v`, else `v`; and the factor that undoes it. -/
def upF (v : Binary64) : Binary64 := if signF v v < cTiny then v * cUp else v
def downF (v : Binary64) : Binary64 := if signF v v < cTiny then cDown else cOne

theorem sin_scale {a : ℝ} (h0 : a ≠ 0) (h : |a| ≤ 1 / 2 ^ 100) :
    |Real.sin a - 2 ^ 100 * Real.sin (a / 2 ^ 100)| ≤ 1 / 2 ^ 100 * |2 ^ 100 * Real.sin (a / 2 ^ 100)| ∧
      1 / 2 * |a| ≤ |2 ^ 100 * Real.sin (a / 2 ^ 100)| ∧
      |2 ^ 100 * Real.sin (a / 2 ^ 100)| ≤ |a| := by
  have ha := abs_pos.2 h0
  have hK : (0 : ℝ) < 2 ^ 100 := by positivity
  have hb : |a / 2 ^ 100| = |a| / 2 ^ 100 := by rw [abs_div, abs_of_pos hK]
  have h1 := (sin_tiny h0).2
  have h2 := (sin_tiny (t := a / 2 ^ 100) (div_ne_zero h0 hK.ne')).2
  have h3 := half_le_abs_sin (t := a / 2 ^ 100) (by
    rw [hb]; refine (div_le_self ha.le (by norm_num)).trans (h.trans (by norm_num)))
  have h4 := Real.abs_sin_le_abs (x := a / 2 ^ 100)
  rw [hb] at h2 h3 h4
  have e : 2 ^ 100 * (|a| / 2 ^ 100) = |a| := by field_simp
  have k3 : |a| ^ 3 ≤ 1 / 2 ^ 200 * |a| := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le h 2) ha.le
    calc |a| ^ 3 = |a| ^ 2 * |a| := by ring
      _ ≤ (1 / 2 ^ 100) ^ 2 * |a| := this
      _ = _ := by norm_num
  have l1 : 1 / 2 * |a| ≤ |2 ^ 100 * Real.sin (a / 2 ^ 100)| := by
    rw [abs_mul, abs_of_pos hK]
    have := mul_le_mul_of_nonneg_left h3 hK.le
    linarith only [this, e]
  refine ⟨?_, l1, ?_⟩
  · have h5 : |a - 2 ^ 100 * Real.sin (a / 2 ^ 100)| ≤ |a| ^ 3 / 6 := by
      have e1 : a - 2 ^ 100 * Real.sin (a / 2 ^ 100) =
          2 ^ 100 * (a / 2 ^ 100 - Real.sin (a / 2 ^ 100)) := by field_simp
      rw [e1, abs_mul, abs_of_pos hK]
      refine (mul_le_mul_of_nonneg_left h2 hK.le).trans ?_
      have : 2 ^ 100 * ((|a| / 2 ^ 100) ^ 3 / 6) = 1 / 2 ^ 200 * (|a| ^ 3 / 6) := by
        field_simp
      rw [this]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    have h6 := abs_sub_le (Real.sin a) a (2 ^ 100 * Real.sin (a / 2 ^ 100))
    rw [abs_sub_comm (Real.sin a) a] at h6
    have h7 := mul_le_mul_of_nonneg_left l1 (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity)
    refine h6.trans (le_trans ?_ h7)
    refine (add_le_add h1 h5).trans ?_
    have h8 : 1 / 2 ^ 200 * |a| ≤ 1 / 2 ^ 100 * (1 / 2 * |a|) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) ha.le
    linarith only [k3, h8, ha]
  · rw [abs_mul, abs_of_pos hK]
    have := mul_le_mul_of_nonneg_left h4 hK.le
    rwa [e] at this

/-- **The factor `sin πv`** as `y·q`, with `y` known to a relative `2^-53`. -/
theorem sin_factor {f : Binary64 → Binary64} (h : Mathri.Pi.SinPiSpec64 f none) {v : Binary64}
    (hv : Fin64 v) : ∃ y q : ℝ, Fin64 (downF v) ∧ val (downF v) = q ∧ 1 / 2 ^ 100 ≤ q ∧ q ≤ 1 ∧
      Rel (f (upF v)) y (uu + 2 ^ (-90 : ℤ)) ∧ |y| ≤ 1 ∧ (y ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |y|) ∧
      y * q = Real.sin (Real.pi * val v) := by
  obtain ⟨f1, v1⟩ := signF_abs hv
  have hlt := F64.lt_iff f1 cTiny_spec.1
  rw [v1, cTiny_spec.2] at hlt
  have hp := Real.pi_pos
  by_cases ht : |val v| < 2 ^ (-900 : ℤ)
  · unfold upF downF
    rw [ite_eq_left (hlt.2 ht), ite_eq_left (hlt.2 ht)]
    refine ⟨2 ^ 100 * Real.sin (Real.pi * val v), 1 / 2 ^ 100, cDown_spec.1, cDown_spec.2, le_rfl,
      by norm_num, ?_⟩
    have ey : 2 ^ 100 * Real.sin (Real.pi * val v) * (1 / 2 ^ 100) = Real.sin (Real.pi * val v) := by
      field_simp
    by_cases h0 : val v = 0
    · have hvz : v * cUp = v :=
        (pos_mul_zero cUp_spec.1 (by rw [cUp_spec.2]; positivity) (eq_zero64 hv h0)).2
      rw [hvz, sinpi_zero h hv h0, h0, mul_zero, Real.sin_zero, mul_zero]
      refine ⟨⟨hv, by rw [h0]; simp⟩, by rw [abs_zero]; norm_num, fun h => absurd rfl h, zero_mul _⟩
    have hvv : val v * val cUp = val v * 2 ^ 100 := by rw [cUp_spec.2]
    have hsm : |val v * 2 ^ 100| ≤ 2 ^ (-800 : ℤ) := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 100 by positivity)]
      refine (mul_le_mul_of_nonneg_right ht.le (by positivity)).trans (le_of_eq ?_)
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have fu : Fin64 (v * cUp) := F64.mul_fin hv cUp_spec.1 (by
      rw [hvv]; exact hsm.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have vu : val (v * cUp) = val v * 2 ^ 100 := by
      rw [F64.mul_exact fu ?_, hvv]
      rw [hvv]
      obtain ⟨m, e, h1, h2, h3⟩ := F64.onGrid_val hv
      refine ⟨m, e + 100, ?_, h2, by omega⟩
      rw [h1, zpow_add₀ (by norm_num), mul_assoc]; norm_num
    set a := Real.pi * (val v * 2 ^ 100) with ha
    have ha0 : a ≠ 0 := by positivity
    have e1 : Real.pi * val v = a / 2 ^ 100 := by rw [ha]; field_simp
    have ha1 : |a| ≤ 1 / 2 ^ 100 := by
      rw [ha, abs_mul, abs_of_pos hp]
      refine (mul_le_mul Real.pi_lt_four.le hsm (abs_nonneg _) (by norm_num)).trans ?_
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
        show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have ha2 : (2 : ℝ) ^ (-999 : ℤ) ≤ |a| := by
      rw [ha, abs_mul, abs_of_pos hp, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 100 by positivity)]
      have h1 := mul_le_mul_of_nonneg_right (val_lower64 hv h0) (show (0 : ℝ) ≤ 2 ^ 100 by positivity)
      have h2 : (2 : ℝ) ^ (-999 : ℤ) ≤ 2 ^ (-1074 : ℤ) * 2 ^ 100 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      refine (h2.trans h1).trans (le_mul_of_one_le_left (by positivity) ?_)
      linarith only [Real.pi_gt_three]
    obtain ⟨s1, s2, s3⟩ := sin_scale ha0 ha1
    have hr := rel_sinpi h fu (.inr (by
      rw [vu, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 100 by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (val_lower64 hv h0) (by positivity))
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    rw [vu] at hr
    rw [e1] at ey ⊢
    refine ⟨⟨hr.1, ?_⟩, s3.trans (ha1.trans (by norm_num)), fun _ => ?_, ey⟩
    · have h1 := hr.2
      set y := 2 ^ 100 * Real.sin (a / 2 ^ 100)
      have h2 := abs_sub_le (val (f (v * cUp))) (Real.sin a) y
      have h3 := abs_sub_abs_le_abs_sub (Real.sin a) y
      have h4 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 (h3.trans s1)) (show 0 ≤ uu by positivity)
      have h5 : (uu * (1 / 2 ^ 100 + 1) + 1 / 2 ^ 100) * |y| ≤ (uu + 2 ^ (-90 : ℤ)) * |y| :=
        mul_le_mul_of_nonneg_right (by norm_num [uu]) (abs_nonneg _)
      refine le_trans ?_ h5
      rw [add_mul, mul_assoc, add_mul, one_mul]
      exact h2.trans (add_le_add (h1.trans h4) s1)
    · refine le_trans ?_ s2
      rw [show (-1000 : ℤ) = -1 + -999 by norm_num, zpow_add₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_left ha2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      refine le_trans (le_of_eq ?_) this
      norm_num
  · unfold upF downF
    rw [ite_eq_right (fun hc => ht (hlt.1 hc)), ite_eq_right (fun hc => ht (hlt.1 hc))]
    have hv1 := not_lt.1 ht
    refine ⟨Real.sin (Real.pi * val v), 1, cOne_spec.1, cOne_spec.2, by norm_num, le_rfl,
      (rel_sinpi h hv (.inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hv1))).mono
        (by norm_num [uu]), Real.abs_sin_le_one _, fun h0 => ?_, mul_one _⟩
    have hi : ∀ n : ℤ, val v ≠ n := fun n hn => h0 (by rw [hn, sin_pi_int])
    refine le_trans (le_min ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      (sin_pi_lower (F64.onGrid_val hv) hi)
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [hv1, h2, abs_nonneg (val v)]

end Mathri.Complex.Pi
