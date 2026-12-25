/-
The errors of a `clog` and a `cexp` within 8 ulp in each part, in the modulus (`log_near`, `exp_rl`), of
their exact arguments' perturbations (`log_pert`, `exp_near`), and the last step: `cexp` of an exponent
near the exact one, in ulps of the modulus (`exp_nclose`).
-/
module

public import Mathri.Complex.Tgamma.Err
public import Mathri.Complex.Exp.Spec
public import Mathri.Complex.Log.Spec
import Mathri.F64.Ops
import Mathri.Complex.Err
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

namespace Mathri.Complex.Tgamma

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val)
open Mathri.Complex.Log (halfSub halfSub_facts CLogSpec64 clogV isNegZero64)

set_option exponentiation.threshold 2000

/-! ## Ulps -/

theorem ulp_le (v : ℝ) : F64.ulp v ≤ 2 * (1 / 2 ^ 53) * |v| + 2 * halfSub := by
  have h4 := F64.halfUlp_le v
  have h5 : Model.halfUlpAt F64.fmt v = F64.ulp v / 2 := by
    unfold Model.halfUlpAt F64.ulp; ring
  have h6 : F64.η = halfSub := rfl
  rw [h5, h6, F64.u_eq] at h4
  linarith only [h4]

theorem le_ulp {N : ℝ} (h : 0 ≤ N) : 1 / 2 ^ 53 * N ≤ F64.ulp N := by
  have := F64.ulp_ge N
  rw [abs_of_nonneg h] at this
  refine le_trans (le_of_eq ?_) this
  norm_num

/-- The ulp of a part of a value of modulus at most `2N`. -/
theorem ulp_two {a N : ℝ} (h : |a| ≤ 2 * |N|) : F64.ulp a ≤ 2 * F64.ulp N := by
  obtain ⟨c, hc, h1, h2, -⟩ := F64.ulp_spec N
  rw [h1]
  by_cases ha : a = 0
  · have := ulp_le a
    rw [ha, abs_zero, mul_zero, zero_add, ← halfSub_facts.2.2] at this
    rw [ha]
    refine this.trans ((zpow_le_zpow_right₀ (by norm_num) hc).trans ?_)
    have : (0 : ℝ) < 2 ^ c := by positivity
    linarith only [this]
  · refine (F64.ulp_le_of_lt ha (E := c + 54) (by omega) ?_).trans (le_of_eq ?_)
    · refine h.trans_lt ?_
      rw [show c + 54 = 1 + (c + 53) by ring, zpow_add₀ (by norm_num), zpow_one]
      linarith only [h2]
    · rw [show c + 54 - 53 = 1 + c by ring, zpow_add₀ (by norm_num), zpow_one]

private theorem e8 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num

/-- A part within 8 ulp of a value far from the largest one. -/
theorem part_near {z : Binary64} {v : ℝ} (h : F64.Close64 z v 3) (hv : |v| ≤ 2 ^ 1000) :
    Fin64 z ∧ |val z - v| ≤ 16 * halfSub + 16 * (1 / 2 ^ 53) * |v| := by
  have hu := ulp_le v
  rcases h with ⟨f, h⟩ | ⟨-, h⟩
  · rw [e8] at h; exact ⟨f, by linarith only [h, hu]⟩
  · exfalso
    rw [e8, F64.max64_def] at h
    have s : halfSub ≤ 1 := halfSub_facts.2.1.trans (by norm_num)
    have big : 100 * (2 : ℝ) ^ 1000 ≤ 2 ^ 1024 - 2 ^ 971 := by norm_num
    have one : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    generalize (2 : ℝ) ^ 1000 = M at hv big one
    generalize (2 : ℝ) ^ 1024 - 2 ^ 971 = L at h big
    linarith only [h, hv, hu, s, big, one, abs_nonneg v]

theorem parts_near {w : Binary64 × Binary64} {v : ℂ} (h : CClose64 w v 3) (hv : ‖v‖ ≤ 2 ^ 1000) :
    Fin2 w ∧ ‖c64 w - v‖ ≤ 16 * (1 / 2 ^ 53) * ‖v‖ + 24 * halfSub := by
  obtain ⟨f1, h1⟩ := part_near h.1 ((Complex.abs_re_le_norm v).trans hv)
  obtain ⟨f2, h2⟩ := part_near h.2 ((Complex.abs_im_le_norm v).trans hv)
  have s := halfSub_facts.1
  have := norm_parts (z := c64 w - v) (by positivity) (by positivity) h1 h2
  exact ⟨⟨f1, f2⟩, by linarith only [this]⟩

/-! ## The logarithm -/

theorem negz_val {y : Binary64} (hb : isNegZero64 y = true) : val y = 0 := by
  have h : ExecFloat.Binary.toNatBits y = 0x8000000000000000 := of_decide_eq_true hb
  exact (F64.zero_of_magword (by rw [h]; norm_num)).2

/-- `clog z`, `z` off the real axis. -/
theorem log_near {lg : Binary64 → Binary64 → Binary64 × Binary64} (hl : CLogSpec64 false 1 lg 3)
    {z : Binary64 × Binary64} (hz : Fin2 z) (h0 : val z.2 ≠ 0)
    (hv : ‖Complex.log (c64 z)‖ ≤ 2 ^ 1000) : Fin2 (lg z.1 z.2) ∧
      ‖c64 (lg z.1 z.2) - Complex.log (c64 z)‖ ≤
        16 * (1 / 2 ^ 53) * ‖Complex.log (c64 z)‖ + 24 * halfSub := by
  have hb : isNegZero64 z.2 = false := by
    cases hb : isNegZero64 z.2
    · rfl
    · exact absurd (negz_val hb) h0
  have h := hl.1 z.1 z.2 hz.1 hz.2 (.inr h0)
  have e : clogV 1 (Log.off false + val z.1) (val z.2) (isNegZero64 z.2) = Complex.log (c64 z) := by
    unfold clogV Log.off
    rw [hb, Complex.ofReal_one, div_one, ite_eq_right (by decide), ite_eq_right (by decide),
      zero_add]
    rfl
  rw [e] at h
  exact parts_near h hv

/-- `clog z`, `z ≠ 0`: near a logarithm of `z`, on either side of the cut. -/
theorem log_near_any {lg : Binary64 → Binary64 → Binary64 × Binary64} (hl : CLogSpec64 false 1 lg 3)
    {z : Binary64 × Binary64} (hz : Fin2 z) (h0 : c64 z ≠ 0)
    (hv : ‖Complex.log (c64 z)‖ ≤ 2 ^ 1000) : ∃ l : ℂ, Complex.exp l = c64 z ∧
      ‖l‖ = ‖Complex.log (c64 z)‖ ∧ Fin2 (lg z.1 z.2) ∧
      ‖c64 (lg z.1 z.2) - l‖ ≤ 16 * (1 / 2 ^ 53) * ‖l‖ + 24 * halfSub := by
  have h := hl.1 z.1 z.2 hz.1 hz.2 (by
    by_contra hc
    push Not at hc
    refine h0 (Complex.ext ?_ hc.2)
    have := hc.1
    unfold Log.off at this
    rwa [ite_eq_right (by decide), zero_add] at this)
  have e : clogV 1 (Log.off false + val z.1) (val z.2) (isNegZero64 z.2) =
      if isNegZero64 z.2 = true then (starRingEnd ℂ) (Complex.log (c64 z)) else Complex.log (c64 z) := by
    have o : Log.off false + val z.1 = val z.1 := zero_add _
    unfold clogV
    rw [o, Complex.ofReal_one, div_one]
    rfl
  rw [e] at h
  cases hb : isNegZero64 z.2
  · rw [hb, ite_eq_right (by decide)] at h
    exact ⟨_, Complex.exp_log h0, rfl, parts_near h hv⟩
  · rw [hb, ite_eq_left rfl] at h
    refine ⟨_, ?_, RCLike.norm_conj _, parts_near h (by rwa [RCLike.norm_conj])⟩
    rw [Complex.exp_conj, Complex.exp_log h0]
    refine Complex.ext rfl ?_
    rw [Complex.conj_im]
    change -val z.2 = val z.2
    rw [negz_val hb, neg_zero]

/-- `log(1 + ξ)` for a small `ξ`. -/
theorem log_one_small {ξ : ℂ} (h : ‖ξ‖ ≤ 1 / 2 ^ 10) :
    ‖Complex.log (1 + ξ)‖ ≤ 1001 / 1000 * ‖ξ‖ := by
  have n0 := norm_nonneg ξ
  refine (Complex.norm_log_one_add_le (h.trans_lt (by norm_num))).trans ?_
  have h1 : (1 - ‖ξ‖)⁻¹ ≤ 1024 / 1023 := by
    rw [inv_le_comm₀ (by linarith only [h]) (by norm_num)]; linarith only [h]
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖ξ‖)
  have h3 := mul_le_mul_of_nonneg_left h n0
  rw [← pow_two] at h3
  linarith only [h2, h3, n0]

/-- The logarithm of a perturbed argument, right of the imaginary axis. -/
theorem log_pert {a b : ℂ} {η : ℝ} (ha : 0 < a.re) (hb : 0 < b.re) (hη : η ≤ 1 / 2 ^ 10)
    (h : ‖a - b‖ ≤ η * ‖b‖) : ‖Complex.log a - Complex.log b‖ ≤ 1001 / 1000 * η := by
  have a0 : a ≠ 0 := by rintro rfl; exact lt_irrefl _ ha
  have b0 : b ≠ 0 := by rintro rfl; exact lt_irrefl _ hb
  have nb := norm_pos_iff.2 b0
  have hq : ‖a / b - 1‖ ≤ η := by
    rw [div_sub_one b0, norm_div, div_le_iff₀ nb]; exact h
  have hs := log_one_small (hq.trans hη)
  rw [add_sub_cancel] at hs
  have a1 := (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl ha))
  have b1 := (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hb))
  -- the argument of the quotient is small
  have hi := Complex.abs_im_le_norm (Complex.log (a / b))
  rw [Complex.log_im] at hi
  have e : Complex.log a = Complex.log (a / b) + Complex.log b := by
    have hm : (a / b).arg + b.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      have hp := Real.pi_gt_three
      have := abs_lt.1 b1
      have := abs_le.1 (hi.trans hs)
      constructor <;> linarith only [this, abs_lt.1 b1, hp, hq.trans hη, abs_le.1 (hi.trans hs)]
    have := (Complex.log_mul_eq_add_log_iff (div_ne_zero a0 b0) b0).2 hm
    rwa [div_mul_cancel₀ a b0] at this
  rw [e, add_sub_cancel_right]
  exact hs.trans (mul_le_mul_of_nonneg_left hq (by norm_num))

/-! ## The exponential -/

/-- `e^T` for a `T` near `t`. -/
theorem exp_near {t T : ℂ} {δ : ℝ} (h : ‖T - t‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖Complex.exp T - Complex.exp t‖ ≤ ‖Complex.exp t‖ * (δ * (1 + δ)) := by
  have e : Complex.exp T - Complex.exp t = Complex.exp t * (Complex.exp (T - t) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one, add_sub_cancel]
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have n0 := norm_nonneg (T - t)
  have h1 := Complex.norm_exp_sub_one_sub_id_le (h.trans hδ)
  have h2 := norm_add_le (Complex.exp (T - t) - 1 - (T - t)) (T - t)
  rw [sub_add_cancel] at h2
  have h3 := mul_le_mul h h n0 (n0.trans h)
  rw [← pow_two] at h3
  linarith only [h1, h2, h3, h]

/-- `cexp T` for a `T` within `d·2^-53` of `t`, far from overflow and underflow. -/
theorem exp_rl {w : Binary64 × Binary64} {t T : ℂ} {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 2 ^ 12)
    (h : ‖T - t‖ ≤ d * (1 / 2 ^ 53)) (hN : Mid ‖Complex.exp t‖)
    (hw : CClose64 w (Complex.exp T) 3) :
    Rl w (Complex.exp t) (d + 161 / 10) := by
  obtain ⟨n0, s, n1⟩ := mid_tiny hN
  set N := ‖Complex.exp t‖ with hNd
  have q : d * (1 / 2 ^ 53) ≤ 1 / 2 ^ 41 := by norm_num at hd' ⊢; linarith only [hd']
  have h1 := exp_near h (q.trans (by norm_num))
  have q1 : d * (1 / 2 ^ 53) * (1 + d * (1 / 2 ^ 53)) ≤ (d + 1 / 100) * (1 / 2 ^ 53) := by
    have a := mul_le_mul_of_nonneg_left q (show 0 ≤ d * (1 / 2 ^ 53) by positivity)
    have b := mul_le_mul_of_nonneg_right hd' (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    norm_num at a b ⊢; linarith only [a, b, hd]
  have h2 := h1.trans (mul_le_mul_of_nonneg_left q1 n0.le)
  have h3 := norm_sub_norm_le (Complex.exp T) (Complex.exp t)
  have q2 : (d + 1 / 100) * (1 / 2 ^ 53) ≤ 1 / 2 ^ 40 := by norm_num at hd' ⊢; linarith only [hd']
  have q3 := mul_le_mul_of_nonneg_left q2 n0.le
  have hT : ‖Complex.exp T‖ ≤ (1 + 1 / 2 ^ 40) * N := by linarith only [h2, h3, q3]
  have M : (2 : ℝ) ^ 1000 = 2 * 2 ^ 999 := by rw [← pow_succ']
  obtain ⟨f, e⟩ := parts_near hw (by
    rw [M]; generalize (2 : ℝ) ^ 999 = M at n1 ⊢; linarith only [hT, n1, n0])
  refine ⟨f, ?_⟩
  have := norm_sub_le_norm_sub_add_norm_sub (c64 w) (Complex.exp T) (Complex.exp t)
  linarith only [this, e, h2, hT, s, n0]

private theorem within_of_close {z : Binary64} {r' r D E : ℝ} (h : F64.Close64 z r' 3)
    (hD : |r' - r| ≤ D) (hE : 8 * F64.ulp r' + D ≤ E) : Within64 z r E := by
  obtain ⟨d1, d2⟩ := abs_le.1 hD
  rcases h with ⟨f, h⟩ | ⟨rfl, h⟩
  · rw [e8] at h
    refine .inl ⟨f, ?_⟩
    have := abs_sub_le (val z) r' r
    linarith only [this, h, hD, hE]
  · rw [e8] at h
    unfold F64.infOf64
    by_cases h0 : r' < 0
    · rw [ite_eq_left h0]
      rw [abs_of_neg h0] at h
      exact .inr (.inr ⟨rfl, by linarith only [h, d1, hE]⟩)
    · rw [ite_eq_right h0]
      rw [abs_of_nonneg (not_lt.1 h0)] at h
      exact .inr (.inl ⟨rfl, by linarith only [h, d2, hE]⟩)

/-- **The last step**: `cexp T` for a `T` within `(232 + 248 κ)·2^-53` of `t`. -/
theorem exp_nclose {w : Binary64 × Binary64} {t T : ℂ} {κ : ℝ} (h0 : 0 ≤ κ) (hκ : κ ≤ 2 ^ 40)
    (h : ‖T - t‖ ≤ (232 + 248 * κ) * (1 / 2 ^ 53)) (hw : CClose64 w (Complex.exp T) 3) :
    NClose64 w (Complex.exp t) (2 ^ (8 : ℤ) * (1 + κ)) := by
  have hδ : (232 + 248 * κ) * (1 / 2 ^ 53) ≤ 1 / 32 := by
    norm_num at hκ ⊢; linarith only [hκ]
  have hE := exp_near h (hδ.trans (by norm_num))
  set N := ‖Complex.exp t‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hU := le_ulp hN0
  have hU0 := ulp64_nonneg N
  have hD : ‖Complex.exp T - Complex.exp t‖ ≤ (240 + 256 * κ) * F64.ulp N := by
    refine hE.trans ?_
    have a : (232 + 248 * κ) * (1 / 2 ^ 53) * (1 + (232 + 248 * κ) * (1 / 2 ^ 53)) ≤
        (240 + 256 * κ) * (1 / 2 ^ 53) := by
      have b := mul_le_mul_of_nonneg_left hδ (show 0 ≤ (232 + 248 * κ) * (1 / 2 ^ 53) by positivity)
      have c : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
      have d : 0 ≤ κ * (1 / 2 ^ 53) := by positivity
      linarith only [b, c, d]
    have b := mul_le_mul_of_nonneg_left a hN0
    have c := mul_le_mul_of_nonneg_left hU (show 0 ≤ 240 + 256 * κ by positivity)
    linarith only [b, c]
  have hN2 : ‖Complex.exp T‖ ≤ 2 * |N| := by
    have a := norm_sub_norm_le (Complex.exp T) (Complex.exp t)
    have b : (232 + 248 * κ) * (1 / 2 ^ 53) * (1 + (232 + 248 * κ) * (1 / 2 ^ 53)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hδ (show 0 ≤ (232 + 248 * κ) * (1 / 2 ^ 53) by positivity)
      linarith only [this, hδ]
    have c := mul_le_mul_of_nonneg_left b hN0
    rw [abs_of_nonneg hN0]; linarith only [a, c, hE]
  have hfin : ∀ {r' : ℝ}, |r'| ≤ ‖Complex.exp T‖ →
      8 * F64.ulp r' + (240 + 256 * κ) * F64.ulp N ≤ 2 ^ (8 : ℤ) * (1 + κ) * F64.ulp N := by
    intro r' h
    have := ulp_two (h.trans hN2)
    rw [show (2 : ℝ) ^ (8 : ℤ) = 256 by norm_num]
    linarith only [this, hU0]
  exact ⟨within_of_close hw.1 (((Complex.abs_re_le_norm (Complex.exp T - Complex.exp t))).trans hD)
      (hfin (Complex.abs_re_le_norm _)),
    within_of_close hw.2 (((Complex.abs_im_le_norm (Complex.exp T - Complex.exp t))).trans hD)
      (hfin (Complex.abs_im_le_norm _))⟩

end Mathri.Complex.Tgamma
