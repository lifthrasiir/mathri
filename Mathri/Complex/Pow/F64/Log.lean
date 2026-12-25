/-
The logarithm of the binary64 complex powers (`logF`), from a `clog` or `clog1p` within 8 ulp in each
part: relative errors `2^-49` and an absolute one that times `|w|` is below `2^-90` (`logF_near`).
-/
module

public import Mathri.Complex.Pow.F64.Core
import Mathri.F64.Sign
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathri.F64.Ops
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Complex.Pow.F64

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val d64 OnGrid)
open Mathri.Complex.Log (off absF absF_spec clogV CLogSpec64 isNegZero64)

set_option exponentiation.threshold 2000

/-! ## The exact logarithm -/

private theorem clogV_or (u y : ℝ) (b : Bool) :
    ‖clogV 1 u y b‖ = ‖Complex.log ⟨u, y⟩‖ ∧ (clogV 1 u y b).re = (Complex.log ⟨u, y⟩).re ∧
      |(clogV 1 u y b).im| = |(Complex.log ⟨u, y⟩).im| := by
  unfold clogV
  rw [Complex.ofReal_one, div_one]
  cases b
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨Complex.norm_conj _, rfl, abs_neg _⟩

private theorem negz {y : Binary64} (hb : isNegZero64 y = true) : val y = 0 := by
  have h : ExecFloat.Binary.toNatBits y = 0x8000000000000000 := of_decide_eq_true hb
  exact (F64.zero_of_magword (by rw [h]; norm_num)).2

/-- A nonzero `u`, `x` or `1 + x`, is at least `2^-1074`. -/
private theorem u_ge (one : Bool) {x : Binary64} (hx : Fin64 x) (h : off one + val x ≠ 0) :
    1 / 2 ^ 1074 ≤ |off one + val x| := by
  obtain ⟨m, e, hv, -, he⟩ := F64.onGrid_val hx
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e + 1074)
  have e1 : val x = ((m * 2 ^ k : ℤ) : ℝ) * (1 / 2 ^ 1074) := by
    rw [hv, show e = k + (-1074) by omega, zpow_add₀ (by norm_num),
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, zpow_natCast, mul_assoc]
    congr 2
    rw [zpow_neg, one_div]; norm_cast
  obtain ⟨j, hj⟩ : ∃ j : ℤ, off one + val x = (j : ℝ) * (1 / 2 ^ 1074) := by
    cases one
    · exact ⟨m * 2 ^ k, by rw [← e1]; simp only [off, Bool.false_eq_true, ite_false, zero_add]⟩
    · refine ⟨2 ^ 1074 + m * 2 ^ k, ?_⟩
      rw [e1, Int.cast_add, add_mul]
      simp only [off, ite_true]
      congr 1
      rw [Int.cast_pow, Int.cast_ofNat, mul_one_div, div_self (by positivity)]
  rw [hj] at h ⊢
  have j0 : j ≠ 0 := by rintro rfl; simp at h
  have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs j0
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 1074)]
  exact le_mul_of_one_le_left (by positivity) h1

/-- The logarithm is at most 1100 in each part. -/
private theorem log_bound (one : Bool) {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)
    (h : off one + val x ≠ 0 ∨ val y ≠ 0) :
    |(Complex.log ⟨off one + val x, val y⟩).re| ≤ 1100 ∧
      |(Complex.log ⟨off one + val x, val y⟩).im| ≤ 1100 := by
  set z : ℂ := ⟨off one + val x, val y⟩ with hz
  have hpi := Real.pi_lt_four
  refine ⟨?_, ?_⟩
  · rw [Complex.log_re]
    have lo : 1 / 2 ^ 1074 ≤ ‖z‖ := by
      rcases h with h | h
      · exact (u_ge one hx h).trans (Complex.abs_re_le_norm z)
      · have := u_ge false hy (by simpa [off] using h)
        simp only [off, Bool.false_eq_true, ite_false, zero_add] at this
        exact this.trans (Complex.abs_im_le_norm z)
    have mx : ∀ {a : Binary64}, Fin64 a → |val a| ≤ 2 ^ 1024 := fun f =>
      (Model.abs_toReal_le_posMaxFinite_of_isFinite _ f).trans F64.max_lt_two_1024.le
    have hi : ‖z‖ ≤ 2 ^ 1026 := by
      have a := Complex.norm_le_abs_re_add_abs_im z
      have b := mx hx
      have c := mx hy
      have d : |z.re| ≤ 1 + |val x| := by
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        cases one <;> simp [off]
      have e : |z.im| = |val y| := rfl
      have t : (2 : ℝ) ^ 1026 = 4 * 2 ^ 1024 := by norm_num
      have t1 : (1 : ℝ) ≤ 2 ^ 1024 := one_le_pow₀ (by norm_num)
      rw [t]; linarith only [a, b, c, d, e, t1]
    have p : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) lo
    have l1 := Real.log_le_log p hi
    have l2 := Real.log_le_log (by positivity) lo
    rw [one_div, Real.log_inv, Real.log_pow] at l2
    rw [Real.log_pow] at l1
    have g := Real.log_two_lt_d9
    push_cast at l1 l2
    rw [abs_le]; constructor <;> linarith only [l1, l2, g]
  · rw [Complex.log_im]
    exact (Complex.abs_arg_le_pi z).trans (by linarith only [hpi])

/-- A binary64 near 1 other than 1 is not nearer than `2^-53`. -/
private theorem eq_one {x : Binary64} (hx : Fin64 x) (h : |val x - 1| < 1 / 2 ^ 53) :
    val x = 1 := by
  obtain ⟨m, e, hv, hm, -⟩ := F64.onGrid_val hx
  have hlt := (abs_lt.1 h).1
  have he : -53 ≤ e := by
    by_contra hc
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (m : ℝ) ≤ 2 ^ 53 := by exact_mod_cast (le_abs_self m).trans hm.le
    have h3 : val x ≤ 2 ^ 53 * 2 ^ (-54 : ℤ) := by
      rw [hv]; exact mul_le_mul h2 h1 (by positivity) (by positivity)
    norm_num at h3 hlt; linarith only [h3, hlt]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e + 53)
  have e1 : val x - 1 = ((m * 2 ^ k - 2 ^ 53 : ℤ) : ℝ) * (1 / 2 ^ 53) := by
    rw [hv, show e = k + (-53) by omega, zpow_add₀ (by norm_num)]
    push_cast; rw [zpow_natCast]; norm_num; ring
  rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 53)] at h
  have h0 : |((m * 2 ^ k - 2 ^ 53 : ℤ) : ℝ)| < 1 := by
    by_contra hc
    exact absurd h (not_lt.2 (le_mul_of_one_le_left (by positivity) (not_lt.1 hc)))
  have h1 : m * 2 ^ k - 2 ^ 53 = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h0)
  rw [h1] at e1
  simp only [Int.cast_zero, zero_mul] at e1
  linarith only [e1]

/-- The logarithm of anything but `1 + iy` with a tiny `y` is not tiny. -/
private theorem log_ge {x y : Binary64} (hx : Fin64 x) (hz : val x ≠ 0 ∨ val y ≠ 0)
    (h : ¬ (val x = 1 ∧ |val y| < 1 / 2 ^ 500)) :
    1 / 2 ^ 502 ≤ ‖Complex.log ⟨val x, val y⟩‖ := by
  by_contra hc
  have hc := not_le.1 hc
  set z : ℂ := ⟨val x, val y⟩ with hzd
  have hz0 : z ≠ 0 := by
    intro e
    rcases hz with h | h
    · exact h (congrArg Complex.re e)
    · exact h (congrArg Complex.im e)
  have s1 : (1 : ℝ) / 2 ^ 502 ≤ 1 := by norm_num
  have h1 := Complex.norm_exp_sub_one_sub_id_le (hc.le.trans s1)
  rw [Complex.exp_log hz0] at h1
  have h2 := norm_add_le (z - 1 - Complex.log z) (Complex.log z)
  rw [sub_add_cancel] at h2
  have h3 := mul_le_mul_of_nonneg_left (hc.le.trans s1) (norm_nonneg (Complex.log z))
  rw [← pow_two] at h3
  have t : (1 : ℝ) / 2 ^ 500 = 4 * (1 / 2 ^ 502) := by norm_num
  have h4 : ‖z - 1‖ < 1 / 2 ^ 500 := by rw [t]; linarith only [h1, h2, h3, hc]
  have a := (Complex.abs_re_le_norm (z - 1)).trans_lt h4
  have b := (Complex.abs_im_le_norm (z - 1)).trans_lt h4
  rw [Complex.sub_re, Complex.one_re] at a
  rw [Complex.sub_im, Complex.one_im, sub_zero] at b
  exact h ⟨eq_one hx (a.trans (by norm_num)), b⟩

/-! ## The logarithm as computed -/

private theorem ulp_le (v : ℝ) : 8 * F64.ulp v ≤ 16 * (1 / 2 ^ 53) * |v| + 1 / 2 ^ 1071 := by
  have h4 := F64.halfUlp_le v
  have h5 : Model.halfUlpAt F64.fmt v = F64.ulp v / 2 := by
    unfold Model.halfUlpAt F64.ulp; ring
  have h6 : F64.η = 1 / 2 ^ 1071 / 16 := by unfold F64.η; norm_num
  rw [h5, h6, F64.u_eq] at h4
  generalize (1 : ℝ) / 2 ^ 1071 = t at h4 ⊢
  norm_num at h4 ⊢
  linarith only [h4]

/-- A part of `clog` or `clog1p`. -/
private theorem part_near {z : Binary64} {v : ℝ} (h : F64.Close64 z v 3) (hv : |v| ≤ 1100) :
    Fin64 z ∧ |val z - v| ≤ 16 * (1 / 2 ^ 53) * |v| + 1 / 2 ^ 1071 := by
  have e8 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
  have hu := ulp_le v
  rcases h with ⟨f, h⟩ | ⟨-, h⟩
  · exact ⟨f, by rw [e8] at h; exact h.trans hu⟩
  · exfalso
    rw [e8, F64.max64_def] at h
    have s : (1 : ℝ) / 2 ^ 1071 ≤ 1 := by norm_num
    have big : (10000 : ℝ) ≤ 2 ^ 1024 - 2 ^ 971 := by norm_num
    linarith only [h, hv, hu, s, big]

/-- **`log u` as computed.** -/
theorem logF_near {one : Bool} {lg : Binary64 → Binary64 → Binary64 × Binary64}
    (hl : CLogSpec64 one 1 lg 3) {x y : Binary64} (hz : Reg one x y) {W : ℝ} (hW : 0 ≤ W)
    (h1 : one = true → W ≤ 2 ^ 64)
    (hκ : W * ‖clogV 1 (off one + val x) (val y) (isNegZero64 y)‖ ≤ 2 ^ 40) :
    ∃ η : ℝ, 0 ≤ η ∧ W * η ≤ 1 / 2 ^ 90 ∧
      Fin64 (logF one lg x y).1 ∧ Fin64 (logF one lg x y).2 ∧
      |val (logF one lg x y).1 - (clogV 1 (off one + val x) (val y) (isNegZero64 y)).re| ≤
        16 * (1 / 2 ^ 53) * |(clogV 1 (off one + val x) (val y) (isNegZero64 y)).re| + η ∧
      |val (logF one lg x y).2 - (clogV 1 (off one + val x) (val y) (isNegZero64 y)).im| ≤
        16 * (1 / 2 ^ 53) * |(clogV 1 (off one + val x) (val y) (isNegZero64 y)).im| + η := by
  obtain ⟨hx, hy, hnz⟩ := hz
  obtain ⟨n1, n2, n3⟩ := clogV_or (off one + val x) (val y) (isNegZero64 y)
  have w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    have := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have wt : Fin64 (d64 0x20b0000000000000) ∧ val (d64 0x20b0000000000000) = 1 / 2 ^ 500 := by
    have := F64.of_decodes (w := 0x20b0000000000000) (q := 1 / 2 ^ 500) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨fa, va⟩ := absF_spec hy
  unfold logF
  split_ifs with ht
  · -- `1 + iy`
    obtain ⟨rfl, rfl, ht⟩ := ht
    rw [F64.lt_iff fa wt.1, va, wt.2] at ht
    have z0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := F64.zero_of_magword (by decide)
    have hoff : off false + val (d64 0x3ff0000000000000) = 1 := by rw [w1.2]; simp [off]
    rw [hoff] at n1 n2 n3 hκ ⊢
    by_cases h0 : val y = 0
    · have hl0 : Complex.log ⟨1, val y⟩ = 0 := by
        rw [h0]; exact Complex.log_one
      rw [hl0] at n2 n3
      have e3 : (clogV 1 1 (val y) (isNegZero64 y)).im = 0 := by simpa using n3
      refine ⟨0, le_rfl, by rw [mul_zero]; positivity, z0.1, hy, ?_, ?_⟩
      · rw [n2, z0.2]; simp
      · rw [e3]; dsimp only; rw [h0]; simp
    · have hb : isNegZero64 y = false := by
        cases hb : isNegZero64 y
        · rfl
        · exact absurd (negz hb) h0
      rw [hb] at hκ ⊢
      have e1 : clogV 1 1 (val y) false = Complex.log (1 + (⟨0, val y⟩ : ℂ)) := by
        unfold clogV
        rw [Complex.ofReal_one, div_one, ite_eq_right (by decide)]
        congr 1
        apply Complex.ext <;> simp
      have ny : ‖(⟨0, val y⟩ : ℂ)‖ = |val y| := by
        have e : (⟨0, val y⟩ : ℂ) = (val y : ℂ) * Complex.I := by apply Complex.ext <;> simp
        rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hy1 : |val y| < 1 / 4 := ht.trans (by norm_num)
      have hs := Complex.norm_log_one_add_sub_self_le (z := (⟨0, val y⟩ : ℂ))
        (by rw [ny]; linarith only [hy1])
      rw [← e1, ny] at hs
      have hs' : ‖clogV 1 1 (val y) false - ⟨0, val y⟩‖ ≤ |val y| ^ 2 := by
        refine hs.trans ?_
        have : (1 - |val y|)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith only [hy1]) (by norm_num)]; linarith only [hy1]
        have := mul_le_mul_of_nonneg_left this (sq_nonneg |val y|)
        linarith only [this]
      have hn : |val y| ≤ 2 * ‖clogV 1 1 (val y) false‖ := by
        have a := norm_sub_norm_le (⟨0, val y⟩ : ℂ) (clogV 1 1 (val y) false)
        rw [norm_sub_rev, ny] at a
        have b := mul_le_mul_of_nonneg_left hy1.le (abs_nonneg (val y))
        rw [← pow_two] at b
        linarith only [a, b, hs', abs_nonneg (val y)]
      refine ⟨|val y| ^ 2, by positivity, ?_, z0.1, hy, ?_, ?_⟩
      · have a := mul_le_mul_of_nonneg_left hn hW
        have b : W * |val y| ≤ 2 ^ 41 := by norm_num at hκ ⊢; linarith only [a, hκ]
        have c := mul_le_mul b ht.le (abs_nonneg _) (by positivity)
        rw [pow_two, ← mul_assoc]
        exact c.trans (by norm_num)
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        have := (Complex.abs_re_le_norm _).trans hs'
        rw [Complex.sub_re, sub_zero] at this
        rw [z0.2, zero_sub, abs_neg]; exact this
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        have := (Complex.abs_im_le_norm _).trans hs'
        rw [Complex.sub_im] at this
        rw [abs_sub_comm]; exact this
  · obtain ⟨b1, b2⟩ := log_bound one hx hy hnz
    rw [← n2] at b1
    rw [← n3] at b2
    obtain ⟨c1, c2⟩ := hl.1 x y hx hy hnz
    obtain ⟨f1, e1⟩ := part_near c1 b1
    obtain ⟨f2, e2⟩ := part_near c2 b2
    refine ⟨1 / 2 ^ 1071, by positivity, ?_, f1, f2, e1, e2⟩
    have hW' : W ≤ 2 ^ 900 := by
      cases one
      · have k : 1 / 2 ^ 502 ≤ ‖clogV 1 (off false + val x) (val y) (isNegZero64 y)‖ := by
          rw [n1]
          have e0 : off false + val x = val x := by simp [off]
          rw [e0] at hnz ⊢
          refine log_ge hx hnz (fun h => ht ⟨rfl, eq_of_val (by rw [h.1, w1.2])
            (by rw [w1.2]; norm_num), ?_⟩)
          rw [F64.lt_iff fa wt.1, va, wt.2]; exact h.2
        have a := mul_le_mul_of_nonneg_left k hW
        have b : W * (1 / 2 ^ 502) ≤ 2 ^ 40 := a.trans hκ
        rw [mul_one_div, div_le_iff₀ (by positivity)] at b
        exact b.trans (by norm_num)
      · exact (h1 rfl).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_right hW' (by positivity)).trans (by norm_num)

end Mathri.Complex.Pow.F64
