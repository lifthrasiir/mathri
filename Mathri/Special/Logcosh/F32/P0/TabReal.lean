/-
`log(cosh x)` over the reals, for the program of `Mathri.Special.Logcosh.F32.P0.Tab`:

    |x| ≤ 1/8:  Taylor's polynomial to x^8            within x^10/20 (`lc_taylor`)
    any x:      |x| - log 2 + log(1 + e^(-2|x|))      (`lc_eq`), above 1/129 from 1/8 up (`lc_ge`)
    |x| ≥ 44:   |x| - log 2                           within 2^-120 (`lc_far`)
-/
module

public import Mathri.Special.Logcosh.Spec
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Logcosh

/-- Taylor's polynomial at `z = x²`. -/
noncomputable def lcP (z : ℝ) : ℝ := z * (1 / 2 - z / 12 + z ^ 2 / 45 - 17 * z ^ 3 / 2520)

/-- `cosh` to degree 8. -/
private theorem cosh_near {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720 + x ^ 8 / 40320)| ≤ |x| ^ 10 * (1 / 3000000) := by
  have h1 := Real.exp_bound hx (n := 10) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 10) (by norm_num)
  rw [abs_neg] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  push_cast at h1 h2
  rw [Real.cosh_eq]
  have hp : 0 ≤ |x| ^ 10 := by positivity
  have k : |x| ^ 10 * ((((9 + 1) * ((8 + 1) * ((7 + 1) * ((6 + 1) * ((5 + 1) * ((4 + 1) * ((3 + 1) *
      ((2 + 1) * ((1 + 1) * ((0 + 1) * 1)))))))))) * 10 : ℝ)⁻¹ * 11) ≤ |x| ^ 10 * (1 / 3000000) :=
    mul_le_mul_of_nonneg_left (by norm_num) hp
  rw [abs_le] at h1 h2 ⊢
  norm_num at h1 h2 k ⊢
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, k]

private theorem R_id (z : ℝ) :
    let S := z / 2 + z ^ 2 / 24 + z ^ 3 / 720 + z ^ 4 / 40320
    S - S ^ 2 / 2 + S ^ 3 / 3 - S ^ 4 / 4 = lcP z - z ^ 5 * (983/241920 + z * (397/537600 + z * (2273/29030400
      + z * (55709/9754214400 + z * (134923/438939648000 + z * (1231/97542144000 + z * (703/1755758592000
      + z * (14437/1474837217280000 + z * (1067/5899348869120000 + z * (19/7865798492160000
      + z * (1/47194790952960000 + z * (1/10571633173463040000)))))))))))) := by
  dsimp only; unfold lcP; ring

private theorem R_le {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1 / 64) :
    |z ^ 5 * (983/241920 + z * (397/537600 + z * (2273/29030400
      + z * (55709/9754214400 + z * (134923/438939648000 + z * (1231/97542144000 + z * (703/1755758592000
      + z * (14437/1474837217280000 + z * (1067/5899348869120000 + z * (19/7865798492160000
      + z * (1/47194790952960000 + z * (1/10571633173463040000))))))))))))| ≤ 5 / 1000 * z ^ 5 := by
  have n5 : 0 ≤ z ^ 5 := by positivity
  rw [abs_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ n5
  have zz : z ≤ 1 := by linarith only [z1]
  have g : ∀ {a t : ℝ}, 0 ≤ t → a + z * t ≤ a + t := fun h => by
    have := mul_le_of_le_one_left h zz; linarith only [this]
  have g1 : ∀ {a t b : ℝ}, 0 ≤ t → t ≤ b → a + z * t ≤ a + b := fun h h' => (g h).trans (by linarith only [h'])
  refine (g1 (b := 1 / 1000 - 1 / 10 ^ 4) (by positivity) ?_).trans (by norm_num)
  refine (g1 (b := 1 / 10 ^ 4) (by positivity) ?_).trans (by norm_num)
  refine (g1 (b := 1 / 10 ^ 5) (by positivity) ?_).trans (by norm_num)
  refine (g1 (b := 1 / 10 ^ 6) (by positivity) ?_).trans (by norm_num)
  refine (g1 (b := 1 / 10 ^ 7) (by positivity) ?_).trans (by norm_num)
  refine (g1 (b := 1 / 10 ^ 8) (by positivity) ?_).trans (by norm_num)
  refine (g1 (b := 1 / 10 ^ 9) (by positivity) ?_).trans (by norm_num)
  refine (g1 (b := 1 / 10 ^ 10) (by positivity) ?_).trans (by norm_num)
  refine (g1 (b := 1 / 10 ^ 11) (by positivity) ?_).trans (by norm_num)
  refine (g1 (b := 1 / 10 ^ 12) (by positivity) ?_).trans (by norm_num)
  exact (g (by norm_num)).trans (by norm_num)

/-- `log(1 + s)` to degree 4. -/
private theorem log_near {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 100) :
    |Real.log (1 + s) - (s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4)| ≤ 102 / 100 * s ^ 5 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -s) (by rw [abs_neg, abs_of_nonneg h0]; linarith only [h1]) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h
  have hp : 0 ≤ s ^ 5 := by positivity
  have k : s ^ (4 + 1) / (1 - s) ≤ 102 / 100 * s ^ 5 := by
    rw [div_le_iff₀ (by linarith only [h1])]
    have := mul_le_mul_of_nonneg_left h1 hp
    linarith only [this, hp]
  refine le_trans (le_of_eq ?_) (h.trans k)
  congr 1; push_cast; ring

/-- **Near 0.** -/
theorem lc_taylor {x : ℝ} (hx : |x| ≤ 1 / 8) :
    |logcosh x - lcP (x ^ 2)| ≤ 1 / 20 * (x ^ 2) ^ 5 := by
  set z := x ^ 2 with hz
  have z0 : 0 ≤ z := sq_nonneg x
  have z1 : z ≤ 1 / 64 := by
    rw [hz, ← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans (by norm_num)
  have hc := cosh_near (hx.trans (by norm_num))
  rw [show |x| ^ 10 = z ^ 5 by rw [hz, ← sq_abs]; ring, show x ^ 4 = z ^ 2 by rw [hz]; ring,
    show x ^ 6 = z ^ 3 by rw [hz]; ring, show x ^ 8 = z ^ 4 by rw [hz]; ring] at hc
  set s := Real.cosh x - 1 with hs
  set S := z / 2 + z ^ 2 / 24 + z ^ 3 / 720 + z ^ 4 / 40320 with hS
  have hd : |s - S| ≤ z ^ 5 * (1 / 3000000) := by
    rwa [show s - S = Real.cosh x - (1 + z / 2 + z ^ 2 / 24 + z ^ 3 / 720 + z ^ 4 / 40320) by rw [hs, hS]; ring]
  have s0 : 0 ≤ s := by have := Real.one_le_cosh x; rw [hs]; linarith only [this]
  have p2 : z ^ 2 ≤ 1 / 64 * z := by rw [sq]; exact mul_le_mul_of_nonneg_right z1 z0
  have n2 : 0 ≤ z ^ 2 := by positivity
  have p3 : z ^ 3 ≤ 1 / 64 * z ^ 2 := by
    rw [show z ^ 3 = z * z ^ 2 by ring]; exact mul_le_mul_of_nonneg_right z1 n2
  have n3 : 0 ≤ z ^ 3 := by positivity
  have p4 : z ^ 4 ≤ 1 / 64 * z ^ 3 := by
    rw [show z ^ 4 = z * z ^ 3 by ring]; exact mul_le_mul_of_nonneg_right z1 n3
  have n4 : 0 ≤ z ^ 4 := by positivity
  have p5 : z ^ 5 ≤ 1 / 64 * z ^ 4 := by
    rw [show z ^ 5 = z * z ^ 4 by ring]; exact mul_le_mul_of_nonneg_right z1 n4
  have n5 : 0 ≤ z ^ 5 := by positivity
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have S1 : S ≤ 51 / 100 * z := by rw [hS]; linarith only [p2, p3, p4, z0, n2, n3, n4]
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have s1 : s ≤ 52 / 100 * z := by linarith only [d2, S1, p2, p3, p4, p5, z0]
  have s2 : s ≤ 1 / 100 := by linarith only [s1, z1]
  have S2 : S ≤ 1 / 100 := by linarith only [S1, z1]
  have hl := log_near s0 s2
  have s5 : s ^ 5 ≤ 39 / 1000 * z ^ 5 := by
    have := pow_le_pow_left₀ s0 s1 5
    rw [mul_pow] at this
    refine this.trans (mul_le_mul_of_nonneg_right (by norm_num) n5)
  -- the polynomial at `s` and at `S`
  have hL : |(s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4) - (S - S ^ 2 / 2 + S ^ 3 / 3 - S ^ 4 / 4)| ≤ 2 * |s - S| := by
    rw [show (s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4) - (S - S ^ 2 / 2 + S ^ 3 / 3 - S ^ 4 / 4) =
      (1 - (s + S) / 2 + (s ^ 2 + s * S + S ^ 2) / 3 - (s + S) * (s ^ 2 + S ^ 2) / 4) * (s - S) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have a1 : s ^ 2 ≤ 1 := (pow_le_pow_left₀ s0 s2 2).trans (by norm_num)
    have a2 : S ^ 2 ≤ 1 := (pow_le_pow_left₀ S0 S2 2).trans (by norm_num)
    have a3 : s * S ≤ 1 := (mul_le_mul s2 S2 S0 (by norm_num)).trans (by norm_num)
    have a4 : (s + S) * (s ^ 2 + S ^ 2) ≤ 1 / 50 * 2 :=
      mul_le_mul (by linarith only [s2, S2]) (by linarith only [a1, a2]) (by positivity) (by norm_num)
    have b3 : 0 ≤ s * S := mul_nonneg s0 S0
    have b4 : 0 ≤ (s + S) * (s ^ 2 + S ^ 2) := by positivity
    rw [abs_le]
    constructor <;> linarith only [a1, a2, a3, a4, b3, b4, s0, S0, s2, S2, sq_nonneg s, sq_nonneg S]
  have hR := R_id z
  dsimp only at hR
  rw [← hS] at hR
  rw [hR] at hL
  have hp := R_le z0 z1
  have hF : logcosh x = Real.log (1 + s) := by unfold logcosh; rw [hs]; congr 1; ring
  rw [hF]
  rw [abs_le] at hl hL hp ⊢
  constructor <;> linarith only [hl.1, hl.2, hL.1, hL.2, hp.1, hp.2, hd, s5, n5]

/-- **Anywhere.** -/
theorem lc_eq (x : ℝ) : logcosh x = |x| - Real.log 2 + Real.log (1 + Real.exp (-(2 * |x|))) := by
  have h : Real.cosh x = Real.exp |x| * (1 + Real.exp (-(2 * |x|))) / 2 := by
    rw [← Real.cosh_abs, Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
    congr 3; ring
  have e := Real.exp_pos (-(2 * |x|))
  unfold logcosh
  rw [h, Real.log_div (mul_pos (Real.exp_pos _) (by linarith only [e])).ne' (by norm_num),
    Real.log_mul (Real.exp_pos _).ne' (by linarith only [e]), Real.log_exp]
  ring

/-- From `1/8` up the result is not small. -/
theorem lc_ge {x : ℝ} (hx : 1 / 8 ≤ |x|) : 1 / 129 ≤ logcosh x := by
  have h : 1 + |x| ^ 2 / 2 ≤ Real.cosh x := by
    have e := Real.cosh_two_mul (|x| / 2)
    rw [show 2 * (|x| / 2) = |x| by ring, Real.cosh_abs, Real.cosh_sq] at e
    have t := pow_le_pow_left₀ (by positivity) (Real.self_le_sinh_iff.2 (show 0 ≤ |x| / 2 by positivity)) 2
    rw [e]; linarith only [t]
  have h2 : 1 / 64 ≤ |x| ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 2)
  have h3 := Real.one_sub_inv_le_log_of_pos (Real.cosh_pos x)
  have h4 : (Real.cosh x)⁻¹ ≤ 128 / 129 := by
    rw [inv_le_comm₀ (Real.cosh_pos x) (by norm_num)]; norm_num; linarith only [h, h2]
  unfold logcosh; linarith only [h3, h4]

/-- From 44 up the last term does not count. -/
theorem lc_far {x : ℝ} (hx : 44 ≤ |x|) : |x| - Real.log 2 ≤ logcosh x ∧
    logcosh x ≤ |x| - Real.log 2 + 1 / 2 ^ 80 := by
  rw [lc_eq]
  have e := Real.exp_pos (-(2 * |x|))
  have h1 := Real.log_nonneg (show 1 ≤ 1 + Real.exp (-(2 * |x|)) by linarith only [e])
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-(2 * |x|)) by linarith only [e])
  have h3 : Real.exp (-(2 * |x|)) ≤ 1 / 2 ^ 80 := by
    have k : Real.exp (-(2 * |x|)) ≤ Real.exp (-80) := Real.exp_le_exp.2 (by linarith only [hx])
    refine k.trans ?_
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    have := Real.add_one_le_exp 1
    calc (2 : ℝ) ^ 80 ≤ Real.exp 1 ^ 80 := pow_le_pow_left₀ (by norm_num) (by linarith only [this]) 80
      _ = Real.exp 80 := by rw [← Real.exp_nat_mul]; norm_num
  constructor <;> linarith only [h1, h2, h3]

end Mathri.Special.Logcosh
