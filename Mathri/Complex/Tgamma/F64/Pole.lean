/-
`2^500 sin(πz)` and the greater of its parts in the binary64 `ctgamma`, for `|y| < 12`: within
`(5.6 + 4.4|y|)·2^-53` of the modulus (`pole_ok`), and divided by the greater part (`PoleOk.quot`).
-/
module

public import Mathri.Complex.Tgamma.F64.Odd
import Mathri.Complex.Tgamma.Trans
import Mathri.F64.Ops
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Log (rn_err halfSub absF absF_spec)

set_option exponentiation.threshold 2000

/-- `(a, b)` approximates `s`, and `M` is the greater of `|a|` and `|b|`. -/
structure PoleOk (a b M : Binary64) (s : ℂ) (ρ : ℝ) : Prop where
  fin : Fin2 (a, b)
  fM : Fin64 M
  err : ‖c64 (a, b) - s‖ ≤ ρ * (1 / 2 ^ 53) * ‖s‖
  le : |val a| ≤ val M ∧ |val b| ≤ val M
  ge : val M ≤ ‖c64 (a, b)‖
  lo : 1 / 2 ^ 600 ≤ val M
  hi : val M ≤ 2 ^ 600
  rho : 0 ≤ ρ ∧ ρ ≤ 100

theorem max_spec {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) : Fin64 (maxF a b) ∧
    (|val a| ≤ val (maxF a b) ∧ |val b| ≤ val (maxF a b)) ∧ val (maxF a b) ≤ ‖c64 (a, b)‖ := by
  obtain ⟨f1, v1⟩ := absF_spec ha
  obtain ⟨f2, v2⟩ := absF_spec hb
  have key := F64.lt_iff f1 f2
  rw [v1, v2] at key
  unfold maxF
  by_cases h : absF a < absF b
  · rw [ite_eq_left (decide_eq_true h), v2]
    exact ⟨f2, ⟨(key.1 h).le, le_rfl⟩, Complex.abs_im_le_norm (c64 (a, b))⟩
  · rw [ite_eq_right fun k => h (of_decide_eq_true k), v1]
    exact ⟨f1, ⟨le_rfl, not_lt.1 fun k => h (key.2 k)⟩, Complex.abs_re_le_norm (c64 (a, b))⟩

/-- `2^500 sin(πz)`. -/
noncomputable def sinP (z : ℂ) : ℂ := (2 ^ 500 : ℝ) * Complex.sin (Real.pi * z)

theorem sinP_parts (x y : ℝ) : (sinP ⟨x, y⟩).re = Real.sin (Real.pi * x) * 2 ^ 500 * Real.cosh (Real.pi * y) ∧
    (sinP ⟨x, y⟩).im = Real.cos (Real.pi * x) * (Real.sinh (Real.pi * y) * 2 ^ 500) := by
  obtain ⟨h1, h2⟩ := csin_parts (Real.pi * x) (Real.pi * y)
  unfold sinP
  rw [Mathri.Complex.Pi.pi_mk, Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1, h2]
  constructor <;> ring

theorem pole_ok {sp cp sh ch : Binary64 → Binary64} (hsp : Mathri.Pi.SinPiSpec64 sp none)
    (hcp : Mathri.Pi.CosPiSpec64 cp none) (hsh : Mathri.Sinh.SinhSpec64CR sh) (hch : Mathri.Sinh.CoshSpec64CR ch)
    {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (h : |val y| ≤ 12) (h0 : val y ≠ 0) :
    PoleOk (poleF sp cp sh ch x y).1 (poleF sp cp sh ch x y).2
      (maxF (poleF sp cp sh ch x y).1 (poleF sp cp sh ch x y).2) (sinP (c64 (x, y)))
      (56 / 10 + 44 / 10 * |val y|) := by
  have y0 := abs_nonneg (val y)
  obtain ⟨a1, a2⟩ := rel_oddsin hsp hx
  obtain ⟨b1, b2⟩ := rel_ch hch hy h
  obtain ⟨c1, c2, c3⟩ := rel_oddsinh hsh hy h h0
  have d1 := Mathri.Complex.Pi.rel_cospi hcp hx
  have d2 : Rm 53 0 (Real.cos (Real.pi * val x)) := by
    by_cases hi : ∃ n : ℤ, val x = n + 1 / 2
    · obtain ⟨n, hn⟩ := hi
      exact .inl (by rw [hn, Mathri.Complex.Pi.cos_pi_half])
    · push Not at hi
      refine .inr ⟨le_trans (le_of_eq ?_) (Mathri.Complex.Pi.cos_pi_lower (F64.onGrid_val hx) hi), ?_⟩
      · rw [zpow_neg, one_div]; norm_cast
      · rw [pow_zero]; exact Real.abs_cos_le_one _
  have u0 : (0 : ℝ) < uu := by rw [uu_eq]; norm_num
  have A := a1.mul b1 (l := (56 / 10 + 44 / 10 * |val y|) * uu) (by positivity)
    (by rw [uu_eq]; norm_num; linarith only [h]) ((a2.mul b2).nml (by norm_num) (by norm_num))
    (by rw [uu_eq]; norm_num; linarith only [h, y0])
  have B := d1.mul c1 (l := (56 / 10 + 44 / 10 * |val y|) * uu) u0.le
    (by rw [uu_eq]; norm_num; linarith only [h]) ((d2.mul (.inr ⟨c2, c3⟩)).nml (by norm_num) (by norm_num))
    (by rw [uu_eq]; norm_num; linarith only [h, y0])
  obtain ⟨p1, p2⟩ := sinP_parts (val x) (val y)
  change (sinP (c64 (x, y))).re = _ at p1
  change (sinP (c64 (x, y))).im = _ at p2
  rw [← p1] at A
  rw [← p2] at B
  change Rel (poleF sp cp sh ch x y).1 _ _ at A
  change Rel (poleF sp cp sh ch x y).2 _ _ at B
  generalize hP : poleF sp cp sh ch x y = P at A B ⊢
  set s := sinP (c64 (x, y)) with hs
  set ρ := 56 / 10 + 44 / 10 * |val y| with hρ
  have r0 : 0 ≤ ρ ∧ ρ ≤ 100 := ⟨by positivity, by rw [hρ]; linarith only [h]⟩
  have ue : uu = 1 / 2 ^ 53 := by rw [uu_eq]; norm_num
  rw [ue] at A B
  have E : ‖c64 (P.1, P.2) - s‖ ≤ ρ * (1 / 2 ^ 53) * ‖s‖ := by
    have := norm_parts (z := c64 (P.1, P.2) - s) (w := s) (c := 0) (k := ρ * (1 / 2 ^ 53)) le_rfl
      (mul_nonneg r0.1 (by positivity)) (by rw [zero_add]; exact A.2) (by rw [zero_add]; exact B.2)
    linarith only [this]
  -- the size of `s`
  have P5 : (0 : ℝ) < 2 ^ 500 := by positivity
  have sup : ‖s‖ ≤ 2 ^ 556 := by
    have k1 : |s.re| ≤ 2 ^ 555 := by
      rcases a2.mul b2 with k | k
      · rw [p1, k, abs_zero]; positivity
      · rw [p1]; exact k.2
    have k2 : |s.im| ≤ 2 ^ 555 := by
      rw [p2, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans c3
    have := norm_parts' k1 k2
    rw [pow_succ]; linarith only [this, show (0 : ℝ) < 2 ^ 555 by positivity]
  have slo : 1 / 2 ^ 575 ≤ ‖s‖ := by
    rw [pow_succ, ← one_div_mul_one_div]
    rcases le_total (1 / 2) |Real.cos (Real.pi * val x)| with k | k
    · refine le_trans ?_ (Complex.abs_im_le_norm s)
      rw [p2, abs_mul, mul_comm]
      exact mul_le_mul k c2 (by positivity) (abs_nonneg _)
    · refine le_trans ?_ (Complex.abs_re_le_norm s)
      have k' : 1 / 2 ≤ |Real.sin (Real.pi * val x)| := by
        have e := Real.sin_sq_add_cos_sq (Real.pi * val x)
        rw [← sq_abs, ← sq_abs (Real.cos _)] at e
        by_contra hc
        have q1 := pow_le_pow_left₀ (abs_nonneg _) (not_le.1 hc).le 2
        have q2 := pow_le_pow_left₀ (abs_nonneg _) k 2
        linarith only [e, q1, q2]
      rw [p1, abs_mul, abs_mul, abs_of_pos P5, abs_of_pos (Real.cosh_pos _)]
      have q := mul_le_mul_of_nonneg_right k' P5.le
      have c := le_mul_of_one_le_right (mul_nonneg (abs_nonneg (Real.sin (Real.pi * val x))) P5.le)
        (Real.one_le_cosh (Real.pi * val y))
      refine le_trans ?_ (q.trans c)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)).trans (one_le_pow₀ (by norm_num))
  obtain ⟨m1, m2, m3⟩ := max_spec A.1 B.1
  have n1 := norm_sub_norm_le (c64 (P.1, P.2)) s
  have n2 := norm_sub_norm_le s (c64 (P.1, P.2))
  rw [norm_sub_rev] at n2
  have E' : ‖c64 (P.1, P.2) - s‖ ≤ 1 / 4 * ‖s‖ := by
    refine E.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    norm_num; linarith only [r0.2]
  have n3 := norm_parts' (z := c64 (P.1, P.2)) m2.1 m2.2
  have pw1 : (1 : ℝ) / 2 ^ 600 = 1 / 2 ^ 25 * (1 / 2 ^ 575) := by rw [one_div_mul_one_div, ← pow_add]
  have pw2 : (2 : ℝ) ^ 600 = 2 ^ 44 * 2 ^ 556 := by rw [← pow_add]
  refine ⟨⟨A.1, B.1⟩, m1, E, m2, m3, ?_, ?_, r0⟩
  · rw [pw1]
    generalize (1 : ℝ) / 2 ^ 575 = t at slo ⊢
    have := norm_nonneg s
    norm_num; linarith only [n2, n3, E', slo, this]
  · rw [pw2]
    generalize (2 : ℝ) ^ 556 = t at sup ⊢
    have := norm_nonneg s
    norm_num; linarith only [n1, m3, E', sup, this]

/-- Both parts over the greater. -/
theorem PoleOk.quot {a b M : Binary64} {s : ℂ} {ρ : ℝ} (h : PoleOk a b M s ρ) :
    Rl (a / M, b / M) (s / (val M : ℂ)) (ρ + 11 / 10) ∧ 1 / 2 ≤ ‖s / (val M : ℂ)‖ ∧ ‖s / (val M : ℂ)‖ ≤ 2 ∧
      9 / 10 ≤ ‖c64 (a / M, b / M)‖ ∧ ‖c64 (a / M, b / M)‖ ≤ 16 / 10 := by
  have m0 : 0 < val M := lt_of_lt_of_le (by positivity) h.lo
  have hs := half_small.2.1
  have s0 := half_small.2.2
  have key : ∀ {c : Binary64}, Fin64 c → |val c| ≤ val M → Fin64 (c / M) ∧
      |val (c / M) - val c / val M| ≤ halfSub + 1 / 2 ^ 53 * |val c / val M| := by
    intro c fc hc
    have f := F64.div_fin fc h.fM m0.ne' (by
      rw [abs_div, abs_of_pos m0]
      exact (div_le_one_of_le₀ hc m0.le).trans (one_le_zpow₀ (by norm_num) (by norm_num)))
    have r := rn_err (val c / val M)
    rw [← F64.div_val h.fM f] at r
    exact ⟨f, by linarith only [r]⟩
  obtain ⟨f1, e1⟩ := key h.fin.1 h.le.1
  obtain ⟨f2, e2⟩ := key h.fin.2 h.le.2
  have nM : ∀ z : ℂ, ‖z / (val M : ℂ)‖ = ‖z‖ / val M := fun z => by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos m0]
  have E := norm_parts (z := c64 (a / M, b / M) - c64 (a, b) / (val M : ℂ)) (w := c64 (a, b) / (val M : ℂ))
    s0.le (k := 1 / 2 ^ 53) (by positivity)
    (by rw [Complex.sub_re, Complex.div_ofReal_re]; exact e1)
    (by rw [Complex.sub_im, Complex.div_ofReal_im]; exact e2)
  have n1 : 1 ≤ ‖c64 (a, b) / (val M : ℂ)‖ := by rw [nM, le_div_iff₀ m0, one_mul]; exact h.ge
  have n2 : ‖c64 (a, b) / (val M : ℂ)‖ ≤ 3 / 2 := by
    rw [nM, div_le_iff₀ m0]; exact norm_parts' (z := c64 (a, b)) h.le.1 h.le.2
  have E2 : ‖c64 (a, b) / (val M : ℂ) - s / (val M : ℂ)‖ ≤ ρ * (1 / 2 ^ 53) * ‖s / (val M : ℂ)‖ := by
    rw [← sub_div, nM, nM, ← mul_div_assoc]; exact div_le_div_of_nonneg_right h.err m0.le
  generalize s / (val M : ℂ) = S at *
  generalize c64 (a, b) / (val M : ℂ) = Q at *
  have r1 : ρ * (1 / 2 ^ 53) * ‖S‖ ≤ 1 / 1000 * ‖S‖ :=
    mul_le_mul_of_nonneg_right (by norm_num; linarith only [h.rho.2]) (norm_nonneg _)
  have t1 := norm_sub_norm_le Q S
  have t2 := norm_sub_norm_le S Q
  rw [norm_sub_rev] at t2
  have t3 := norm_sub_norm_le (c64 (a / M, b / M)) Q
  have t4 := norm_sub_norm_le Q (c64 (a / M, b / M))
  rw [norm_sub_rev] at t4
  have t5 := norm_sub_le_norm_sub_add_norm_sub (c64 (a / M, b / M)) Q S
  norm_num at E hs
  refine ⟨⟨⟨f1, f2⟩, ?_⟩, by linarith only [t1, E2, r1, n1], by linarith only [t2, E2, r1, n2],
    by linarith only [t4, E, n1, n2, hs], by linarith only [t3, E, n1, n2, hs]⟩
  norm_num at E2 r1 ⊢
  linarith only [t5, E, E2, t1, r1, hs, n1, norm_nonneg S]

end Mathri.Complex.Tgamma.F64
