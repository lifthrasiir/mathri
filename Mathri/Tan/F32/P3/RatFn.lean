/-
`tanf` within `2^3` ulp as a rational function of the argument reduced modulo π/2:

    if (|x| as a word) < (M as a word):          -- finite and below the cutoff
      t = fma(x, 2/π, 0x1.8p23); r = x - k·π/2   (Cody–Waite, `Mathri.Tan.tanRed`)
      s = r·r
      n = fma(s·r, a1 + s·a2, r)                 ≈ r·P(s)
      d = fma(s, b1 + s·b2, 1)                   ≈ Q(s)
      N = (k even ? n : -d);  D = (k even ? d : n)   -- selects
      y = N / D                                  -- tan ρ, or -cot ρ for odd k
      |x| < T ? x : y                            -- a select
    else: `mathri_tanf_p3`'s former program (`tanQFullIR`): Payne–Hanek, NaN.

`r·P(r²)/Q(r²)` is a minimax rational approximation of `tan` on `[-π/4, π/4]`. One division and two
short Horner chains replace the two polynomials and the double-word reduction of `tanQFullIR`.
`tanRatFullIR_spec` proves it from `tanRed_spec` (the reduction), `ratKer_spec` (the kernel's
roundings), `rat_approx` (the approximation, one inequality in `S = r²`), `tan_pert`, `cot_pert` and
`quot_close` (`Mathri.Tan.F32.P3.RatKer`).
-/
module

public import Mathri.Tan.F32.P3.RatRed
public import Mathri.Tan.F32.P3.RatKer
public import Mathri.Tan.F32.P3.Fn
public import Mathri.F32.Cmp
public import Mathri.Sin.F32.WordFn
import Mathri.Tan.F32.Lower
import Mathri.Tan.F32.Tiny
import Mathri.F32.PiDistHCert
import Mathri.F32.Word
import Mathri.Promise

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- The words of a rational `tanf`. -/
structure RatParams where
  wT : Nat
  wIP : Nat
  wSH : Nat
  wP1 : Nat
  wP2 : Nat
  wP3 : Nat
  wONE : Nat
  wM : Nat
  /-- `P'(s)`, lowest degree first: `n = r + r·s·P'(s)`. -/
  wa : Nat
  was : List Nat
  /-- `Q(s) = 1 + s·b1 + …`, from `b1` on. -/
  wbs : List Nat

/-- The Cody–Waite path on `x` (variable 0), its tiny inputs by a select. -/
def tanRatCWIR (R : RatParams) : Exp [.f32] .f32 :=
  .note (.rem
      "tan x, |x| below the cutoff: reduce by pi/2, then r*P(r^2)/Q(r^2).") <|
  .let_ "y"
    (.note (.rem "\nk = x*2/pi rounded; the low bits of t = x*2/pi + 1.5*2^23 are k.") <|
     .let_ "t" (.fma (v# 0) (.f32 R.wIP) (.f32 R.wSH))
    (.let_ "k" (.sub (v# 0) (.f32 R.wSH))
    (.note (.rem "r = x - k*pi/2, pi/2 in three parts.") <|
     .let_ "r" (.fma (v# 0) (.f32 R.wP3)
              (.fma (v# 0) (.f32 R.wP2)
                (.fma (v# 0) (.f32 R.wP1) (v# 2))))
    (.note (.rem "\ntan r ~ n / d with n = r*P(r^2), d = Q(r^2).") <|
     .let_ "n" (oddPolyIR R.wa R.was)
    (.let_ "d" (.let_ "s" (.mul (v# 1) (v# 1)) (hornerIR R.wONE R.wbs))
    (.note (.rem "k even: tan x = tan r = n/d; k odd: tan x = -cot r = -d/n.") <|
     .let_ "num" (.ite (.ult (.and (.bits (v# 4)) (.word 1#32)) (.word 1#32)) (v# 1) (.neg (v# 0)))
    (.let_ "den" (.ite (.ult (.and (.bits (v# 5)) (.word 1#32)) (.word 1#32)) (v# 1) (v# 2))
      (.div (v# 1) (v# 0)))))))))
    (.note (.rem "\nBelow T, x itself is tan x rounded (chosen by a select).") <|
     .ite (.lt (.abs (v# 1)) (.f32 R.wT)) (v# 1) (v# 0))

/-- The whole program: the rational path below `M`, `tanQFullIR` elsewhere. -/
def tanRatFullIR (R : RatParams) (P : QParams) (Q : QPHParams) : Exp [.f32] .f32 :=
  .note (.rem
      "Rational path below the cutoff; else Payne-Hanek, and NaN if x is not finite.") <|
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.wM)))
    (tanRatCWIR R) (tanQFullIR P Q)

/-- The function an instance names. -/
def tanRatFullFn (R : RatParams) (P : QParams) (Q : QPHParams) (name : String) : Fn1 :=
  ⟨name, tanRatFullIR R P Q⟩

/-- The Cody–Waite path as a function of its constants. -/
def tanRatF (T IP SH NP1 NP2 NP3 ONE a : Binary32) (as bs : List Binary32) (x : Binary32) :
    Binary32 :=
  if ExecFloat.Binary.abs x < T then x else
    if ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x IP SH) % 2 = 0 then
      oddPolyF a as (tanRed IP SH NP1 NP2 NP3 x) /
        hornerF (tanRed IP SH NP1 NP2 NP3 x * tanRed IP SH NP1 NP2 NP3 x) ONE bs
    else
      -hornerF (tanRed IP SH NP1 NP2 NP3 x * tanRed IP SH NP1 NP2 NP3 x) ONE bs /
        oddPolyF a as (tanRed IP SH NP1 NP2 NP3 x)

theorem tan_and_one (w : Nat) :
    (BitVec.ofNat 32 w &&& 1#32).toNat < (1#32).toNat ↔ w % 2 = 0 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod,
    Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2 ^ 32)]
  omega

set_option maxRecDepth 8000 in
private theorem tanRatCWIR_eval (R : RatParams) (x : Binary32) :
    (tanRatCWIR R).evalP (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) (.cons x .nil) =
      tanRatF (ExecFloat.Binary.ofNatBits R.wT) (ExecFloat.Binary.ofNatBits R.wIP)
        (ExecFloat.Binary.ofNatBits R.wSH) (ExecFloat.Binary.ofNatBits R.wP1)
        (ExecFloat.Binary.ofNatBits R.wP2) (ExecFloat.Binary.ofNatBits R.wP3)
        (ExecFloat.Binary.ofNatBits R.wONE) (ExecFloat.Binary.ofNatBits R.wa)
        (R.was.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
        (R.wbs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x := by
  simp only [tanRatCWIR, Exp.evalP, Env.get, oddPolyIR_eval, hornerIR_eval, tanRatF, tanRed,
    tanRedG, decide_eq_true_eq, tan_and_one]
  by_cases h1 : ExecFloat.Binary.abs x <
      (ExecFloat.Binary.ofNatBits R.wT : Binary32)
  · simp only [h1, ite_true]
  · by_cases h2 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x
        (ExecFloat.Binary.ofNatBits R.wIP : Binary32) (ExecFloat.Binary.ofNatBits R.wSH)) % 2 = 0
    · simp only [h1, h2, ite_true, ite_false]
    · simp only [h1, h2, ite_false]

/-! ## The Cody–Waite path -/

/-- `tan` on the quadrants. -/
private theorem tan_quad (ρ : ℝ) (k : ℤ) :
    (k % 2 = 0 → Real.tan (ρ + k * (Real.pi / 2)) = Real.sin ρ / Real.cos ρ) ∧
      (k % 2 = 1 → Real.tan (ρ + k * (Real.pi / 2)) = -(Real.cos ρ / Real.sin ρ)) := by
  constructor
  · intro h
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    rw [show ρ + ((2 * j : ℤ) : ℝ) * (Real.pi / 2) = ρ + (j : ℝ) * Real.pi by push_cast; ring,
      Real.tan_add_int_mul_pi, Real.tan_eq_sin_div_cos]
  · intro h
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    rw [show ρ + ((2 * j + 1 : ℤ) : ℝ) * (Real.pi / 2) = (ρ + Real.pi / 2) + (j : ℝ) * Real.pi by
      push_cast; ring, Real.tan_add_int_mul_pi, Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two, div_neg]

/-- Two relative errors in a row. -/
private theorem rel_compose {A T Z e G : ℝ} (h1 : |A - T| ≤ e * |T|) (h2 : |T - Z| ≤ G * |Z|)
    (he : 0 ≤ e) : |A - Z| ≤ (e * (1 + G) + G) * |Z| := by
  have hT : |T| ≤ (1 + G) * |Z| := by
    have := abs_sub_abs_le_abs_sub T Z; linarith only [h2, this]
  have := abs_sub_le A T Z
  have := mul_le_mul_of_nonneg_left hT he
  linarith

/-- Below `2^-12`, `x` is `tan x` rounded to nearest, so within `2^3` ulp. -/
theorem tan_tiny_close {x : Binary32} (hx : Fin32 x) (h : |val x| < 1 / 4096) :
    |val x - Real.tan (val x)| ≤ 2 ^ (3 : ℤ) * ulp (Real.tan (val x)) := by
  by_cases h0 : val x = 0
  · rw [h0, Real.tan_zero, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (le_trans (by positivity) (ulp_ge 0))
  · have hr := roundAt_tan_tiny32 (onGrid_val hx) h0 h
    exact (F32.close_of_rn (y := x) ⟨hx, hr.symm⟩ (by norm_num)).2

/-- The distance of a binary32 `|y| ≤ M < 2^20` from the nonzero multiples of π/2. -/
theorem tan_pi_dist {M : ℝ} {Kmax : ℤ} (hM20 : M < 2 ^ 20) :
    ∀ y : Binary32, Fin32 y → |val y| ≤ M → ∀ k : ℤ, k ≠ 0 → |k| ≤ Kmax →
      1 / 2 ^ 31 ≤ |val y - k * (Real.pi / 2)| := by
  intro y hy hyM k hk0 _
  have h2 : OnGrid (2 * val y) := by
    obtain ⟨m, e, he, hm, hel⟩ := onGrid_val hy
    exact ⟨m, e + 1, by rw [he, zpow_add_one₀ two_ne_zero]; ring, hm, by omega⟩
  have h2M : |2 * val y| < 2 ^ (21 : ℤ) := by
    rw [abs_mul, abs_two]; norm_num; linarith only [hM20, hyM]
  have := Mathri.F32.PiDistHCert.pi_dist h2 h2M k hk0
  rw [show 2 * val y - k * Real.pi = 2 * (val y - k * (Real.pi / 2)) by ring, abs_mul,
    abs_two] at this
  linarith only [this]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **The kernel and the quotient** after a reduction `r` of `x = ρ + k·π/2` within `εred`: for a
numerator `N r ≈ r·P(r²)` and a denominator `D r ≈ Q(r²)`, `N r / D r` or `-D r / N r`, by the
parity of the quadrant word `w`, is within `2^3` ulp of `tan x`. -/
theorem tanQuot_spec
    {N D : Binary32 → Binary32} {A : ℝ} {As Bs : List ℝ}
    {M B0 B rlo εred ea tc ts Lm Cm G ε0 e1 e2 : ℝ}
    (hM20 : M < 2 ^ 20) (hεred0 : 0 ≤ εred) (hεred1 : εred < 1)
    (hrlo0 : 0 < rlo) (hrlo : rlo ≤ 1 / 2 ^ 31 * (1 - εred)) (hB : B0 * (1 + εred) ≤ B)
    (hB1 : B ≤ 1)
    (hker : ∀ r : Binary32, Fin32 r → rlo ≤ |val r| → |val r| ≤ B →
      Fin32 (N r) ∧ Fin32 (D r) ∧
        |val (N r) - val r * (1 + val r ^ 2 * hornerR (val r ^ 2) A As)|
          ≤ e1 * |val r * (1 + val r ^ 2 * hornerR (val r ^ 2) A As)| ∧
        |val (D r) - hornerR (val r ^ 2) 1 Bs| ≤ e2 * |hornerR (val r ^ 2) 1 Bs|)
    (hpos : ∀ S ∈ Set.Icc 0 (B ^ 2), 0 < 1 + S * hornerR S A As ∧ 0 < hornerR S 1 Bs)
    (htc : B ^ 13 / 87178291200 ≤ tc) (hts : B ^ 13 / 87178291200 ≤ ts)
    (happ : ∀ S ∈ Set.Icc 0 (B ^ 2),
      |(1 + S * hornerR S A As) * cosT S - hornerR S 1 Bs * sinT S| +
        |1 + S * hornerR S A As| * tc + |hornerR S 1 Bs| * ts ≤ ea * hornerR S 1 Bs * sinL S)
    (hea : 0 ≤ ea) (hea1 : ea < 1)
    (hLm : 0 < Lm) (hL : ∀ t ∈ Set.Icc 0 (B ^ 2), Lm ≤ sinL t) (hCm : 0 < Cm)
    (hC : Cm ≤ 1 - B ^ 2 / 2)
    (hG : εred / ((1 - εred) * Lm * Cm) ≤ G) (hε0 : ea / (1 - ea) * (1 + G) + G ≤ ε0)
    (he10 : 0 ≤ e1) (he1 : e1 ≤ 1 / 2 ^ 20) (he20 : 0 ≤ e2) (he2 : e2 ≤ 1 / 2 ^ 20)
    (hE : u * (1 + ((e1 + e2 + 1 / 2 ^ 38) * (1 + ε0) + ε0)) +
      ((e1 + e2 + 1 / 2 ^ 38) * (1 + ε0) + ε0) + 1 / 2 ^ 60 ≤ 1 / 2 ^ 21)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) (hge : 1 / 4096 ≤ |val x|)
    (w : ℕ) (k : ℤ) (hpar : (w : ℤ) % 2 = k % 2) (r : Binary32) (hrf : Fin32 r)
    (hδρ : 1 / 2 ^ 31 ≤ |val x - k * (Real.pi / 2)|) (hρB0 : |val x - k * (Real.pi / 2)| ≤ B0)
    (hred : |val r - (val x - k * (Real.pi / 2))| ≤ εred * |val x - k * (Real.pi / 2)|) :
    Fin32 (if w % 2 = 0 then N r / D r else -D r / N r) ∧
      |val (if w % 2 = 0 then N r / D r else -D r / N r) - Real.tan (val x)| ≤
        2 ^ (3 : ℤ) * ulp (Real.tan (val x)) := by
  generalize hρ : val x - k * (Real.pi / 2) = ρ at hδρ hρB0 hred
  -- the kernel's range
  have hρ0 : ρ ≠ 0 := fun h => by
    rw [h, abs_zero] at hδρ; linarith [show (0 : ℝ) < 1 / 2 ^ 31 by norm_num]
  have hrlo' : rlo ≤ |val r| := by
    have := abs_sub_abs_le_abs_sub ρ (val r); rw [abs_sub_comm] at this
    have h6 : 1 / 2 ^ 31 * (1 - εred) ≤ |ρ| * (1 - εred) :=
      mul_le_mul_of_nonneg_right hδρ (by linarith only [hrlo0, hrlo])
    linarith only [this, h6, hred, hrlo]
  have hB0B : B0 ≤ B :=
    le_trans (le_mul_of_one_le_right ((abs_nonneg _).trans hρB0) (by linarith only [hεred0])) hB
  have hρB : |ρ| ≤ B := hρB0.trans hB0B
  have hrB : |val r| ≤ B := by
    have h9 := abs_sub_abs_le_abs_sub (val r) ρ
    have h10 : |ρ| * (1 + εred) ≤ B0 * (1 + εred) :=
      mul_le_mul_of_nonneg_right hρB0 (by linarith only [hεred0])
    linarith only [h9, h10, hred, hB]
  obtain ⟨hnf, hdf, hn, hd⟩ := hker r hrf hrlo' hrB
  have hS : val r ^ 2 ∈ Set.Icc 0 (B ^ 2) :=
    ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrB 2⟩
  obtain ⟨hP0, hQ0⟩ := hpos _ hS
  have hap := rat_approx (Pf := fun S => 1 + S * hornerR S A As)
    (Qf := fun S => hornerR S 1 (Bs)) hB1 hea htc hts (fun S hS => (hpos S hS).2) happ
    (val r) hrB
  generalize 1 + val r ^ 2 * hornerR (val r ^ 2) A As = P at hn hap hP0
  generalize hornerR (val r ^ 2) 1 (Bs) = Q at hd hap hQ0
  -- facts on `r`
  have hr0 : 0 < |val r| := lt_of_lt_of_le hrlo0 hrlo'
  have hcr : Real.cos (val r) ≠ 0 := by
    have := Real.one_sub_sq_div_two_le_cos (x := val r)
    have : val r ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hrB.trans hB1)
    intro h; linarith
  have hsr : Real.sin (val r) ≠ 0 := by
    have h1' := abs_sin_ge' (val r)
    have h2' := hL _ hS
    intro h; rw [h, abs_zero] at h1'
    have := mul_le_mul_of_nonneg_left h2' hr0.le
    have := mul_pos hr0 hLm
    linarith
  have hrP : val r * P ≠ 0 := mul_ne_zero (abs_pos.1 hr0) hP0.ne'
  -- `tan x` and its range
  have hxe : val x = ρ + k * (Real.pi / 2) := by rw [← hρ]; ring
  obtain ⟨hsl, hcl, -⟩ := f32_sincos_lower (onGrid_val hx) (by linarith only [hge])
    (by linarith only [hM20, hM])
  have hZlo : 1 / 2 ^ 32 ≤ |Real.tan (val x)| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ (lt_of_lt_of_le (by norm_num) hcl)]
    have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (val x))
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 32)
    linarith only [hsl, this]
  have hZhi : |Real.tan (val x)| ≤ 2 ^ 32 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hcl)]
    have := Real.abs_sin_le_one (val x)
    have := mul_le_mul_of_nonneg_left hcl (by norm_num : (0 : ℝ) ≤ 2 ^ 32)
    norm_num at this
    linarith
  have hG0 : 0 ≤ G := le_trans (by
    have : 0 < 1 - εred := by linarith only [hrlo0, hrlo]
    positivity) hG
  have hεa : ea ≤ ea / (1 - ea) := by
    rw [le_div_iff₀ (by linarith only [hea1])]; linarith only [mul_self_nonneg ea]
  have hpt := tan_pert hρ0 hρB hrB hεred0 hεred1 hLm hL hCm hC hred
  have hpc := cot_pert hρ0 hρB hrB hεred0 hεred1 hLm hL hCm hC hred
  have hE0 : ea / (1 - ea) * (1 + G) + G ≤ ε0 := hε0
  by_cases hk2 : w % 2 = 0
  · simp only [hk2, ite_true]
    have hk : k % 2 = 0 := by omega
    rw [hxe, (tan_quad ρ k).1 hk] at hZlo hZhi ⊢
    have ht := tan_of_approx hQ0 hcr hap
    have hA : |val r * P / Q - Real.sin ρ / Real.cos ρ| ≤ ε0 * |Real.sin ρ / Real.cos ρ| := by
      have := rel_compose ht (hpt.trans (mul_le_mul_of_nonneg_right hG (abs_nonneg _))) hea
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      have := mul_le_mul_of_nonneg_right hεa (by linarith only [hG0] : (0 : ℝ) ≤ 1 + G)
      linarith only [hE0, this]
    exact quot_close hnf hdf hn hd he10 he20 he1 he2 hQ0.ne' hA hZlo hZhi hE
  · simp only [hk2, ite_false]
    have hk : k % 2 = 1 := by omega
    rw [hxe, (tan_quad ρ k).2 hk] at hZlo hZhi ⊢
    have ht := cot_of_approx hQ0 hcr hsr hrP hea1 hap
    have hea' : 0 ≤ ea / (1 - ea) := div_nonneg hea (by linarith only [hea1])
    have hA : |-Q / (val r * P) - -(Real.cos ρ / Real.sin ρ)| ≤
        ε0 * |-(Real.cos ρ / Real.sin ρ)| := by
      rw [neg_div, neg_sub_neg, abs_neg]
      have := rel_compose ht (hpc.trans (mul_le_mul_of_nonneg_right hG (abs_nonneg _))) hea'
      rw [abs_sub_comm]
      exact this.trans (mul_le_mul_of_nonneg_right hE0 (abs_nonneg _))
    have hnd : |val (-D r) - -Q| ≤ e2 * |-Q| := by
      rw [val_neg hdf, abs_neg, neg_sub_neg, abs_sub_comm]; exact hd
    exact quot_close (neg_fin hdf) hnf hnd hn he20 he10 he2 he1 hrP hA hZlo hZhi
      (by linarith only [hE])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **The Cody–Waite path is within `2^3` ulp of `tan`** below `M`. -/
theorem tanRatF_spec
    {T IP SH NP1 NP2 NP3 ONE a : Binary32} {as bs : List Binary32}
    {tT ip p1 p2 p3 M B0 B rlo τ2 τ εred ea tc ts Lm Cm G ε0 e1 e2 : ℝ} {m1 Kmax : ℤ}
    (hTf : Fin32 T) (hIPf : Fin32 IP) (hSHf : Fin32 SH) (hP1f : Fin32 NP1) (hP2f : Fin32 NP2)
    (hP3f : Fin32 NP3) (hONEf : Fin32 ONE) (haf : Fin32 a) (has : ∀ c ∈ as, Fin32 c)
    (hbs : ∀ c ∈ bs, Fin32 c)
    (hT : val T = tT) (hIP : val IP = ip) (hSH : val SH = 12582912)
    (hP1 : val NP1 = -p1) (hP2 : val NP2 = -p2) (hP3 : val NP3 = -p3)
    (hm1 : p1 = m1 * 2 ^ (-23 : ℤ))
    (hONE : val ONE = 1)
    (hT12 : tT = 1 / 4096) (hM20 : M < 2 ^ 20)
    (hMip : M * |ip| ≤ 2097152) (hip1 : |ip| ≤ 1) (hKmax : M * |ip| + 1 / 2 ≤ Kmax)
    (hB0 : Real.pi / 2 * (1 / 2 + M * |2 / Real.pi - ip|) ≤ B0)
    (h1 : B0 + Kmax * |Real.pi / 2 - p1| < 1)
    (hτ2 : |Real.pi / 2 - p1 - p2| ≤ τ2) (hKτ2 : Kmax * τ2 ≤ 1)
    (hτ : |Real.pi / 2 - p1 - p2 - p3| ≤ τ) (hKτ : Kmax * τ ≤ 1)
    (hεred : u * (2 + u) + ((1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η) / (1 / 2 ^ 31) ≤ εred)
    (hεred1 : εred < 1)
    (hrlo0 : 0 < rlo) (hrlo : rlo ≤ 1 / 2 ^ 31 * (1 - εred)) (hB : B0 * (1 + εred) ≤ B)
    (hB1 : B ≤ 1)
    (hsafe : ∀ S ∈ Set.Icc 0 (B ^ 2),
      kSafe (val a) (as.map val) S ∧ hornerSafe S (kEs S) 1 (bs.map val))
    (hpos : ∀ S ∈ Set.Icc 0 (B ^ 2),
      0 < 1 + S * hornerR S (val a) (as.map val) ∧ 0 < hornerR S 1 (bs.map val))
    (hN : ∀ S ∈ Set.Icc 0 (B ^ 2),
      kA (val a) (as.map val) S + kB (val a) (as.map val) S / rlo ≤
        e1 * (1 + S * hornerR S (val a) (as.map val)))
    (hD : ∀ S ∈ Set.Icc 0 (B ^ 2),
      hornerE S (kEs S) 1 (bs.map val) ≤ e2 * hornerR S 1 (bs.map val))
    (htc : B ^ 13 / 87178291200 ≤ tc) (hts : B ^ 13 / 87178291200 ≤ ts)
    (happ : ∀ S ∈ Set.Icc 0 (B ^ 2),
      |(1 + S * hornerR S (val a) (as.map val)) * cosT S - hornerR S 1 (bs.map val) * sinT S| +
        |1 + S * hornerR S (val a) (as.map val)| * tc + |hornerR S 1 (bs.map val)| * ts ≤
        ea * hornerR S 1 (bs.map val) * sinL S)
    (hea : 0 ≤ ea) (hea1 : ea < 1)
    (hLm : 0 < Lm) (hL : ∀ t ∈ Set.Icc 0 (B ^ 2), Lm ≤ sinL t) (hCm : 0 < Cm)
    (hC : Cm ≤ 1 - B ^ 2 / 2)
    (hG : εred / ((1 - εred) * Lm * Cm) ≤ G) (hε0 : ea / (1 - ea) * (1 + G) + G ≤ ε0)
    (he10 : 0 ≤ e1) (he1 : e1 ≤ 1 / 2 ^ 20) (he20 : 0 ≤ e2) (he2 : e2 ≤ 1 / 2 ^ 20)
    (hE : u * (1 + ((e1 + e2 + 1 / 2 ^ 38) * (1 + ε0) + ε0)) +
      ((e1 + e2 + 1 / 2 ^ 38) * (1 + ε0) + ε0) + 1 / 2 ^ 60 ≤ 1 / 2 ^ 21)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) :
    Fin32 (tanRatF T IP SH NP1 NP2 NP3 ONE a as bs x) ∧
      |val (tanRatF T IP SH NP1 NP2 NP3 ONE a as bs x) - Real.tan (val x)| ≤
        2 ^ (3 : ℤ) * ulp (Real.tan (val x)) := by
  unfold tanRatF
  by_cases htin : ExecFloat.Binary.abs x < T
  · simp only [htin, ite_true]
    refine ⟨hx, tan_tiny_close hx ?_⟩
    have := (lt_iff (abs_fin hx) hTf).1 htin
    rw [val_abs hx, hT, hT12] at this
    exact this
  simp only [htin, ite_false]
  have hge : tT ≤ |val x| := by
    rw [← hT, ← val_abs hx]
    exact not_lt.1 (fun h => htin ((lt_iff (abs_fin hx) hTf).2 h))
  rw [hT12] at hge
  have hu0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have hη0 : (0 : ℝ) ≤ η := by unfold η; positivity
  have hεred0 : 0 ≤ εred := by
    have hτ0 := (abs_nonneg _).trans hτ
    have hτ20 := (abs_nonneg _).trans hτ2
    have hK0 : (0 : ℝ) ≤ Kmax := by
      have := mul_nonneg ((abs_nonneg (val x)).trans hM) (abs_nonneg ip)
      linarith only [hKmax, this]
    have a1 := mul_nonneg (mul_nonneg hu0 hK0) hτ20
    have a2 := mul_nonneg hK0 hτ0
    have a3 : 0 ≤ u * Kmax * τ2 + Kmax * τ + η := by linarith only [hη0, a1, a2]
    have a4 := mul_nonneg (by linarith only [hu0] : (0 : ℝ) ≤ 1 + u) a3
    have hc : 0 ≤ (1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η := by linarith only [hη0, a4]
    have := div_nonneg hc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 31)
    have := mul_nonneg hu0 (by linarith only [hu0] : (0 : ℝ) ≤ 2 + u)
    linarith
  obtain ⟨htf, hrf, k, hpar, hδρ, hρB0, hred⟩ := tanRed_spec hIPf hSHf hP1f hP2f hP3f hIP hSH
    hP1 hP2 hP3 hm1 (tan_pi_dist hM20) hMip hip1 hKmax hB0 h1 hτ2 hKτ2 hτ hKτ (by norm_num) hεred
    x hx hM (le_trans (by norm_num) hge)
  have hn := fun r hr hlo hhi => ratKer_spec a as ONE bs haf has hONEf hONE hbs
    (hB1.trans (by norm_num)) hrlo0 hsafe hpos hN hD r hr hlo hhi
  exact tanQuot_spec (N := oddPolyF a as) (D := fun r => hornerF (r * r) ONE bs)
    (A := val a) (As := as.map val) (Bs := bs.map val) hM20 hεred0 hεred1 hrlo0 hrlo hB hB1 hn
    hpos htc hts happ hea hea1 hLm hL hCm hC hG hε0 he10 he1 he20 he2 hE x hx hM hge
    (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x IP SH)) k hpar _ hrf hδρ hρB0 hred

/-- The facts on π/2 that `tanRatF_spec` asks, from rational bounds on π. -/
theorem ratPi_checks {lo hi ip p1 p2 p3 M B0 Kmax τ2 τ : ℚ} (hlo : (lo : ℝ) < Real.pi)
    (hhi : Real.pi < hi) (h0 : 0 < lo) (hM0 : 0 ≤ M) (hK0 : 0 ≤ Kmax)
    (c1 : hi / 2 * (1 / 2 + M * absDist (2 / hi) (2 / lo) ip) ≤ B0)
    (c2 : B0 + Kmax * absDist (lo / 2) (hi / 2) p1 < 1)
    (c3 : absDist (lo / 2) (hi / 2) (p1 + p2) ≤ τ2)
    (c4 : absDist (lo / 2) (hi / 2) (p1 + p2 + p3) ≤ τ) :
    Real.pi / 2 * (1 / 2 + (M : ℝ) * |2 / Real.pi - ip|) ≤ B0 ∧
      (B0 : ℝ) + Kmax * |Real.pi / 2 - p1| < 1 ∧ |Real.pi / 2 - p1 - p2| ≤ τ2 ∧
      |Real.pi / 2 - p1 - p2 - p3| ≤ τ := by
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have hlo0 : (0 : ℝ) < lo := by exact_mod_cast h0
  have hpi0 := Real.pi_pos
  have h2a : ((2 / hi : ℚ) : ℝ) < 2 / Real.pi := by
    push_cast; exact div_lt_div_of_pos_left (by norm_num) hpi0 hhi
  have h2b : 2 / Real.pi < ((2 / lo : ℚ) : ℝ) := by
    push_cast; exact div_lt_div_of_pos_left (by norm_num) hlo0 hlo
  have hpa : ((lo / 2 : ℚ) : ℝ) < Real.pi / 2 := by push_cast; linarith only [hlo]
  have hpb : Real.pi / 2 < ((hi / 2 : ℚ) : ℝ) := by push_cast; linarith only [hhi]
  have d1 := abs_sub_le_absDist ip h2a h2b
  have d2 := abs_sub_le_absDist p1 hpa hpb
  have d3 := abs_sub_le_absDist (p1 + p2) hpa hpb
  have d4 := abs_sub_le_absDist (p1 + p2 + p3) hpa hpb
  push_cast at d3 d4
  have hM0r : (0 : ℝ) ≤ M := by exact_mod_cast hM0
  have hK0r : (0 : ℝ) ≤ Kmax := by exact_mod_cast hK0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := cq c1; push_cast at this
    have hin : (0 : ℝ) ≤ 1 / 2 + M * |2 / Real.pi - ip| := by positivity
    calc Real.pi / 2 * (1 / 2 + (M : ℝ) * |2 / Real.pi - ip|)
        ≤ (hi : ℝ) / 2 * (1 / 2 + M * absDist (2 / hi) (2 / lo) ip) := by
          apply mul_le_mul (by linarith only [hhi]) _ hin (by have := (hpi0.trans hhi); positivity)
          have := mul_le_mul_of_nonneg_left d1 hM0r; linarith only [this]
      _ ≤ B0 := by convert this using 3
  · have := Rat.cast_lt (K := ℝ) |>.2 c2; push_cast at this
    have := mul_le_mul_of_nonneg_left d2 hK0r; linarith
  · rw [show Real.pi / 2 - p1 - p2 = Real.pi / 2 - (p1 + p2) by ring]
    exact d3.trans (cq c3)
  · rw [show Real.pi / 2 - p1 - p2 - p3 = Real.pi / 2 - (p1 + p2 + p3) by ring]
    exact d4.trans (cq c4)

/-! ## The whole program -/

set_option maxRecDepth 8000 in
private theorem tanRatFull_run (R : RatParams) (P : QParams) (Q : QPHParams) (name name' : String)
    (x : Binary32) :
    (tanRatFullFn R P Q name).run x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.wM % 2 ^ 32 then
        tanRatF (ExecFloat.Binary.ofNatBits R.wT) (ExecFloat.Binary.ofNatBits R.wIP)
          (ExecFloat.Binary.ofNatBits R.wSH) (ExecFloat.Binary.ofNatBits R.wP1)
          (ExecFloat.Binary.ofNatBits R.wP2) (ExecFloat.Binary.ofNatBits R.wP3)
          (ExecFloat.Binary.ofNatBits R.wONE) (ExecFloat.Binary.ofNatBits R.wa)
          (R.was.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
          (R.wbs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x
      else (tanQFullFn P Q name').run x := by
  have e : (tanRatFullFn R P Q name).run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (BitVec.ofNat 32 R.wM).toNat then
        (tanRatCWIR R).evalP (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) (.cons x .nil)
      else (tanQFullFn P Q name').run x := by
    unfold tanRatFullFn tanQFullFn Fn1.run Exp.eval tanRatFullIR
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [e, tanRatCWIR_eval, word_abs_toNat _ (bits32_lt x), BitVec.toNat_ofNat]

/-- **The rational `tanf` keeps the promise of `mathri_tanf_p3`**: within `2^3` ulp of `tan` on
every finite input (the rational path below `M`, `tanQFullIR` above), NaN on NaN and infinities,
signed zeros returned as they are. -/
theorem tanRatFullIR_spec (R : RatParams) (P : QParams) (Q : QPHParams) (name name' : String)
    (hOld : TanSpecFull (tanQFullFn P Q name').run 3) {Mr : ℝ} {Mr' : ℚ}
    (hw1 : 2 ^ 23 ≤ R.wM) (hw2 : R.wM < 0x7f800000) (hMr : wordAbs32 R.wM = Mr)
    (hdM : decodes R.wM Mr' = true) (hMr' : (Mr' : ℝ) = Mr)
    (hT0 : 0 < val (ExecFloat.Binary.ofNatBits R.wT : Binary32))
    (hTf : Fin32 (ExecFloat.Binary.ofNatBits R.wT : Binary32))
    (hCW : ∀ x : Binary32, Fin32 x → |val x| ≤ Mr →
      Fin32 (tanRatF (ExecFloat.Binary.ofNatBits R.wT) (ExecFloat.Binary.ofNatBits R.wIP)
          (ExecFloat.Binary.ofNatBits R.wSH) (ExecFloat.Binary.ofNatBits R.wP1)
          (ExecFloat.Binary.ofNatBits R.wP2) (ExecFloat.Binary.ofNatBits R.wP3)
          (ExecFloat.Binary.ofNatBits R.wONE) (ExecFloat.Binary.ofNatBits R.wa)
          (R.was.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
          (R.wbs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x) ∧
      |val (tanRatF (ExecFloat.Binary.ofNatBits R.wT) (ExecFloat.Binary.ofNatBits R.wIP)
          (ExecFloat.Binary.ofNatBits R.wSH) (ExecFloat.Binary.ofNatBits R.wP1)
          (ExecFloat.Binary.ofNatBits R.wP2) (ExecFloat.Binary.ofNatBits R.wP3)
          (ExecFloat.Binary.ofNatBits R.wONE) (ExecFloat.Binary.ofNatBits R.wa)
          (R.was.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
          (R.wbs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x) -
        Real.tan (val x)| ≤ 2 ^ (3 : ℤ) * ulp (Real.tan (val x))) :
    TanSpecFull (tanRatFullFn R P Q name).run 3 := by
  obtain ⟨hMf, hMv⟩ := of_decodes hdM
  rw [hMr'] at hMv
  have hMv' : val (ExecFloat.Binary.ofNatBits R.wM : Binary32) = wordAbs32 R.wM := by
    rw [hMv, hMr]
  have hwM : R.wM % 2 ^ 32 = R.wM := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [tanRatFull_run _ _ _ _ name', hwM]
    by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.wM
    · simp only [h1, ite_true]
      have hlt := (Mathri.Sin.abs_lt_iff_word hx hw1 hMf hMv').2 h1
      have : |val x| ≤ Mr := by
        rw [← hMv, ← val_abs hx]; exact ((lt_iff (abs_fin hx) hMf).1 hlt).le
      exact hCW x hx this
    · simp only [h1, ite_false]; exact hOld.1 x hx
  · intro x hx
    rw [tanRatFull_run _ _ _ _ name', hwM]
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := bits32_lt x
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((fin_iff_word x).2 h)
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.wM := by omega
    simp only [h1, ite_false]; exact hOld.2.1 x hx
  · intro x hx h0
    rw [tanRatFull_run _ _ _ _ name', hwM]
    have hlt : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wM : Binary32) := by
      rw [lt_iff (abs_fin hx) hMf, val_abs hx, h0, abs_zero, hMv']
      exact lt_of_lt_of_le (by positivity) (wordAbs32_bounds R.wM).1
    have h1 := (Mathri.Sin.abs_lt_iff_word hx hw1 hMf hMv').1 hlt
    simp only [h1, ite_true]
    unfold tanRatF
    have hT : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wT : Binary32) := by
      rw [lt_iff (abs_fin hx) hTf, val_abs hx, h0, abs_zero]; exact hT0
    simp only [hT, ite_true]

end Mathri.Tan
