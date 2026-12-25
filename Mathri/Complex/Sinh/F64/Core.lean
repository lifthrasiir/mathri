/-
The programs of `csinh` and `ccosh` and their main arm.

For `|x| ≤ 700` each part is the product of two correctly rounded values, within 4 ulp. Beyond, `sinh`
and `cosh` are `±e^|x|/2` to a relative `2^-1000`, and may overflow where the product with `sin y` or
`cos y` does not. There a part is

    ((g · e^400) · e^(|x| - 800)) · (e^400/2),     g = ±sin y or ±cos y,

with `|x|` cut to 1500 (`Mathri.Complex.Sinh.F64.Last`): the first product lifts a subnormal `g`, and
at the cut every nonzero part is beyond the largest finite value.
-/
module

public import Mathri.Complex.Sinh.Promise
public import Mathri.Complex.Sinh.F64.Last
public import Mathri.Exp.Spec
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Complex.Sinh

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)

/-! ## The programs -/

/-- `-b` where `a < 0`, else `b`. -/
def signE {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64 := .ite (.lt64 a (.f64 0)) (.neg64 b) b

/-- `(f x · g y, h x · k y)` for finite `x = v# 1` and `y = v# 0`: `f` and `h` are `sinh` and `cosh`
in either order, `e` is `exp`, and `fs` and `hs` say which of them is odd. -/
def mainE64 (f g h k e : Fn1D) (fs hs : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "ax" (signE (v# 1) (v# 1)) (.let_ "gy" (call1 g (v# 1)) (.let_ "ky" (call1 k (v# 2))
    (.ite (.expect (.lt64 (.f64 0x4085e00000000000) (v# 2)) false)
      (.note (.rem "|x| > 700: sinh and cosh are +-e^|x|/2, which overflows where a part need not.") <|
      .note (.rem "A part is ((g*e^400) * e^(|x|-800)) * (e^400/2), g = cos y or sin y with its sign.") <|
      .let_ "e400" (call1 e (.f64 0x4079000000000000))
        (.note (.rem "|x| is cut at 1500, where every nonzero part overflows.") <|
        .let_ "e" (call1 e (.sub64 (.ite (.lt64 (.f64 0x4097700000000000) (v# 3))
            (.f64 0x4097700000000000) (v# 3)) (.f64 0x4089000000000000)))
          (.let_ "h400" (.mul64 (v# 1) (.f64 0x3fe0000000000000))
            (pairE
              (.mul64 (.mul64 (.mul64 (if fs then signE (v# 7) (v# 4) else v# 4) (v# 2)) (v# 1)) (v# 0))
              (.mul64 (.mul64 (.mul64 (if hs then signE (v# 7) (v# 3) else v# 3) (v# 2)) (v# 1))
                (v# 0))))))
      (.note (.rem "Up to 700: a product of the correctly rounded values for each part.") <|
        pairE (.mul64 (call1 f (v# 4)) (v# 1)) (.mul64 (call1 h (v# 4)) (v# 0))))))

/-- `csinh` where `x` or `y` is infinite or NaN. The invalid flag comes from `y - y`. -/
def sinhSpecial64 (s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (isFin64E (v# 0))
    (.ite (isZero64E (v# 0))
      (.note (.rem "y = +-0 and x infinite or NaN: x and y.") <| pairE (v# 1) (v# 0))
      (.note (.rem "y finite, x infinite or NaN: x*cos y and x*x*sin y, infinities or NaN.") <|
        pairE (.mul64 (v# 1) (call1 c (v# 0)))
          (.mul64 (.mul64 (v# 1) (v# 1)) (call1 s (v# 0)))))
    (.note (.rem "y infinite or NaN: y - y is NaN and raises invalid for an infinite y.") <|
    .let_ "d" (.sub64 (v# 0) (v# 0))
      (pairE (.ite (isZero64E (v# 2)) (v# 2) (.ite (isFin64E (v# 2)) (v# 0) (v# 2))) (v# 0)))

/-- `ccosh` where `x` or `y` is infinite or NaN. -/
def coshSpecial64 (s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (isFin64E (v# 0))
    (.ite (isZero64E (v# 0))
      (.note (.rem "y = +-0, x infinite or NaN: x*x, and a zero with the sign of x times that of y.") <|
        pairE (.mul64 (v# 1) (v# 1))
          (.ite (isNeg64E (v# 1)) (.neg64 (v# 0)) (v# 0)))
      (.note (.rem "y finite, x infinite or NaN: x*x*cos y and x*sin y, infinities or NaN.") <|
        pairE (.mul64 (.mul64 (v# 1) (v# 1)) (call1 c (v# 0)))
          (.mul64 (v# 1) (call1 s (v# 0)))))
    (.note (.rem "y infinite or NaN: y - y is NaN and raises invalid for an infinite y.") <|
    .let_ "d" (.sub64 (v# 0) (v# 0))
      (pairE (.ite (isFin64E (v# 2)) (v# 0) (.mul64 (v# 2) (v# 2)))
        (.ite (isZero64E (v# 2)) (v# 2) (v# 0))))

/-- The shell: the main arm for finite `x` and `y`, else the call of the special one. -/
def shellE64 (name : String) (main special : Exp [.f64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (.expect (.ite (isFin64E (v# 0)) (isFin64E (v# 1)) (.bconst false)) true) main
    (.note (.rem "An infinite or NaN argument.") <|
      .call (ps := [.f64, .f64]) name .cold special (.tcons (v# 1) (.tcons (v# 0) .tnil))
        (params := ["x", "y"]))

/-! ## The values the main arm computes -/

def c400 : Binary64 := ExecFloat.Binary.ofNatBits 0x4079000000000000
def c700 : Binary64 := ExecFloat.Binary.ofNatBits 0x4085e00000000000
def c800 : Binary64 := ExecFloat.Binary.ofNatBits 0x4089000000000000
def c1500 : Binary64 := ExecFloat.Binary.ofNatBits 0x4097700000000000
def chalf : Binary64 := ExecFloat.Binary.ofNatBits 0x3fe0000000000000

def signF (a b : Binary64) : Binary64 := if a < zero64 then -b else b
def cut15 (a : Binary64) : Binary64 := if c1500 < a then c1500 else a

/-- `((s·e^400)·e^(|x| - 800))·(e^400/2)` as computed. -/
def bigF (e : Fn1D) (x s : Binary64) : Binary64 :=
  s * e.run c400 * e.run (cut15 (signF x x) - c800) * (e.run c400 * chalf)

theorem c400_spec : Fin64 c400 ∧ val c400 = 400 := by
  have := F64.of_decodes (w := 0x4079000000000000) (q := 400) (by decide +kernel)
  exact ⟨this.1, by rw [c400, this.2]; norm_num⟩
theorem c700_spec : Fin64 c700 ∧ val c700 = 700 := by
  have := F64.of_decodes (w := 0x4085e00000000000) (q := 700) (by decide +kernel)
  exact ⟨this.1, by rw [c700, this.2]; norm_num⟩
theorem c800_spec : Fin64 c800 ∧ val c800 = 800 := by
  have := F64.of_decodes (w := 0x4089000000000000) (q := 800) (by decide +kernel)
  exact ⟨this.1, by rw [c800, this.2]; norm_num⟩
theorem c1500_spec : Fin64 c1500 ∧ val c1500 = 1500 := by
  have := F64.of_decodes (w := 0x4097700000000000) (q := 1500) (by decide +kernel)
  exact ⟨this.1, by rw [c1500, this.2]; norm_num⟩
theorem chalf_spec : Fin64 chalf ∧ val chalf = 1 / 2 := by
  have := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [chalf, this.2]; norm_num⟩
theorem zero64_spec : Fin64 zero64 ∧ val zero64 = 0 := by
  have := F64.of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [zero64, this.2]; norm_num⟩

theorem signF_spec {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) :
    Fin64 (signF a b) ∧ val (signF a b) = if val a < 0 then -val b else val b := by
  unfold signF
  have h := F64.lt_iff ha zero64_spec.1
  rw [zero64_spec.2] at h
  by_cases h0 : val a < 0
  · rw [ite_eq_left (h.2 h0), ite_eq_left h0]; exact ⟨F64.neg_fin hb, F64.val_neg hb⟩
  · rw [ite_eq_right (fun hh => h0 (h.1 hh)), ite_eq_right h0]; exact ⟨hb, rfl⟩

theorem signF_abs {x : Binary64} (hx : Fin64 x) : Fin64 (signF x x) ∧ val (signF x x) = |val x| := by
  obtain ⟨h1, h2⟩ := signF_spec hx hx
  refine ⟨h1, h2.trans ?_⟩
  split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (not_lt.1 h)).symm

theorem cut15_spec {a : Binary64} (ha : Fin64 a) :
    Fin64 (cut15 a) ∧ val (cut15 a) = min (val a) 1500 := by
  unfold cut15
  have h := F64.lt_iff c1500_spec.1 ha
  rw [c1500_spec.2] at h
  by_cases h0 : 1500 < val a
  · rw [ite_eq_left (h.2 h0), min_eq_right h0.le]; exact c1500_spec
  · rw [ite_eq_right (fun hh => h0 (h.1 hh)), min_eq_left (not_lt.1 h0)]; exact ⟨ha, rfl⟩

section

variable {e : Fn1D} (he : Exp.ExpSpec64CR e.run)
include he

/-- `exp` on `[-700, 700]`. -/
theorem rel_exp {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 700) :
    Rel (e.run x) (Real.exp (val x)) uu := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine .of_rn (he.1 x hx (by linarith only [h2, Real.log_two_gt_d9])) (.inr ?_)
  rw [abs_of_pos (Real.exp_pos _), ← neg_neg (val x), Real.exp_neg,
    show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  exact inv_anti₀ (Real.exp_pos _) (exp_le_two_pow 1022 (by linarith only [h1]))

theorem rel_A : Rel (e.run c400) (Real.exp 400) uu := by
  have := rel_exp he c400_spec.1 (by rw [c400_spec.2]; norm_num)
  rwa [c400_spec.2] at this

omit he in
theorem exp400 : (2 : ℝ) ^ 576 ≤ Real.exp 400 ∧ Real.exp 400 ≤ 2 ^ 578 :=
  ⟨two_pow_le_exp 576 (by norm_num), exp_le_two_pow 578 (by norm_num)⟩

theorem half_A : Fin64 (e.run c400 * chalf) ∧ val (e.run c400 * chalf) = val (e.run c400) / 2 := by
  obtain ⟨fA, hA⟩ := rel_A he
  obtain ⟨h1, h2⟩ := exp400
  have hp := Real.exp_pos (400 : ℝ)
  rw [uu_eq, abs_of_pos hp] at hA
  obtain ⟨h3, h4⟩ := abs_le.1 hA
  have hv : (1 : ℝ) ≤ val (e.run c400) := by
    have : (2 : ℝ) ≤ 2 ^ 576 := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
    generalize (2 : ℝ) ^ 576 = q at h1 this
    linarith only [h3, h1, this]
  have hv2 : val (e.run c400) ≤ 2 ^ 579 := by
    rw [show 579 = 578 + 1 by norm_num, pow_succ]
    generalize (2 : ℝ) ^ 578 = q at h2 ⊢
    linarith only [h4, h2, hp]
  have hm : val (e.run c400) * val chalf = val (e.run c400) / 2 := by rw [chalf_spec.2]; ring
  have hf : Fin64 (e.run c400 * chalf) := F64.mul_fin fA chalf_spec.1 (by
    rw [hm, abs_of_pos (by linarith only [hv])]
    have h5 : (2 : ℝ) ^ 579 ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    generalize (2 : ℝ) ^ 579 = q at hv2 h5
    exact le_trans (by linarith only [hv, hv2]) h5)
  refine ⟨hf, (F64.mul_exact hf ?_).trans hm⟩
  rw [hm]
  obtain ⟨m, k, h5, h6, h7⟩ := F64.onGrid_val fA
  refine ⟨m, k - 1, by rw [h5, zpow_sub_one₀ (by norm_num)]; ring, h6, ?_⟩
  by_contra hc
  have hk : k = -1074 := by omega
  have h8 : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast h6
  rw [h5, hk] at hv
  have h9 := (le_abs_self _).trans (abs_mul (m : ℝ) (2 ^ (-1074 : ℤ))).le
  rw [abs_of_pos (show (0 : ℝ) < 2 ^ (-1074 : ℤ) by positivity)] at h9
  have h10 := mul_le_mul_of_nonneg_right h8.le (show (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) by positivity)
  have h11 : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) < 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    exact zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
  linarith only [hv, h9, h10, h11]

/-- `exp` up to 709. -/
theorem rel_exp709 {x : Binary64} (hx : Fin64 x) (h1 : -700 ≤ val x) (h2 : val x ≤ 709) :
    Rel (e.run x) (Real.exp (val x)) uu := by
  by_cases h : val x ≤ 700
  · exact rel_exp he hx (abs_le.2 ⟨h1, h⟩)
  refine .of_rn (he.1 x hx (by linarith only [h2, Real.log_two_gt_d9])) (.inr ?_)
  rw [abs_of_pos (Real.exp_pos _)]
  exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans
    (Real.one_le_exp (by linarith only [h]))

/-- The factor `e^400/2`, for one near it. -/
theorem rel_H {d : ℝ} (hd : |d| ≤ 2 ^ (-100 : ℤ)) :
    Rel (e.run c400 * chalf) (Real.exp 400 / 2 * (1 + d)) (uu + 2 ^ (-90 : ℤ)) ∧
      (2 : ℝ) ^ (500 : ℤ) ≤ Real.exp 400 / 2 * (1 + d) := by
  have hA := rel_A he
  obtain ⟨fH, vH⟩ := half_A he
  have hE := Real.exp_pos (400 : ℝ)
  have hd' : |d| ≤ 1 / 2 ^ 100 := hd.trans (by norm_num)
  obtain ⟨d1, d2⟩ := abs_le.1 hd'
  refine ⟨⟨fH, ?_⟩, ?_⟩
  · have hpos : 0 < Real.exp 400 / 2 * (1 + d) :=
      mul_pos (by positivity) (by norm_num at d1; linarith only [d1])
    have h3 := hA.2
    rw [abs_of_pos hE] at h3
    rw [vH, abs_of_pos hpos]
    have h4 : val (e.run c400) / 2 - Real.exp 400 / 2 * (1 + d) =
        (val (e.run c400) - Real.exp 400) / 2 - Real.exp 400 / 2 * d := by ring
    have h5 := abs_sub ((val (e.run c400) - Real.exp 400) / 2) (Real.exp 400 / 2 * d)
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
      abs_of_pos (show 0 < Real.exp 400 / 2 by positivity)] at h5
    have h6 := mul_le_mul_of_nonneg_left hd' (show 0 ≤ Real.exp 400 / 2 by positivity)
    have h7 := mul_le_mul_of_nonneg_left d1 (show 0 ≤ Real.exp 400 / 2 by positivity)
    rw [h4]
    rw [uu_eq] at h3 ⊢
    norm_num at h3 h6 h7 ⊢
    linarith only [h3, h5, h6, h7, hE]
  · have h3 := (exp400).1
    have h4 : (2 : ℝ) ^ (500 : ℤ) * 4 ≤ 2 ^ 576 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), ← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h5 : Real.exp 400 / 2 * (1 / 2) ≤ Real.exp 400 / 2 * (1 + d) :=
      mul_le_mul_of_nonneg_left (by norm_num at d1; linarith only [d1]) (by positivity)
    generalize (2 : ℝ) ^ (500 : ℤ) = q at h4 ⊢
    generalize (2 : ℝ) ^ 576 = r at h3 h4
    linarith only [h3, h4, h5]

/-- The factors where `|x| ≤ 1500`, for `C = e^|x|/2·(1 + d)`. -/
theorem factors {s : Binary64} {g t d : ℝ} {a : Binary64} (fa : Fin64 a) (va : val a = t)
    (h1 : 700 ≤ t) (h2 : t ≤ 1500) (hd : |d| ≤ 2 ^ (-100 : ℤ)) (hs : Rel s g uu) (g1 : |g| ≤ 1)
    (g0 : g ≠ 0 → (2 : ℝ) ^ (-1075 : ℤ) ≤ |g|) :
    Factors s (e.run c400) (e.run (a - c800)) (e.run c400 * chalf) g (Real.exp (t - 800))
      (Real.exp 400 / 2 * (1 + d)) uu (uu + 2 ^ (-90 : ℤ)) := by
  have hr : |val a - val c800| ≤ 700 := by
    rw [va, c800_spec.2, abs_le]; exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have f1 : Fin64 (a - c800) := F64.sub_fin fa c800_spec.1 (hr.trans (by
    refine le_trans (b := (2 : ℝ) ^ (10 : ℤ)) (by norm_num) ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have v1 : val (a - c800) = t - 800 := by
    rw [F64.sub_val f1, F64.sterbenz (F64.onGrid_val fa) (F64.onGrid_val c800_spec.1)
      (by rw [va, c800_spec.2]; linarith only [h2]) (by rw [va, c800_spec.2]; linarith only [h1]),
      va, c800_spec.2]
  have hB := rel_exp he f1 (by rw [v1, ← va]; rw [c800_spec.2] at hr; exact hr)
  rw [v1] at hB
  have hH := rel_H he hd
  refine ⟨hs.mono (by norm_num [uu]), rel_A he, hB, hH.1, by positivity, by norm_num [uu],
    by positivity, by norm_num [uu], g1, g0, ?_, ?_⟩
  · rw [show t - 800 = -(800 - t) by ring, Real.exp_neg,
      show (-150 : ℤ) = -((150 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact inv_anti₀ (Real.exp_pos _) (exp_le_two_pow 150 (by norm_num; linarith only [h1]))
  · exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hH.2

/-- **The far arm**: `g·C` for `C = e^|x|/2·(1 + d)`. -/
theorem big_close {x s : Binary64} {g d C : ℝ} (hx : Fin64 x) (h700 : 700 < |val x|)
    (hC : C = Real.exp |val x| / 2 * (1 + d)) (hd : |d| ≤ 2 ^ (-100 : ℤ)) (hs : Rel s g uu)
    (g1 : |g| ≤ 1) (g0 : g ≠ 0 → (2 : ℝ) ^ (-1075 : ℤ) ≤ |g|) :
    F64.Close64 (bigF e x s) (g * C) 3 := by
  obtain ⟨f1, v1⟩ := signF_abs hx
  obtain ⟨f2, v2⟩ := cut15_spec f1
  rw [v1] at v2
  unfold bigF
  rcases le_or_gt |val x| 1500 with h | h
  · rw [min_eq_left h] at v2
    have := four_close (p := 3) (by norm_num [uu]) (factors he f2 v2 h700.le h hd hs g1 g0)
    have e1 : g * C = g * Real.exp 400 * Real.exp (|val x| - 800) * (Real.exp 400 / 2 * (1 + d)) := by
      rw [hC, show |val x| = 400 + (|val x| - 800) + 400 by ring, Real.exp_add, Real.exp_add]
      rw [show 400 + (|val x| - 800) + 400 - 800 = |val x| - 800 by ring]; ring
    rw [e1]; exact this
  · rw [min_eq_right h.le] at v2
    have F := factors he f2 v2 (by norm_num) le_rfl (d := 0) (by rw [abs_zero]; positivity) hs g1 g0
    by_cases h0 : g = 0
    · have := four_close (p := 3) (by norm_num [uu]) F
      subst h0
      simp only [zero_mul] at this ⊢
      exact this
    have hE : Real.exp 400 * Real.exp (1500 - 800) * (Real.exp 400 / 2 * (1 + 0)) =
        Real.exp 1500 / 2 := by
      rw [show (1500 : ℝ) = 400 + (1500 - 800) + 400 by norm_num, Real.exp_add, Real.exp_add]
      norm_num; ring
    have h3 : (2 : ℝ) ^ 1027 ≤ |g| * (Real.exp 1500 / 2) := by
      have h4 := two_pow_le_exp 2164 (a := 1500) (by norm_num)
      have h5 : (2 : ℝ) ^ 1027 = 2 ^ (-1075 : ℤ) * (2 ^ 2103 / 2) := by
        have h9 : (2 : ℝ) ^ 2103 / 2 = 2 ^ 2102 := by
          rw [div_eq_iff (by norm_num), ← pow_succ]
        rw [h9, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        exact congrArg _ (by norm_num)
      have h6 : (2 : ℝ) ^ 2103 ≤ 2 ^ 2164 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      rw [h5]
      exact mul_le_mul (g0 h0) (div_le_div_of_nonneg_right (h6.trans h4) (by norm_num)) (by positivity) (abs_nonneg _)
    have h7 := four_big F h0 (by
      rw [mul_assoc, mul_assoc, ← mul_assoc (Real.exp 400), hE, abs_mul,
        abs_of_pos (show 0 < Real.exp 1500 / 2 by positivity)]
      exact (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans h3)
    have hd1 : -(1 / 2 : ℝ) ≤ d := by
      have := (abs_le.1 (hd.trans (show (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 2 by norm_num))).1; exact this
    have hC1 : Real.exp 1500 / 2 / 2 ≤ C := by
      have h8 := Real.exp_le_exp.2 h.le
      have h9 := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ Real.exp |val x| / 2 by positivity)
      rw [hC, mul_add, mul_one]
      linarith only [h8, h9]
    have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC1
    refine .inr ⟨h7.trans (infOf64_congr ⟨fun h => mul_neg_of_neg_of_pos h hC0,
      fun h => neg_of_mul_neg_left h hC0.le⟩), ?_⟩
    have h10 := mul_le_mul_of_nonneg_left hC1 (abs_nonneg g)
    have h11 : F64.max64 ≤ 2 ^ 1024 := by
      rw [F64.max64_def]; exact sub_le_self _ (by positivity)
    have h12 : (0 : ℝ) ≤ 2 ^ (3 : ℤ) * F64.ulp (g * C) := mul_nonneg (by positivity) (ulp64_nonneg _)
    rw [abs_mul, abs_of_pos hC0]
    rw [show 1027 = 1024 + 3 by norm_num, pow_add] at h3
    generalize (2 : ℝ) ^ 1024 = q at h3 h11
    have h13 : (0 : ℝ) < F64.max64 := by
      rw [F64.max64_def]; exact sub_pos.2 (pow_lt_pow_right₀ (by norm_num) (by norm_num))
    linarith only [h3, h10, h11, h12, h13]

omit he in
/-- `e^|x|/2` against `cosh x` and `sinh |x|`. -/
theorem half_exp {t : ℝ} (h : 700 < |t|) :
    (∃ d : ℝ, |d| ≤ 2 ^ (-100 : ℤ) ∧ Real.cosh t = Real.exp |t| / 2 * (1 + d)) ∧
      ∃ d : ℝ, |d| ≤ 2 ^ (-100 : ℤ) ∧ Real.sinh |t| = Real.exp |t| / 2 * (1 + d) := by
  have h1 : Real.exp (-(2 * |t|)) ≤ 2 ^ (-100 : ℤ) := by
    rw [Real.exp_neg, show (-100 : ℤ) = -((100 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (two_pow_le_exp 100 (by norm_num; linarith only [h]))
  have h2 : Real.exp (-|t|) = Real.exp |t| * Real.exp (-(2 * |t|)) := by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨⟨Real.exp (-(2 * |t|)), by rwa [abs_of_pos (Real.exp_pos _)], ?_⟩,
    ⟨-Real.exp (-(2 * |t|)), by rwa [abs_neg, abs_of_pos (Real.exp_pos _)], ?_⟩⟩
  · rw [← Real.cosh_abs, Real.cosh_eq, h2]; ring
  · rw [Real.sinh_eq, h2]; ring

end

end Mathri.Complex.Sinh
