/-
The programs of `csinhf` and `ccoshf` and their main arm: the products of `sinh x`, `cosh x`, `sin y` and `cos y`, correctly
rounded in binary64, multiplied in binary64 and rounded to binary32. Nothing cancels, and each
part is within `2^-50` of its value, relatively, before the last rounding.

`|x|` is cut to 200 first: `|sin y| ≥ 2^-150` at every nonzero binary32 and `cosh 200 > 2^284`, so both
the cut and the exact results are beyond binary32 (or 0, at `y = ±0`), and nothing overflows in
binary64. Infinities and NaNs take the other arms (`special`).
-/
module

public import Mathri.Complex.Sinh.Promise
public import Mathri.Complex.Sinh.Rel
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Complex.Sinh

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val rndF extF inf64 ninf64 zero64)

/-! ## The programs -/

/-- `a` cut to `[-200, 200]`. -/
def cutE {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .let_ "w" a (.ite (.lt64 (.f64 0x4069000000000000) (v# 0)) (.f64 0x4069000000000000)
    (.ite (.lt64 (v# 0) (.f64 0xc069000000000000)) (.f64 0xc069000000000000) (v# 0)))

/-- `(rnd (f x · g y), rnd (h x · k y))` for finite `x = v# 1` and `y = v# 0`, `x` cut. -/
def mainE (f g h k : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "x cut to +-200, where every nonzero part already overflows binary32.") <|
  .let_ "xd" (cutE (.ext (v# 1))) (.let_ "yd" (.ext (v# 1))
    (.note (.rem "Products of correctly rounded binary64 values, rounded once to binary32.") <|
    pairE (.rnd (.mul64 (call1 f (v# 1)) (call1 g (v# 0))))
      (.rnd (.mul64 (call1 h (v# 1)) (call1 k (v# 0))))))

/-- `csinhf` where `x` or `y` is infinite or NaN. The invalid flag comes from `y - y`. -/
def sinhSpecial (s c : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .ite (isFinE (v# 0))
    (.ite (isZeroE (v# 0))
      (.note (.rem "y = +-0 and x infinite or NaN: x and y.") <| pairE (v# 1) (v# 0))
      (.note (.rem "y finite, x infinite or NaN: x*cos y and x*x*sin y, infinities or NaN.") <|
      .let_ "xd" (.ext (v# 1)) (.let_ "yd" (.ext (v# 1))
        (pairE (.rnd (.mul64 (v# 1) (call1 c (v# 0))))
          (.rnd (.mul64 (.mul64 (v# 1) (v# 1)) (call1 s (v# 0))))))))
    (.note (.rem "y infinite or NaN: y - y is NaN and raises invalid for an infinite y.") <|
    .let_ "d" (.sub (v# 0) (v# 0))
      (pairE (.ite (isZeroE (v# 2)) (v# 2) (.ite (isFinE (v# 2)) (v# 0) (v# 2))) (v# 0)))

/-- `ccoshf` where `x` or `y` is infinite or NaN. -/
def coshSpecial (s c : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .ite (isFinE (v# 0))
    (.ite (isZeroE (v# 0))
      (.note (.rem "y = +-0, x infinite or NaN: x*x, and a zero with the sign of x times that of y.") <|
        pairE (.mul (v# 1) (v# 1))
          (.ite (isNegE (v# 1)) (.neg (v# 0)) (v# 0)))
      (.note (.rem "y finite, x infinite or NaN: x*x*cos y and x*sin y, infinities or NaN.") <|
      .let_ "xd" (.ext (v# 1)) (.let_ "yd" (.ext (v# 1))
        (pairE (.rnd (.mul64 (.mul64 (v# 1) (v# 1)) (call1 c (v# 0))))
          (.rnd (.mul64 (v# 1) (call1 s (v# 0))))))))
    (.note (.rem "y infinite or NaN: y - y is NaN and raises invalid for an infinite y.") <|
    .let_ "d" (.sub (v# 0) (v# 0))
      (pairE (.ite (isFinE (v# 2)) (v# 0) (.mul (v# 2) (v# 2)))
        (.ite (isZeroE (v# 2)) (v# 2) (v# 0))))

/-- The shell: the main arm for finite `x` and `y`, else the call of the special one. -/
def shellE (name : String) (main special : Exp [.f32, .f32] (.tup [.f32, .f32])) :
    Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .ite (.expect (.ite (isFinE (v# 0)) (isFinE (v# 1)) (.bconst false)) true) main
    (.note (.rem "An infinite or NaN argument.") <|
      .call (ps := [.f32, .f32]) name .cold special (.tcons (v# 1) (.tcons (v# 0) .tnil))
        (params := ["x", "y"]))

/-! ## The cut -/

def c200 : Binary64 := ExecFloat.Binary.ofNatBits 0x4069000000000000
def cm200 : Binary64 := ExecFloat.Binary.ofNatBits 0xc069000000000000

def cutF (a : Binary64) : Binary64 := if c200 < a then c200 else if a < cm200 then cm200 else a

theorem cutE_eval {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (cutE a).eval ρ = cutF (a.eval ρ) := by
  show (if decide _ = true then _ else if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]
  rfl

theorem c200_spec : Fin64 c200 ∧ val c200 = 200 := by
  have := F64.of_decodes (w := 0x4069000000000000) (q := 200) (by decide +kernel)
  exact ⟨this.1, by rw [c200, this.2]; norm_num⟩

theorem cm200_spec : Fin64 cm200 ∧ val cm200 = -200 := by
  have := F64.of_decodes (w := 0xc069000000000000) (q := -200) (by decide +kernel)
  exact ⟨this.1, by rw [cm200, this.2]; norm_num⟩

/-- The cut keeps `|a| ≤ 200`, and gives `±200` with the sign of `a` beyond. -/
theorem cutF_spec {a : Binary64} (ha : Fin64 a) :
    Fin64 (cutF a) ∧ |val (cutF a)| ≤ 200 ∧
      (val (cutF a) = val a ∨ (|val (cutF a)| = 200 ∧ 200 < |val a| ∧ 0 < val (cutF a) * val a)) := by
  obtain ⟨f1, v1⟩ := c200_spec
  obtain ⟨f2, v2⟩ := cm200_spec
  unfold cutF
  split_ifs with h1 h2
  · rw [F64.lt_iff f1 ha, v1] at h1
    refine ⟨f1, by rw [v1]; norm_num, .inr ⟨by rw [v1]; norm_num, h1.trans_le (le_abs_self _), ?_⟩⟩
    rw [v1]; linarith only [h1]
  · rw [F64.lt_iff ha f2, v2] at h2
    refine ⟨f2, by rw [v2]; norm_num, .inr ⟨by rw [v2]; norm_num, ?_, ?_⟩⟩
    · exact lt_of_lt_of_le (by linarith only [h2]) (neg_le_abs _)
    · rw [v2]; linarith only [h2]
  · rw [F64.lt_iff f1 ha, v1] at h1
    rw [F64.lt_iff ha f2, v2] at h2
    exact ⟨ha, abs_le.2 ⟨not_lt.1 h2, not_lt.1 h1⟩, .inl rfl⟩

/-! ## The main arm -/

/-- A result beyond binary32, from a value `v` beyond it and the exact `r` beyond `v`. -/
theorem close32_big {w : Binary64} {v r : ℝ} (hw : Rel w v (1 / 4)) (hv : (2 : ℝ) ^ 130 ≤ |v|)
    (hr : |v| ≤ |r|) (hs : 0 < v * r) : Close32 (rndF w) r 0 := by
  obtain ⟨h1, h2⟩ := hw
  have hu := ulp32_nonneg r
  have h130 : (2 : ℝ) ^ 130 = 1361129467683753853853498429727072845824 := by norm_num
  rw [h130] at hv
  refine .inr ⟨?_, ?_⟩
  · unfold infOf32
    rcases le_or_gt 0 r with h0 | h0
    · have hv0 : 0 < v := by
        by_contra hc
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) h0
        linarith only [this, hs]
      rw [ite_eq_right (not_lt.2 h0)]
      rw [abs_of_pos hv0] at h2 hv
      exact F64.rnd_inf h1 (by linarith only [(abs_le.1 h2).1, hv])
    · have hv0 : v < 0 := by
        by_contra hc
        have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hc) h0.le
        linarith only [this, hs]
      rw [ite_eq_left h0]
      rw [abs_of_neg hv0] at h2 hv
      exact rnd_ninf h1 (by linarith only [(abs_le.1 h2).2, hv])
  · rw [zpow_zero, one_mul]
    unfold max32
    linarith only [hv, hr, hu]

theorem min32 {y : Binary32} (hy : F32.Fin32 y) (h : F32.val y ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val y| := by
  obtain ⟨m, e, hx, -, he⟩ := F32.onGrid_val hy
  rw [hx] at h ⊢
  have hm : m ≠ 0 := by rintro rfl; simp at h
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ e by positivity)]
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 1 * 2 ^ e := by
        rw [one_mul]; exact zpow_le_zpow_right₀ (by norm_num) he
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

private theorem nml_of {v : ℝ} (h1 : (2 : ℝ) ^ (-400 : ℤ) ≤ |v|) (h2 : |v| ≤ 2 ^ 400) : Nml v :=
  ⟨(zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h1, h2.trans (by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))⟩

private theorem abs_mono {F : ℝ → ℝ} (hF : F = Real.sinh ∨ F = Real.cosh) {a b : ℝ}
    (h : |a| ≤ |b|) : |F a| ≤ |F b| := by
  rcases hF with rfl | rfl
  · rw [Real.abs_sinh, Real.abs_sinh]; exact Real.sinh_le_sinh.2 h
  · rw [abs_of_pos (Real.cosh_pos _), abs_of_pos (Real.cosh_pos _)]; exact Real.cosh_le_cosh.2 h

private theorem mul_pos_of {F : ℝ → ℝ} (hF : F = Real.sinh ∨ F = Real.cosh) {a b : ℝ}
    (h : 0 < a * b) : 0 < F a * F b := by
  rcases hF with rfl | rfl
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_pos (Real.sinh_pos_iff.2 h1) (Real.sinh_pos_iff.2 h2)
    · exact mul_pos_of_neg_of_neg (Real.sinh_neg_iff.2 h1) (Real.sinh_neg_iff.2 h2)
  · exact mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

/-- One part: `F` is `sinh` or `cosh` at `X`, computed at `t`, which is `X` or a cut of it, and `G`
is `sin` or `cos`. -/
theorem part_cut {F : ℝ → ℝ} {t X : ℝ} {fa gb : Binary64} {G : ℝ}
    (hF : F = Real.sinh ∨ F = Real.cosh) (hfa : Rel fa (F t) (2 ^ (-40 : ℤ))) (hgb : Rel gb G uu)
    (hG1 : |G| ≤ 1) (hG : G = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |G|) (f2 : |t| ≤ 205)
    (f3 : t = X ∨ (200 ≤ |t| ∧ |t| ≤ |X| ∧ 0 < t * X))
    (hX : t = 0 ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ |t|) : Close32 (rndF (fa * gb)) (F X * G) 0 := by
  have hle : ∀ a : ℝ, |F a| ≤ Real.cosh a := fun a => by
    rcases hF with rfl | rfl
    · exact abs_sinh_le_cosh a
    · rw [abs_of_pos (Real.cosh_pos a)]
  have hup : |F t| ≤ 2 ^ 300 := (hle t).trans ((cosh_le_exp_abs t).trans
    (exp_le_two_pow 300 (f2.trans (by norm_num))))
  have hlo : F t = 0 ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ |F t| := by
    rcases hF with rfl | rfl
    · by_cases h0 : t = 0
      · left; rw [h0, Real.sinh_zero]
      · right
        refine le_trans ?_ (abs_le_abs_sinh t)
        exact hX.resolve_left h0
    · right
      rw [abs_of_pos (Real.cosh_pos t)]
      exact le_trans (by norm_num) (Real.one_le_cosh t)
  have hn : F t * G = 0 ∨ Nml (F t * G) := by
    rcases hlo with h | h
    · left; rw [h, zero_mul]
    rcases hG with h' | h'
    · left; rw [h', mul_zero]
    right
    refine nml_of ?_ ?_ <;> rw [abs_mul]
    · calc (2 : ℝ) ^ (-400 : ℤ) ≤ 2 ^ (-149 : ℤ) * 2 ^ (-150 : ℤ) := by
            rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := mul_le_mul h h' (by positivity) (abs_nonneg _)
    · calc |F t| * |G| ≤ 2 ^ 300 * 1 := mul_le_mul hup hG1 (abs_nonneg _) (by positivity)
        _ ≤ _ := by rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hw : Rel (fa * gb) (F t * G) (2 ^ (-39 : ℤ)) :=
    hfa.mul hgb (by positivity) (by norm_num [uu]) hn (by norm_num [uu])
  rcases f3 with h | ⟨h1, h2, h3⟩
  · rw [h] at hw
    exact hw.close32 (by norm_num)
  rcases hG with h' | h'
  · rw [h', mul_zero] at hw ⊢
    exact hw.close32 (by norm_num)
  have hbig : (2 : ℝ) ^ 280 ≤ |F t| := by
    rcases hF with rfl | rfl
    · exact sinh_ge 280 (le_trans (by norm_num) h1)
    · refine (sinh_ge 280 (t := t) (le_trans (by norm_num) h1)).trans ?_
      rw [abs_of_pos (Real.cosh_pos t)]; exact abs_sinh_le_cosh t
  have hG0 : G ≠ 0 := by
    rintro rfl; rw [abs_zero] at h'; exact absurd h' (not_le.2 (by positivity))
  have hmono : |F t| ≤ |F (X)| := abs_mono hF h2
  have hsign : 0 < F t * F (X) := mul_pos_of hF h3
  refine close32_big (v := F t * G) (hw.mono (by norm_num)) ?_ ?_ ?_
  · rw [abs_mul]
    calc (2 : ℝ) ^ 130 = 2 ^ 280 * 2 ^ (-150 : ℤ) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := mul_le_mul hbig h' (by positivity) (abs_nonneg _)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hmono (abs_nonneg _)
  · have := mul_pos hsign (mul_self_pos.2 hG0)
    linarith only [this]

/-- One part of `csinhf` or `ccoshf`: `G` is `sin` or `cos` at a binary32 `y`. -/
theorem part32 {F : ℝ → ℝ} {x : Binary32} {fa gb : Binary64} {G : ℝ} (hx : F32.Fin32 x)
    (hF : F = Real.sinh ∨ F = Real.cosh) (hfa : Rel fa (F (val (cutF (extF x)))) uu)
    (hgb : Rel gb G uu) (hG1 : |G| ≤ 1) (hG : G = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |G|) :
    Close32 (rndF (fa * gb)) (F (F32.val x) * G) 0 := by
  obtain ⟨fx, vx⟩ := F64.ext_spec hx
  obtain ⟨-, f2, f3⟩ := cutF_spec fx
  rw [vx] at f3
  refine part_cut hF (hfa.mono (by norm_num [uu])) hgb hG1 hG (f2.trans (by norm_num))
    (f3.imp id fun h => ⟨h.1.ge, by rw [h.1]; exact h.2.1.le, h.2.2⟩) ?_
  by_cases h0 : val (cutF (extF x)) = 0
  · exact .inl h0
  right
  rcases f3 with h | ⟨h, -⟩
  · rw [h] at h0 ⊢; exact min32 hx h0
  · rw [h]; norm_num

/-! ## The values of the arms -/

section

variable (x y : Binary32)

/-- A body run on `(x, y)`. -/
def ev (e : Exp [.f32, .f32] (.tup [.f32, .f32])) : Binary32 × Binary32 := (Fn2I.mk "" e).run x y

theorem mainE_ev (f g h k : Fn1D) : ev x y (mainE f g h k) =
    (rndF (f.run (cutF (extF x)) * g.run (extF y)), rndF (h.run (cutF (extF x)) * k.run (extF y))) := by
  exact congrArg (fun a => (rndF (f.run a * g.run (extF y)), rndF (h.run a * k.run (extF y))))
    (cutE_eval (Γ := [.f32, .f32]) (.ext (v# 1)) (.cons y (.cons x .nil)))

/-- The environment of the arguments. -/
def env : Env [.f32, .f32] := .cons (t := .f32) y (.cons (t := .f32) x .nil)

theorem ite_ev (c : Exp [.f32, .f32] .bool) (a b : Exp [.f32, .f32] (.tup [.f32, .f32])) :
    ev x y (.ite c a b) = if c.eval (env x y) = true then ev x y a else ev x y b :=
  apply_ite (fun r : Ty.denote (.tup [.f32, .f32]) => (r.1, r.2.1)) (c.eval (env x y) = true)
    (a.eval (env x y)) (b.eval (env x y))

private theorem cond_iff :
    (Exp.expect (.ite (isFinE (v# 0)) (isFinE (v# 1)) (.bconst false)) true :
      Exp [.f32, .f32] .bool).eval (env x y) = true ↔ F32.Fin32 x ∧ F32.Fin32 y := by
  have h1 := isFinE_iff (ρ := env x y) (v# 0)
  have h2 := isFinE_iff (ρ := env x y) (v# 1)
  change (if (isFinE (v# 0)).eval (env x y) = true then (isFinE (v# 1)).eval (env x y) else false)
    = true ↔ _
  split_ifs with h
  · exact ⟨fun h' => ⟨h2.1 h', h1.1 h⟩, fun h' => h2.2 h'.1⟩
  · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd (h1.2 h'.2) h⟩

theorem shellE_fin (n : String) (m s : Exp [.f32, .f32] (.tup [.f32, .f32])) (hx : F32.Fin32 x)
    (hy : F32.Fin32 y) : ev x y (shellE n m s) = ev x y m :=
  (ite_ev x y _ _ _).trans (ite_eq_left ((cond_iff x y).2 ⟨hx, hy⟩))

theorem shellE_not (n : String) (m s : Exp [.f32, .f32] (.tup [.f32, .f32]))
    (h : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) : ev x y (shellE n m s) = ev x y s :=
  (ite_ev x y _ _ _).trans (ite_eq_right fun hc => h ((cond_iff x y).1 hc))

end

end Mathri.Complex.Sinh
