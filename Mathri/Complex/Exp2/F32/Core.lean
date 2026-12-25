/-
The program `cexp2f_pe0` and `cexp10f_pe0` share: `B^x`, correctly rounded in binary64, times
`cos(y·log B)` and `sin(y·log B)` (`Mathri.Complex.Exp2.F32.Cis`), rounded to binary32. Nothing
cancels: each part is within `2^-26` of its value, relatively, before the last rounding.

`x` is cut first, to `K` (401 for `B = 2`, 200 for `B = 10`): the cosine and the sine of a nonzero
binary32 `y` are at least `2^-159` in magnitude and `B^K ≥ 2^400`, so both the cut and the exact parts
are beyond binary32, and nothing overflows in binary64. Far below, `B^x` is subnormal or 0 in
binary64 and both parts round to 0.
-/
module

public import Mathri.Complex.Exp2.Spec
public import Mathri.Complex.Exp2.F32.Cis
import Mathri.Complex.Sinh.Rel
import Mathri.Complex.Sinh.Special
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val rndF extF)

/-! ## The program -/

/-- Both parts for finite `x = v# 3` and `y = v# 2`; `v# 1` and `v# 0` are the cosine and the
sine. -/
def mainE (e : Fn1D) (Kw : ℕ) : Exp [.f64, .f64, .f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "B^x*cos and B^x*sin in binary64, rounded once; x is cut above, beyond binary32.") <|
  .let_ "xd" (.ext (v# 3)) (.let_ "e"
    (call1 e (.ite (.lt64 (.f64 Kw) (v# 0)) (.f64 Kw) (v# 0)))
    (.note (.rem "Where y = +-0 the imaginary part is y itself.") <|
    pairE (.rnd (.mul64 (v# 0) (v# 3)))
      (.ite (isZeroE (v# 4)) (v# 4) (.rnd (.mul64 (v# 0) (v# 2))))))

/-- `y`, where it is a zero, else `a`. -/
def orZero (a : Exp [.f64, .f64, .f32, .f32] .f32) : Exp [.f64, .f64, .f32, .f32] .f32 :=
  .ite (isZeroE (v# 2)) (v# 2) a

/-- Both parts for a finite `y`. -/
def finYE (e : Fn1D) (Kw : ℕ) : Exp [.f64, .f64, .f32, .f32] (.tup [.f32, .f32]) :=
  .ite (.expect (isFinE (v# 3)) true) (mainE e Kw)
    (.note (.rem "x infinite or NaN; signs from cos and sin, and y = +-0 stays as it is.") <|
    .ite (isNInfE (v# 3))
      (.note (.rem "x = -inf: zeros.") <| pairE (zeroOf32E (v# 1)) (orZero (zeroOf32E (v# 0))))
      (.ite (isPInfE (v# 3))
        (.note (.rem "x = +inf: infinities.") <| pairE (infOf32E (v# 1)) (orZero (infOf32E (v# 0))))
        (.note (.rem "x NaN.") <| pairE (v# 3) (orZero (v# 3)))))

/-- Both parts where `y` is infinite or NaN; the invalid flag comes from `y - y`. -/
def badYE : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .ite (isNInfE (v# 1)) (.note (.rem "x = -inf: +0 and +0.") <| pairE (.f32 0) (.f32 0))
    (.note (.rem "y - y is NaN and raises invalid for an infinite y.") <|
    .let_ "d" (.sub (v# 0) (v# 0)) (pairE (.ite (isFinE (v# 2)) (v# 0) (v# 2)) (v# 0)))

/-- The program, on the correctly rounded `B^x` (`e`), `sinpi` (`s`) and `cospi` (`c`), and the
table `T` of the base; `cis` names the function of the angle. -/
def cexpBFn (name cisName : String) (e s c : Fn1D) (T : RedTab) (Kw : ℕ) : Fn2I where
  name := name
  body := .ite (.expect (isFinE (v# 0)) true)
    (.note (.rem "y finite: (c, s) = (cos, sin)(y*log B), then the cases of x.") <|
      .unpack (names := ["c", "s"])
      (.call (ps := [.f32]) cisName .dontCare (cisBody s c T) (.tcons (v# 0) .tnil) (params := ["y"]))
      (finYE e Kw))
    (.note (.rem "y infinite or NaN.") <| badYE)

private theorem ninf_nf : ¬ F32.Fin32 F32.ninf32 := by decide
private theorem inf_nf : ¬ F32.Fin32 F32.inf32 := by decide
private theorem inf_ne : F32.inf32 ≠ F32.ninf32 := by decide

/-! ## What it computes -/

/-- `x` cut to `K`. -/
def cut (Kw : ℕ) (a : Binary64) : Binary64 :=
  if decide ((ExecFloat.Binary.ofNatBits Kw : Binary64) < a) = true then
    ExecFloat.Binary.ofNatBits Kw else a

private theorem ite_t {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : b.eval ρ = true) : (Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

private theorem ite_f {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : ¬ b.eval ρ = true) : (Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

private theorem ite_te {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : b.eval ρ = true) : (Exp.ite (.expect b true) p q).eval ρ = p.eval ρ := ite_eq_left h

private theorem ite_fe {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : ¬ b.eval ρ = true) : (Exp.ite (.expect b true) p q).eval ρ = q.eval ρ := ite_eq_right h

/-- The environment of the arguments. -/
private abbrev env2 (x y : Binary32) : Env [.f32, .f32] := .cons y (.cons x .nil)

private theorem unpack_call {ps ns : List String} (cn : String) (X : Exp [.f32] (.tup [.f64, .f64]))
    (k : Exp [.f64, .f64, .f32, .f32] (.tup [.f32, .f32])) (x y : Binary32) :
    (Exp.unpack (.call (ps := [.f32]) cn .dontCare X (.tcons (v# 0) .tnil) ps) k ns).eval (env2 x y) =
      k.eval (.cons (X.eval (.cons y .nil)).2.1 (.cons (X.eval (.cons y .nil)).1 (env2 x y))) := rfl

section

variable (nm cn : String) (e s c : Fn1D) (T : RedTab) (Kw : ℕ)

/-- The environment of the arms with a finite `y`. -/
private abbrev env (x y : Binary32) : Env [.f64, .f64, .f32, .f32] :=
  .cons (cis s c T y).2 (.cons (cis s c T y).1 (env2 x y))

private theorem run_fin {x y : Binary32} (hy : F32.Fin32 y) :
    (cexpBFn nm cn e s c T Kw).run x y = (((finYE e Kw).eval (env s c T x y)).1,
      ((finYE e Kw).eval (env s c T x y)).2.1) := by
  have h1 : (cexpBFn nm cn e s c T Kw).body.eval (env2 x y) = _ :=
    ite_te ((isFinE_iff (env2 x y) (v# 0)).2 hy)
  have h2 := unpack_call (ps := ["y"]) (ns := ["c", "s"]) cn (cisBody s c T) (finYE e Kw) x y
  have h3 : env s c T x y = .cons ((cisBody s c T).eval (.cons y .nil)).2.1
      (.cons ((cisBody s c T).eval (.cons y .nil)).1 (env2 x y)) := by
    unfold env; rw [cis]
  rw [← h3] at h2
  have h := h1.trans h2
  exact congrArg (fun r : Binary32 × Binary32 × Unit => (r.1, r.2.1)) h

private theorem run_bad {x y : Binary32} (hy : ¬ F32.Fin32 y) :
    (cexpBFn nm cn e s c T Kw).run x y = ((badYE.eval (env2 x y)).1,
      (badYE.eval (env2 x y)).2.1) := by
  have h : (cexpBFn nm cn e s c T Kw).body.eval (env2 x y) = _ :=
    ite_fe (fun h' => hy ((isFinE_iff (env2 x y) (v# 0)).1 h'))
  unfold Fn2I.run
  rw [h]
  rfl

private theorem orZero_zero {x y : Binary32} {a} (hy : F32.Fin32 y) (h : F32.val y = 0) :
    (orZero a).eval (env s c T x y) = y :=
  ite_t ((isZeroE_iff (env s c T x y) (v# 2)).2 ⟨hy, h⟩)

private theorem orZero_ne {x y : Binary32} {a} (h : ¬ (F32.Fin32 y ∧ F32.val y = 0)) :
    (orZero a).eval (env s c T x y) = a.eval (env s c T x y) :=
  ite_f (fun h' => h ((isZeroE_iff (env s c T x y) (v# 2)).1 h'))

private theorem main_eval (e : Fn1D) (Kw : ℕ) (C S : Binary64) (x y : Binary32) :
    (mainE e Kw).eval (.cons S (.cons C (env2 x y))) =
      (rndF (e.run (cut Kw (extF x)) * C),
        (if (isZeroE (v# 4)).eval (.cons (t := .f64) (e.run (cut Kw (extF x)))
          (.cons (t := .f64) (extF x) (.cons (t := .f64) S (.cons (t := .f64) C (env2 x y))))) = true
          then y else rndF (e.run (cut Kw (extF x)) * S)), ()) := by rfl

private theorem main_run {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    ((cexpBFn nm cn e s c T Kw).run x y).1 =
        rndF (e.run (cut Kw (extF x)) * (cis s c T y).1) ∧
      (F32.val y = 0 → ((cexpBFn nm cn e s c T Kw).run x y).2 = y) ∧
      (F32.val y ≠ 0 → ((cexpBFn nm cn e s c T Kw).run x y).2 =
        rndF (e.run (cut Kw (extF x)) * (cis s c T y).2)) := by
  have h1 : (finYE e Kw).eval (env s c T x y) = (mainE e Kw).eval (env s c T x y) :=
    ite_te ((isFinE_iff (env s c T x y) (v# 3)).2 hx)
  rw [run_fin nm cn e s c T Kw hy, h1, main_eval]
  have hz := isZeroE_iff (.cons (t := .f64) (e.run (cut Kw (extF x))) (.cons (t := .f64) (extF x)
    (env s c T x y))) (v# 4)
  exact ⟨rfl, fun h => ite_eq_left (hz.2 ⟨hy, h⟩), fun h => ite_eq_right (fun h' => h (hz.1 h').2)⟩

private theorem run_ninf {y : Binary32} (hy : F32.Fin32 y) :
    (cexpBFn nm cn e s c T Kw).run F32.ninf32 y =
      ((zeroOf32E (v# 1)).eval (env s c T F32.ninf32 y),
        (orZero (zeroOf32E (v# 0))).eval (env s c T F32.ninf32 y)) := by
  have h1 : (finYE e Kw).eval (env s c T F32.ninf32 y) = _ :=
    (ite_fe (fun h => ninf_nf ((isFinE_iff (env s c T F32.ninf32 y) (v# 3)).1 h))).trans
      (ite_t ((isNInfE_iff (env s c T F32.ninf32 y) (v# 3)).2 rfl))
  rw [run_fin nm cn e s c T Kw hy, h1]; rfl

private theorem run_pinf {y : Binary32} (hy : F32.Fin32 y) :
    (cexpBFn nm cn e s c T Kw).run F32.inf32 y =
      ((infOf32E (v# 1)).eval (env s c T F32.inf32 y),
        (orZero (infOf32E (v# 0))).eval (env s c T F32.inf32 y)) := by
  have h1 : (finYE e Kw).eval (env s c T F32.inf32 y) = _ :=
    (ite_fe (fun h => inf_nf ((isFinE_iff (env s c T F32.inf32 y) (v# 3)).1 h))).trans
      ((ite_f (fun h => inf_ne ((isNInfE_iff (env s c T F32.inf32 y) (v# 3)).1 h))).trans
        (ite_t ((isPInfE_iff (env s c T F32.inf32 y) (v# 3)).2 rfl)))
  rw [run_fin nm cn e s c T Kw hy, h1]; rfl

private theorem nan_ne {x : Binary32} (hx : NaN32 x) :
    ¬ F32.Fin32 x ∧ x ≠ F32.ninf32 ∧ x ≠ F32.inf32 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := F32.not_nan_of_fin h
    unfold NaN32 at hx; rw [hx] at this; exact absurd this (by decide)
  · rintro rfl; revert hx; unfold NaN32; decide
  · rintro rfl; revert hx; unfold NaN32; decide

private theorem run_nan {x y : Binary32} (hx : NaN32 x) (hy : F32.Fin32 y) :
    (cexpBFn nm cn e s c T Kw).run x y = (x, (orZero (v# 3)).eval (env s c T x y)) := by
  obtain ⟨n0, n1, n2⟩ := nan_ne hx
  have h1 : (finYE e Kw).eval (env s c T x y) = _ :=
    (ite_fe (fun h => n0 ((isFinE_iff (env s c T x y) (v# 3)).1 h))).trans
      ((ite_f (fun h => n1 ((isNInfE_iff (env s c T x y) (v# 3)).1 h))).trans
        (ite_f (fun h => n2 ((isPInfE_iff (env s c T x y) (v# 3)).1 h))))
  rw [run_fin nm cn e s c T Kw hy, h1]; rfl

private theorem run_ninf' {y : Binary32} (hy : ¬ F32.Fin32 y) :
    (cexpBFn nm cn e s c T Kw).run F32.ninf32 y = (F32.zero32, F32.zero32) := by
  have h1 : badYE.eval (env2 F32.ninf32 y) = _ :=
    ite_t ((isNInfE_iff (env2 F32.ninf32 y) (v# 1)).2 rfl)
  rw [run_bad nm cn e s c T Kw hy, h1]; rfl

private theorem bad_eval {r : Note} (x y : Binary32) :
    (Exp.note r (Exp.let_ "d" (.sub (v# 0) (v# 0)) (pairE (.ite (isFinE (v# 2)) (v# 0) (v# 2)) (v# 0)))).eval
      (env2 x y) = (if (isFinE (v# 2)).eval (.cons (t := .f32) (y - y) (env2 x y)) = true
        then y - y else x, y - y, ()) := by rfl

private theorem run_ynan {x y : Binary32} (hx : x ≠ F32.ninf32) (hy : ¬ F32.Fin32 y) :
    (F32.Fin32 x → ((cexpBFn nm cn e s c T Kw).run x y).1 = y - y) ∧
      (¬ F32.Fin32 x → ((cexpBFn nm cn e s c T Kw).run x y).1 = x) ∧
      ((cexpBFn nm cn e s c T Kw).run x y).2 = y - y := by
  have h1 : badYE.eval (env2 x y) = _ :=
    ite_f (fun h => hx ((isNInfE_iff (env2 x y) (v# 1)).1 h))
  rw [run_bad nm cn e s c T Kw hy, h1, bad_eval]
  have hf := isFinE_iff (.cons (t := .f32) (y - y) (env2 x y)) (v# 2)
  exact ⟨fun h => ite_eq_left (hf.2 h), fun h => ite_eq_right (fun h' => h (hf.1 h')), rfl⟩

end

/-! ## Finite arguments -/

/-- What the program asks of `B^x` (`e`) and of the cut `K`, `L = log B`: `B^x` correctly rounded up
to `K`, `B^K` beyond `2^400`, and no overflow. -/
structure ExpOK (e : Fn1D) (L : ℝ) (Kw : ℕ) (K : ℝ) : Prop where
  fin : Fin64 (ExecFloat.Binary.ofNatBits Kw)
  value : val (ExecFloat.Binary.ofNatBits Kw) = K
  pos : 0 < L
  low : 400 * 0.6931471808 ≤ K * L
  high : K * L ≤ 700
  one : 1 ≤ K
  rn : ∀ x : Binary64, Fin64 x → val x ≤ K → Fin64 (e.run x) ∧
    val (e.run x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.exp (val x * L))

variable {e s c : Fn1D} {T : RedTab} {L K : ℝ} {Kw : ℕ}

private theorem cut_spec (hE : ExpOK e L Kw K) {a : Binary64} (ha : Fin64 a) :
    Fin64 (cut Kw a) ∧ ((cut Kw a = a ∧ val a ≤ K) ∨ (val (cut Kw a) = K ∧ K < val a)) := by
  unfold cut
  split_ifs with h
  · rw [decide_eq_true_iff, F64.lt_iff hE.fin ha, hE.value] at h
    exact ⟨hE.fin, .inr ⟨hE.value, h⟩⟩
  · rw [decide_eq_true_iff, F64.lt_iff hE.fin ha, hE.value] at h
    exact ⟨ha, .inl ⟨rfl, not_lt.1 h⟩⟩

/-- A part beyond binary32, from `w` near a value `v` beyond it and the exact `r` beyond `v`. -/
private theorem close32_big {w : Binary64} {v r : ℝ} (hw : Fin64 w)
    (h2 : |val w - v| ≤ 1 / 4 * |v|) (hv : (2 : ℝ) ^ 130 ≤ |v|) (hr : |v| ≤ |r|)
    (hs : r < 0 ↔ v < 0) : Close32 (rndF w) r 0 := by
  have hu := ulp32_nonneg r
  have h130 : (2 : ℝ) ^ 130 = 1361129467683753853853498429727072845824 := by norm_num
  rw [h130] at hv
  refine .inr ⟨?_, ?_⟩
  · unfold infOf32
    by_cases h0 : v < 0
    · rw [ite_eq_left (hs.2 h0)]
      rw [abs_of_neg h0] at h2 hv
      exact rnd_ninf hw (by linarith only [(abs_le.1 h2).2, hv])
    · rw [ite_eq_right (fun h => h0 (hs.1 h))]
      rw [abs_of_nonneg (not_lt.1 h0)] at h2 hv
      exact F64.rnd_inf hw (by linarith only [(abs_le.1 h2).1, hv])
  · rw [zpow_zero, one_mul]
    unfold max32
    linarith only [hv, hr, hu]

private theorem mul_neg_iff_of_pos {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h => by by_contra h'; exact absurd h (not_lt.2 (mul_nonneg ha.le (not_lt.1 h'))),
    fun h => mul_neg_of_pos_of_neg ha h⟩

/-- The product of `a ≈ X`, a rounded exponential, subnormal or 0 included, and `g ≈ G`. -/
private theorem prod_err {a g : Binary64} {X G : ℝ} (fa : Fin64 a) (hX : 0 ≤ X)
    (hX1 : X ≤ 2 ^ 1020) (hG : |G| ≤ 1) (ha : |val a - X| ≤ 2 ^ (-53 : ℤ) * X + 2 ^ (-1074 : ℤ))
    (hg : Rel g G κ) :
    Fin64 (a * g) ∧ |val (a * g) - X * G| ≤ 1 / 100000000 * |X * G| + 2 ^ (-200 : ℤ) := by
  obtain ⟨fg, hg⟩ := hg
  have h53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 9007199254740992 := by norm_num
  have hκ : κ = 1 / 134217728 := by unfold κ; norm_num
  have hd0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  have hd1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-200 : ℤ) / 8 := by
    rw [show (2 : ℝ) ^ (-200 : ℤ) / 8 = 2 ^ (-203 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h200 : (2 : ℝ) ^ (-200 : ℤ) ≤ 1 := by norm_num
  have hd2 : (0 : ℝ) < 2 ^ (-200 : ℤ) := by positivity
  rw [h53] at ha
  rw [hκ] at hg
  generalize (2 : ℝ) ^ (-200 : ℤ) = d2 at *
  have hG0 := abs_nonneg G
  have hg1 : |val g| ≤ 1.00000001 * |G| := by
    have := abs_sub_abs_le_abs_sub (val g) G
    linarith only [this, hg, hG0]
  have e1 : val a * val g - X * G = (val a - X) * val g + X * (val g - G) := by ring
  have h1 : |(val a - X) * val g| ≤
      (1 / 9007199254740992 * X + 2 ^ (-1074 : ℤ)) * (1.00000001 * |G|) := by
    rw [abs_mul]; exact mul_le_mul ha hg1 (abs_nonneg _) (by positivity)
  have h2 : |X * (val g - G)| ≤ X * (1 / 134217728 * |G|) := by
    rw [abs_mul, abs_of_nonneg hX]; exact mul_le_mul_of_nonneg_left hg hX
  have h3 : (2 : ℝ) ^ (-1074 : ℤ) * |G| ≤ d2 / 8 :=
    (mul_le_of_le_one_right hd0.le hG).trans hd1
  have hXG : |X * G| = X * |G| := by rw [abs_mul, abs_of_nonneg hX]
  have hXG1 : X * |G| ≤ 2 ^ 1020 := (mul_le_of_le_one_right hX hG).trans hX1
  have hXG0 : 0 ≤ X * |G| := mul_nonneg hX hG0
  have h := abs_add_le ((val a - X) * val g) (X * (val g - G))
  rw [← e1] at h
  have hz : |val a * val g - X * G| ≤ 1 / 130000000 * (X * |G|) + d2 / 4 := by
    linarith only [h, h1, h2, h3, hXG0, hd2]
  have t1 := abs_sub_abs_le_abs_sub (val a * val g) (X * G)
  rw [hXG] at t1 ⊢
  have hm : |val a * val g| ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1020 : ℕ) : ℤ) + 3 by norm_num, zpow_add₀ (by norm_num), zpow_natCast]
    have h1022 : (8 : ℝ) ≤ 2 ^ 1020 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
    generalize (2 : ℝ) ^ 1020 = M at hXG1 h1022 ⊢
    rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
    linarith only [hz, t1, hXG1, h1022, h200, hd2]
  have fm := F64.mul_fin fa fg hm
  refine ⟨fm, ?_⟩
  have h5 := rn_abs_err ⟨fm, F64.mul_val fm⟩
  rw [h53] at h5
  have h6 := abs_sub_le (val (a * g)) (val a * val g) (X * G)
  linarith only [h5, h6, hz, t1, hXG0, hd1, hd2]

/-- One part: `G` is a sine or cosine, not 0. -/
private theorem part (hE : ExpOK e L Kw K) {x : Binary32} {g : Binary64} {G : ℝ}
    (hx : F32.Fin32 x) (hg : Rel g G κ) (h1 : |G| ≤ 1) (h0 : 1 / 2 ^ 159 ≤ |G|) :
    Close32 (rndF (e.run (cut Kw (extF x)) * g)) (Real.exp (F32.val x * L) * G) 0 := by
  obtain ⟨fx, vx⟩ := F64.ext_spec hx
  obtain ⟨f1, f2⟩ := cut_spec hE fx
  have hle : val (cut Kw (extF x)) ≤ K := by
    rcases f2 with ⟨h, h'⟩ | ⟨h, -⟩
    · rw [h]; exact h'
    · exact h.le
  have e2 := rn_abs_err (hE.rn _ f1 hle)
  rw [abs_of_pos (Real.exp_pos _)] at e2
  have hL := mul_le_mul_of_nonneg_right hle hE.pos.le
  obtain ⟨p1, p2⟩ := prod_err (hE.rn _ f1 hle).1 (Real.exp_pos _).le
    (Mathri.Complex.exp_le_two_pow 1020 ((hL.trans hE.high).trans (by norm_num))) h1 e2 hg
  have hP := abs_nonneg (Real.exp (val (cut Kw (extF x)) * L) * G)
  rcases f2 with ⟨h, -⟩ | ⟨h, hbig⟩
  · rw [h, vx] at p2 hP
    rw [h] at p1 ⊢
    refine close32_rnd p1 ?_
    rw [show (2 : ℝ) ^ (-26 : ℤ) = 1 / 67108864 by norm_num]
    linarith only [p2, hP]
  · rw [h] at p2 hP
    rw [vx] at hbig
    have hexp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hbig.le hE.pos.le)
    have hv : (2 : ℝ) ^ 130 ≤ |Real.exp (K * L) * G| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc (2 : ℝ) ^ 130 ≤ 2 ^ 400 * (1 / 2 ^ 159) := by
            rw [show 400 = 241 + 159 by norm_num, pow_add, mul_assoc,
              mul_one_div_cancel (by positivity), mul_one]
            exact pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := mul_le_mul (Mathri.Complex.two_pow_le_exp 400 (by exact_mod_cast hE.low)) h0
          (by positivity) (Real.exp_pos _).le
    have hd1 : (2 : ℝ) ^ (-200 : ℤ) ≤ 1 / 8 := by norm_num
    have h130 : (1 : ℝ) ≤ 2 ^ 130 := by norm_num
    refine close32_big p1 (by linarith only [p2, hd1, hv, h130]) hv ?_ ?_
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
    · rw [mul_neg_iff_of_pos (Real.exp_pos _), mul_neg_iff_of_pos (Real.exp_pos _)]

/-- The parts of `B^z`. -/
theorem cpow_parts {B : ℝ} (hB : 0 < B) (x y : ℝ) :
    ((B : ℂ) ^ (⟨x, y⟩ : ℂ)).re = Real.exp (x * Real.log B) * Real.cos (y * Real.log B) ∧
      ((B : ℂ) ^ (⟨x, y⟩ : ℂ)).im = Real.exp (x * Real.log B) * Real.sin (y * Real.log B) := by
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [Complex.cpow_def_of_ne_zero hB', ← Complex.ofReal_log hB.le, Complex.exp_re, Complex.exp_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_comm x, mul_comm y]
  exact ⟨rfl, rfl⟩

/-- A value of relative error `κ` has the sign of the exact one. -/
private theorem neg_iff {w : Binary64} {v : ℝ} (h : Rel w v κ) : val w < 0 ↔ v < 0 := by
  have h2 := h.2
  have hκ : κ = 1 / 134217728 := by unfold κ; norm_num
  rw [hκ] at h2
  rcases lt_trichotomy v 0 with h0 | h0 | h0
  · rw [abs_of_neg h0] at h2
    exact iff_of_true (by linarith only [(abs_le.1 h2).2, h0]) h0
  · rw [h0, abs_zero, mul_zero, sub_zero] at h2
    rw [h0, abs_nonpos_iff.1 h2]
  · rw [abs_of_pos h0] at h2
    exact iff_of_false (by linarith only [(abs_le.1 h2).1, h0]) (not_lt.2 h0.le)

section

variable (nm cn : String) (hE : ExpOK e L Kw K) (hs : Mathri.Pi.SinPiSpec64 s.run none)
  (hc : Mathri.Pi.CosPiSpec64 c.run none) (hT : T.OK (2 * L / Real.pi))

include hE hs hc hT

private theorem ends : CexpBEnds32 L (cexpBFn nm cn e s c T Kw).run := by
  refine ⟨fun x y hx h0 hy h1 => ?_, fun x y hy h => ?_, fun y hy => ?_, fun y hy h => ?_,
    fun y hy => ⟨fun x hx => ?_, ?_, ?_, run_ninf' nm cn e s c T Kw hy⟩, fun x y hx => ?_⟩
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    rw [h0] at vx
    have c2 := cis_one hs hc hT hy h1
    rw [(main_run nm cn e s c T Kw hx hy).1]
    have hcut : cut Kw (extF x) = extF x := by
      rcases (cut_spec hE fx).2 with h | h
      · exact h.1
      · have := hE.one
        rw [vx] at h; exact absurd h.2 (by linarith only [this])
    obtain ⟨e1, e2⟩ := hE.rn _ fx (by rw [vx]; exact zero_le_one.trans hE.one)
    rw [vx, zero_mul, Real.exp_zero, F64.roundAt_of_onGrid F64.onGrid_one] at e2
    have fm := F64.mul_fin e1 c2.1 (by
      rw [e2, c2.2, mul_one, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
    have vm := F64.mul_val fm
    rw [e2, c2.2, one_mul, F64.roundAt_of_onGrid F64.onGrid_one] at vm
    rw [hcut]
    obtain ⟨r1, r2⟩ := rnd_fin fm (by rw [vm]; norm_num)
    refine ⟨r1, ?_⟩
    rw [r2, vm]
    simp
  · by_cases hx : F32.Fin32 x
    · exact (main_run nm cn e s c T Kw hx hy).2.1 h
    · rcases Mathri.Complex.inf_or_nan32 hx with (rfl | rfl) | hx
      · rw [run_pinf nm cn e s c T Kw hy]; exact orZero_zero s c T hy h
      · rw [run_ninf nm cn e s c T Kw hy]; exact orZero_zero s c T hy h
      · rw [run_nan nm cn e s c T Kw hx hy]; exact orZero_zero s c T hy h
  · have r := (cis_spec hs hc hT hy).1.1
    rw [run_pinf nm cn e s c T Kw hy, run_ninf nm cn e s c T Kw hy]
    exact ⟨infOf32E_eval (env s c T _ y) (v# 1) r.1 (neg_iff r),
      zeroOf32E_eval (env s c T _ y) (v# 1) r.1 (neg_iff r)⟩
  · have r := ((cis_spec hs hc hT hy).2 h).1
    rw [run_pinf nm cn e s c T Kw hy, run_ninf nm cn e s c T Kw hy]
    exact ⟨(orZero_ne s c T (fun h' => h h'.2)).trans
        (infOf32E_eval (env s c T _ y) (v# 0) r.1 (neg_iff r)),
      (orZero_ne s c T (fun h' => h h'.2)).trans
        (zeroOf32E_eval (env s c T _ y) (v# 0) r.1 (neg_iff r))⟩
  · obtain ⟨h1, -, h2⟩ := run_ynan nm cn e s c T Kw (x := x) (by rintro rfl; revert hx; decide) hy
    rw [h1 hx, h2]
    exact ⟨Mathri.Complex.nan_self_sub32 hy, Mathri.Complex.nan_self_sub32 hy⟩
  · exact (run_ynan nm cn e s c T Kw (x := F32.inf32) (by decide) hy).2.1 (by decide)
  · rw [(run_ynan nm cn e s c T Kw (x := F32.inf32) (by decide) hy).2.2]
    exact Mathri.Complex.nan_self_sub32 hy
  · by_cases hy : F32.Fin32 y
    · rw [run_nan nm cn e s c T Kw hx hy]
      exact ⟨hx, fun h => by rw [orZero_ne s c T h]; exact hx⟩
    · obtain ⟨-, h1, h2⟩ := run_ynan nm cn e s c T Kw (nan_ne hx).2.1 hy
      rw [h1 (nan_ne hx).1, h2]
      exact ⟨hx, fun _ => Mathri.Complex.nan_self_sub32 hy⟩

end

/-- **The promise**, from those of the real functions and of the table. -/
theorem cexpB_sound (nm cn : String) {B : ℝ} (hB : 0 < B) (hE : ExpOK e (Real.log B) Kw K)
    (hs : Mathri.Pi.SinPiSpec64 s.run none) (hc : Mathri.Pi.CosPiSpec64 c.run none)
    (hT : T.OK (2 * Real.log B / Real.pi)) :
    CexpBSpec32 B (cexpBFn nm cn e s c T Kw).run 0 := by
  refine ⟨fun x y hx hy => ?_, ends nm cn hE hs hc hT⟩
  obtain ⟨h1, h2, h3⟩ := main_run nm cn e s c T Kw hx hy
  obtain ⟨p1, p2⟩ := cpow_parts hB (F32.val x) (F32.val y)
  obtain ⟨⟨rc, lc⟩, rs⟩ := cis_spec hs hc hT hy
  unfold CClose32 c32
  rw [p1, p2]
  constructor
  · rw [h1]; exact part hE hx rc (Real.abs_cos_le_one _) lc
  · by_cases h : F32.val y = 0
    · rw [h2 h, h, zero_mul, Real.sin_zero, mul_zero]
      refine .inl ⟨hy, ?_⟩
      rw [h, sub_zero, abs_zero, zpow_zero, one_mul]
      exact ulp32_nonneg _
    · rw [h3 h]
      exact part hE hx (rs h).1 (Real.abs_sin_le_one _) (rs h).2

end Mathri.Complex.Exp2
