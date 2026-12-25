/-
The program `cexp2` and `cexp10` share: `B^x`, correctly rounded in binary64, times `cos(y·log B)`
and `sin(y·log B)` (`Mathri.Complex.Exp2.F64.Cis`). Nothing cancels: the errors stay relative, except
that they are counted in units of the least subnormal where `B^x` is subnormal
(`Mathri.Complex.Exp2.F64.Part`).

* `x ≤ x₀` (1000 for `B = 2`, 300 for `B = 10`): the products themselves.
* `x > x₀`: `B^x` may overflow where a part does not. A part is `(G·B^D)·B^(x - D)` for its sine or
  cosine `G`, at least `2^-159` in magnitude, and `x - D` is exact.
* `|y| < 2^-90`: `sin(y·L)` is `y·L`, `L = log B`, far below an ulp, and the imaginary part is
  `(B^x·L)·y`, or `((y·(B^H·L))·B^H)·B^(x - 2H)` above `x₀`, `y` being as small as `2^-1074`.

`x` is cut above, where both the cut and the exact part are beyond binary64. Here are the program and
its runs (`Run64`); `Mathri.Complex.Exp2.F64.Sound` proves the promise.
-/
module

public import Mathri.Complex.Exp2.Spec
public import Mathri.Complex.Exp2.F64.Cis
public import Mathri.Complex.Exp2.F64.Part
import Mathri.Complex.Sinh.Special
import Mathri.F64.Word
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Complex.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)

/-! ## The program -/

/-- The words of the constants: `x₀`; `D`, `B^D` and the cut of `x` for it; `2H`, `B^H`, `B^H·L` and
the cut for it; `L`. -/
structure Par where
  x0 : ℕ
  dD : ℕ
  bD : ℕ
  mD : ℕ
  dH : ℕ
  bH : ℕ
  lH : ℕ
  mH : ℕ
  cL : ℕ

/-- `|a| < 2^-90`. -/
def tinyE {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .bool :=
  .ult (mag64 a) (.word 0x3a50000000000000#64)

/-- `y = v# 2` where it is a zero, else `a`. -/
def orZ (a : Exp [.f64, .f64, .f64, .f64] .f64) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .ite (isZero64E (v# 2)) (v# 2) a

/-- `B^(min(x, m) - d)`, `x = v# 3`. -/
def shiftE (e : Fn1D) (m d : ℕ) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  call1 e (.sub64 (.ite (.lt64 (.f64 m) (v# 3)) (.f64 m) (v# 3)) (.f64 d))

/-- Both parts for finite `x = v# 3`, at most `x₀`, and `y = v# 2`; `v# 1` and `v# 0` are the cosine
and the sine. -/
def smallE64 (e : Fn1D) (P : Par) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "e = B^x. Where |y| < 2^-90, sin(y log B) is y log B.") <|
  .unpack (names := ["e"]) (.tcons (call1 e (v# 3)) .tnil)
    (pairE (.mul64 (v# 0) (v# 2)) (.ite (isZero64E (v# 3)) (v# 3)
      (.ite (tinyE (v# 3)) (.mul64 (.mul64 (v# 0) (.f64 P.cL)) (v# 3)) (.mul64 (v# 0) (v# 1)))))

/-- Both parts above `x₀`. -/
def bigE64' (e : Fn1D) (P : Par) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "B^x may overflow where a part does not: a part is (G * B^D) * e with e = B^(x - D).") <|
  .note (.rem "G is cos or sin. x is cut above, and x - D is exact.") <|
  .unpack (names := ["e"]) (.tcons (shiftE e P.mD P.dD) .tnil)
    (.note (.rem "Where |y| < 2^-90 the sine is y log B: ((y*B^H*log B) * B^H) * B^(x - 2H).") <|
    pairE (.mul64 (.mul64 (v# 2) (.f64 P.bD)) (v# 0)) (.ite (isZero64E (v# 3)) (v# 3)
      (.ite (tinyE (v# 3))
        (.mul64 (.mul64 (.mul64 (v# 3) (.f64 P.lH)) (.f64 P.bH))
          (call1 e (.sub64 (.ite (.lt64 (.f64 P.mH) (v# 4)) (.f64 P.mH) (v# 4)) (.f64 P.dH))))
        (.mul64 (.mul64 (v# 1) (.f64 P.bD)) (v# 0)))))

/-- A value with the sign of the sine: `y` itself where it is tiny. -/
def sgnE : Exp [.f64, .f64, .f64, .f64] .f64 := .ite (tinyE (v# 2)) (v# 2) (v# 0)

/-- Both parts for a finite `y`. -/
def finYE64 (e : Fn1D) (P : Par) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .ite (.expect (isFin64E (v# 3)) true)
    (.ite (.expect (.lt64 (.f64 P.x0) (v# 3)) false) (bigE64' e P) (smallE64 e P))
    (.note (.rem "x infinite or NaN; signs from cos and the sine, and y = +-0 stays as it is.") <|
    .ite (isNInf64E (v# 3))
      (.note (.rem "x = -inf: zeros.") <| pairE (zeroOf64E (v# 1)) (orZ (zeroOf64E sgnE)))
      (.ite (isPInf64E (v# 3))
        (.note (.rem "x = +inf: infinities.") <| pairE (infOf64E (v# 1)) (orZ (infOf64E sgnE)))
        (.note (.rem "x NaN.") <| pairE (v# 3) (orZ (v# 3)))))

/-- Both parts where `y` is infinite or NaN; the invalid flag comes from `y - y`. -/
def badYE64 : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (isNInf64E (v# 1)) (.note (.rem "x = -inf: +0 and +0.") <| pairE (.f64 0) (.f64 0))
    (.note (.rem "y - y is NaN and raises invalid for an infinite y.") <|
    .let_ "d" (.sub64 (v# 0) (v# 0)) (pairE (.ite (isFin64E (v# 2)) (v# 0) (v# 2)) (v# 0)))

/-- The program, on the correctly rounded `B^x` (`e`), `sinpi` (`s`) and `cospi` (`c`), and the
constants `T`, `P` of the base; `cis` names the function of the angle. -/
def cexpBFn64 (name cisName : String) (e s c : Fn1D) (T : RedTab64) (P : Par) : Fn2DI where
  name := name
  body := .ite (.expect (isFin64E (v# 0)) true)
    (.note (.rem "y finite: (c, s) = (cos, sin)(y*log B), then the cases of x.") <|
      .unpack (names := ["c", "s"])
      (.call (ps := [.f64]) cisName .dontCare (cisBody64 s c T) (.tcons (v# 0) .tnil) (params := ["y"]))
      (finYE64 e P))
    (.note (.rem "y infinite or NaN.") <| badYE64)

/-! ## What it computes -/

private theorem ninf_nf : ¬ Fin64 F64.ninf64 := by decide
private theorem inf_nf : ¬ Fin64 F64.inf64 := by decide
private theorem inf_ne : F64.inf64 ≠ F64.ninf64 := by decide

namespace Run64

/-- `x` cut to `m`. -/
def cut64 (m : ℕ) (a : Binary64) : Binary64 :=
  if decide (F64.d64 m < a) = true then F64.d64 m else a

theorem ite_t {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : b.eval ρ = true) : (Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

theorem ite_f {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : ¬ b.eval ρ = true) : (Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

theorem ite_te {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : b.eval ρ = true) : (Exp.ite (.expect b true) p q).eval ρ = p.eval ρ := ite_eq_left h

theorem ite_fe {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : ¬ b.eval ρ = true) : (Exp.ite (.expect b true) p q).eval ρ = q.eval ρ := ite_eq_right h

/-- The environment of the arguments. -/
abbrev env2 (x y : Binary64) : Env [.f64, .f64] := .cons y (.cons x .nil)

theorem unpack_call {ps ns : List String} (cn : String) (X : Exp [.f64] (.tup [.f64, .f64]))
    (k : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64])) (x y : Binary64) :
    (Exp.unpack (.call (ps := [.f64]) cn .dontCare X (.tcons (v# 0) .tnil) ps) k ns).eval (env2 x y) =
      k.eval (.cons (X.eval (.cons y .nil)).2.1 (.cons (X.eval (.cons y .nil)).1 (env2 x y))) := rfl

theorem tiny_iff {Γ : List Ty} {ρ : Env Γ} {i : Exp Γ .f64} (hy : Fin64 (i.eval ρ)) :
    ((tinyE i).eval ρ = true → |val (i.eval ρ)| < 1 / 2 ^ 90) ∧
      (¬ (tinyE i).eval ρ = true → 1 / 2 ^ 90 ≤ |val (i.eval ρ)|) := by
  have hw := F64.word64_abs_toNat (i.eval ρ)
  have hb : (tinyE i).eval ρ = true ↔
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (i.eval ρ))) &&& 0x7fffffffffffffff#64).toNat <
        0x3a50000000000000 := decide_eq_true_iff
  rw [hb, hw]
  constructor <;> intro h
  · have := F64.abs_lt_of_word hy (T := 933) (by norm_num) (by omega)
    norm_num at this ⊢; exact this
  · have := (F64.le_abs_of_word hy (T := 933) (by norm_num) (by omega)).1
    norm_num at this ⊢; exact this

theorem nan_ne {x : Binary64} (hx : NaN64 x) :
    ¬ Fin64 x ∧ x ≠ F64.ninf64 ∧ x ≠ F64.inf64 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := F64.not_nan_of_fin h
    unfold NaN64 at hx; rw [hx] at this; exact absurd this (by decide)
  · rintro rfl; revert hx; unfold NaN64; decide
  · rintro rfl; revert hx; unfold NaN64; decide

/-- `B^(min(x, m) - d)` as computed. -/
def shift (e : Fn1D) (m d : ℕ) (x : Binary64) : Binary64 := e.run (cut64 m x - F64.d64 d)

section

variable (nm cn : String) (e s c : Fn1D) (T : RedTab64) (P : Par)

/-- The environment of the arms with a finite `y`. -/
abbrev env (x y : Binary64) : Env [.f64, .f64, .f64, .f64] :=
  .cons (cis64 s c T y).2 (.cons (cis64 s c T y).1 (env2 x y))

theorem run_fin {x y : Binary64} (hy : Fin64 y) :
    (cexpBFn64 nm cn e s c T P).run x y = (((finYE64 e P).eval (env s c T x y)).1,
      ((finYE64 e P).eval (env s c T x y)).2.1) := by
  have h1 : (cexpBFn64 nm cn e s c T P).body.eval (env2 x y) = _ :=
    ite_te ((isFin64E_iff (env2 x y) (v# 0)).2 hy)
  have h2 := unpack_call (ps := ["y"]) (ns := ["c", "s"]) cn (cisBody64 s c T) (finYE64 e P) x y
  have h3 : env s c T x y = .cons ((cisBody64 s c T).eval (.cons y .nil)).2.1
      (.cons ((cisBody64 s c T).eval (.cons y .nil)).1 (env2 x y)) := by
    unfold env; rw [cis64]
  rw [← h3] at h2
  have h := h1.trans h2
  exact congrArg (fun r : Binary64 × Binary64 × Unit => (r.1, r.2.1)) h

theorem run_bad {x y : Binary64} (hy : ¬ Fin64 y) :
    (cexpBFn64 nm cn e s c T P).run x y = ((badYE64.eval (env2 x y)).1,
      (badYE64.eval (env2 x y)).2.1) := by
  have h : (cexpBFn64 nm cn e s c T P).body.eval (env2 x y) = _ :=
    ite_fe (fun h' => hy ((isFin64E_iff (env2 x y) (v# 0)).1 h'))
  unfold Fn2DI.run
  rw [h]
  rfl

theorem orZ_zero {x y : Binary64} {a} (hy : Fin64 y) (h : val y = 0) :
    (orZ a).eval (env s c T x y) = y :=
  ite_t ((isZero64E_iff (env s c T x y) (v# 2)).2 ⟨hy, h⟩)

theorem orZ_ne {x y : Binary64} {a} (h : ¬ (Fin64 y ∧ val y = 0)) :
    (orZ a).eval (env s c T x y) = a.eval (env s c T x y) :=
  ite_f (fun h' => h ((isZero64E_iff (env s c T x y) (v# 2)).1 h'))

abbrev env5 (m S C x y : Binary64) : Env [.f64, .f64, .f64, .f64, .f64] :=
  .cons m (.cons S (.cons C (env2 x y)))

theorem small_eval (S C x y : Binary64) :
    (smallE64 e P).eval (.cons S (.cons C (env2 x y))) =
      (e.run x * C, (if (isZero64E (v# 3)).eval (env5 (e.run x) S C x y) = true then y else
        if (tinyE (v# 3)).eval (env5 (e.run x) S C x y) = true then e.run x * F64.d64 P.cL * y
        else e.run x * S), ()) := by rfl

theorem big_eval (S C x y : Binary64) :
    (bigE64' e P).eval (.cons S (.cons C (env2 x y))) =
      (C * F64.d64 P.bD * shift e P.mD P.dD x,
        (if (isZero64E (v# 3)).eval (env5 (shift e P.mD P.dD x) S C x y) = true then y else
          if (tinyE (v# 3)).eval (env5 (shift e P.mD P.dD x) S C x y) = true then
            y * F64.d64 P.lH * F64.d64 P.bH * shift e P.mH P.dH x
          else S * F64.d64 P.bD * shift e P.mD P.dD x), ()) := by rfl

/-- What a run with a finite `y` gives, `r` the real part and `it`, `is` the imaginary part for a
tiny and another `y`. -/
def Runs (y r it is : Binary64) (o : Binary64 × Binary64) : Prop :=
  o.1 = r ∧ (val y = 0 → o.2 = y) ∧ (val y ≠ 0 →
    (|val y| < 1 / 2 ^ 90 ∧ o.2 = it) ∨ (1 / 2 ^ 90 ≤ |val y| ∧ o.2 = is))

theorem runs_of {y r it is : Binary64} {ρ : Env [.f64, .f64, .f64, .f64, .f64]} (hy : Fin64 y)
    (hρ : (Exp.eval (v# 3) ρ : Binary64) = y) :
    Runs y r it is (r, if (isZero64E (v# 3)).eval ρ = true then y else
      if (tinyE (v# 3)).eval ρ = true then it else is) := by
  have hz := isZero64E_iff ρ (v# 3)
  have ht := tiny_iff (ρ := ρ) (i := v# 3) (by rw [hρ]; exact hy)
  rw [hρ] at hz ht
  refine ⟨rfl, fun h => ite_eq_left (hz.2 ⟨hy, h⟩), fun h => ?_⟩
  have hz' := fun h' => h (hz.1 h').2
  by_cases h1 : (tinyE (v# 3)).eval ρ = true
  · exact .inl ⟨ht.1 h1, (ite_eq_right hz').trans (ite_eq_left h1)⟩
  · exact .inr ⟨ht.2 h1, (ite_eq_right hz').trans (ite_eq_right h1)⟩

theorem small_run {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (h : ¬ F64.d64 P.x0 < x) :
    Runs y (e.run x * (cis64 s c T y).1) (e.run x * F64.d64 P.cL * y) (e.run x * (cis64 s c T y).2)
      ((cexpBFn64 nm cn e s c T P).run x y) := by
  have h1 : (finYE64 e P).eval (env s c T x y) = (smallE64 e P).eval (env s c T x y) :=
    (ite_te ((isFin64E_iff (env s c T x y) (v# 3)).2 hx)).trans
      (ite_eq_right (fun h' => h (of_decide_eq_true h')))
  rw [run_fin nm cn e s c T P hy, h1, small_eval]
  exact runs_of hy rfl

theorem big_run {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (h : F64.d64 P.x0 < x) :
    Runs y ((cis64 s c T y).1 * F64.d64 P.bD * shift e P.mD P.dD x)
      (y * F64.d64 P.lH * F64.d64 P.bH * shift e P.mH P.dH x)
      ((cis64 s c T y).2 * F64.d64 P.bD * shift e P.mD P.dD x)
      ((cexpBFn64 nm cn e s c T P).run x y) := by
  have h1 : (finYE64 e P).eval (env s c T x y) = (bigE64' e P).eval (env s c T x y) :=
    (ite_te ((isFin64E_iff (env s c T x y) (v# 3)).2 hx)).trans
      (ite_eq_left (decide_eq_true h))
  rw [run_fin nm cn e s c T P hy, h1, big_eval]
  exact runs_of hy rfl

theorem run_ninf {y : Binary64} (hy : Fin64 y) :
    (cexpBFn64 nm cn e s c T P).run F64.ninf64 y =
      ((zeroOf64E (v# 1)).eval (env s c T F64.ninf64 y),
        (orZ (zeroOf64E sgnE)).eval (env s c T F64.ninf64 y)) := by
  have h1 : (finYE64 e P).eval (env s c T F64.ninf64 y) = _ :=
    (ite_fe (fun h => ninf_nf ((isFin64E_iff (env s c T F64.ninf64 y) (v# 3)).1 h))).trans
      (ite_t ((isNInf64E_iff (env s c T F64.ninf64 y) (v# 3)).2 rfl))
  rw [run_fin nm cn e s c T P hy, h1]; rfl

theorem run_pinf {y : Binary64} (hy : Fin64 y) :
    (cexpBFn64 nm cn e s c T P).run F64.inf64 y =
      ((infOf64E (v# 1)).eval (env s c T F64.inf64 y),
        (orZ (infOf64E sgnE)).eval (env s c T F64.inf64 y)) := by
  have h1 : (finYE64 e P).eval (env s c T F64.inf64 y) = _ :=
    (ite_fe (fun h => inf_nf ((isFin64E_iff (env s c T F64.inf64 y) (v# 3)).1 h))).trans
      ((ite_f (fun h => inf_ne ((isNInf64E_iff (env s c T F64.inf64 y) (v# 3)).1 h))).trans
        (ite_t ((isPInf64E_iff (env s c T F64.inf64 y) (v# 3)).2 rfl)))
  rw [run_fin nm cn e s c T P hy, h1]; rfl

theorem run_nan {x y : Binary64} (hx : NaN64 x) (hy : Fin64 y) :
    (cexpBFn64 nm cn e s c T P).run x y = (x, (orZ (v# 3)).eval (env s c T x y)) := by
  obtain ⟨n0, n1, n2⟩ := nan_ne hx
  have h1 : (finYE64 e P).eval (env s c T x y) = _ :=
    (ite_fe (fun h => n0 ((isFin64E_iff (env s c T x y) (v# 3)).1 h))).trans
      ((ite_f (fun h => n1 ((isNInf64E_iff (env s c T x y) (v# 3)).1 h))).trans
        (ite_f (fun h => n2 ((isPInf64E_iff (env s c T x y) (v# 3)).1 h))))
  rw [run_fin nm cn e s c T P hy, h1]; rfl

theorem run_ninf' {y : Binary64} (hy : ¬ Fin64 y) :
    (cexpBFn64 nm cn e s c T P).run F64.ninf64 y = (F64.zero64, F64.zero64) := by
  have h1 : badYE64.eval (env2 F64.ninf64 y) = _ :=
    ite_t ((isNInf64E_iff (env2 F64.ninf64 y) (v# 1)).2 rfl)
  rw [run_bad nm cn e s c T P hy, h1]; rfl

theorem bad_eval {r : Note} (x y : Binary64) :
    (Exp.note r (Exp.let_ "d" (.sub64 (v# 0) (v# 0))
      (pairE (.ite (isFin64E (v# 2)) (v# 0) (v# 2)) (v# 0)))).eval
      (env2 x y) = (if (isFin64E (v# 2)).eval (.cons (t := .f64) (y - y) (env2 x y)) = true
        then y - y else x, y - y, ()) := by rfl

theorem run_ynan {x y : Binary64} (hx : x ≠ F64.ninf64) (hy : ¬ Fin64 y) :
    (Fin64 x → ((cexpBFn64 nm cn e s c T P).run x y).1 = y - y) ∧
      (¬ Fin64 x → ((cexpBFn64 nm cn e s c T P).run x y).1 = x) ∧
      ((cexpBFn64 nm cn e s c T P).run x y).2 = y - y := by
  have h1 : badYE64.eval (env2 x y) = _ :=
    ite_f (fun h => hx ((isNInf64E_iff (env2 x y) (v# 1)).1 h))
  rw [run_bad nm cn e s c T P hy, h1, bad_eval]
  have hf := isFin64E_iff (.cons (t := .f64) (y - y) (env2 x y)) (v# 2)
  exact ⟨fun h => ite_eq_left (hf.2 h), fun h => ite_eq_right (fun h' => h (hf.1 h')), rfl⟩

end

end Run64

end Mathri.Complex.Exp2
