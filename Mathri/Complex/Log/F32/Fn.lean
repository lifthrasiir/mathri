/-
The binary32 complex logarithms, one program for the six functions (`clogFn`): `log w` or
`log w / L` for `w = z` or `w = 1 + z`, from the correctly rounded binary64 `log` and `log1p` (or those
of base 2 or 10) and `atan2`, in binary64 throughout and each part rounded once (`clogFn_spec`, within
1 ulp).

The imaginary part is `atan2(y, u)`, times `1/L`, on every input: `atan2` has all the signs, and its
values at zeros, infinities and NaNs are the ones Annex G asks of `clog`. The real part is
`Mathri.Complex.Log.F32.Re`'s on finite inputs, `+∞` beside an infinity, and otherwise the imaginary
part's NaN. At the pole the real `log` raises divide-by-zero.
-/
module

public import Mathri.Complex.Log.F32.Arg
public import Mathri.Complex.Log.F32.Re
public import Mathri.Complex.Word
import Mathri.Complex.Log.Real
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.NaN

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.F64 (Fin64 val d64 rndF extF)
open Mathri.Real (atan2R)

/-! ## The program -/

/-- `uF` as an expression. -/
def uE {Γ : List Ty} (one : Bool) (X : Exp Γ .f64) : Exp Γ .f64 :=
  if one then .add64 (.f64 wOne) X else X

theorem uE_eval {Γ : List Ty} (one : Bool) (X : Exp Γ .f64) (ρ : Env Γ) :
    (uE one X).eval ρ = uF one (X.eval ρ) := by cases one <;> rfl

/-- `tF` as an expression. -/
def tE {Γ : List Ty} (one : Bool) (X Y : Exp Γ .f64) : Exp Γ .f64 :=
  if one then sum3E (.add64 X X) (.mul64 Y Y) (.mul64 X X)
  else sum3E (.mul64 X X) (.mul64 Y Y) (.f64 wMOne)

theorem tE_eval {Γ : List Ty} (one : Bool) (X Y : Exp Γ .f64) (ρ : Env Γ) :
    (tE one X Y).eval ρ = tF one (X.eval ρ) (Y.eval ρ) := by cases one <;> rfl

/-- The real part on finite inputs, in the context `[im, U, Y, X, y, x]`; the functions of `1 + z`
return `x` at `±0 ± i0`. -/
def reE (one : Bool) (lg lp : Fn1D) : Exp [.f32, .f64, .f64, .f64, .f32, .f32] .f32 :=
  let e : Exp [.f32, .f64, .f64, .f64, .f32, .f32] .f32 :=
    .note (.rem "half the log of W = u^2 + y^2: log W below 1/2, else log1p(W - 1), by clog_sum3") <|
    .let_ "W" (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 2) (v# 2))) <|
    .rnd (.mul64 (.f64 wHalf) (.ite (.lt64 (v# 0) (.f64 wHalf)) (call1 lg (v# 0))
      (call1 lp (tE one (v# 4) (v# 3)))))
  if one then .ite (isZeroE (v# 5)) (.ite (isZeroE (v# 4))
    (.note (.rem "log1p of +-0 +- i0: the real part is x itself") <| v# 5) e) e else e

/-- The complex logarithm: `log`, `log1p` and `atan2` of the family, the word of `1/L`. -/
def clogFn (name : String) (one : Bool) (sc : Option Nat) (lg lp : Fn1D) (at2 : Fn2D) : Fn2I where
  name := name
  body :=
    .let_ "xd" (.ext (v# 1)) <|
    .let_ "yd" (.ext (v# 1)) <|
    .note (.rem "u is the real part of w = z or 1 + z") <|
    .let_ "u" (uE one (v# 1)) <|
    .note (.rem "the imaginary part is atan2(y, u), times 1/log(base), on every input") <|
    .let_ "im" (.rnd (scE sc (call2 at2 (v# 1) (v# 0)))) <|
    .note (.rem "the real part: +inf beside an infinity, the NaN of im for a NaN") <|
    pairE
      (.ite (isFinE (v# 5))
        (.ite (isFinE (v# 4)) (reE one lg lp) (.ite (isInfE (v# 4)) (.f32 0x7f800000) (v# 0)))
        (.ite (isInfE (v# 5)) (.f32 0x7f800000)
          (.ite (isInfE (v# 4)) (.f32 0x7f800000) (v# 0))))
      (v# 0)

/-! ## Its meaning -/

/-- The imaginary part. -/
def imP (one : Bool) (sc : Option Nat) (a : Binary64 → Binary64 → Binary64) (x y : Binary32) :
    Binary32 := imF sc (a (extF y) (uF one (extF x)))

theorem clogFn_im (name : String) (one : Bool) (sc : Option Nat) (lg lp : Fn1D) (at2 : Fn2D)
    (x y : Binary32) :
    ((clogFn name one sc lg lp at2).run x y).2 = imP one sc at2.run x y := by
  have e : ((clogFn name one sc lg lp at2).run x y).2 =
      rndF ((scE sc (call2 at2 (v# 1) (v# 0)) : Exp [.f64, .f64, .f64, .f32, .f32] .f64).eval
        (.cons ((uE one (v# 1) : Exp [.f64, .f64, .f32, .f32] .f64).eval
          (.cons (extF y) (.cons (extF x) (.cons y (.cons x .nil)))))
          (.cons (extF y) (.cons (extF x) (.cons y (.cons x .nil)))))) := rfl
  rw [e, scE_eval, uE_eval]; rfl

private theorem ite_bool {α : Type} {b : Bool} {P : Prop} (h : b = true ↔ P) (u v : α) :
    (P → (if b = true then u else v) = u) ∧ (¬ P → (if b = true then u else v) = v) :=
  ⟨fun hp => ite_eq_left (h.2 hp), fun hp => ite_eq_right (fun hb => hp (h.1 hb))⟩

/-- The real part: on finite inputs, beside an infinity and otherwise. -/
theorem clogFn_re (name : String) (one : Bool) (sc : Option Nat) (lg lp : Fn1D) (at2 : Fn2D)
    (x y : Binary32) :
    (F32.Fin32 x → F32.Fin32 y →
      ((clogFn name one sc lg lp at2).run x y).1 =
        if one = true ∧ F32.val x = 0 ∧ F32.val y = 0 then x
        else rndF (reF one lg.run lp.run (extF x) (extF y))) ∧
    (Inf32 x ∨ Inf32 y → ((clogFn name one sc lg lp at2).run x y).1 = F32.inf32) ∧
    (NaN32 x ∨ NaN32 y → ¬ Inf32 x → ¬ Inf32 y →
      ((clogFn name one sc lg lp at2).run x y).1 = imP one sc at2.run x y) := by
  -- the environment of the pair
  set ρ : Env [.f32, .f64, .f64, .f64, .f32, .f32] :=
    .cons (imP one sc at2.run x y) (.cons (uF one (extF x)) (.cons (extF y) (.cons (extF x)
      (.cons y (.cons x .nil))))) with hρ
  have e : ((clogFn name one sc lg lp at2).run x y).1 =
      if ((isFinE (v# 5) : Exp [.f32, .f64, .f64, .f64, .f32, .f32] .bool).eval ρ) = true then
        (if ((isFinE (v# 4) : Exp [.f32, .f64, .f64, .f64, .f32, .f32] .bool).eval ρ) = true then
          (reE one lg lp).eval ρ
          else if ((isInfE (v# 4) : Exp [.f32, .f64, .f64, .f64, .f32, .f32] .bool).eval ρ) = true
            then F32.inf32 else imP one sc at2.run x y)
      else if ((isInfE (v# 5) : Exp [.f32, .f64, .f64, .f64, .f32, .f32] .bool).eval ρ) = true
        then F32.inf32
        else if ((isInfE (v# 4) : Exp [.f32, .f64, .f64, .f64, .f32, .f32] .bool).eval ρ) = true
          then F32.inf32 else imP one sc at2.run x y := by
    -- the two bound parts as variables
    have key : ∀ (u : Binary64) (i : Binary32),
        (uE one (v# 1) : Exp [.f64, .f64, .f32, .f32] .f64).eval
          (.cons (extF y) (.cons (extF x) (.cons y (.cons x .nil)))) = u →
        rndF ((scE sc (call2 at2 (v# 1) (v# 0)) : Exp [.f64, .f64, .f64, .f32, .f32] .f64).eval
          (.cons u (.cons (extF y) (.cons (extF x) (.cons y (.cons x .nil)))))) = i →
        ((clogFn name one sc lg lp at2).run x y).1 =
          let ρ : Env [.f32, .f64, .f64, .f64, .f32, .f32] := .cons i (.cons u (.cons (extF y)
            (.cons (extF x) (.cons y (.cons x .nil)))))
          if (isFinE (v# 5)).eval ρ = true then
            (if (isFinE (v# 4)).eval ρ = true then (reE one lg lp).eval ρ
              else if (isInfE (v# 4)).eval ρ = true then F32.inf32 else i)
          else if (isInfE (v# 5)).eval ρ = true then F32.inf32
            else if (isInfE (v# 4)).eval ρ = true then F32.inf32 else i := by
      intro u i h1 h2; subst h1; subst h2; rfl
    exact key _ _ (uE_eval _ _ _) (by rw [scE_eval]; rfl)
  have hfx := isFinE_iff ρ (v# 5)
  have hfy := isFinE_iff ρ (v# 4)
  have hix := isInfE_iff ρ (v# 5)
  have hiy := isInfE_iff ρ (v# 4)
  change _ ↔ F32.Fin32 x at hfx
  change _ ↔ F32.Fin32 y at hfy
  change _ ↔ Inf32 x at hix
  change _ ↔ Inf32 y at hiy
  have infNF : ∀ z : Binary32, Inf32 z → ¬ F32.Fin32 z := by
    rintro z (rfl | rfl) <;> decide
  rw [e]
  refine ⟨fun hx hy => ?_, fun h => ?_, fun h h1 h2 => ?_⟩
  · rw [(ite_bool hfx _ _).1 hx, (ite_bool hfy _ _).1 hy]
    have e2 : ∀ b, b = one → (Exp.let_ "W" (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 2) (v# 2))) <|
        .rnd (.mul64 (.f64 wHalf) (.ite (.lt64 (v# 0) (.f64 wHalf)) (call1 lg (v# 0))
          (call1 lp (tE one (v# 4) (v# 3))))) : Exp [.f32, .f64, .f64, .f64, .f32, .f32] .f32).eval ρ
        = rndF (reF one lg.run lp.run (extF x) (extF y)) := by
      intro _ _
      rw [hρ]; unfold reF
      cases one <;> rfl
    have hzx := isZeroE_iff ρ (v# 5)
    have hzy := isZeroE_iff ρ (v# 4)
    change _ ↔ F32.Fin32 x ∧ F32.val x = 0 at hzx
    change _ ↔ F32.Fin32 y ∧ F32.val y = 0 at hzy
    cases one
    · rw [ite_eq_right (by simp)]; exact e2 _ rfl
    · refine (show (reE true lg lp).eval ρ = if _ = true then (if _ = true then x else _) else _
        from rfl).trans ?_
      by_cases h1 : F32.val x = 0
      · by_cases h2 : F32.val y = 0
        · rw [(ite_bool hzx _ _).1 ⟨hx, h1⟩, (ite_bool hzy _ _).1 ⟨hy, h2⟩,
            ite_eq_left ⟨rfl, h1, h2⟩]
        · rw [(ite_bool hzx _ _).1 ⟨hx, h1⟩, (ite_bool hzy _ _).2 (fun h => h2 h.2),
            ite_eq_right (fun h => h2 h.2.2)]; exact e2 _ rfl
      · rw [(ite_bool hzx _ _).2 (fun h => h1 h.2), ite_eq_right (fun h => h1 h.2.1)]
        exact e2 _ rfl
  · by_cases hx : F32.Fin32 x
    · have hy : Inf32 y := h.resolve_left (fun h => infNF _ h hx)
      rw [(ite_bool hfx _ _).1 hx, (ite_bool hfy _ _).2 (infNF _ hy), (ite_bool hiy _ _).1 hy]
    · rw [(ite_bool hfx _ _).2 hx]
      by_cases hx' : Inf32 x
      · rw [(ite_bool hix _ _).1 hx']
      · rw [(ite_bool hix _ _).2 hx', (ite_bool hiy _ _).1 (h.resolve_left hx')]
  · by_cases hx : F32.Fin32 x
    · have hy : NaN32 y := h.resolve_left (fun h => F32.nan_not_fin h hx)
      rw [(ite_bool hfx _ _).1 hx, (ite_bool hfy _ _).2 (F32.nan_not_fin hy),
        (ite_bool hiy _ _).2 h2]
    · rw [(ite_bool hfx _ _).2 hx, (ite_bool hix _ _).2 h1, (ite_bool hiy _ _).2 h2]

end Mathri.Complex.Log
