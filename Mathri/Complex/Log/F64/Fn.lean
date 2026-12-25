/-
The binary64 complex logarithms, one program for the six functions (`clogFn64`): `log w` or
`log w / L` for `w = z` or `w = 1 + z`, from the correctly rounded `log` and `log1p` (or those of
base 2 or 10) and `atan2` (`Mathri.Complex.Log.F64.Spec`: within 8 ulp).

The imaginary part is `atan2(y, u)`, times `RN(1/L)`, on every input; the real part is
`Mathri.Complex.Log.F64.Re`'s on finite inputs, `+∞` beside an infinity, and otherwise the imaginary
part's NaN. At the pole the real `log` raises divide-by-zero.
-/
module

public import Mathri.Complex.Log.F64.Re
public import Mathri.Complex.Word
import Mathri.Complex.Log.F64.NearEval

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.F64 (Fin64 val d64)

/-! ## The program -/

/-- `uF64` as an expression. -/
def uE64 {Γ : List Ty} (one : Bool) (X : Var Γ .f64) : Exp Γ .f64 :=
  if one then .ite (.lt64 (.f64 wLarge) (absE X)) (.var X) (.add64 (.f64 wOne) (.var X)) else .var X

/-- `nF` as an expression. -/
def nE {Γ : List Ty} (P Q : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["a", "b"]) "clog_norm" .hot
    (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 0) (v# 0))) (.tcons P (.tcons Q .tnil))

/-- `midF` in the context `[m, ay, au, im, u, y, x]`, `au = |u|`, `ay = |y|`, `m` the larger. -/
def midE (one : Bool) (lg lp : Fn1D) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64] .f64 :=
  .let_ "W" (nE (v# 4) (v# 5)) <|
  .note (.rem "for W = u^2 + y^2 in (1/2, 2] the log cancels: log1p of W - 1, computed by clog_near") <|
  .ite (.lt64 (.f64 wHalf) (v# 0))
    (.ite (.lt64 (.f64 wTwo) (v# 0)) (.mul64 (.f64 wHalf) (call1 lg (v# 0)))
      (.mul64 (.f64 wHalf) (call1 lp (if one then
        nearE (.ite (.lt64 (v# 7) (.f64 wMOne)) (.sub64 (.f64 wMTwo) (v# 7)) (v# 7)) (v# 6)
        else nearE (.sub64 (.ite (.lt64 (v# 3) (v# 2)) (v# 2) (v# 3)) (.f64 wOne))
          (.ite (.lt64 (v# 3) (v# 2)) (v# 3) (v# 2))))))
    (.mul64 (.f64 wHalf) (call1 lg (v# 0)))

/-- `reF64` in the context `[im, U, y, x]`. -/
def reE64 (one : Bool) (kw : ℕ) (lg lp : Fn1D) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .let_ "au" (absE (.succ .zero)) <|
  .let_ "ay" (absE (.succ (.succ (.succ .zero)))) <|
  .let_ "m" (.ite (.lt64 (v# 1) (v# 0)) (v# 0) (v# 1)) <|
  .note (.rem "m = max(|u|, |y|); if it is huge or tiny, scale first so that the squares stay in range") <|
  .ite (.lt64 (.f64 wBig) (v# 0))
    (.add64 (.mul64 (.f64 wHalf) (call1 lg (nE (.mul64 (v# 4) (.f64 wDown))
      (.mul64 (v# 5) (.f64 wDown))))) (.f64 kw)) <|
  .ite (.lt64 (v# 0) (.f64 wTiny))
    (.add64 (.mul64 (.f64 wHalf) (call1 lg (nE (.mul64 (v# 4) (.f64 wUp))
      (.mul64 (v# 5) (.f64 wUp))))) (.neg64 (.f64 kw)))
    (midE one lg lp)

/-- With `±0 ± i0` for the functions of `1 + z`. -/
def reZE (one : Bool) (kw : ℕ) (lg lp : Fn1D) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  if one then .ite (isZero64E (v# 3)) (.ite (isZero64E (v# 2))
      (.note (.rem "log1p of +-0 +- i0: the real part is x itself") <| v# 3) (reE64 one kw lg lp))
    (reE64 one kw lg lp) else reE64 one kw lg lp

/-- The complex logarithm: `log`, `log1p` and `atan2` of the family, the words of `1/L` and
`600 log 2/L`. -/
def clogFn64 (name : String) (one : Bool) (sc : Option Nat) (kw : ℕ) (lg lp : Fn1D) (at2 : Fn2D) :
    Fn2DI where
  name := name
  body :=
    .note (.rem "u is the real part of w = z or 1 + z") <|
    .let_ "u" (uE64 one (.succ .zero)) <|
    .note (.rem "the imaginary part is atan2(y, u), times 1/log(base), on every input") <|
    .let_ "im" (scE sc (call2 at2 (v# 1) (v# 0))) <|
    .note (.rem "the real part: +inf beside an infinity, the NaN of im for a NaN") <|
    pairE
      (.ite (isFin64E (v# 3))
        (.ite (isFin64E (v# 2)) (reZE one kw lg lp)
          (.ite (isInf64E (v# 2)) (.f64 0x7ff0000000000000) (v# 0)))
        (.ite (isInf64E (v# 3)) (.f64 0x7ff0000000000000)
          (.ite (isInf64E (v# 2)) (.f64 0x7ff0000000000000) (v# 0))))
      (v# 0)

/-! ## Its meaning -/

theorem uE64_eval {Γ : List Ty} (one : Bool) (X : Var Γ .f64) (ρ : Env Γ) :
    (uE64 one X).eval ρ = uF64 one (ρ.get X) := by cases one <;> rfl

private theorem reE64_evalP (one : Bool) (kw : ℕ) (lg lp : Fn1D) (im X Y : Binary64)
    (pool : ℕ → Binary32) (hp : pool = fun w => ExecFloat.Binary.ofNatBits w) :
    (reE64 one kw lg lp).evalP pool (.cons im (.cons (uF64 one X) (.cons Y (.cons X .nil)))) =
      reF64 one lg.run lp.run kw X Y := by
  have h1 : ∀ (f : Fn1D) {Γ : List Ty} (e : Exp Γ .f64) (ρ : Env Γ),
      (call1 f e).evalP pool ρ = f.run (e.evalP pool ρ) := by
    subst hp; exact fun f Γ e ρ => rfl
  have h2 : ∀ {Γ : List Ty} (P Q : Exp Γ .f64) (ρ : Env Γ),
      (nE P Q).evalP pool ρ = nF (P.evalP pool ρ) (Q.evalP pool ρ) := fun P Q ρ => rfl
  have h3 : ∀ {Γ : List Ty} (d b : Exp Γ .f64) (ρ : Env Γ),
      (nearE d b).evalP pool ρ = nearF (d.evalP pool ρ) (b.evalP pool ρ) := by
    subst hp; exact fun d b ρ => nearE_eval d b ρ
  cases one <;>
  · unfold reE64 midE reF64 midF maxF dF bF
    simp only [Exp.evalP, h1, h2, h3, absE, Env.get, Bool.false_eq_true, ite_true, ite_false]
    rfl

theorem reE64_eval (one : Bool) (kw : ℕ) (lg lp : Fn1D) (im X Y : Binary64) :
    (reE64 one kw lg lp).eval (.cons im (.cons (uF64 one X) (.cons Y (.cons X .nil)))) =
      reF64 one lg.run lp.run kw X Y := reE64_evalP one kw lg lp im X Y _ rfl

/-- The imaginary part. -/
def imP64 (one : Bool) (sc : Option Nat) (a : Binary64 → Binary64 → Binary64) (x y : Binary64) :
    Binary64 := scF sc (a y (uF64 one x))

private theorem env_eq (name : String) (one : Bool) (sc : Option Nat) (kw : ℕ) (lg lp : Fn1D)
    (at2 : Fn2D) (x y : Binary64) :
    let ρ : Env [.f64, .f64, .f64, .f64] :=
      .cons (imP64 one sc at2.run x y) (.cons (uF64 one x) (.cons y (.cons x .nil)))
    (clogFn64 name one sc kw lg lp at2).run x y =
      ((if (isFin64E (v# 3)).eval ρ = true then
        (if (isFin64E (v# 2)).eval ρ = true then (reZE one kw lg lp).eval ρ
          else if (isInf64E (v# 2)).eval ρ = true then F64.inf64 else imP64 one sc at2.run x y)
      else if (isInf64E (v# 3)).eval ρ = true then F64.inf64
        else if (isInf64E (v# 2)).eval ρ = true then F64.inf64 else imP64 one sc at2.run x y),
      imP64 one sc at2.run x y) := by
  intro ρ
  have e1 : (uE64 one (.succ .zero) : Exp [.f64, .f64] .f64).eval (.cons y (.cons x .nil)) =
      uF64 one x := uE64_eval _ _ _
  have e2 : (scE sc (call2 at2 (v# 1) (v# 0)) : Exp [.f64, .f64, .f64] .f64).eval
      (.cons (uF64 one x) (.cons y (.cons x .nil))) = imP64 one sc at2.run x y := scE_eval _ _ _
  have key : ∀ u i : Binary64,
      (uE64 one (.succ .zero) : Exp [.f64, .f64] .f64).eval (.cons y (.cons x .nil)) = u →
      (scE sc (call2 at2 (v# 1) (v# 0)) : Exp [.f64, .f64, .f64] .f64).eval
        (.cons u (.cons y (.cons x .nil))) = i →
      (clogFn64 name one sc kw lg lp at2).run x y =
        let ρ : Env [.f64, .f64, .f64, .f64] := .cons i (.cons u (.cons y (.cons x .nil)))
        ((if (isFin64E (v# 3)).eval ρ = true then
          (if (isFin64E (v# 2)).eval ρ = true then (reZE one kw lg lp).eval ρ
            else if (isInf64E (v# 2)).eval ρ = true then F64.inf64 else i)
        else if (isInf64E (v# 3)).eval ρ = true then F64.inf64
          else if (isInf64E (v# 2)).eval ρ = true then F64.inf64 else i), i) := by
    intro u i h1 h2; subst h1; subst h2; rfl
  exact key _ _ e1 e2

private theorem ite_bool {α : Type} {b : Bool} {P : Prop} (h : b = true ↔ P) (u v : α) :
    (P → (if b = true then u else v) = u) ∧ (¬ P → (if b = true then u else v) = v) :=
  ⟨fun hp => ite_eq_left (h.2 hp), fun hp => ite_eq_right (fun hb => hp (h.1 hb))⟩

theorem clogFn64_im (name : String) (one : Bool) (sc : Option Nat) (kw : ℕ) (lg lp : Fn1D)
    (at2 : Fn2D) (x y : Binary64) :
    ((clogFn64 name one sc kw lg lp at2).run x y).2 = imP64 one sc at2.run x y := by
  rw [env_eq]

private theorem reZE_eval (one : Bool) (kw : ℕ) (lg lp : Fn1D) (im x y : Binary64)
    (hx : Fin64 x) (hy : Fin64 y) :
    (reZE one kw lg lp).eval (.cons im (.cons (uF64 one x) (.cons y (.cons x .nil)))) =
      if one = true ∧ val x = 0 ∧ val y = 0 then x else reF64 one lg.run lp.run kw x y := by
  rw [← reE64_eval one kw lg lp im x y]
  set ρ : Env [.f64, .f64, .f64, .f64] := .cons im (.cons (uF64 one x) (.cons y (.cons x .nil)))
  have hzx := isZero64E_iff ρ (v# 3)
  have hzy := isZero64E_iff ρ (v# 2)
  change _ ↔ Fin64 x ∧ val x = 0 at hzx
  change _ ↔ Fin64 y ∧ val y = 0 at hzy
  cases one
  · rw [ite_eq_right (by simp)]; rfl
  · refine (show (reZE true kw lg lp).eval ρ =
      if (isZero64E (v# 3)).eval ρ = true then (if (isZero64E (v# 2)).eval ρ = true then x else
        (reE64 true kw lg lp).eval ρ) else (reE64 true kw lg lp).eval ρ from rfl).trans ?_
    by_cases h1 : val x = 0
    · by_cases h2 : val y = 0
      · rw [(ite_bool hzx _ _).1 ⟨hx, h1⟩, (ite_bool hzy _ _).1 ⟨hy, h2⟩,
          ite_eq_left ⟨rfl, h1, h2⟩]
      · rw [(ite_bool hzx _ _).1 ⟨hx, h1⟩, (ite_bool hzy _ _).2 (fun h => h2 h.2),
          ite_eq_right (fun h => h2 h.2.2)]
    · rw [(ite_bool hzx _ _).2 (fun h => h1 h.2), ite_eq_right (fun h => h1 h.2.1)]

/-- The real part: on finite inputs, beside an infinity and otherwise. -/
theorem clogFn64_re (name : String) (one : Bool) (sc : Option Nat) (kw : ℕ) (lg lp : Fn1D)
    (at2 : Fn2D) (x y : Binary64) :
    (Fin64 x → Fin64 y → ((clogFn64 name one sc kw lg lp at2).run x y).1 =
        if one = true ∧ val x = 0 ∧ val y = 0 then x else reF64 one lg.run lp.run kw x y) ∧
    (Inf64 x ∨ Inf64 y → ((clogFn64 name one sc kw lg lp at2).run x y).1 = F64.inf64) ∧
    (NaN64 x ∨ NaN64 y → ¬ Inf64 x → ¬ Inf64 y →
      ((clogFn64 name one sc kw lg lp at2).run x y).1 = imP64 one sc at2.run x y) := by
  rw [env_eq]
  set ρ : Env [.f64, .f64, .f64, .f64] :=
    .cons (imP64 one sc at2.run x y) (.cons (uF64 one x) (.cons y (.cons x .nil))) with hρ
  have hfx := isFin64E_iff ρ (v# 3)
  have hfy := isFin64E_iff ρ (v# 2)
  have hix := isInf64E_iff ρ (v# 3)
  have hiy := isInf64E_iff ρ (v# 2)
  change _ ↔ Fin64 x at hfx
  change _ ↔ Fin64 y at hfy
  change _ ↔ Inf64 x at hix
  change _ ↔ Inf64 y at hiy
  have infNF : ∀ z : Binary64, Inf64 z → ¬ Fin64 z := by
    rintro z (rfl | rfl) <;> decide
  have nanNF : ∀ z : Binary64, NaN64 z → ¬ Fin64 z := by
    intro z h f
    have := F64.not_nan_of_fin f
    rw [NaN64, this] at h; cases h
  refine ⟨fun hx hy => ?_, fun h => ?_, fun h h1 h2 => ?_⟩
  · dsimp only
    rw [(ite_bool hfx _ _).1 hx, (ite_bool hfy _ _).1 hy, hρ]
    exact reZE_eval one kw lg lp _ x y hx hy
  · dsimp only
    by_cases hx : Fin64 x
    · have hy : Inf64 y := h.resolve_left (fun h => infNF _ h hx)
      rw [(ite_bool hfx _ _).1 hx, (ite_bool hfy _ _).2 (infNF _ hy), (ite_bool hiy _ _).1 hy]
    · rw [(ite_bool hfx _ _).2 hx]
      by_cases hx' : Inf64 x
      · rw [(ite_bool hix _ _).1 hx']
      · rw [(ite_bool hix _ _).2 hx', (ite_bool hiy _ _).1 (h.resolve_left hx')]
  · dsimp only
    by_cases hx : Fin64 x
    · have hy : NaN64 y := h.resolve_left (fun h => nanNF _ h hx)
      rw [(ite_bool hfx _ _).1 hx, (ite_bool hfy _ _).2 (nanNF _ hy), (ite_bool hiy _ _).2 h2]
    · rw [(ite_bool hfx _ _).2 hx, (ite_bool hix _ _).2 h1, (ite_bool hiy _ _).2 h2]

end Mathri.Complex.Log
