/-
The program `cexpm1`, `cexp2m1` and `cexp10m1` share, on the real `B^x` (`e`) and `B^x - 1` (`m`),
correctly rounded, and the cosine `C` and the sine `S` of the angle `y·log B` (`ang`).

* `y = ±0`: `B^x - 1`, correctly rounded, and `y`.
* `x ≤ x₀`: the real part is `m(x)·C - S²/(1 + C)` for `C ≥ 0`, which is `B^x·cos - 1` without the
  cancellation near 0, and `B^x·C - 1` for `C < 0`, where nothing cancels; the imaginary part is
  `B^x·S`. `Mathri.Complex.Expm1.F64.Real` bounds the errors.
* `x > x₀`: `B^x` may overflow where a part does not. The parts are `(H·C)·H` and `(H·S)·H`,
  `H = B^(x/2)`; the 1 is far below an ulp of the modulus.

Here are the program and its runs; `Mathri.Complex.Expm1.F64.Sound` proves the promise.
-/
module

public import Mathri.Complex.Expm1.Spec
import Mathri.Complex.Sinh.F64.Ends

@[expose] public section

namespace Mathri.Complex.Expm1

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)
open Mathri.Complex.Sinh (sub_ev mul_ev add_ev lt_ev ltx_ev)

/-! ## The program -/

/-- `x ≤ x₀`: `x = v# 3`, `C = v# 1`, `S = v# 0`. -/
def smallE (e m : Fn1D) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "e^x*cos y - 1 and e^x*sin y, written so that the real part does not cancel.") <|
  .let_ "e" (call1 e (v# 3)) (pairE
    (.ite (.lt64 (v# 2) (.f64 0)) (.sub64 (.mul64 (v# 0) (v# 2)) (.f64 0x3ff0000000000000))
      (.sub64 (.mul64 (call1 m (v# 4)) (v# 2))
        (.div64 (.mul64 (v# 1) (v# 1)) (.add64 (.f64 0x3ff0000000000000) (v# 2)))))
    (.mul64 (v# 0) (v# 1)))

/-- `x > x₀`. -/
def bigE (e : Fn1D) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "B^x may overflow where a part does not: (B^(x/2) * cos) * B^(x/2), the -1 below an ulp.") <|
  .let_ "e" (call1 e (.mul64 (v# 3) (.f64 0x3fe0000000000000)))
    (pairE (.mul64 (.mul64 (v# 0) (v# 2)) (v# 0)) (.mul64 (.mul64 (v# 0) (v# 1)) (v# 0)))

/-- Both parts for a finite `y ≠ 0`; `x₀` is a word. -/
def finE (e m : Fn1D) (x0 : ℕ) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .ite (.expect (isFin64E (v# 3)) true)
    (.ite (.expect (.lt64 (.f64 x0) (v# 3)) false) (bigE e) (smallE e m))
    (.note (.rem "x infinite or NaN; signs from cos y and sin y.") <|
    .ite (isNInf64E (v# 3))
      (.note (.rem "x = -inf: -1 and a zero.") <| pairE (.f64 0xbff0000000000000) (zeroOf64E (v# 0)))
      (.ite (isPInf64E (v# 3))
        (.note (.rem "x = +inf: infinities.") <| pairE (infOf64E (v# 1)) (infOf64E (v# 0)))
        (.note (.rem "x NaN.") <| pairE (v# 3) (v# 3))))

/-- Both parts where `y` is infinite or NaN; the invalid flag comes from `y - y`. -/
def badE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (isNInf64E (v# 1))
    (.note (.rem "x = -inf: -1 and +0.") <| pairE (.f64 0xbff0000000000000) (.f64 0))
    (.note (.rem "y - y is NaN and raises invalid for an infinite y.") <|
    .let_ "d" (.sub64 (v# 0) (v# 0)) (pairE (.ite (isFin64E (v# 2)) (v# 0) (v# 2)) (v# 0)))

/-- The program; `ang` computes the cosine and the sine of the angle from `y = v# 0`. -/
def cm1Fn (name : String) (e m : Fn1D) (ang : Exp [.f64, .f64] (.tup [.f64, .f64])) (x0 : ℕ) :
    Fn2DI where
  name := name
  body := .ite (.expect (isFin64E (v# 0)) true)
    (.ite (.expect (isZero64E (v# 0)) false)
      (.note (.rem "y = +-0: B^x - 1, correctly rounded, and y itself.") <|
        pairE (call1 m (v# 1)) (v# 0))
      (.note (.rem "y finite: (c, s) = (cos, sin)(y*log B), then the cases of x.") <|
        .unpack (names := ["c", "s"]) ang (finE e m x0)))
    (.note (.rem "y infinite or NaN.") <| badE)

/-! ## What it computes -/

abbrev one64 : Binary64 := F64.d64 0x3ff0000000000000
abbrev half64 : Binary64 := F64.d64 0x3fe0000000000000

/-- The environment of the arguments. -/
abbrev env2 (x y : Binary64) : Env [.f64, .f64] := .cons y (.cons x .nil)

/-- The cosine and the sine as computed. -/
def cosA (ang : Exp [.f64, .f64] (.tup [.f64, .f64])) (x y : Binary64) : Binary64 :=
  (ang.eval (env2 x y)).1
def sinA (ang : Exp [.f64, .f64] (.tup [.f64, .f64])) (x y : Binary64) : Binary64 :=
  (ang.eval (env2 x y)).2.1

abbrev env4 (S C x y : Binary64) : Env [.f64, .f64, .f64, .f64] := .cons S (.cons C (env2 x y))

private theorem note_ev {Γ : List Ty} {t : Ty} {n : Note} {b : Exp Γ t} {ρ : Env Γ} :
    (Exp.note n b).eval ρ = b.eval ρ := rfl

theorem ite_t {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : b.eval ρ = true) : (Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

theorem ite_f {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : ¬ b.eval ρ = true) : (Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

theorem ite_xt {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ} {w : Bool}
    (h : b.eval ρ = true) : (Exp.ite (.expect b w) p q).eval ρ = p.eval ρ := ite_eq_left h

theorem ite_xf {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ} {w : Bool}
    (h : ¬ b.eval ρ = true) : (Exp.ite (.expect b w) p q).eval ρ = q.eval ρ := ite_eq_right h

theorem div_ev {Γ : List Ty} {a b : Exp Γ .f64} {ρ : Env Γ} :
    (Exp.div64 a b).eval ρ = a.eval ρ / b.eval ρ := rfl

private theorem ninf_nf : ¬ Fin64 F64.ninf64 := by decide
private theorem inf_nf : ¬ Fin64 F64.inf64 := by decide
private theorem inf_ne : F64.inf64 ≠ F64.ninf64 := by decide

section

variable (nm : String) (e m : Fn1D) (ang : Exp [.f64, .f64] (.tup [.f64, .f64])) (x0 : ℕ)

/-- A run as a pair, from the value of the body. -/
theorem run_of {x y : Binary64} {a b : Binary64}
    (h : (cm1Fn nm e m ang x0).body.eval (env2 x y) = (a, b, ())) :
    (cm1Fn nm e m ang x0).run x y = (a, b) :=
  congrArg (fun r : Binary64 × Binary64 × Unit => (r.1, r.2.1)) h

theorem run_zero {x y : Binary64} (hy : Fin64 y) (h0 : val y = 0) :
    (cm1Fn nm e m ang x0).run x y = (m.run x, y) :=
  run_of nm e m ang x0 (((ite_xt ((isFin64E_iff (env2 x y) (v# 0)).2 hy)).trans
    (ite_xt ((isZero64E_iff (env2 x y) (v# 0)).2 ⟨hy, h0⟩))).trans rfl)

theorem unpack_ev (E : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64])) (x y : Binary64) :
    (Exp.unpack ang E).eval (env2 x y) = E.eval (env4 (sinA ang x y) (cosA ang x y) x y) := rfl

theorem run_ne {x y : Binary64} {a b : Binary64} (hy : Fin64 y) (h0 : val y ≠ 0)
    (h : (finE e m x0).eval (env4 (sinA ang x y) (cosA ang x y) x y) = (a, b, ())) :
    (cm1Fn nm e m ang x0).run x y = (a, b) :=
  run_of nm e m ang x0 (((ite_xt ((isFin64E_iff (env2 x y) (v# 0)).2 hy)).trans
    (ite_xf (fun h' => h0 ((isZero64E_iff (env2 x y) (v# 0)).1 h').2))).trans
      ((unpack_ev ang _ x y).trans h))

theorem small_eval (S C x y : Binary64) : (smallE e m).eval (env4 S C x y) =
    ((if C < F64.zero64 then e.run x * C - one64 else m.run x * C - S * S / (one64 + C)),
      e.run x * S, ()) := by
  have h1 : (Exp.ite (.lt64 (v# 2) (.f64 0))
      (.sub64 (.mul64 (v# 0) (v# 2)) (.f64 0x3ff0000000000000))
      (.sub64 (.mul64 (call1 m (v# 4)) (v# 2))
        (.div64 (.mul64 (v# 1) (v# 1)) (.add64 (.f64 0x3ff0000000000000) (v# 2))))).eval
      (.cons (t := .f64) (e.run x) (env4 S C x y)) =
      if C < F64.zero64 then e.run x * C - one64 else m.run x * C - S * S / (one64 + C) := by
    rw [lt_ev, sub_ev, sub_ev, mul_ev, mul_ev, div_ev, mul_ev, add_ev, call1_eval]
    rfl
  exact congrArg (fun r : Binary64 => (r, e.run x * S, ())) h1

/-- The two arms of a finite `x`. -/
theorem fin_ev {S C x y : Binary64} (hx : Fin64 x) : (finE e m x0).eval (env4 S C x y) =
    if F64.d64 x0 < x then (bigE e).eval (env4 S C x y) else (smallE e m).eval (env4 S C x y) := by
  refine (ite_xt ((isFin64E_iff (env4 S C x y) (v# 3)).2 hx)).trans ?_
  rw [ltx_ev]
  rfl

section

variable {x y : Binary64} (hy : Fin64 y) (h0 : val y ≠ 0)
include hy h0

theorem run_small (hx : Fin64 x) (h : ¬ F64.d64 x0 < x) : (cm1Fn nm e m ang x0).run x y =
    ((if cosA ang x y < F64.zero64 then e.run x * cosA ang x y - one64 else
        m.run x * cosA ang x y - sinA ang x y * sinA ang x y / (one64 + cosA ang x y)),
      e.run x * sinA ang x y) := by
  refine run_ne nm e m ang x0 hy h0 ?_
  generalize sinA ang x y = S
  generalize cosA ang x y = C
  exact (fin_ev e m x0 hx).trans ((ite_eq_right h).trans (small_eval e m S C x y))

omit hy h0 in
theorem big_eval (S C x y : Binary64) : (bigE e).eval (env4 S C x y) =
    (e.run (x * half64) * C * e.run (x * half64), e.run (x * half64) * S * e.run (x * half64),
      ()) := by
  have h : (call1 e (.mul64 (v# 3) (.f64 0x3fe0000000000000))).eval (env4 S C x y) =
      e.run (x * half64) := by rw [call1_eval, mul_ev]; rfl
  unfold bigE
  rw [note_ev, Sinh.let_ev h]
  rfl

theorem run_big (hx : Fin64 x) (h : F64.d64 x0 < x) : (cm1Fn nm e m ang x0).run x y =
    (e.run (x * half64) * cosA ang x y * e.run (x * half64),
      e.run (x * half64) * sinA ang x y * e.run (x * half64)) := by
  refine run_ne nm e m ang x0 hy h0 ?_
  generalize sinA ang x y = S
  generalize cosA ang x y = C
  exact (fin_ev e m x0 hx).trans ((ite_eq_left h).trans (big_eval e S C x y))

theorem run_ninf : (cm1Fn nm e m ang x0).run F64.ninf64 y =
    (mone64, (zeroOf64E (v# 0)).eval (env4 (sinA ang F64.ninf64 y) (cosA ang F64.ninf64 y)
      F64.ninf64 y)) := by
  refine run_ne nm e m ang x0 hy h0 ?_
  generalize sinA ang F64.ninf64 y = S
  generalize cosA ang F64.ninf64 y = C
  exact ((ite_xf (fun h => ninf_nf ((isFin64E_iff (env4 S C F64.ninf64 y) (v# 3)).1 h))).trans
    (note_ev.trans ((ite_t ((isNInf64E_iff (env4 S C F64.ninf64 y) (v# 3)).2 rfl)).trans
      note_ev))).trans rfl

theorem run_pinf : (cm1Fn nm e m ang x0).run F64.inf64 y =
    ((infOf64E (v# 1)).eval (env4 (sinA ang F64.inf64 y) (cosA ang F64.inf64 y) F64.inf64 y),
      (infOf64E (v# 0)).eval (env4 (sinA ang F64.inf64 y) (cosA ang F64.inf64 y) F64.inf64 y)) := by
  refine run_ne nm e m ang x0 hy h0 ?_
  generalize sinA ang F64.inf64 y = S
  generalize cosA ang F64.inf64 y = C
  exact ((ite_xf (fun h => inf_nf ((isFin64E_iff (env4 S C F64.inf64 y) (v# 3)).1 h))).trans
    (note_ev.trans ((ite_f (fun h => inf_ne ((isNInf64E_iff (env4 S C F64.inf64 y) (v# 3)).1 h))).trans
      ((ite_t ((isPInf64E_iff (env4 S C F64.inf64 y) (v# 3)).2 rfl)).trans note_ev)))).trans rfl

theorem run_nan (h1 : ¬ Fin64 x) (h2 : x ≠ F64.ninf64) (h3 : x ≠ F64.inf64) :
    (cm1Fn nm e m ang x0).run x y = (x, x) := by
  refine run_ne nm e m ang x0 hy h0 ?_
  generalize sinA ang x y = S
  generalize cosA ang x y = C
  exact ((ite_xf (fun h => h1 ((isFin64E_iff (env4 S C x y) (v# 3)).1 h))).trans
    (note_ev.trans ((ite_f (fun h => h2 ((isNInf64E_iff (env4 S C x y) (v# 3)).1 h))).trans
      ((ite_f (fun h => h3 ((isPInf64E_iff (env4 S C x y) (v# 3)).1 h))).trans note_ev)))).trans rfl

end

theorem run_bad_ninf {y : Binary64} (hy : ¬ Fin64 y) : (cm1Fn nm e m ang x0).run F64.ninf64 y =
    (mone64, F64.zero64) :=
  run_of nm e m ang x0 (((ite_xf (fun h => hy ((isFin64E_iff (env2 F64.ninf64 y) (v# 0)).1 h))).trans
    (note_ev.trans ((ite_t ((isNInf64E_iff (env2 F64.ninf64 y) (v# 1)).2 rfl)).trans note_ev))).trans rfl)

/-- `x` finite gives `y - y` twice, another `x` itself and `y - y`. -/
theorem run_bad {x y : Binary64} (hy : ¬ Fin64 y) (hx : x ≠ F64.ninf64) :
    (Fin64 x → (cm1Fn nm e m ang x0).run x y = (y - y, y - y)) ∧
      (¬ Fin64 x → (cm1Fn nm e m ang x0).run x y = (x, y - y)) := by
  have h1 : (cm1Fn nm e m ang x0).body.eval (env2 x y) =
      (Exp.let_ "d" (.sub64 (v# 0) (v# 0))
        (pairE (.ite (isFin64E (v# 2)) (v# 0) (v# 2)) (v# 0))).eval (env2 x y) :=
    (ite_xf (w := true) (fun h => hy ((isFin64E_iff (env2 x y) (v# 0)).1 h))).trans
      (note_ev.trans ((ite_f (fun h => hx ((isNInf64E_iff (env2 x y) (v# 1)).1 h))).trans note_ev))
  have h2 := h1.trans (Sinh.let_ev (w := y - y) rfl)
  have hf := isFin64E_iff (.cons (t := .f64) (y - y) (env2 x y)) (v# 2)
  refine ⟨fun h => run_of nm e m ang x0 (h2.trans ?_), fun h => run_of nm e m ang x0 (h2.trans ?_)⟩
  · exact congrArg (fun r : Binary64 => (r, y - y, ())) (ite_t (hf.2 h))
  · exact congrArg (fun r : Binary64 => (r, y - y, ())) (ite_f (fun h' => h (hf.1 h')))

end

end Mathri.Complex.Expm1
