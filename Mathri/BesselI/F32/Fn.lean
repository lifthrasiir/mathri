/-
`i0f` and `i1f` as MathriIR programs and their Lean models: the power series in `t = h²`, `h = x/2`,
in binary64 (both exact for a binary32 `x`), rounded once to binary32.

    ux = bits(x), ax = ux & 0x7fffffff
    ax < T            rnd(p(t)) or rnd(h·p(t)), p the first n + 1 terms by Horner's scheme,
                      n from the first row (w, n) of the table with ax < w
    ax ≤ ∞            +∞, or ±∞ with the sign of x
    NaN               NaN

`T` is the first word whose result is at least `2^128`. `i1f` returns `x` at `±0`. All the coefficients
are positive, so that every rounding of the scheme adds a relative error only (`Mathri.BesselI.F32.Err`).
-/
module

public import Mathri.F64.Cvt
public import Mathri.F32.Word
public import Mathri.F32.Special
public import Mathri.IR

@[expose] public section

namespace Mathri.BesselI

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `a·b + c`, with one rounding or two. -/
def maIR (fm : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) : Exp Γ .f64 :=
  if fm then .fma64 a b c else .add64 (.mul64 a b) c

/-- The model of `maIR`. -/
def maF (fm : Bool) (a b c : Binary64) : Binary64 :=
  if fm then ExecFloat.Binary.fma a b c else a * b + c

/-- `t`, `h = x/2`, `|x|`'s word, `x`'s word, `x`. -/
abbrev Ctx : List Ty := [.f64, .f64, .u32, .u32, .f32]

/-- Horner's scheme in `t`, the lowest coefficient first. -/
def hornIR (fm : Bool) (w : Nat) : List Nat → Exp Ctx .f64
  | [] => .f64 w
  | v :: vs => maIR fm (hornIR fm v vs) (v# 0) (.f64 w)

/-- The model of `hornIR`. -/
def hornF (fm : Bool) (t : Binary64) (w : Nat) : List Nat → Binary64
  | [] => f64w w
  | v :: vs => maF fm (hornF fm t v vs) t (f64w w)

/-- The number of terms by the size of `|x|`: `n + 1` for the first row `(w, n)` with `ax < w`, else all. -/
def segIR (fm : Bool) (w : Nat) (ws : List Nat) : List (BitVec 32 × Nat) → Exp Ctx .f64
  | [] => hornIR fm w ws
  | r :: rs => .ite (.ult (v# 2) (.word r.1)) (hornIR fm w (ws.take r.2)) (segIR fm w ws rs)

/-- The model of `segIR`. -/
def segF (fm : Bool) (ax : BitVec 32) (t : Binary64) (w : Nat) (ws : List Nat) :
    List (BitVec 32 × Nat) → Binary64
  | [] => hornF fm t w ws
  | r :: rs => if ax.toNat < r.1.toNat then hornF fm t w (ws.take r.2) else segF fm ax t w ws rs

/-- The program: `T` the first word that overflows, `w :: ws` the coefficients, `S` the rows. -/
def besIR (fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) :
    Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0)) (.let_ "" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word T))
    (.let_ "" (.mul64 (.ext (v# 2)) (.f64 0x3fe0000000000000)) (.let_ "" (.mul64 (v# 0) (v# 0))
      (if odd then .ite (.eq (v# 2) (.word 0#32)) (v# 4) (.rnd (.mul64 (v# 1) (segIR fm w ws S)))
        else .rnd (segIR fm w ws S))))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.flag .overflow (.f32 0x7f000000) (.ofBits (infW odd)))
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (infW odd)) (.ofBits (.word 0x7fc00000#32))))))
where
  /-- `∞`, with the sign of `x` for an odd function. -/
  infW (odd : Bool) : Exp [.u32, .u32, .f32] .u32 :=
    if odd then .or (.and (v# 1) (.word 0x80000000#32)) (.word 0x7f800000#32) else .word 0x7f800000#32

/-- The word of `∞`, with the sign of the word `ux` for an odd function. -/
def infF (odd : Bool) (ux : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits
    (if odd then ux &&& 0x80000000#32 ||| 0x7f800000#32 else 0x7f800000#32).toNat

/-- `x/2`. -/
def halfF (x : Binary32) : Binary64 := extF x * f64w 0x3fe0000000000000

/-- The binary64 that `besIR` rounds. -/
def besY (fm odd : Bool) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) (x : Binary32) :
    Binary64 :=
  let p := segF fm (F32.wordOf x &&& 0x7fffffff#32) (halfF x * halfF x) w ws S
  if odd then halfF x * p else p

/-- The model of `besIR`. -/
def besF (fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat))
    (x : Binary32) : Binary32 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < T.toNat then
    if odd = true ∧ F32.wordOf x &&& 0x7fffffff#32 = 0#32 then x else rndF (besY fm odd w ws S x)
  else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then infF odd (F32.wordOf x)
  else if F32.wordOf x &&& 0x7fffffff#32 = 0x7f800000#32 then infF odd (F32.wordOf x)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

theorem hornIR_eval (fm : Bool) (t X : Binary64) (ax ux : BitVec 32) (x : Binary32) (vs : List Nat) :
    ∀ w, (hornIR fm w vs).eval (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))) =
      hornF fm t w vs := by
  induction vs with
  | nil => intro w; rfl
  | cons v vs ih =>
    intro w
    have h := ih v
    unfold Exp.eval at h ⊢
    cases fm <;>
    · simp only [hornIR, hornF, maIR, maF, Exp.evalP, Env.get, h, ite_true, ite_false, Bool.false_eq_true]

theorem segIR_eval (fm : Bool) (t X : Binary64) (ax ux : BitVec 32) (x : Binary32) (w : Nat)
    (ws : List Nat) (S : List (BitVec 32 × Nat)) :
    (segIR fm w ws S).eval (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))) =
      segF fm ax t w ws S := by
  induction S with
  | nil => exact hornIR_eval _ _ _ _ _ _ _ _
  | cons r rs ih =>
    have h := hornIR_eval fm t X ax ux x (ws.take r.2) w
    unfold Exp.eval at h ih ⊢
    simp only [segIR, segF, Exp.evalP, Env.get, h, ih, decide_eq_true_eq]

theorem besIR_run (name : String) (fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat)
    (S : List (BitVec 32 × Nat)) :
    (Fn1.mk name (besIR fm odd T w ws S)).run = besF fm odd T w ws S := by
  funext x
  have h := fun t X ax ux => segIR_eval fm t X ax ux x w ws S
  unfold Exp.eval at h
  unfold Fn1.run Exp.eval besIR besF besY halfF infF besIR.infW
  cases odd <;>
  · simp only [Exp.evalP, Env.get, h, decide_eq_true_eq, ite_true, ite_false, Bool.false_eq_true,
      false_and, true_and]
    split_ifs <;> rfl

end Mathri.BesselI
