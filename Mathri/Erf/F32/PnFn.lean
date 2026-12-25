/-
Parts of a binary32 program by cells `j/8`, `j = ⌊8a + 1/2⌋`, of Horner's scheme (`Mathri.Erfc.pnFn` uses them on
`a = 2|x|`), as Lean models and MathriIR: the index from the word of `a`, with `m = mantissa + 2^23` and
`e` the exponent field,

    j = 0                                   a < 1/16
    j = ((m >> (146 - e)) + 1) >> 1         otherwise

and the coefficients, one table per degree.
-/
module

public import Mathri.Erf.F32.PnHorner
public import Mathri.IR

@[expose] public section

namespace Mathri.Erf

open Mathri.IR FloatLib.Floats

/-- The words of an instance: the centers of the cells and one table per degree. -/
structure PnWords where
  C : List (BitVec 32)
  T : List (List (BitVec 32))

/-- The cell of `ax`: `0` below `1/16`, `⌊8a + 1/2⌋` above. -/
def pnIdx (ax : BitVec 32) : BitVec 32 :=
  if ax.toNat < 0x3d800000 then 0#32 else
    ((((ax &&& 0x7fffff#32) + 0x800000#32) >>> ((146#32 - (ax >>> 23)).toNat % 32)) + 1#32) >>> 1

/-- A table entry. -/
def pnTab (T : List (BitVec 32)) (i : BitVec 32) : Nat := (T.getD (i.toNat % T.length) 0).toNat

/-- The coefficient words of the cell `j`. -/
def pnCoefs (W : PnWords) (j : BitVec 32) : List Nat := W.T.map fun T => pnTab T j

/-! ## The program -/

/-- Horner's scheme with the coefficients read from tables at `i`. -/
def hornerWIR {Γ : List Ty} (fm : Bool) (r : Exp Γ .f32) (i : Exp Γ .u32) :
    List (List (BitVec 32)) → Exp Γ .f32
  | [] => .f32 0
  | [T] => .ofBits (.table "" T i)
  | T :: T' :: Ts =>
    if fm then .fma r (hornerWIR fm r i (T' :: Ts)) (.ofBits (.table "" T i))
    else .add (.ofBits (.table "" T i)) (.mul r (hornerWIR fm r i (T' :: Ts)))

theorem hornerWIR_evalP (pool : Nat → Binary32) (hp : ∀ w, pool w = ExecFloat.Binary.ofNatBits w)
    {Γ : List Ty} (fm : Bool) (r : Exp Γ .f32) (i : Exp Γ .u32) (ρ : Env Γ) :
    ∀ Ts : List (List (BitVec 32)), (hornerWIR fm r i Ts).evalP pool ρ =
      hornerW fm (r.evalP pool ρ) (Ts.map fun T => pnTab T (i.evalP pool ρ))
  | [] => by simp only [hornerWIR, hornerW, Exp.evalP, List.map_nil, hp]
  | [T] => rfl
  | T :: T' :: Ts => by
    cases fm <;>
      simp only [hornerWIR, hornerW, List.map_cons, Exp.evalP, Bool.false_eq_true, ↓reduceIte,
        hornerWIR_evalP pool hp _ r i ρ (T' :: Ts)] <;> rfl

/-- The cell, from `ax` in `v# 0`. -/
def pnIdxIR {Γ : List Ty} : Exp (.u32 :: Γ) .u32 :=
  .ite (.ult (v# 0) (.word 0x3d800000#32)) (.word 0#32)
    (.shr (.iadd (.shrv (.iadd (.and (v# 0) (.word 0x7fffff#32)) (.word 0x800000#32))
      (.isub (.word 146#32) (.shr (v# 0) 23))) (.word 1#32)) 1)

end Mathri.Erf
