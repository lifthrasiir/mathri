/-
The binary32 `erf` tiers as a MathriIR program and its Lean model, all in binary32 arithmetic in
round-to-nearest (outside it `mathri_erff_pN` runs a faithful program, `Mathri.Erf.altErff`):

    ax = bits(x) & 0x7fffffff,  a = |x|
    j = 0                                   a < 1/16
    j = ((m >> (146 - e)) + 1) >> 1         otherwise: ⌊8a + 1/2⌋, from the word,
                                            m = mantissa + 2^23, e = exponent field
    h = a - j/8                             exact, |h| ≤ 1/16
    y = a·G_j(h)                            G_j of degree d, Horner's scheme from d + 1 tables,
                                            one `fma` per step or a product and a sum per step

`erf x` for `0x1.f64p1 ≤ |x|` is `±1`, `±∞` give `±1`, `±0` give `±0`, NaN gives NaN.
-/
module

public import Mathri.Erf.F32.PnHorner
public import Mathri.Erf.F32.Fn

@[expose] public section

namespace Mathri.Erf

open Mathri.IR FloatLib.Floats

/-- The words of an instance: the centers `j/8` of the 32 cells and one table per degree. -/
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

/-- The kernel on `ax = bits(x) & 0x7fffffff`, `a·G_j(a - j/8)`. -/
def pnKer (fm : Bool) (W : PnWords) (ax : BitVec 32) : Binary32 :=
  let a : Binary32 := ExecFloat.Binary.ofNatBits ax.toNat
  let j := pnIdx ax
  let h := a - ExecFloat.Binary.ofNatBits (pnTab W.C j)
  a * hornerW fm h (pnCoefs W j)

/-- The kernel with the sign of `x`. -/
def pnSgn (fm : Bool) (W : PnWords) (ux : BitVec 32) : Binary32 :=
  if ux.toNat < 0x80000000 then pnKer fm W (ux &&& 0x7fffffff#32)
  else -pnKer fm W (ux &&& 0x7fffffff#32)

/-- The program's model, with the signed kernel `S` of the words (`ux = bits(x)`). -/
def erfTopF (S : BitVec 32 → Binary32) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wBig).toNat then S ux
    else if ux.toNat < (0x80000000#32).toNat then ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat
    else ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model. -/
def pnF (fm : Bool) (W : PnWords) : Binary32 → Binary32 := erfTopF (pnSgn fm W)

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

/-- The kernel, in the context `[ax, …]`. -/
def pnKerIR {Γ : List Ty} (fm : Bool) (W : PnWords) : Exp (.u32 :: Γ) .f32 :=
  -- a: [a, ax, …]
  .note (.rem "erf x = a*G_j(a - j/8) for a = |x|, with j = floor(8*a + 1/2), and 0 below \
      1/16") <|
  .let_ "a" (.ofBits (v# 0)) <|
  -- j: [j, a, ax, …]
  .let_ "j" (.let_ "" (v# 1) pnIdxIR) <|
  -- h: [h, j, a, ax, …]
  .note (.rem "h = a - j/8 (exact), then G_j by Horner's scheme") <|
  .let_ "h" (.sub (v# 1) (.ofBits (.table "" W.C (v# 0)))) <|
  .mul (v# 2) (hornerWIR fm (v# 0) (v# 1) W.T)

/-- The signed kernel, in the context `[ux, …]`. -/
def pnSgnIR {Γ : List Ty} (fm : Bool) (W : PnWords) : Exp (.u32 :: Γ) .f32 :=
  .note (.rem "\nThe kernel on |x|, then the sign of x") <|
  .let_ "y" (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (pnKerIR fm W)) <|
  .ite (.ult (v# 1) (.word 0x80000000#32)) (v# 0) (.neg (v# 0))

/-- The MathriIR of `mathri_erff_pN`. -/
def pnIR (fm : Bool) (W : PnWords) : Exp [.f32] .f32 :=
  .note (.rem "erf(x): +-1 from |x| = 0x1.f64p1 on, NaN for NaN") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wBig)))
      (pnSgnIR fm W)
      (.ite (.ult (v# 0) (.word 0x80000000#32)) (.ofBits (.word 0x3f800000#32))
        (.ofBits (.word 0xbf800000#32))))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x3f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0xbf800000#32))
        (.ofBits (.word 0x7fc00000#32)))))

/-- The program. -/
def pnFn (fm : Bool) (W : PnWords) (name : String) : Fn1 := ⟨name, pnIR fm W⟩

/-- **The program is the model** (in round-to-nearest). -/
theorem pnFn_run (fm : Bool) (W : PnWords) (name : String) (x : Binary32) :
    (pnFn fm W name).run x = pnF fm W x := by
  unfold pnFn Fn1.run pnIR pnF erfTopF pnSgn pnKer pnIdx
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq, pnSgnIR, pnKerIR, pnIdxIR,
    hornerWIR_evalP _ (fun _ => rfl)]
  rfl

end Mathri.Erf
