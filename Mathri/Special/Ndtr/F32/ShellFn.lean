/-
The shell of a positive binary32 function on a binary64 kernel, as MathriIR programs and their Lean
models in every rounding mode `m`: `ndtrf`, `expx2f`, `expmx2f` and `npdff`.

    ux = bits(x)                    or bits(x) & 0x7fffffff for an even function
    ux & 0x7fffffff < +∞            `_cr`: rnd(z), `_in`: the ends of z (`Mathri.Erfc.erfcEnds`), for
                                    the binary64 z listed for `ux`, or the kernel value `k m ux`
    +∞, -∞                          the words `wp`, `wm`
    NaN                             NaN

`_in` returns `[w0, w0]` at `±0` when the result there is a binary32 (`w0 = some _`), and
`[0x1.fffffep127, +∞]` where the kernel value is at least `2^128` (when `ovf`).
-/
module

public import Mathri.Erfc.F32.IN.CellFn

@[expose] public section

namespace Mathri.Special.Ndtr

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR)
open Mathri.Erfc (erfcZ erfcEnds erfcEndsIR erfcZIR erfcZIR_evalM)

/-- What the shell needs beside the kernel: whether the function is even, its results at `±∞`, its
result at `±0` when it is a binary32, and whether it overflows. -/
structure Shape where
  even : Bool
  wp : BitVec 32
  wm : BitVec 32
  w0 : Option (BitVec 32)
  ovf : Bool

/-- The word the program works on. -/
def key (even : Bool) (w : BitVec 32) : BitVec 32 := if even then w &&& 0x7fffffff#32 else w

/-- `2^128` as a binary64 word. -/
def w128 : Nat := 0x47f0000000000000

/-- The model of the `_cr` program, on the word `ux`. -/
noncomputable def crW (S : Shape) (k : Mode → BitVec 32 → Binary64) (X : List (Nat × Nat))
    (m : Mode) (ux : BitVec 32) : Binary32 :=
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then cpExc m X ux (rndM m (k m ux))
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits S.wp.toNat
  else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits S.wm.toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model of the `_cr` program. -/
noncomputable def crF (S : Shape) (k : Mode → BitVec 32 → Binary64) (X : List (Nat × Nat))
    (m : Mode) (x : Binary32) : Binary32 :=
  crW S k X m (key S.even (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))

/-- The ends of the binary64 `v`, above `2^128` too. -/
noncomputable def endsO (ovf : Bool) (m : Mode) (v : Binary64) : Ends32 :=
  if ovf then
    if decide (v < f64w w128) then erfcEnds m v else endsW 0x7f7fffff#32 0x7f800000#32
  else erfcEnds m v

/-- The model of the `_in` program, on the word `ux`. -/
noncomputable def inW (S : Shape) (k : Mode → BitVec 32 → Binary64) (X : List (Nat × Nat))
    (m : Mode) (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    match S.w0 with
    | some w0 =>
      if ux &&& 0x7fffffff#32 = 0#32 then endsW w0 w0 else endsO S.ovf m (erfcZ X ux (k m ux))
    | none => endsO S.ovf m (erfcZ X ux (k m ux))
  else if ux = 0x7f800000#32 then endsW S.wp S.wp
  else if ux = 0xff800000#32 then endsW S.wm S.wm
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The model of the `_in` program. -/
noncomputable def inF (S : Shape) (k : Mode → BitVec 32 → Binary64) (X : List (Nat × Nat))
    (m : Mode) (x : Binary32) : Ends32 :=
  inW S k X m (key S.even (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))

/-! ## The programs -/

/-- `key`, on `x`. -/
def keyIR (even : Bool) : Exp [.f32] .u32 :=
  if even then .and (.bits (v# 0)) (.word 0x7fffffff#32) else .bits (v# 0)

/-- The results at `±∞` and NaN, for the `t` that a word gives. -/
def infIR {t : Ty} (S : Shape) (c : BitVec 32 → Exp [.u32, .f32] t) : Exp [.u32, .f32] t :=
  .ite (.eq (v# 0) (.word 0x7f800000#32)) (c S.wp)
    (if S.even then c 0x7fc00000#32
     else .ite (.eq (v# 0) (.word 0xff800000#32)) (c S.wm) (c 0x7fc00000#32))

/-- The `_cr` program around the kernel `K`, in the context `[ux, x]`. -/
def crIR (S : Shape) (X : List (Nat × Nat)) (H : ExHash) (K : Exp [.u32, .f32] .f64) :
    Exp [.f32] .f32 :=
  .let_ "" (keyIR S.even)
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (cpExcIR H X (.rnd K)) (infIR S fun w => .ofBits (.word w)))

/-- `endsO`, on the binary64 in front of the context. -/
def endsOIR {Γ : List Ty} (ovf : Bool) : Exp (.f64 :: Γ) (.tup [.f32, .f32]) :=
  if ovf then .ite (.lt64 (v# 0) (.f64 w128)) erfcEndsIR (endsWIR 0x7f7fffff#32 0x7f800000#32)
  else erfcEndsIR

/-- The `_in` program around the kernel `K`. -/
def inIR (S : Shape) (X : List (Nat × Nat)) (H : ExHash) (K : Exp [.u32, .f32] .f64) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "" (keyIR S.even)
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (match S.w0 with
     | some w0 => .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (endsWIR w0 w0)
        (.let_ "" (erfcZIR H X K) (endsOIR S.ovf))
     | none => .let_ "" (erfcZIR H X K) (endsOIR S.ovf))
    (infIR S fun w => endsWIR w w))

/-- The kernel program `K` computes `k`. -/
def KerIR (k : Mode → BitVec 32 → Binary64) (K : Exp [.u32, .f32] .f64) : Prop :=
  ∀ (m : Mode) (ux : BitVec 32) (x : Binary32),
    K.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = k m ux

private theorem key_ne (w : BitVec 32) : w &&& 0x7fffffff#32 ≠ 0xff800000#32 := by
  intro h
  have := congrArg (fun v : BitVec 32 => v.getLsbD 31) h
  simp at this

theorem keyIR_evalM (m : Mode) (even : Bool) (x : Binary32) :
    (keyIR even).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      key even (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := by
  cases even <;> rfl

/-- **The `_cr` program is the model.** -/
theorem crIR_runM (S : Shape) {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true)
    {k : Mode → BitVec 32 → Binary64} {K : Exp [.u32, .f32] .f64} (hK : KerIR k K)
    (name : String) (m : Mode) (x : Binary32) :
    (⟨name, crIR S X H K⟩ : Fn1).runM m x = crF S k X m x := by
  unfold Fn1.runM crIR crF crW infIR
  simp only [Exp.evalM, keyIR_evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, hK m]
  cases he : S.even
  · simp only [Bool.false_eq_true, ite_false, Exp.evalM, Env.get, decide_eq_true_eq]
    rfl
  · simp only [ite_true, Exp.evalM, key, key_ne, ite_false]
    rfl

/-- **The `_in` program is the model.** -/
theorem inIR_runM (S : Shape) {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true)
    {k : Mode → BitVec 32 → Binary64} {K : Exp [.u32, .f32] .f64} (hK : KerIR k K)
    (name : String) (m : Mode) (x : Binary32) :
    (⟨name, inIR S X H K⟩ : Fn1I).runM m x = ((inF S k X m x).1, (inF S k X m x).2.1) := by
  have hO : ∀ {Γ : List Ty} (v : Binary64) (ρ : Env Γ),
      (endsOIR S.ovf).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) =
        endsO S.ovf m v := by
    intro Γ v ρ
    unfold endsOIR endsO
    cases S.ovf <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, erfcEndsIR, erfcEnds, Exp.evalM, Env.get,
        endsWIR, endsW, F32.tail2IR_evalM]
  unfold Fn1I.runM inIR inF inW infIR
  cases hw : S.w0 <;> cases he : S.even <;>
    simp only [Exp.evalM, keyIR_evalM, Env.get, decide_eq_true_eq, erfcZIR_evalM m hok, hK m, hO,
      Bool.false_eq_true, ite_false, ite_true, endsWIR, endsW, key, key_ne]

end Mathri.Special.Ndtr
