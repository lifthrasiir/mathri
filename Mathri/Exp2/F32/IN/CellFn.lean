/-
The interval shell of `exp2f_in` and `expf_in` (`Mathri.Exp2.F32.IN.Fn`) around any body that
gives the ends on the kernel's inputs, in every rounding mode:

    x not finite             → [+∞, +∞], [+0, +0] for -∞, [NaN, NaN]
    x ≥ hi                   → [largest finite, +∞]
    x < lo                   → [+0, 2^-149]
    |x| < 2^-24              → [1, 1] for ±0, [1, 1 + 2^-23] for x > 0, [1 - 2^-24, 1] for x < 0
    otherwise                → the body's ends

The model `e2InMF` takes the body's model; `e2InMIR_evalM` runs the program in the mode `m`.
With the body of a CellPoly kernel (`Mathri.F32.cpTailIR`) the ends are right in every mode
(`Mathri.Exp2.F32.IN.CellSpec`), and the C needs no rounding-mode guard.
-/
module

public import Mathri.Exp2.F32.IN.Spec
public import Mathri.Exp2.F32.CR.Fn
public import Mathri.F32.CellIn
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR)

/-- The whole interval function around the body `body` (from the word and the value of `x`). -/
def e2InMF (hi lo : Nat) (body : BitVec 32 → Binary32 → Ends32) (x : Binary32) : Ends32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits hi : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits lo : Binary32) then endsW 0#32 1#32
      else if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x33800000 : Binary32) then
        e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      else body (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x
    else endsW 0x7f7fffff#32 0x7f800000#32
  else
    if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
      endsW 0x7f800000#32 0x7f800000#32
    else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0xff800000#32 then endsW 0#32 0#32
    else endsW 0x7fc00000#32 0x7fc00000#32

/-- The whole program around the body `body` (in the context `[ux, x]`), as `e2InMF`. -/
def e2InMIR (hi lo : Nat) (body : Exp [.u32, .f32] (.tup [.f32, .f32])) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "Interval version of 2^x: overflow, underflow and special") <|
    .note (.rem "values give fixed ends; |x| < 2^-24 the ends around 1.") <|
    .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (v# 1) (.f32 hi))
      (.ite (.lt (v# 1) (.f32 lo)) (endsWIR 0#32 1#32)
        (.ite (.lt (.abs (v# 1)) (.f32 0x33800000)) e2TinyIR body))
      (endsWIR 0x7f7fffff#32 0x7f800000#32))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (endsWIR 0x7f800000#32 0x7f800000#32)
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (endsWIR 0#32 0#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32))))

private theorem e2TinyIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    e2TinyIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2TinyF ux := by
  simp only [e2TinyIR, e2TinyF, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

theorem e2InMIR_evalM (m : Mode) (hi lo : Nat) {body : Exp [.u32, .f32] (.tup [.f32, .f32])}
    {bodyF : BitVec 32 → Binary32 → Ends32}
    (hb : ∀ (ux : BitVec 32) (x : Binary32),
      body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = bodyF ux x)
    (x : Binary32) :
    (e2InMIR hi lo body).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      e2InMF hi lo bodyF x := by
  unfold e2InMIR
  simp only [Exp.evalM, Env.get, e2TinyIR_evalM, decide_eq_true_eq, hb]
  rfl

/-! ## `exp2f_in` on the kernel of `exp2f_cr` -/

/-- The body: the ends of the kernel of `W`, or of the binary64 listed in `E`. -/
def e2InCPBody (W : E2Words) (E : List (Nat × Nat)) (H : ExHash) :
    Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  F32.cpTailIR H E (e2KerIR W)

private theorem e2KerIR_evalM'' (m : Mode) (W : E2Words) (ux : BitVec 32) (x : Binary32) :
    (e2KerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2KerM m W x := by
  simp only [e2KerIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

theorem e2InCPBody_evalM (m : Mode) (W : E2Words) {E : List (Nat × Nat)} {H : ExHash}
    (hok : CellPoly.cpHashOK H E = true) (ux : BitVec 32) (x : Binary32) :
    (e2InCPBody W E H).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      F32.cpTailFM m E ux (e2KerM m W x) := by
  rw [e2InCPBody, F32.cpTailIR_evalM m hok, e2KerIR_evalM'']

/-- The interval program around the kernel of `W` of `exp2f_cr`, with the exceptions `E`. -/
def e2InCPFn (W : E2Words) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, e2InMIR wHi32 wLoI32 (e2InCPBody W E H)⟩

theorem e2InCPFn_runM (m : Mode) (W : E2Words) {E : List (Nat × Nat)} {H : ExHash}
    (hok : CellPoly.cpHashOK H E = true) (name : String) (x : Binary32) :
    (e2InCPFn W E H name).runM m x =
      ((e2InMF wHi32 wLoI32 (fun ux x => F32.cpTailFM m E ux (e2KerM m W x)) x).1,
        (e2InMF wHi32 wLoI32 (fun ux x => F32.cpTailFM m E ux (e2KerM m W x)) x).2.1) := by
  rw [Fn1I.runM, show (e2InCPFn W E H name).body = e2InMIR wHi32 wLoI32 (e2InCPBody W E H) from rfl,
    e2InMIR_evalM m wHi32 wLoI32 (e2InCPBody_evalM m W hok) x]

end Mathri.Exp2
