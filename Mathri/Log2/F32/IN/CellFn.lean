/-
The interval shell of `log2f_in` and `logf_in` around any body that gives the ends on the
kernel's inputs, in every rounding mode:

    0 < x < +∞, x ≠ 1        the body's ends
    x = 1                    [+0, +0]
    x = ±0                   [-∞, -∞]
    x = +∞                   [+∞, +∞]
    otherwise (x < 0, NaN)   [NaN, NaN]

The model `l2InMF` takes the body's model; `l2InMIR_evalM` runs the program in the mode `m`. With
the body of the CellPoly kernel of `log2f_cr` or `logf_cr` (`Mathri.F32.cpTailIR`) the ends are
right in every mode (`Mathri.Log2.F32.IN.CellSpec`), and the C needs no rounding-mode guard. At
`x = 1` the kernel gives `-0` in round-down, hence the test.
-/
module

public import Mathri.Log2.F32.CR.CellPoly.Fn
public import Mathri.F32.CellIn
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR)

/-- The whole interval function around the body `body` (from the word and the value of `x`). -/
def l2InMF (body : BitVec 32 → Binary32 → Ends32) (x : Binary32) : Ends32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat then
    if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x3f800000#32 then endsW 0#32 0#32
    else body (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x
  else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (1#32).toNat then
    endsW 0xff800000#32 0xff800000#32
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
    endsW 0x7f800000#32 0x7f800000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The whole program around the body `body` (in the context `[ux, x]`), as `l2InMF`. -/
def l2InMIR (body : Exp [.u32, .f32] (.tup [.f32, .f32])) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "[lo, hi] around log(x). x = 1 is exact, [+0,")
    <| .note (.rem "+0]; x = +-0 gives -inf, +inf gives +inf,")
    <| .note (.rem "x < 0 and NaN give NaN.")
  <| .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    (.ite (.eq (v# 0) (.word 0x3f800000#32)) (endsWIR 0#32 0#32) body)
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32))
      (endsWIR 0xff800000#32 0xff800000#32)
      (.ite (.eq (v# 0) (.word 0x7f800000#32))
        (endsWIR 0x7f800000#32 0x7f800000#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32))))

theorem l2InMIR_evalM (m : Mode) {body : Exp [.u32, .f32] (.tup [.f32, .f32])}
    {bodyF : BitVec 32 → Binary32 → Ends32}
    (hb : ∀ (ux : BitVec 32) (x : Binary32),
      body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = bodyF ux x)
    (x : Binary32) :
    (l2InMIR body).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      l2InMF bodyF x := by
  unfold l2InMIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hb]
  rfl

/-! ## The kernels of `log2f_cr` and `logf_cr` -/

private theorem lcpKerEIR_evalM' (m : Mode) (W : L2Words) (C : CPWords) (ux : BitVec 32)
    (x : Binary32) :
    (lcpKerEIR W C).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      lcpKerEM m W C x := by
  simp only [lcpKerEIR, Exp.evalM, lcpKerIR_evalM]
  rfl

private theorem cpTailIR_evalM' (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : E = [] ∨ CellPoly.cpHashOK H E = true) (k : Exp [.u32, .f32] .f64) (ux : BitVec 32)
    (x : Binary32) :
    (F32.cpTailIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      F32.cpTailFM m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  rcases hok with rfl | hok
  · rfl
  · exact F32.cpTailIR_evalM m hok k ux (.cons x .nil)

/-- The interval program around the kernel `ker` of a CellPoly logarithm, with the exceptions
`E`. -/
def l2InCPFnOf (ker : Exp [.u32, .f32] .f64) (E : List (Nat × Nat)) (H : ExHash) (name : String) :
    Fn1I :=
  ⟨name, l2InMIR (F32.cpTailIR H E ker)⟩

theorem l2InCPFnOf_runM (m : Mode) {ker : Exp [.u32, .f32] .f64} {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    {E : List (Nat × Nat)} {H : ExHash} (hok : E = [] ∨ CellPoly.cpHashOK H E = true) (name : String)
    (x : Binary32) :
    (l2InCPFnOf ker E H name).runM m x =
      ((l2InMF (fun ux x => F32.cpTailFM m E ux (kerF x)) x).1,
        (l2InMF (fun ux x => F32.cpTailFM m E ux (kerF x)) x).2.1) := by
  rw [Fn1I.runM, show (l2InCPFnOf ker E H name).body = l2InMIR (F32.cpTailIR H E ker) from rfl,
    l2InMIR_evalM m (bodyF := fun ux x => F32.cpTailFM m E ux (kerF x))
      (fun ux x => by rw [cpTailIR_evalM' m hok, hk]) x]

/-- `log2f_in` around the kernel of `log2f_cr`. -/
abbrev l2InCPFn (W : L2Words) (C : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) :
    Fn1I :=
  l2InCPFnOf (lcpKerIR W C) E H name

/-- `logf_in` around the kernel of `logf_cr`. -/
abbrev lInCPFn (W : L2Words) (C : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) :
    Fn1I :=
  l2InCPFnOf (lcpKerEIR W C) E H name

theorem l2InCPFn_runM (m : Mode) (W : L2Words) (C : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ CellPoly.cpHashOK H E = true) (name : String) (x : Binary32) :
    (l2InCPFn W C E H name).runM m x =
      ((l2InMF (fun ux x => F32.cpTailFM m E ux (lcpKerM m W C x)) x).1,
        (l2InMF (fun ux x => F32.cpTailFM m E ux (lcpKerM m W C x)) x).2.1) :=
  l2InCPFnOf_runM m (lcpKerIR_evalM m W C) hok name x

theorem lInCPFn_runM (m : Mode) (W : L2Words) (C : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ CellPoly.cpHashOK H E = true) (name : String) (x : Binary32) :
    (lInCPFn W C E H name).runM m x =
      ((l2InMF (fun ux x => F32.cpTailFM m E ux (lcpKerEM m W C x)) x).1,
        (l2InMF (fun ux x => F32.cpTailFM m E ux (lcpKerEM m W C x)) x).2.1) :=
  l2InCPFnOf_runM m (lcpKerEIR_evalM' m W C) hok name x

end Mathri.Log2
