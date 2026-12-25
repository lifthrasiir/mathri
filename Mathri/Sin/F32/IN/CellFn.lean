/-
`sinf_in` and `cosf_in` on the CellPoly kernel of `sinf_cr` and `cosf_cr`
(`Mathri.Sin.F32.CR.CellPoly.Fn`), in every rounding mode:

    ux = bits(x), ax = ux & 0x7fffffff
    ax not finite     → [NaN, NaN]
    ax < 2^-12        → sinf: `F32.tinyBelowF` ([x, x] at ±0, [x⁻, x] for x > 0, [x, x⁺] for
                        x < 0); cosf: `Mathri.Cos.cosTinyF` ([1, 1] at ±0, [1⁻, 1] otherwise)
    otherwise         → the binary32 ends of the kernel's binary64 `±u·P(u²)`, or of the one listed
                        for `ux` in `E` (`Mathri.F32.cpTail2FM`)

The model is `scpInF`; `scpInFn_runM` runs the program in the mode `m`.
-/
module

public import Mathri.Sin.F32.CR.CellPoly.Fn
public import Mathri.Cos.F32.IN.Fn
public import Mathri.F32.EndsSel
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tinyBelowF tinyBelowIR)

/-- The tiny ends: `tinyBelowF` for sinf, `cosTinyF` for cosf. -/
def scpInTinyF (cos : Bool) (ux : BitVec 32) : Ends32 :=
  if cos then Mathri.Cos.cosTinyF ux else tinyBelowF ux

/-- **The model of the interval program** in the mode `m`. -/
noncomputable def scpInF (m : Mode) (cos : Bool) (W : ScpWords) (E : List (Nat × Nat))
    (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wcpTiny).toNat then scpInTinyF cos ux
    else F32.cpTail2FM m E ux (scpKerM m cos W x)
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The tiny ends, in the context `[ax, ux, x]`. -/
def scpInTinyIR (cos : Bool) : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  if cos then Mathri.Cos.cosTinyIR else tinyBelowIR

/-- The MathriIR of the interval program. -/
def scpInIR (cos : Bool) (W : ScpWords) (E : List (Nat × Nat)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "Enclosure [lo, hi] of sin x or cos x: the floats rounded down and up.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wcpTiny)))
      (.note (.rem "|x| < 2^-12: the ends are known directly.") <|
      .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (scpInTinyIR cos))
      (F32.cpTail2IR H E (scpKerIR cos W)))
    (endsWIR 0x7fc00000#32 0x7fc00000#32))

/-- The interval program. -/
def scpInFn (cos : Bool) (W : ScpWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) :
    Fn1I :=
  ⟨name, scpInIR cos W E H⟩

/-! ## The program is the model -/

private theorem scpRedIR_evalM' (m : Mode) (cos : Bool) (cs : List Nat) (ax ux : BitVec 32)
    (x : Binary32) :
    (scpRedIR cos cs).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      scpTailM m cs (scpRedM m cos x).1 ((scpRedM m cos x).2.setWidth 32 ^^^ scpSgn cos ux) := by
  cases cos <;>
  · simp only [scpRedIR, scpSgnIR, scpSgn, Exp.evalM, Env.get, scpTailIR_evalM, Bool.false_eq_true,
      ite_false, ite_true]
    rfl

private theorem scpPHIR_evalM' (m : Mode) (cos : Bool) (W : ScpWords) (ax : BitVec 32)
    (x : Binary32) :
    (scpPHIR cos W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      scpTailM m W.cs (scpPHU m cos (crPHFM m W.T0 W.T1 W.T2 W.T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1
        ((scpPHU m cos (crPHFM m W.T0 W.T1 W.T2 W.T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).2 ^^^
          scpSgn cos (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) := by
  cases cos <;>
  · simp only [scpPHIR, scpSgnIR, scpSgn, Exp.evalM, Env.get, scpTailIR_evalM, Bool.false_eq_true,
      ite_false, ite_true]
    rfl

private theorem scpKerIR_evalM' (m : Mode) (cos : Bool) (W : ScpWords) (x : Binary32) :
    (scpKerIR cos W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      scpKerM m cos W x := by
  simp only [scpKerIR, Exp.evalM, Env.get, decide_eq_true_eq, scpRedIR_evalM', scpPHIR_evalM']
  rfl

private theorem cpTailIR_evalM3 (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : E = [] ∨ cpHashOK H E = true) (k : Exp [.u32, .f32] .f64) (ux : BitVec 32)
    (x : Binary32) :
    (F32.cpTail2IR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      F32.cpTail2FM m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  rcases hok with rfl | hok
  · rfl
  · exact F32.cpTail2IR_evalM m hok k ux (.cons x .nil)

/-- **The interval program in the mode `m` is the model.** -/
theorem scpInFn_runM (m : Mode) (cos : Bool) (W : ScpWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ cpHashOK H E = true) (name : String) (x : Binary32) :
    (scpInFn cos W E H name).runM m x = ((scpInF m cos W E x).1, (scpInF m cos W E x).2.1) := by
  unfold scpInFn Fn1I.runM scpInIR scpInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpTailIR_evalM3 m hok, scpKerIR_evalM']
  cases cos <;>
  · simp only [scpInTinyIR, scpInTinyF, Mathri.Cos.cosTinyIR, Mathri.Cos.cosTinyF, tinyBelowIR,
      tinyBelowF, endsWIR, endsW, Exp.evalM, Env.get, decide_eq_true_eq, Bool.false_eq_true,
      ite_true, ite_false]

end Mathri.Sin
