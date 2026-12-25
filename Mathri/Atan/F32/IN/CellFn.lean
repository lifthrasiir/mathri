/-
The interval shell of `atanf_in` around any body that gives the ends for `|x| ≥ 2^-12`, in every
rounding mode (`atInMF`, `atInMIR`):

    ux = bits(x); ax = ux & 0x7fffffff
    ax = +∞                  [RD(±π/2), RU(±π/2)] (`atanInfF`)
    |x| < 2^-12              [x⁻, x] for x > 0 (`tinyBelowF`: integer steps, the same in any mode)
    |x| finite               the body's ends
    otherwise (NaN)          [NaN, NaN]

With the body of the CellPoly kernel of `atanf_cr`, signed (`Mathri.F32.cpTail2IR` over
`Mathri.Atan.acpSgnIR (Mathri.Atan.acpKerIR W)`), the ends are right in every mode
(`Mathri.Atan.F32.IN.CellSpec`), and the C needs no rounding-mode guard.
-/
module

public import Mathri.Atan.F32.IN.Fn
public import Mathri.Atan.F32.CR.CellPoly.Fn
public import Mathri.F32.EndsSel
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tinyBelowF tinyBelowIR wordOf)

/-- The whole interval function around the body `body` (from the word and the value of `x`). -/
def atInMF (body : BitVec 32 → Binary32 → Ends32) (x : Binary32) : Ends32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then tinyBelowF (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then body (wordOf x) x
  else if (wordOf x &&& 0x7fffffff#32) = 0x7f800000#32 then atanInfF (wordOf x)
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The whole program around the body `body` (in the context `[ux, x]`), as `atInMF`. -/
def atInMIR (body : Exp [.u32, .f32] (.tup [.f32, .f32])) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "atanf_in, bounds of atan(x) rounded down and up: a tiny x gives x and its
      neighbour toward zero; +-inf the two neighbours of +-pi/2; NaN gives NaN for both.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) tinyBelowIR)
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) body
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
        (.ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR 0x3fc90fda#32 0x3fc90fdb#32)
          (endsWIR 0xbfc90fdb#32 0xbfc90fda#32))
        (endsWIR 0x7fc00000#32 0x7fc00000#32))))

theorem atInMIR_evalM (m : Mode) {body : Exp [.u32, .f32] (.tup [.f32, .f32])}
    {bodyF : BitVec 32 → Binary32 → Ends32}
    (hb : ∀ (ux : BitVec 32) (x : Binary32),
      body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = bodyF ux x)
    (x : Binary32) :
    (atInMIR body).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      atInMF bodyF x := by
  unfold atInMIR atInMF atanInfF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hb, tinyBelowIR, tinyBelowF, endsWIR, endsW]

/-! ## The kernel of `atanf_cr` -/

private theorem acpKerIR_evalM' (m : Mode) (W : ACPWords) (ux : BitVec 32) (x : Binary32) :
    (acpKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = acpKerM m W (ux &&& 0x7fffffff#32) := by
  simp only [acpKerIR, acpIdxIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold acpKerM acpRedM acpPolyM acpTab acpIdx
  split_ifs <;> rfl

private theorem acpSgnKerIR_evalM (m : Mode) (W : ACPWords) (ux : BitVec 32) (x : Binary32) :
    (acpSgnIR (acpKerIR W)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = acpSgn ux (acpKerM m W (ux &&& 0x7fffffff#32)) := by
  simp only [acpSgnIR, Exp.evalM, Env.get, decide_eq_true_eq, acpKerIR_evalM']
  unfold acpSgn
  rfl

/-- `atanf_in` around the kernel of `atanf_cr`, signed, with the listed inputs `E` (by the word of
`x`). -/
def atInCPFn (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, atInMIR (F32.cpTail2IR H E (acpSgnIR (acpKerIR W)))⟩

theorem atInCPFn_runM (m : Mode) (W : ACPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : CellPoly.cpHashOK H E = true) (name : String) (x : Binary32) :
    (atInCPFn W E H name).runM m x =
      ((atInMF (fun ux _ => F32.cpTail2FM m E ux (acpSgn ux (acpKerM m W (ux &&& 0x7fffffff#32)))) x).1,
        (atInMF (fun ux _ => F32.cpTail2FM m E ux
          (acpSgn ux (acpKerM m W (ux &&& 0x7fffffff#32)))) x).2.1) := by
  rw [Fn1I.runM, show (atInCPFn W E H name).body =
      atInMIR (F32.cpTail2IR H E (acpSgnIR (acpKerIR W))) from rfl,
    atInMIR_evalM m (bodyF := fun ux _ => F32.cpTail2FM m E ux
        (acpSgn ux (acpKerM m W (ux &&& 0x7fffffff#32))))
      (fun ux x => by rw [F32.cpTail2IR_evalM m hok, acpSgnKerIR_evalM]) x]

end Mathri.Atan
