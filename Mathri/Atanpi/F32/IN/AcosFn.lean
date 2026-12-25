/-
`mathri_acospif_in` (docs/acospif.md): the strict enclosure of `acospi x = arccos(x)/π` in every
rounding mode, as a MathriIR program and its Lean model. It runs the kernel of `mathri_acospif_cr`
(`Mathri.Atanpi.aqpKerM`) with its exceptions, and takes the binary32 ends of the result
(`Mathri.F32.cpTail2IR`):

    ux = bits(x), ax = ux & 0x7fffffff
    2^-25 ≤ ax < 1                              the ends of the kernel (or of the listed binary64)
    0 < ax < 2^-25                              the ends of `1/2 - 2^-28` (x > 0) or `1/2 + 2^-27`
    ax = 0                                      [1/2, 1/2]
    x = 1, x = -1                               [+0, +0], [1, 1]
    otherwise (|x| > 1, ±∞, NaN)                [NaN, NaN]

Below `2^-25`, `acospi x` lies within `2^-26` of `1/2`, in the cell of the 25-bit grid next to `1/2`
on that side, which holds the binary64 chosen.
-/
module

public import Mathri.Atanpi.F32.IN.Fn
public import Mathri.Atanpi.F32.CR.AcosFn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tail2FM tail2IR wordOf)

/-- `mathri_acospif_in` in the mode `m`. -/
noncomputable def aqpInF (m : Mode) (W : ACPWords) (Tn : List (BitVec 64)) (E : List (Nat × Nat))
    (x : Binary32) : Ends32 :=
  let ux := wordOf x
  if ((ux &&& 0x7fffffff#32) - 0x33000000#32).toNat < (0x0c800000#32).toNat then
    F32.cpTail2FM m E ux (aqpKerM m W Tn ux)
  else if (ux &&& 0x7fffffff#32).toNat < (0x33000000#32).toNat then
    if (ux &&& 0x7fffffff#32) = 0#32 then endsW 0x3f000000#32 0x3f000000#32
    else tail2FM m (f64w (if ux.toNat < (0x80000000#32).toNat then wAtpHalfLo else wAqpHalfHi))
  else if (ux &&& 0x7fffffff#32) = 0x3f800000#32 then atpPmF ux 0#32 0x3f800000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The MathriIR of `mathri_acospif_in`. -/
def aqpInIR (W : ACPWords) (Tn : List (BitVec 64)) (E : List (Nat × Nat)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ux" (.note (.rem "Ends of acos(x)/pi.") (.bits (v# 0)))
  (.note (.rem "2^-25 <= |x| < 1: the ends of the kernel value.") <|
  .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x33000000#32))
      (.word 0x0c800000#32))
    (F32.cpTail2IR H E (.mul64 (acosKerCPIR W Tn) (.f64 wAtpInvPi)))
    (.note (.rem "|x| < 2^-25: [1/2, 1/2] at 0, else the ends of a double beside 1/2.") <|
      .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x33000000#32))
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
        (endsWIR 0x3f000000#32 0x3f000000#32)
        (.let_ "y" (.ite (.ult (v# 0) (.word 0x80000000#32)) (.f64 wAtpHalfLo) (.f64 wAqpHalfHi))
          tail2IR))
      (.note (.rem "+1 gives [0, 0], -1 gives [1, 1]; |x| > 1, infinities and NaN give NaN.") <|
        .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
        (atpPmIR 0#32 0x3f800000#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32))))

/-- The program. -/
def aqpInFn (W : ACPWords) (Tn : List (BitVec 64)) (E : List (Nat × Nat)) (H : ExHash)
    (name : String) : Fn1I :=
  ⟨name, aqpInIR W Tn E H⟩

theorem aqpInFn_runM (m : Mode) (W : ACPWords) (Tn : List (BitVec 64)) {E : List (Nat × Nat)}
    {H : ExHash} (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (aqpInFn W Tn E H name).runM m x = ((aqpInF m W Tn E x).1, (aqpInF m W Tn E x).2.1) := by
  unfold aqpInFn Fn1I.runM aqpInIR aqpInF aqpKerM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.cpTail2IR_evalM m hok,
    acosKerCPIR_evalM', atpPmIR, atpPmF, endsWIR, endsW, F32.tail2IR_evalM]
  split_ifs <;> rfl

end Mathri.Atanpi
