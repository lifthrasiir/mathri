/-
`tanpif_in` on the CellPoly kernels of `tanpif_cr` (`Mathri.Pi.F32.CR.CellPoly.TanFn`), in every
rounding mode: the program of `tanpif_cr` with ends in place of each rounding.

    ux listed in E      → the binary32 ends (`Mathri.F32.tail2FM`) of its binary64 `z`
    0 < ax < 2^-29      → the ends of `x·π₆₄`
    ax < 2^24           → the reductions `rs`, `rc` and the sign words of `sinpi`, `cospi`:
                          0 < rs, 0 < rc: rs = rc (an odd multiple of 1/4): [±1, ±1],
                                          else the ends of `±ker(rs)/ker(rc)`;
                          rc = 0: [±∞, ±∞];  rs = 0: [±0, ±0]
    larger finite       → [±0, ±0] with the sign of x
    NaN, ±∞             → [NaN, NaN]

The model is `ptInTanF`; `ptInTanFn_runM` runs the program in the mode `m`.
-/
module

public import Mathri.Pi.F32.IN.CellFn
public import Mathri.Pi.F32.CR.CellPoly.TanFn

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR)

/-! ## The model -/

/-- The reduced branch. -/
def ptBranchIn (m : Mode) (P : PCPoly) (rs rc : Binary64) (sgS sgC : BitVec 32) : Ends32 :=
  if (ExecFloat.Binary.ofNatBits 0 : Binary64) < rs then
    if (ExecFloat.Binary.ofNatBits 0 : Binary64) < rc then
      if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits rs) =
          BitVec.ofNat 64 (ExecFloat.Binary.toNatBits rc) then pcBoth (pcOne (sgS ^^^ sgC))
      else F32.tail2FM m (pcSigned (sgS ^^^ sgC) (ptQuot m P rs rc))
    else pcBoth (ptSpecial true sgS)
  else pcBoth (ptSpecial false sgS)

/-- `tanpi` in the mode `m`, without the exceptions. -/
def ptInTanC (m : Mode) (P : PCPoly) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x30ffffff#32).toNat then
    F32.tail2FM m (mul64M m (extM m x) (f64w wPCPi))
  else if (ux &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat then
    ptBranchIn m P (pcRS m x) (pcRC m x) (pcSgS m x ux) (pcSgC m x)
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    pcBoth (ptSpecial false (ux >>> 31))
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- **The model of `tanpif_in`** in the mode `m`. -/
def ptInTanF (m : Mode) (P : PCPoly) (E : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  pcExcIn m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ptInTanC m P x)

/-! ## The MathriIR -/

/-- The reduced branch on `sgC`, `sgS`, `rc`, `rs` (variables 0 to 3). -/
def ptBranchInIR {Γ : List Ty} (P : PCPoly) :
    Exp (.u32 :: .u32 :: .f64 :: .f64 :: Γ) (.tup [.f32, .f32]) :=
  .ite (.lt64 (.f64 0) (v# 3))
    (.ite (.lt64 (.f64 0) (v# 2))
      (.ite (.eq (.bits64 (v# 3)) (.bits64 (v# 2)))
        (.note (.rem "rs = rc (|x| an odd multiple of 1/4): tanpi is exactly +-1.") <|
          pcBothIR (.ite (.eq (.xor (v# 1) (v# 0)) (.word 1#32)) (.f32 0xbf800000)
            (.f32 0x3f800000)))
        (.note (.rem "y = +-ker(rs)/ker(rc) (sine over cosine) in binary64, then both ends.") <|
          .let_ "y" (.let_ "q" (.div64 (ptKerIR P (v# 3) (v# 4)) (ptKerIR P (v# 2) (v# 3)))
            (.ite (.eq (.xor (v# 2) (v# 1)) (.word 1#32)) (.neg64 (v# 0)) (v# 0)))
          F32.tail2IR))
      (.note (.rem "rc = 0: a pole, [+-inf, +-inf].") <|
        pcBothIR (.ofBits (.or (.word 0x7f800000#32) (.shl (v# 1) 31)))))
    (.note (.rem "rs = 0: a zero of tanpi, [+-0, +-0].") <|
      pcBothIR (.ofBits (.shl (v# 1) 31)))

/-- `ptInTanC` on `ux` and `x`. -/
def ptInTanCIR (P : PCPoly) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x30ffffff#32))
      (.note (.rem "0 < |x| < 2^-29: the ends of x*pi.") <|
        .let_ "y" (.mul64 (.ext (v# 2)) (.f64 wPCPi)) F32.tail2IR)
      (.ite (.ult (v# 0) (.word 0x4b800000#32))
        (pcRedInIR
          (.note (.rem "v = 1/2 - |u|; the reduced arguments of the sine (rs = 1/2 - |v|) and the") <|
            .note (.rem "cosine (rc = |v|), and their sign words sgS and sgC (1: negative).") <|
          .let_ "v" (.sub64 (.f64 wPCHalf) (pcAbsIR (v# 0)))
            (.let_ "rs" (.sub64 (.f64 wPCHalf) (pcAbsIR (v# 0)))
              (.let_ "rc" (pcAbsIR (v# 1))
                (.let_ "sgS" (.xor (.xor (.shr (v# 7) 31)
                    (.and (.trunc (.bits64 (v# 4))) (.word 1#32)))
                    (.ite (.lt64 (v# 3) (.f64 0)) (.word 1#32) (.word 0#32)))
                  (.let_ "sgC" (.xor (.and (.trunc (.bits64 (v# 5))) (.word 1#32))
                      (.ite (.lt64 (v# 3) (.f64 0)) (.word 1#32) (.word 0#32)))
                    (ptBranchInIR P)))))))
        (.ite (.ult (v# 0) (.word 0x7f800000#32))
          (.note (.rem "\n|x| >= 2^24 is an even integer: [+-0, +-0], with the sign of x.") <|
            pcBothIR (.ofBits (.shl (.shr (v# 1) 31) 31)))
          (.note (.rem "x is NaN or infinity: [NaN, NaN].")
              (endsWIR 0x7fc00000#32 0x7fc00000#32))))))

/-- The program. -/
def ptInTanFn (P : PCPoly) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, .let_ "ux" (.bits (v# 0)) (pcExcInIR H E (ptInTanCIR P))⟩

/-! ## The program is the model -/

private theorem ptInTanCIR_evalM (m : Mode) (P : PCPoly) (x : Binary32) :
    (ptInTanCIR P).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      ptInTanC m P x := by
  unfold ptInTanCIR ptInTanC pcRedInIR ptBranchInIR ptBranchIn ptKerIR ptQuot ptSpecial pcAbsIR
    pcBothIR pcBoth pcKer pcRS pcRC pcSgS pcSgC pcV pcU pcS pcA pcPar pcSigned pcAbs pcOne
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, pcHornerIR_evalM, F32.tail2IR_evalM]
  rfl

/-- **`tanpif_in` in the mode `m` is the model.** -/
theorem ptInTanFn_runM (m : Mode) (P : PCPoly) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (ptInTanFn P E H name).runM m x = ((ptInTanF m P E x).1, (ptInTanF m P E x).2.1) := by
  unfold ptInTanFn Fn1I.runM ptInTanF
  simp only [Exp.evalM, Env.get, pcExcInIR_evalM m hok, ptInTanCIR_evalM]

end Mathri.Pi
