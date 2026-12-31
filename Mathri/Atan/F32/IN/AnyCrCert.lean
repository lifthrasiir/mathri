/-
The kernel's checks for `Mathri.Atan.F32.IN.AnyCr`: the hard cases of `mathri_<f>_cr`'s axioms in
every mode, and the inputs whose ends are constants.
-/
module

public import Mathri.Atan.F32.IN.Inst
public import Mathri.Atan.F32.CR.CellPoly.SqRun
public import Mathri.Atan.F32.CR.CellPoly.AsinGen
public import Mathri.Atan.F32.CR.CellPoly.AcosGen

@[expose] public section

namespace Mathri.Atan.F32.IN.AnyCrCert

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.F64 Mathri.CellPoly Mathri.Atan

/-- The listed `|x|` of `asinf`'s axiom, the exceptions apart: the kernel in the mode `m` rounds
down and up as the cell does. -/
def asinNearUD (nf : Bool) (m : Mode) : Bool :=
  Mathri.TMD.asinfCellNear.all fun p => asinSkip CR.CellPoly.AsinGen.E p.1 ||
    (acpInCellM .down p.2 (asqAsinKerM nf m (BitVec.ofNat 32 p.1)) &&
      acpInCellM .up p.2 (asqAsinKerM nf m (BitVec.ofNat 32 p.1)))

def acosNearUD (m : Mode) : Bool :=
  Mathri.TMD.acosfCellNear.all fun p => (CR.CellPoly.AcosGen.E.map Prod.fst).contains p.1 ||
    p.1 == 0xbc406ccd ||
    (acpInCellM .down p.2
        (asqAcosKerM true m (BitVec.ofNat 32 p.1)) &&
      acpInCellM .up p.2
        (asqAcosKerM true m (BitVec.ofNat 32 p.1)))

set_option maxRecDepth 100000 in
/-- Down and up rounding of the kernel at every listed `|x|`, in every mode. -/
theorem asin_nearUD (nf : Bool) (m : Mode) : asinNearUD nf m = true := by
  cases nf <;> cases m <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 900000 in
theorem acos_nearUD (m : Mode) : acosNearUD m = true := by
  cases m <;> decide +kernel

set_option maxRecDepth 100000 in
/-- The words whose ends `AnyCr` gives as constants, with those of round-to-nearest. -/
theorem asin_consts :
    ([(0x3f083a1a, 0x3f0fa5b2, 0x3f0fa5b3), (0xbf083a1a, 0xbf0fa5b3, 0xbf0fa5b2),
      (0x3f800000, 0x3fc90fda, 0x3fc90fdb), (0xbf800000, 0xbfc90fdb, 0xbfc90fda)] :
      List (ℕ × ℕ × ℕ)).all (fun p =>
        ExecFloat.Binary.toNatBits (Mathri.Atan.asinInF Mathri.Atan.F32.Data.W Mathri.Atan.F32.IN.Inst.asinEx
          (ExecFloat.Binary.ofNatBits p.1)).1 == p.2.1 &&
        ExecFloat.Binary.toNatBits (Mathri.Atan.asinInF Mathri.Atan.F32.Data.W Mathri.Atan.F32.IN.Inst.asinEx
          (ExecFloat.Binary.ofNatBits p.1)).2.1 == p.2.2) = true := by
  float_decide []

set_option maxRecDepth 100000 in
theorem acos_consts :
    ([(0, 0x3fc90fda, 0x3fc90fdb), (0x80000000, 0x3fc90fda, 0x3fc90fdb),
      (0x328885a3, 0x3fc90fda, 0x3fc90fdb), (0x39826222, 0x3fc907b4, 0x3fc907b5),
      (0xbc406ccd, 0x3fca90b6, 0x3fca90b7), (0x3f800000, 0, 0), (0xbf800000, 0x40490fda, 0x40490fdb)] :
      List (ℕ × ℕ × ℕ)).all (fun p =>
        ExecFloat.Binary.toNatBits (Mathri.Atan.acosInF Mathri.Atan.F32.Data.W Mathri.Atan.F32.IN.Inst.acosEx
          (ExecFloat.Binary.ofNatBits p.1)).1 == p.2.1 &&
        ExecFloat.Binary.toNatBits (Mathri.Atan.acosInF Mathri.Atan.F32.Data.W Mathri.Atan.F32.IN.Inst.acosEx
          (ExecFloat.Binary.ofNatBits p.1)).2.1 == p.2.2) = true := by
  float_decide []

end Mathri.Atan.F32.IN.AnyCrCert
