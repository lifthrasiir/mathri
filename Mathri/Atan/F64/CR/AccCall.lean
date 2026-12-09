/-
The accurate paths of the binary64 `atan_cr`, `asin_cr` and `acos_cr` as the programs the fast
paths call (`Mathri.Atan.ArcAccIR`), and the promise they keep on the inputs that reach them:
`RN(f x)` (axioms `Mathri.TMD.atan_tmd`, `asin_tmd`, `acos_tmd`).
-/
import Mathri.Atan.F64.CR.AccSpec
import Mathri.Atan.F64.CR.FnRun
import Mathri.Atan.F64.CR.LinAsin
import Mathri.Atan.F64.CR.LinAtan
import Mathri.Atan.F64.CR.LinPreSin

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A cold call on the word on top of the context computes its body on that word alone. Stated
for any body, so that the kernel never unfolds the accurate path itself. -/
theorem arc_call_ir (name : String) (h : Inline) (body : Exp [.u64] .f64) :
    ArcAccIR (fun Γ => Exp.call (ps := [.u64]) (Γ := .u64 :: Γ) name h body (.tcons (.var .zero) .tnil))
      (fun w => body.evalP a64Pool (.cons w .nil)) :=
  fun _ _ _ => rfl

/-- What `atanAccCall` computes, as a function of the word. -/
def atanAccF (D : ArcAccData) (w : BitVec 64) : Binary64 := (atanAccIR D [.u64]).evalP a64Pool (.cons w .nil)

/-- What `asinAccCall` computes. -/
def asinAccF (D : ArcAccData) (w : BitVec 64) : Binary64 := (asinAccIR D [.u64]).evalP a64Pool (.cons w .nil)

/-- What `acosAccCall` computes. -/
def acosAccF (D : ArcAccData) (w : BitVec 64) : Binary64 := (acosAccIR D [.u64]).evalP a64Pool (.cons w .nil)

theorem atanAccCall_ir (D : ArcAccData) : ArcAccIR (atanAccCall D) (atanAccF D) :=
  arc_call_ir _ _ _

theorem asinAccCall_ir (D : ArcAccData) : ArcAccIR (asinAccCall D) (asinAccF D) :=
  arc_call_ir _ _ _

theorem acosAccCall_ir (D : ArcAccData) : ArcAccIR (acosAccCall D) (acosAccF D) :=
  arc_call_ir _ _ _

theorem bits64_toNat (x : Binary64) : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

theorem atanAccF_spec {D : ArcAccData} (hI : ArcAccInst D) (hL : ArcLinOK D = true) (x : Binary64)
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 54) :
    Fin64 (atanAccF D (bits64 x)) ∧ val (atanAccF D (bits64 x)) = Model.roundAt fmt (Real.arctan (val x)) := by
  have h := atanAccIR_eval a64Pool hL _ (word_cons_zero .nil (bits64 x)) (by rw [bits64_toNat]; exact arcPreAtan_of hI hx hlo hhi)
  rw [atanAccF, h, bits64_toNat]
  exact atanAcc_spec hI hx hlo hhi

theorem asinAccF_spec {D : ArcAccData} (hI : ArcAccInst D) (hL : ArcLinOK D = true) (x : Binary64)
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (hhi : |val x| < 1) :
    Fin64 (asinAccF D (bits64 x)) ∧ val (asinAccF D (bits64 x)) = Model.roundAt fmt (Real.arcsin (val x)) := by
  have h := asinAccIR_eval a64Pool hL _ (word_cons_zero .nil (bits64 x)) (by rw [bits64_toNat]; exact arcPreAsin_of hI hx hlo hhi)
  rw [asinAccF, h, bits64_toNat]
  exact asinAcc_spec hI hx hlo hhi

theorem acosAccF_spec {D : ArcAccData} (hI : ArcAccInst D) (hL : ArcLinOK D = true) (x : Binary64)
    (hx : Fin64 x) (hlo : 1 / 2 ^ 55 ≤ |val x|) (hhi : |val x| < 1) :
    Fin64 (acosAccF D (bits64 x)) ∧ val (acosAccF D (bits64 x)) = Model.roundAt fmt (Real.arccos (val x)) := by
  have h := acosAccIR_eval a64Pool hL _ (word_cons_zero .nil (bits64 x)) (by rw [bits64_toNat]; exact arcPreAcos_of hI hx hlo hhi)
  rw [acosAccF, h, bits64_toNat]
  exact acosAcc_spec hI hx hlo hhi

end Mathri.Atan
