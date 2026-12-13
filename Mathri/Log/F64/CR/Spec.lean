/-
The binary64 `log`'s `cr` (`Mathri.Log.F64.Fn`) is correctly rounded, given its accurate path.

When the two ends of Ziv's test round alike, `Mathri.Log.lnZiv` makes the fast result `RN(log x)`;
otherwise the accurate path runs on the word that `log2`'s would get, and `LnAccSpec` says what it
must give.
-/
module

public import Mathri.Log.F64.Spec
public import Mathri.F64.Bits
public import Mathri.Log.Spec
public import Mathri.Log2.F64.Kernel
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the accurate path promises, on the word that `cr` passes it. -/
def LnAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 0 < val x →
    Fin64 (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) ∧
      val (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) =
        Model.roundAt fmt (Real.log (val x))

/-- Two binary64 numbers with the same word are equal. -/
theorem eq_of_xor {a b : Binary64}
    (h : ¬ 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)).toNat) : a = b := by
  have hx : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)) = 0 :=
    BitVec.eq_of_toNat_eq (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
  have h1 := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 hx)
  simp only [BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (toNatBits_lt64 _), Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h1
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b, h1]

/-- **`cr`'s main path is correctly rounded.** -/
private theorem lnCRMainF_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : LnAccSpec acc) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (lnCRMainF W acc x) ∧ val (lnCRMainF W acc x) = Model.roundAt fmt (Real.log (val x)) := by
  obtain ⟨fh, fl, hrel, hlr, hy0⟩ := l64Main_spec hI hx hpos
  have hy1 := abs_logb2_le64 hx hpos
  unfold lnCRMainF
  dsimp only
  split_ifs with hb
  · exact hA x hx hpos
  · rw [Mathri.Real.log_eq_logb2]
    exact lnZiv fh fl hrel hlr hy0 hy1 (eq_of_xor hb)

/-- **`cr` is correctly rounded.** -/
private theorem lnCRF_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : LnAccSpec acc) : LogSpec64CR (lnCRF W acc) := by
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  unfold lnCRF
  rw [l64Shell_pos _ hx hpos]
  exact lnCRMainF_spec hI hA hx hpos

/-- **`cr` as a program is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem lnCRFn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : LnAccSpec accF) (name : String) :
    LogSpec64CR (lnCRFn W acc name).run := by
  rw [show (lnCRFn W acc name).run = lnCRF W accF from funext (lnCRFn_run W hacc name)]
  exact lnCRF_spec hI hA

end Mathri.Log
