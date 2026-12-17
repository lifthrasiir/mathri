/-
The binary64 `log10`'s `cr` (`Mathri.Log10.F64.Fn`) is correctly rounded, given its accurate path.

When the two ends of Ziv's test round alike, `Mathri.Log10.lgZiv` makes the fast result `RN(log10 x)`;
otherwise the accurate path runs on the word that `log2`'s would get, and `LgAccSpec` says what it
must give.
-/
module

public import Mathri.Log10.F64.Spec
public import Mathri.F64.Bits
public import Mathri.Log10.Spec
public import Mathri.Log2.F64.Kernel
import Mathri.Log2.F64.Spec
import Mathri.Log10.Real

@[expose] public section

namespace Mathri.Log10

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the accurate path promises, on the word that `cr` passes it. -/
def LgAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 0 < val x →
    Fin64 (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) ∧
      val (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) =
        Model.roundAt fmt (Real.logb 10 (val x))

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
private theorem lgCRMainF_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : LgAccSpec acc) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (lgCRMainF W acc x) ∧ val (lgCRMainF W acc x) = Model.roundAt fmt (Real.logb 10 (val x)) := by
  obtain ⟨fh, fl, hrel, hlr, hy0⟩ := l64Main_spec hI hx hpos
  have hy1 := abs_logb2_le64 hx hpos
  unfold lgCRMainF
  dsimp only
  split_ifs with hp hb
  · exact lgPow_hit_round hx hpos hp
  · exact hA x hx hpos
  · rw [Mathri.Log10.logb10_eq]
    exact lgZiv fh fl hrel hlr hy0 hy1 (eq_of_xor hb)

/-- **`cr` is correctly rounded.** -/
private theorem lgCRF_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : LgAccSpec acc) : Log10Spec64CR (lgCRF W acc) := by
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  unfold lgCRF
  rw [l64Shell_pos _ hx hpos]
  exact lgCRMainF_spec hI hA hx hpos

/-- **`cr` as a program is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem lgCRFn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : LgAccSpec accF) (name : String) :
    Log10Spec64CR (lgCRFn W acc name).run := by
  rw [show (lgCRFn W acc name).run = lgCRF W accF from funext (lgCRFn_run W hacc name)]
  exact lgCRF_spec hI hA

end Mathri.Log10
