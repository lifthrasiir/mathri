/-
The `cvt` node: a 64-bit word read as a signed integer and rounded to binary32.
-/
module

public import Mathri.F32.Ops
public import Mathri.F32.Bits
public import Mathri.IR

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open FloatLib.Numerics.Representations

/-- The meaning of `cvt`. -/
def cvtF (a : BitVec 64) : Binary32 :=
  ExecFloat.Binary.ofModel (ExecDType.convertFromInt FloatFormat.binary32 (⟨a⟩ : FixedInt 64) .nearest)

/-- `cvt` is finite and the nearest-even rounding of the signed integer. -/
theorem cvt_spec (a : BitVec 64) :
    Fin32 (cvtF a) ∧ val (cvtF a) = Model.roundAt fmt (a.toInt : ℝ) := by
  have hfin : Model.isFinite (ExecDType.convertFromInt FloatFormat.binary32
      (⟨a⟩ : FixedInt 64) .nearest) = true := by
    let n := FixedInt.toInt (⟨a⟩ : FixedInt 64)
    simp only [ExecDType.convertFromInt]
    simp only [ExecDType.Internal.Status.convertFromInt]
    change Model.isFinite
      (Model.Internal.Directed.roundDyadic FloatFormat.binary32 .nearest
        ({ negative := decide (n < 0), significand := n.natAbs, exponent := 0 } :
          FloatLib.Numerics.Dyadic)) = true
    simp only [Model.Internal.Directed.roundDyadic]
    apply Model.isFinite_roundDyadic_of_isIEEE_of_abs_toReal_le_posMaxFinite _ fmt_ieee
    have hn : |(n : ℝ)| ≤ 2 ^ 63 := by
      have h1 := BitVec.toInt_lt (x := a)
      have h2 := BitVec.le_toInt (x := a)
      have : |n| ≤ 2 ^ 63 := by
        change |a.toInt| ≤ _; rw [abs_le]; constructor <;> push_cast at h1 h2 <;> omega
      rw [← Int.cast_abs]; exact_mod_cast this
    have hd : (({ negative := decide (n < 0), significand := n.natAbs, exponent := 0 } :
        FloatLib.Numerics.Dyadic)).toReal = n := by
      cases n <;> simp [FloatLib.Numerics.Dyadic.toReal]
    rw [hd]
    refine hn.trans (le_trans ?_ big_le_posMax)
    norm_num
  refine ⟨?_, ?_⟩
  · unfold cvtF Fin32
    exact (congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans hfin
  · unfold cvtF val
    exact (ExecFloat.Binary.toReal_ofModel _).trans
      (ExecDType.convertFromInt_nearest_eq_round _ fmt_ieee hfin)

end Mathri.F32
