/-
Special values through the conversions between binary32 and binary64, and the error of a binary64 power
rounded to binary32 (`near32`).
-/
module

public import Mathri.Complex.Pow.Spec
import Mathri.Complex.Norm32
import Mathri.Complex.Word
import Mathri.F32.Step
import Mathri.F32.Sign
import Mathri.F64.Exact
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.NaN

@[expose] public section

namespace Mathri.Complex.Pow.F32

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val extF rndF)
open Mathri.F32 (Fin32)
open Mathri.Complex.Log (isNegZero32 isNegZero64)

/-- The pair in binary32. -/
def rnd2 (r : Binary64 × Binary64) : Binary32 × Binary32 := (rndF r.1, rndF r.2)

private theorem rnd_nan {x : Binary64} (h : NaN64 x) : NaN32 (rndF x) :=
  (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) h)

theorem ext_nan {x : Binary32} (h : NaN32 x) : NaN64 (extF x) :=
  (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) h)

private theorem ext_infs : extF F32.inf32 = F64.inf64 ∧ extF F32.ninf32 = F64.ninf64 := by decide

theorem ext_inf {x : Binary32} (h : Inf32 x) : Inf64 (extF x) := by
  rcases h with rfl | rfl
  · exact .inl ext_infs.1
  · exact .inr ext_infs.2

private theorem not_inf_of_nan {x : Binary64} (h : NaN64 x) : ¬ Inf64 x := by
  rintro (rfl | rfl) <;> exact absurd h (by unfold NaN64; decide)

private theorem not_inf_of_fin {x : Binary64} (h : Fin64 x) : ¬ Inf64 x := by
  rintro (rfl | rfl) <;> exact absurd h (by decide)

theorem ext_not_inf {x : Binary32} (h : ¬ Inf32 x) : ¬ Inf64 (extF x) := by
  rcases Mathri.IR.class32 x with f | f | f | f
  · exact not_inf_of_fin (F64.ext_spec f).1
  · exact absurd (.inl f) h
  · exact absurd (.inr f) h
  · exact not_inf_of_nan (ext_nan f)

theorem ext_not_fin {x : Binary32} (h : ¬ Fin32 x) : ¬ Fin64 (extF x) := by
  rcases Mathri.IR.class32 x with f | f | f | f
  · exact absurd f h
  · rw [f, ext_infs.1]; decide
  · rw [f, ext_infs.2]; decide
  · intro k
    have a := F64.not_nan_of_fin k
    have b : ExecFloat.Binary.isNaN (extF x) = true := ext_nan f
    rw [a] at b; cases b

private theorem zero_facts :
    isNegZero64 (extF (ExecFloat.Binary.ofNatBits 0)) = false ∧
      isNegZero64 (extF (ExecFloat.Binary.ofNatBits 0x80000000)) = true ∧
      isNegZero32 (ExecFloat.Binary.ofNatBits 0) = false ∧
      isNegZero32 (ExecFloat.Binary.ofNatBits 0x80000000) = true := by decide

/-- The side of the cut. -/
theorem ext_negz {y : Binary32} (hy : Fin32 y) : isNegZero64 (extF y) = isNegZero32 y := by
  obtain ⟨a, b, c, d⟩ := zero_facts
  by_cases h0 : F32.val y = 0
  · have h := F32.word_zero hy h0
    have h2 := F32.bits32_lt y
    rcases (by omega : ExecFloat.Binary.toNatBits y = 0 ∨ ExecFloat.Binary.toNatBits y = 0x80000000)
      with h | h
    · rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h, a, c]
    · rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h, b, d]
  · have e1 : isNegZero32 y = false := by
      refine decide_eq_false (fun h => F32.word_nonzero hy h0 ?_)
      rw [h]; norm_num
    have e2 : isNegZero64 (extF y) = false := by
      refine decide_eq_false (fun h => h0 ?_)
      rw [← (F64.ext_spec hy).2]
      exact (F64.zero_of_magword (by rw [h]; norm_num)).2
    rw [e1, e2]

theorem negz32 {y : Binary32} (hy : Fin32 y) (hb : isNegZero32 y = true) : F32.val y = 0 := by
  by_contra h0
  have h : ExecFloat.Binary.toNatBits y = 0x80000000 := of_decide_eq_true hb
  exact F32.word_nonzero hy h0 (by rw [h]; norm_num)

theorem rnd_nan2 {r : Binary64 × Binary64} (h : Nan2_64 r) : Nan2_32 (rnd2 r) :=
  ⟨rnd_nan h.1, rnd_nan h.2⟩

theorem rnd_lim {r : Binary64 × Binary64} {s : ℝ} (h : Lim64 r s) : Lim32 (rnd2 r) s := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => rnd_nan2 (h.2.2 k)⟩
  · rw [h.1 k]; decide
  · obtain ⟨a, b⟩ := h.2.1 k
    refine ⟨?_, rnd_nan b⟩
    change rndF r.1 = _
    rw [a]; decide

theorem rnd_one : rnd2 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000, F64.zero64) =
    (ExecFloat.Binary.ofNatBits 0x3f800000, F32.zero32) := by decide

/-- `2^5·(1 + κ)` binary64 ulp, rounded. -/
theorem near32 {r : Binary64 × Binary64} {v : ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : NClose64 r v (2 ^ (5 : ℤ) * (1 + κ))) :
    NClose32 (rnd2 r) v (2 ^ (0 : ℤ) + κ * 2 ^ (-20 : ℤ)) := by
  refine (nclose32_rnd h (by positivity)).mono ?_
  norm_num; linarith only [hκ]

end Mathri.Complex.Pow.F32
