/-
The fast reduction of `mathri_sinf_p0_any` and `mathri_cosf_p0_any` (`Mathri.Sin.crRedNM`), for
`2^-12 ≤ |x| < 2^20` (`tfRedNM`): the shift of the correctly rounded `sinf`
(`Mathri.Sin.crRedF`, `crRedSM`) in round-to-nearest, the integer rounding of `Mathri.Tan.tfRedM`
in the other modes. The program tests the mode (`Mathri.F32.rnTestIR`), a branch that is always
predicted: the shift is 11 cycles shorter on the M4, but in a directed mode it takes the floor or
the ceiling of `x·128/π`. Both are within `2u·|T| + 3·2^-78·|x|` of `T = x·128/π - K`
(`tfRedNM_spec`, as `tfRedM_spec`).

`mathri_tanf_p0` keeps `tfRedM`: with this reduction its scalar function was 54 / 9.8 cycles in
round-to-nearest on the M4 against 65 / 9.4, but its SPMD versions, which run both copies of the
kernel, lost up to 13% of throughput.
-/
module

public import Mathri.Tan.F32.AnyMode.Red

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The shift reduction of `mathri_sinf_cr` (`Mathri.Sin.crRedF`) in the mode `m`: `t` and the
index. In a directed mode the shift takes the floor or the ceiling, and `|t|` may reach 1. -/
noncomputable def crRedSM (m : Mode) (x : Binary32) : Binary64 × BitVec 32 :=
  let xd := extM m x
  let kf := ExecFloat.Binary.add (ExecFloat.Binary.mul xd (ExecFloat.Binary.ofNatBits wMK) m)
    (ExecFloat.Binary.ofNatBits wC) m
  (ExecFloat.Binary.add
    (ExecFloat.Binary.sub (ExecFloat.Binary.mul xd (ExecFloat.Binary.ofNatBits wMHI) m)
      (ExecFloat.Binary.sub kf (ExecFloat.Binary.ofNatBits wC) m) m)
    (ExecFloat.Binary.mul xd (ExecFloat.Binary.ofNatBits wMLO) m) m,
   (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits kf)).setWidth 32)

/-- The fast reduction in the mode `m`: the shift of `mathri_sinf_cr` in round-to-nearest, the
integer rounding of `tfRedM` in the other modes. -/
noncomputable def tfRedNM (m : Mode) (x : Binary32) : Binary64 × BitVec 32 :=
  if m = .nearest then crRedSM m x else tfRedM m x

/-- **The fast reduction in any mode**, as `tfRedM_spec`: from `Mathri.Sin.crRed_spec` in
round-to-nearest. -/
theorem tfRedNM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (hhi : |F32.val x| < 2 ^ 20) :
    ∃ K : ℤ, (tfRedNM m x).2.toNat % 256 = (K % 256).toNat ∧
      Fin64 (tfRedNM m x).1 ∧ |F32.val x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20 ∧
      |val (tfRedNM m x).1 - (F32.val x * (128 / Real.pi) - K)| ≤
        2 * u * |F32.val x * (128 / Real.pi) - K| + 3 / 2 ^ 78 * |F32.val x| := by
  by_cases hm : m = .nearest
  · subst hm
    obtain ⟨K, hi, hf, hT, ht⟩ := crRed_spec hx hlo hhi
    have hu : 0 ≤ u * |F32.val x * (128 / Real.pi) - K| :=
      mul_nonneg (by unfold u; positivity) (abs_nonneg _)
    have hX0 := abs_nonneg (F32.val x)
    refine ⟨K, ?_, hf, hT, ?_⟩
    · have e : (tfRedNM .nearest x).2 =
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32 := rfl
      rw [e, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      generalize ExecFloat.Binary.toNatBits (crRedF x).2 = n at hi ⊢
      omega
    · show |val (crRedF x).1 - _| ≤ _
      linarith only [ht, hu, hX0]
  · simp only [tfRedNM, ite_eq_right hm]
    exact tfRedM_spec m hx hlo hhi

end Mathri.Tan
