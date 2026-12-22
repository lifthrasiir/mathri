/-
The `_pN` tiers of `atan2pif`: the shell of `Mathri.Atanpi.atan2pfG` (the special values of C23
F.10.1.5 exact, NaN, the sign of `y`) around the general case of `atan2f`'s tiers
(`Mathri.Atan2.Pn.genF`, or the FMA-free kernels of `Mathri.Atan2.F32.NoFma`) times
`c = RN(1/π)` (`Mathri.Atanpi.Pn.cInvPi`).

`atan2pfScaled_spec`: a general case within `2^N` ulp of `atan2` is within `2^M` ulp of `atan2pi`,
`1.2734·2^N + 1.688 ≤ 2^M` (`Mathri.Atanpi.Pn.scale_close_pow`).
-/
module

public import Mathri.Atanpi.F32.Scale
public import Mathri.Atanpi.F32.Atan2Shell
public import Mathri.Atanpi.F32.Atan2ShellSpec
public import Mathri.Atan2.F32.Spec
import Mathri.F32.Word
import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Atanpi.Pn

open Mathri.IR FloatLib.Floats
open Mathri.F32 (wordOf)
open Mathri.Atan2 (a2fF)

/-- The general case of a tier, times `c`. -/
noncomputable def atan2pfScaled (g : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)
    (ux ax ay : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (ExecFloat.Binary.toNatBits
    ((ExecFloat.Binary.ofNatBits (g ux ax ay).toNat : Binary32) * cInvPi))

/-- The program around a general case `gen` of a tier. -/
def atan2pifScaledIR (gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32) :
    Exp [.f32, .f32] .f32 :=
  atan2pfIR (fun {_} => .bits (.mul (.ofBits gen) (.f32 wInvPi)))

def atan2pifScaledFn (gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32)
    (name : String) : Fn2 := ⟨name, atan2pifScaledIR gen⟩

theorem atan2pifScaledFn_run {gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32}
    {g : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ'),
      gen.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons ax (.cons ay ρ))) =
        g ux ax ay) (name : String) (y x : Binary32) :
    (atan2pifScaledFn gen name).run y x = atan2pfG (atan2pfScaled g) y x := by
  unfold Fn2.run atan2pifScaledFn atan2pifScaledIR Exp.eval
  refine atan2pfIR_eval _ (gen := fun {_} => .bits (.mul (.ofBits gen) (.f32 wInvPi)))
    (genF := atan2pfScaled g) ?_ y x
  intro Γ' ux ax ay ρ
  simp only [Exp.evalP, hgen]
  unfold atan2pfScaled
  rfl

/-- **`atan2pif` around a general case within `2^N` ulp of `atan2`.** -/
theorem atan2pfScaled_spec {g : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32} {N : ℕ} {M : ℤ}
    (hN : N ≤ 20) (hM : (2 : ℝ) ^ (N : ℤ) * (6367 / 5000) + 211 / 125 ≤ 2 ^ M)
    (hg : ∀ y x : Binary32, F32.Fin32 y → F32.Fin32 x → F32.val y ≠ 0 → F32.val x ≠ 0 →
      ∃ z : Binary32, F32.Fin32 z ∧
        |F32.val z - a2fF (F32.val y) (F32.val x)| ≤
          2 ^ (N : ℤ) * F32.ulp (a2fF (F32.val y) (F32.val x)) ∧
        g (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
          BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) :
    Atan2piSpec32 (atan2pfG (atan2pfScaled g)) M := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2pfG_ends _⟩
  obtain ⟨z, zf, ze, hz⟩ := hg y x hy hx hy0 hx0
  obtain ⟨sf, se⟩ := scale_close_pow hN zf ze hM
  have hz' : atan2pfScaled g (wordOf x) (wordOf x &&& 0x7fffffff#32)
      (wordOf y &&& 0x7fffffff#32) = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (z * cInvPi)) := by
    unfold atan2pfScaled
    rw [hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt z),
      ExecFloat.Binary.ofNatBits_toNatBits]
  rw [atan2pfG_gen _ hy hx hy0 hx0 hz', F32.sgnOr_eq]
  have hs : atan2piR (F32.val y) (F32.val x) =
      (if ExecFloat.Binary.toNatBits y < 2 ^ 31 then 1 else -1) *
        (a2fF (F32.val y) (F32.val x) / Real.pi) := by
    unfold atan2piR; rw [Mathri.Atan2.atan2R_sgn hy hy0 hx0]; ring
  rw [hs]
  split_ifs
  · rw [one_mul]; exact ⟨sf, se⟩
  · refine ⟨F32.neg_fin sf, ?_⟩
    rw [F32.val_neg sf, neg_one_mul, Mathri.Sin.ulp_neg,
      show -F32.val (z * cInvPi) - -(a2fF (F32.val y) (F32.val x) / Real.pi) =
        -(F32.val (z * cInvPi) - a2fF (F32.val y) (F32.val x) / Real.pi) by ring, abs_neg]
    exact se

end Mathri.Atanpi.Pn
