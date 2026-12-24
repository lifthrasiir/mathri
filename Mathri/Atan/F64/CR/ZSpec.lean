/-
**The two-stage binary64 `atan` `cr` is correctly rounded** (`atan64ZF_spec`), given its accurate path
and a correctly rounded program for the inputs outside the first stage's range.
-/
module

public import Mathri.Atan.F64.CR.ZFn
public import Mathri.Atan.F64.CR.FastInst
public import Mathri.Atan.Spec
import Mathri.Atan.F64.CR.FastSpecOut
import Mathri.Atan.F64.CR.ZKerF
import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem z_range {x : Binary64}
    (h : (absW x - 0x3e40000000000000#64).toNat < 0x022fe00000000000) :
    0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x406fe00000000000 := by
  rw [BitVec.toNat_sub, sp64_absW] at h
  simp only [BitVec.toNat_ofNat] at h
  omega

/-- **The two-stage `atan`.** -/
theorem atan64ZF_spec {W : A64CRWords} (hI : A64CRInst W) {acc : BitVec 64 → Binary64}
    {rest : Binary64 → Binary64} (hrest : AtanSpec64CR rest)
    (hacc : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 2 ^ 54 →
      Fin64 (acc (bits64 x)) ∧ val (acc (bits64 x)) = Model.roundAt fmt (Real.arctan (val x))) :
    AtanSpec64CR (atan64ZF W acc rest) := by
  obtain ⟨hr, h1, h2, h3, h4⟩ := hrest
  have out : ∀ x : Binary64, ¬ (0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x406fe00000000000) → atan64ZF W acc rest x = rest x :=
    fun x hx => ite_eq_right_of_eq_false _ _ (eq_false (fun h => hx (z_range h)))
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · unfold atan64ZF
    by_cases h : (absW x - 0x3e40000000000000#64).toNat < 0x022fe00000000000
    · rw [ite_eq_left h]
      obtain ⟨hlo, hhi⟩ := z_range h
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
      have ha0 : 1 / 2 ^ 27 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
        rw [← sp64_wa_at]; exact sp64_le (by norm_num) (by omega)
      have ha1 : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 2 ^ 54 := by
        rw [← sp64_wa_huge]; exact sp64_lt hn (by omega)
      have ha := hacc x hx (by rw [hxa]; exact ha0) (by rw [hxa]; exact ha1)
      by_cases h5 : (absW x).toNat < 0x3f70200000000000
      · rw [ite_eq_left h5]
        rw [sp64_absW] at h5
        have hk := a64KZ0_spec hI fa (by rw [va]; linarith only [ha0]) (by
          rw [va]
          refine (wordAbs_lt (c := 0x3f70200000000000) hn h5).le.trans ?_
          unfold wordAbs; norm_num)
        rw [va] at hk
        unfold a64ZSel
        split_ifs with ht
        · obtain ⟨fy, vy⟩ := zt_near64 hk ht
          exact fk_odd_cr Real.arctan_neg hx hn fy vy
        · exact ha
      · rw [ite_eq_right h5]
        rw [sp64_absW] at h5
        have hk := a64KZ_spec hI fa (by rw [va]; linarith only [ha0])
          (by rw [sp64_bits, ta]; exact h5) (by rw [sp64_bits, ta]; exact hhi)
        rw [va] at hk
        unfold a64ZSel
        split_ifs with ht
        · obtain ⟨fy, vy⟩ := zt_near68 hk ht
          exact fk_odd_cr Real.arctan_neg hx hn fy vy
        · exact ha
    · rw [ite_eq_right h]; exact hr x hx
  · rw [out x (by have := sp64_nan_word hx; omega)]; exact h1 x hx
  · rw [out _ (by rw [sp64_inf_val]; omega)]; exact h2
  · rw [out _ (by rw [sp64_ninf_val]; omega)]; exact h3
  · rw [out x (by rw [sp64_zero hx h0]; omega)]; exact h4 x hx h0

end Mathri.Atan
