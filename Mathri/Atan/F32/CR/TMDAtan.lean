/-
The statement of the axiom `Mathri.TMD.atanf_tmd`, proved in the kernel (`atanf_tmd_proved`): every
finite binary32 `x ≥ +0` is a hard case, rounded from its lane checked with no margin
(`Mathri.Atan.F32.CR.AtanCert.atanCells`), an input decided by its lane in a region of `AtanCert`
(`good_atan_region`), `x < 2^-12` (`good_small_atan`), or `x ≥ 2^26` (`good_large`).

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
module

public import Mathri.Atan.F32.CR.TMDAtanNear
public import Mathri.Atan.F32.CR.TMDProof
import Mathri.F32.Hard

@[expose] public section

namespace Mathri.Atan.F32.CR

open Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The hard cases of `atan`, each from its lane checked with no margin. -/
private theorem hard_word_atan (x : Binary32) {y : ℕ}
    (hl : atanfHard.lookup (ExecFloat.Binary.toNatBits x) = some y) :
    Model.roundAt fmt (Real.arctan (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hm := List.all_eq_true.1 AtanCert.atanCells_cover _ (lookup_mem hl)
  obtain ⟨cc, hc, hcw⟩ := List.any_eq_true.1 hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hcw
  obtain ⟨hw, hy⟩ := hcw
  have hok := List.all_eq_true.1 AtanCert.atanCells_ok cc hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hk, hJ⟩, hh⟩, hdw⟩, hdy⟩ := hok
  have hx : x = ExecFloat.Binary.ofNatBits cc.w := by
    rw [hw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx, (Mathri.F32.of_decodes hdw).2, ← hy, (Mathri.F32.of_decodes hdy).2]
  have := round_atan_region hk hJ hh
  push_cast at this ⊢
  exact this

/-- Every input of `atan` with the sign bit clear, outside the hard cases. -/
private theorem good_word_atan (x : Binary32) (hx : Fin32 x) (hdom : ExecFloat.Binary.toNatBits x < 2 ^ 31)
    (hl : atanfHard.lookup (ExecFloat.Binary.toNatBits x) = none) : GoodAt (val x) := by
  by_cases hs : ExecFloat.Binary.toNatBits x < 115 * 2 ^ 23
  · exact good_small_atan x hx hs.le
  by_cases hb : 153 * 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x
  · apply good_large
    have := val_ge_word hx (c := 153 * 2 ^ 23) (by norm_num) hb hdom
    have hw : wordAbs32 (153 * 2 ^ 23) = 2 ^ 26 := by unfold wordAbs32; norm_num
    rwa [hw] at this
  have hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by omega
  have hv := val_of_word x hx hE0
  have hS : ExecFloat.Binary.toNatBits x / 2 ^ 31 ≠ 1 := by omega
  simp only [hS, ↓reduceIte, one_mul] at hv
  generalize ExecFloat.Binary.toNatBits x = w at hs hb hE0 hv hdom hl
  set k := w / 2 ^ 23 % 256 - 115 with hkdef
  have hk : k ≤ 37 := by omega
  have hz : (2 : ℝ) ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) = 2 ^ k / 2 ^ 35 := by
    rw [show ((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150 = (k : ℤ) - 35 by omega, zpow_sub₀ (by norm_num)]
    norm_num
  rw [hz, ← mul_div_assoc] at hv
  rw [hv]
  apply good_atan_region hk (J := w % 2 ^ 23) (Nat.mod_lt _ (by norm_num))
  intro hm
  have := (AtanCert.atan_spec k hk).2 _ hm
  rw [show (k + 115) * 2 ^ 23 + w % 2 ^ 23 = w by omega, hl] at this
  simp at this

end Mathri.Atan.F32.CR

namespace Mathri.TMD

open Mathri.Atan.F32.CR

/-- **The statement of the axiom `atanf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem atanf_tmd_proved : ArcTMD Real.arctan (· < 2 ^ 31) atanfHard := by
  intro x hx hdom
  split
  · rename_i y hy
    exact hard_word_atan x hy
  · rename_i hy
    exact good_word_atan x hx hdom hy

end Mathri.TMD
