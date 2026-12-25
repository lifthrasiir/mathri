/-
`mathri_asinpif_p3` and `mathri_acospif_p3` with FMA: the arcs of `Mathri.Atanpi.Arc32` on `2^-27 ≤ |x| < 1`,
within `2^3` ulp, and the `p0` programs of `Mathri.Atanpi.F32.P0.CastInst`, called cold, elsewhere. No
axiom. Outside round-to-nearest they run the `cr` programs (`…_p3_any`).
-/
module

public import Mathri.Atanpi.F32.ArcSpec
public import Mathri.Atanpi.F32.P0.CastInst
import Mathri.Atanpi.F32.CR.AsinSpec
import Mathri.Atanpi.F32.CR.Ker
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.EFT
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atanpi.F32.ArcInst

open Mathri.IR Mathri.Atanpi Mathri.Atanpi.Arc32 Mathri.F32 FloatLib.Floats
open Mathri.Atanpi.F32.ArcData

/-- The range, in words. -/
private theorem range_iff (x : Binary32) :
    ((wordOf x &&& 0x7fffffff#32) - 0x32000000#32).toNat < (0x0d800000#32).toNat ↔
      0x32000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by
  have h' := ax_toNat x
  have hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  rw [BitVec.toNat_sub, h']
  change (2 ^ 32 - 0x32000000 + ExecFloat.Binary.toNatBits x % 2 ^ 31) % 2 ^ 32 < 0x0d800000 ↔ _
  omega

private theorem wa27 : wordAbs32 0x32000000 = 1 / 2 ^ 27 := by unfold wordAbs32; norm_num
private theorem wa1 : wordAbs32 0x3f000000 = 1 / 2 := by unfold wordAbs32; norm_num
private theorem wa0 : wordAbs32 0x3f800000 = 1 := by unfold wordAbs32; norm_num

/-- `a = |x|` on the range, and the test `a < 1/2`. -/
private theorem arg {x : Binary32} (h0 : 0x32000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    Fin32 x ∧ Fin32 (ExecFloat.Binary.ofNatBits (wordOf x &&& 0x7fffffff#32).toNat : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (wordOf x &&& 0x7fffffff#32).toNat : Binary32) = |val x| ∧
      1 / 2 ^ 27 ≤ |val x| ∧ |val x| < 1 ∧
      (decide ((wordOf x &&& 0x7fffffff#32).toNat < (0x3f000000#32).toNat) = true ↔ |val x| < 1 / 2) := by
  have hx : Fin32 x := (fin_iff_word x).2 (by omega)
  have ew : (wordOf x &&& 0x7fffffff#32) = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [ax_toNat, BitVec.toNat_ofNat]; omega
  obtain ⟨fa, va⟩ := abs_word hx
  rw [← ew] at fa va
  refine ⟨hx, fa, va, ?_, ?_, ?_⟩
  · obtain ⟨-, c2, c3⟩ := word_cmp32 hx (c := 0x32000000) (by norm_num)
    rw [← wa27]
    rcases Nat.lt_or_eq_of_le h0 with h | h
    · exact (c3 h).le
    · exact (c2 h.symm).ge
  · rw [← wa0]; exact (word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 h1
  · obtain ⟨c1, c2, c3⟩ := word_cmp32 hx (c := 0x3f000000) (by norm_num)
    rw [wa1] at c1 c2 c3
    rw [decide_eq_true_iff, ax_toNat]
    change ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f000000 ↔ _
    refine ⟨c1, fun h => ?_⟩
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h' | h'
    · exact absurd (c3 h') (not_lt.2 h.le)
    · exact h.ne (c2 h'.symm)

private theorem ulp_neg32 (v : ℝ) : ulp (-v) = ulp v :=
  le_antisymm (Formats.BinaryInterchange.Model.ulpAt_mono fmt (by rw [abs_neg]))
    (Formats.BinaryInterchange.Model.ulpAt_mono fmt (by rw [abs_neg]))

/-- **`asinpif`**, for `rest` faithful. -/
theorem asinF_spec {rest : Binary32 → Binary32} (hr : AsinpiSpec32 rest 0) :
    AsinpiSpec32 (asinF (g4 w0 w1 w2 w3 w4) rest) 3 := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hr
  have out : ∀ {x : Binary32}, ¬ (0x32000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) → asinF (g4 w0 w1 w2 w3 w4) rest x = rest x := by
    intro x h
    unfold asinF; dsimp only
    rw [ite_eq_right fun hc => h ((range_iff x).1 hc)]
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩
  · by_cases h : 0x32000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · obtain ⟨-, fa, va, a0, a1, hlo⟩ := arg h.1 h.2
      rw [← va] at a0 a1 hlo
      obtain ⟨fK, eK⟩ := asinK_ok fa a0 a1 hlo
      unfold asinF; dsimp only
      rw [ite_eq_left ((range_iff x).2 h), sgnOr_eq]
      rw [va] at eK
      obtain ⟨p, q, -⟩ := val_word_sign x hx
      split_ifs with hs
      · rw [abs_of_nonneg (p hs)] at eK; exact ⟨fK, eK⟩
      · rw [abs_of_nonpos (q (by omega)), asinpiR_neg, ulp_neg32] at eK
        refine ⟨neg_fin fK, ?_⟩
        rw [val_neg fK, ← abs_neg]
        refine le_trans (le_of_eq ?_) eK
        congr 1; ring
    · rw [out h]; exact F32.close_mono (s1 x hx h1) (by decide)
  · rw [out fun h => hx (by obtain ⟨a, -, -, -, b, -⟩ := arg h.1 h.2; exact ⟨a, b.le⟩)]; exact s2 x hx
  · rw [out (by have := word_zero hx h0; omega)]; exact s3 x hx h0
  · rw [out (by decide)]; exact s4
  · rw [out (by decide)]; exact s5

/-- **`acospif`**, for `rest` faithful. -/
theorem acosF_spec {rest : Binary32 → Binary32} (hr : AcospiSpec32 rest 0) :
    AcospiSpec32 (acosF (g4 w0 w1 w2 w3 w4) rest) 3 := by
  obtain ⟨s1, s2⟩ := hr
  have out : ∀ {x : Binary32}, ¬ (0x32000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) → acosF (g4 w0 w1 w2 w3 w4) rest x = rest x := by
    intro x h
    unfold acosF; dsimp only
    rw [ite_eq_right fun hc => h ((range_iff x).1 hc)]
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_⟩
  · by_cases h : 0x32000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · obtain ⟨-, fa, va, a0, a1, hlo⟩ := arg h.1 h.2
      rw [← va] at a0 a1 hlo
      unfold acosF; dsimp only
      rw [ite_eq_left ((range_iff x).2 h)]
      refine acosK_ok fa hx a0 a1 hlo ?_
      obtain ⟨p, q, -⟩ := val_word_sign x hx
      have hu : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (bits32_lt x)
      rw [va, hu]
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · rw [decide_eq_false (by change ¬ (0x7fffffff < _); omega), abs_of_nonneg (p hs)]; rfl
      · rw [decide_eq_true (by change 0x7fffffff < _; omega), abs_of_nonpos (q (by omega)), neg_neg]; rfl
    · rw [out h]; exact F32.close_mono (s1 x hx h1) (by decide)
  · rw [out fun h => hx (by obtain ⟨a, -, -, -, b, -⟩ := arg h.1 h.2; exact ⟨a, b.le⟩)]; exact s2 x hx

/-- The programs, for any `rest`: `rfl` would unfold a given one. -/
private theorem asinFn_spec (rest : Fn1) (name cold : String) (hr : AsinpiSpec32 rest.run 0) :
    AsinpiSpec32 (asinFn name (g4IR w0 w1 w2 w3 w4) rest cold).run 3 := by
  rw [show (asinFn name (g4IR w0 w1 w2 w3 w4) rest cold).run = _ from
    funext (asinFn_run (g4IR_is w0 w1 w2 w3 w4) rest name cold)]
  exact asinF_spec hr

private theorem acosFn_spec (rest : Fn1) (name cold : String) (hr : AcospiSpec32 rest.run 0) :
    AcospiSpec32 (acosFn name (g4IR w0 w1 w2 w3 w4) rest cold).run 3 := by
  rw [show (acosFn name (g4IR w0 w1 w2 w3 w4) rest cold).run = _ from
    funext (acosFn_run (g4IR_is w0 w1 w2 w3 w4) rest name cold)]
  exact acosF_spec hr

theorem asinpif_sound : AsinpiSpec32 (asinFn "mathri_asinpif_p3" (g4IR w0 w1 w2 w3 w4)
    P0.CastInst.asinpif_p0.fn "asinpif_rest").run 3 := asinFn_spec _ _ _ P0.CastInst.asinpif_p0.sound

theorem acospif_sound : AcospiSpec32 (acosFn "mathri_acospif_p3" (g4IR w0 w1 w2 w3 w4)
    P0.CastInst.acospif_p0.fn "acospif_rest").run 3 := acosFn_spec _ _ _ P0.CastInst.acospif_p0.sound

/-- `mathri_asinpif_p3`. -/
def asinpif_p3 : CertifiedAsinpif where
  fn := asinFn "mathri_asinpif_p3" (g4IR w0 w1 w2 w3 w4) P0.CastInst.asinpif_p0.fn "asinpif_rest"
  p := 3
  theorem_ := "Mathri.Atanpi.F32.ArcInst.asinpif_p3"
  sound := asinpif_sound

/-- `mathri_acospif_p3`. -/
def acospif_p3 : CertifiedAcospif where
  fn := acosFn "mathri_acospif_p3" (g4IR w0 w1 w2 w3 w4) P0.CastInst.acospif_p0.fn "acospif_rest"
  p := 3
  theorem_ := "Mathri.Atanpi.F32.ArcInst.acospif_p3"
  sound := acospif_sound

/-- With the `cr` programs outside round-to-nearest they keep their promise in every mode. -/
theorem asinpif_p3_any (m : IR.Mode) : AsinpiSpec32 (asinpif_p3.fn.runAlt asinpifCrFma.fn m) 3 :=
  asinpif_alt asinpif_p3 asinpifCrFma asinpifCrFma_any (by decide) m

theorem acospif_p3_any (m : IR.Mode) : AcospiSpec32 (acospif_p3.fn.runAlt acospifCrFma.fn m) 3 :=
  acospif_alt acospif_p3 acospifCrFma acospifCrFma_any (by decide) m

end Mathri.Atanpi.F32.ArcInst
