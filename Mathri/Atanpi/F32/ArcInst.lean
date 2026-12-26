/-
`mathri_asinpif_p3` and `mathri_acospif_p3` with FMA: the arcs of `Mathri.Atanpi.Arc32` on `|x| ≤ 1`,
within `2^3` ulp. No axiom. Outside round-to-nearest they run the `cr` programs (`…_p3_any`).
-/
module

public import Mathri.Atanpi.F32.ArcSpec
public import Mathri.Atanpi.F32.CrAlt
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

private theorem wa27 : wordAbs32 0x32000000 = 1 / 2 ^ 27 := by unfold wordAbs32; norm_num
private theorem wa12 : wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold wordAbs32; norm_num
private theorem wa24 : wordAbs32 0x33800000 = 1 / 2 ^ 24 := by unfold wordAbs32; norm_num
private theorem wa1 : wordAbs32 0x3f000000 = 1 / 2 := by unfold wordAbs32; norm_num
private theorem wa0 : wordAbs32 0x3f800000 = 1 := by unfold wordAbs32; norm_num

/-- `a = |x| < 1` and the tests of its word. -/
private theorem arg {x : Binary32} (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    Fin32 x ∧ Fin32 (ExecFloat.Binary.ofNatBits (wordOf x &&& 0x7fffffff#32).toNat : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (wordOf x &&& 0x7fffffff#32).toNat : Binary32) = |val x| ∧
      |val x| < 1 ∧ (loB (wordOf x &&& 0x7fffffff#32) = true ↔ |val x| < 1 / 2) ∧
      (tinyB (wordOf x &&& 0x7fffffff#32) = true → loB (wordOf x &&& 0x7fffffff#32) = true ∧
        |val x| ≤ 1 / 2 ^ 27) ∧
      (tinyB (wordOf x &&& 0x7fffffff#32) = false → 1 / 2 ^ 27 ≤ |val x|) := by
  have hx : Fin32 x := (fin_iff_word x).2 (by omega)
  have ew : (wordOf x &&& 0x7fffffff#32) = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [ax_toNat, BitVec.toNat_ofNat]; omega
  obtain ⟨fa, va⟩ := abs_word hx
  rw [← ew] at fa va
  have ht : tinyB (wordOf x &&& 0x7fffffff#32) = true ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32000000 := by
    unfold tinyB; rw [decide_eq_true_iff, ax_toNat]; rfl
  have hl : loB (wordOf x &&& 0x7fffffff#32) = true ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f000000 := by
    unfold loB; rw [decide_eq_true_iff, ax_toNat]; rfl
  obtain ⟨d1, d2, d3⟩ := word_cmp32 hx (c := 0x32000000) (by norm_num)
  rw [wa27] at d1 d2 d3
  refine ⟨hx, fa, va, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [← wa0]; exact (word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 h1
  · obtain ⟨c1, c2, c3⟩ := word_cmp32 hx (c := 0x3f000000) (by norm_num)
    rw [wa1] at c1 c2 c3
    rw [hl]
    refine ⟨c1, fun h => ?_⟩
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h' | h'
    · exact absurd (c3 h') (not_lt.2 h.le)
    · exact h.ne (c2 h'.symm)
  · have h' := ht.1 h
    exact ⟨hl.2 (by omega), (d1 h').le⟩
  · have h' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32000000 := fun hc => by
      rw [ht.2 hc] at h; exact Bool.noConfusion h
    rcases Nat.lt_or_eq_of_le (not_lt.1 h') with h' | h'
    · exact (d3 h').le
    · exact (d2 h'.symm).ge

/-- `±1` from the word of `|x|`. -/
private theorem one_word {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) :
    x = ExecFloat.Binary.ofNatBits 0x3f800000 ∨ x = ExecFloat.Binary.ofNatBits 0xbf800000 := by
  have hw := bits32_lt x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0x3f800000 ∨
    ExecFloat.Binary.toNatBits x = 0xbf800000) with e | e
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e]
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e]

/-- Off `[-1, 1]` the word of `|x|` is above that of `1`. -/
private theorem dom {x : Binary32} (h : ¬ (Fin32 x ∧ |val x| ≤ 1)) :
    ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800001 := fun hc => by
  have hx : Fin32 x := (fin_iff_word x).2 (by omega)
  obtain ⟨c1, c2, -⟩ := word_cmp32 hx (c := 0x3f800000) (by norm_num)
  rw [wa0] at c1 c2
  rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 ∨
    ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) with h' | h'
  · exact h ⟨hx, (c1 h').le⟩
  · exact h ⟨hx, (c2 h').le⟩

/-- Within `[-1, 1]` it is not. -/
private theorem dom' {x : Binary32} (hx : Fin32 x) (h : |val x| ≤ 1) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800001 := by
  obtain ⟨-, -, c3⟩ := word_cmp32 hx (c := 0x3f800000) (by norm_num)
  rw [wa0] at c3
  by_contra hc
  exact absurd (c3 (by omega)) (not_lt.2 h)

private theorem lim_iff (x : Binary32) : (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat ↔
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800001 := by rw [ax_toNat]; rfl

private theorem ulp_neg32 (v : ℝ) : ulp (-v) = ulp v :=
  le_antisymm (Formats.BinaryInterchange.Model.ulpAt_mono fmt (by rw [abs_neg]))
    (Formats.BinaryInterchange.Model.ulpAt_mono fmt (by rw [abs_neg]))

private theorem zero_near (f : ℝ) : |f - f| ≤ 2 ^ (3 : ℤ) * ulp f := by
  rw [sub_self, abs_zero]
  exact mul_nonneg (by norm_num) (le_trans (by positivity) (ulp_ge f))

/-- **`asinpi`** from its values `k` on the words of `a < 1`, at `0` and at `1`. -/
private theorem oddF_asinpi {k : BitVec 32 → Binary32}
    (hk : ∀ x : Binary32, ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 →
      Fin32 (k (wordOf x &&& 0x7fffffff#32)) ∧
        |val (k (wordOf x &&& 0x7fffffff#32)) - asinpiR (|val x|)| ≤ 2 ^ (3 : ℤ) * ulp (asinpiR (|val x|)))
    (z1 : k 0x3f800000#32 = ExecFloat.Binary.ofNatBits 0x3f000000) (z0 : k 0#32 = ExecFloat.Binary.ofNatBits 0) :
    AsinpiSpec32 (oddF 0x3f800001#32 k) 3 := by
  have e1 : oddF 0x3f800001#32 k (ExecFloat.Binary.ofNatBits 0x3f800000) =
      ExecFloat.Binary.ofNatBits 0x3f000000 := by
    unfold oddF
    rw [show wordOf (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) &&& 0x7fffffff#32 = 0x3f800000#32 by decide,
      z1]
    decide +kernel
  have e2 : oddF 0x3f800001#32 k (ExecFloat.Binary.ofNatBits 0xbf800000) =
      ExecFloat.Binary.ofNatBits 0xbf000000 := by
    unfold oddF
    rw [show wordOf (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) &&& 0x7fffffff#32 = 0x3f800000#32 by decide,
      z1]
    decide +kernel
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, fun x hx h0 => ?_, e1, e2⟩
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · obtain ⟨fK, eK⟩ := hk x h
      unfold oddF
      rw [ite_eq_left ((lim_iff x).2 (by omega)), sgnOr_eq]
      obtain ⟨p, q, -⟩ := val_word_sign x hx
      split_ifs with hs
      · rw [abs_of_nonneg (p hs)] at eK; exact ⟨fK, eK⟩
      · rw [abs_of_nonpos (q (by omega)), asinpiR_neg, ulp_neg32] at eK
        refine ⟨neg_fin fK, ?_⟩
        rw [val_neg fK, ← abs_neg]
        refine le_trans (le_of_eq ?_) eK
        congr 1; ring
    · have v1 : Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) ∧
          val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 := by
        have := of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel); push_cast at this; exact this
      have v2 : Fin32 (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) ∧
          val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) = -1 := by
        have := of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel); push_cast at this; exact this
      have v3 : Fin32 (ExecFloat.Binary.ofNatBits 0x3f000000 : Binary32) ∧
          val (ExecFloat.Binary.ofNatBits 0x3f000000 : Binary32) = 1 / 2 := by
        have := of_decodes (w := 0x3f000000) (q := 1 / 2) (by decide +kernel); push_cast at this; exact this
      have v4 : Fin32 (ExecFloat.Binary.ofNatBits 0xbf000000 : Binary32) ∧
          val (ExecFloat.Binary.ofNatBits 0xbf000000 : Binary32) = -(1 / 2) := by
        have := of_decodes (w := 0xbf000000) (q := -(1 / 2)) (by decide +kernel); push_cast at this; exact this
      have r1 : asinpiR 1 = 1 / 2 := by
        unfold asinpiR; rw [Real.arcsin_one]; have := Real.pi_pos; field_simp
      have := dom' hx h1
      rcases one_word (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) with rfl | rfl
      · rw [e1, v1.2, v3.2, r1]; exact ⟨v3.1, zero_near _⟩
      · rw [e2, v2.2, v4.2, asinpiR_neg, r1]; exact ⟨v4.1, zero_near _⟩
  · unfold oddF
    rw [ite_eq_right fun hc => dom hx ((lim_iff x).1 hc)]; exact nan32_isNaN
  · have hw := bits32_lt x
    have h := word_zero hx h0
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) with e | e <;>
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e] <;> unfold oddF
    · rw [show wordOf (ExecFloat.Binary.ofNatBits 0 : Binary32) &&& 0x7fffffff#32 = 0#32 by decide, z0]
      decide +kernel
    · rw [show wordOf (ExecFloat.Binary.ofNatBits 0x80000000 : Binary32) &&& 0x7fffffff#32 = 0#32 by decide, z0]
      decide +kernel

private theorem asinV_spec : AsinpiSpec32 (oddF 0x3f800001#32 (asinV (g4 w0 w1 w2 w3 w4))) 3 := by
  refine oddF_asinpi (fun x h => ?_) (by decide +kernel) (by decide +kernel)
  obtain ⟨-, fa, va, a1, hlo, ht, ht'⟩ := arg h
  unfold asinV ofAx
  rw [← va] at a1 hlo ht ht' ⊢
  cases hc : tinyB (wordOf x &&& 0x7fffffff#32) with
  | true => rw [(ht hc).1]; exact asinK_tiny fa (by rw [va]; exact abs_nonneg _) (ht hc).2
  | false => exact asinK_ok fa (ht' hc) a1 hlo fun _ => rfl

private theorem asinS_spec : AsinpiSpec32 (oddF 0x3f800001#32 (asinS (g4 w0 w1 w2 w3 w4) w0)) 3 := by
  refine oddF_asinpi (fun x h => ?_) (by decide +kernel) (by decide +kernel)
  obtain ⟨hx, fa, va, a1, hlo, ht, ht'⟩ := arg h
  obtain ⟨c1, -, -⟩ := word_cmp32 hx (c := 0x39800000) (by norm_num)
  rw [wa12] at c1
  unfold asinS ofAx
  rw [← va] at a1 hlo ht ht' c1 ⊢
  by_cases hc : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
  · rw [ite_eq_left hc]
    exact mul_tiny fa (by rw [va]; exact abs_nonneg _) (c1 (by rwa [ax_toNat] at hc)).le
  · rw [ite_eq_right hc]
    refine asinK_ok fa (ht' ?_) a1 hlo fun _ => rfl
    unfold tinyB
    exact decide_eq_false fun h' => hc (lt_trans h' (by decide))

/-- **`acospif`.** -/
theorem acosF_spec (v : Bool) : AcospiSpec32 (acosF (g4 w0 w1 w2 w3 w4) v) 3 := by
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_⟩
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · obtain ⟨-, fa, va, a1, hlo, ht, ht'⟩ := arg h
      obtain ⟨c1, -, -⟩ := word_cmp32 hx (c := 0x33800000) (by norm_num)
      rw [wa24] at c1
      unfold acosF; dsimp only
      rw [ite_eq_left ((lim_iff x).2 (by omega))]
      by_cases hv : (!v && decide ((wordOf x &&& 0x7fffffff#32).toNat < (0x33800000#32).toNat)) = true
      · rw [ite_eq_left hv]
        have h' := decide_eq_true_iff.1 (Bool.and_eq_true_iff.1 hv).2
        exact half_tiny (c1 (by rwa [ax_toNat] at h')).le
      rw [ite_eq_right hv]
      cases hc : (v && tinyB (wordOf x &&& 0x7fffffff#32)) with
      | true =>
        have h' := (Bool.and_eq_true_iff.1 hc).2
        rw [(ht h').1]; exact acosK_tiny hx (ht h').2 _
      | false =>
        have hc' : tinyB (wordOf x &&& 0x7fffffff#32) = false := by
          cases v
          · refine decide_eq_false fun h' => hv ?_
            rw [Bool.not_false, Bool.true_and]
            exact decide_eq_true (lt_trans h' (by decide))
          · rwa [Bool.true_and] at hc
        rw [← va] at a1 hlo ht'
        refine acosK_ok fa hx (ht' hc') a1 hlo (fun _ => rfl) ?_
        obtain ⟨p, q, -⟩ := val_word_sign x hx
        have hu : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (bits32_lt x)
        rw [va, hu]
        by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
        · rw [decide_eq_false (by change ¬ (0x7fffffff < _); omega), abs_of_nonneg (p hs)]; rfl
        · rw [decide_eq_true (by change 0x7fffffff < _; omega), abs_of_nonpos (q (by omega)), neg_neg]; rfl
    · have v1 : Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) ∧
          val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 := by
        have := of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel); push_cast at this; exact this
      have v2 : Fin32 (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) ∧
          val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) = -1 := by
        have := of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel); push_cast at this; exact this
      have v3 : Fin32 (ExecFloat.Binary.ofNatBits 0 : Binary32) ∧
          val (ExecFloat.Binary.ofNatBits 0 : Binary32) = 0 := by
        have := of_decodes (w := 0) (q := 0) (by decide +kernel); push_cast at this; exact this
      have e1 : acosF (g4 w0 w1 w2 w3 w4) v (ExecFloat.Binary.ofNatBits 0x3f800000) =
          ExecFloat.Binary.ofNatBits 0 := by cases v <;> decide +kernel
      have e2 : acosF (g4 w0 w1 w2 w3 w4) v (ExecFloat.Binary.ofNatBits 0xbf800000) =
          ExecFloat.Binary.ofNatBits 0x3f800000 := by cases v <;> decide +kernel
      have := dom' hx h1
      rcases one_word (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) with rfl | rfl
      · rw [e1, v1.2, v3.2, show acospiR 1 = 0 by unfold acospiR; rw [Real.arccos_one, zero_div]]
        exact ⟨v3.1, zero_near _⟩
      · rw [e2, v2.2, v1.2, show acospiR (-1) = 1 by
          unfold acospiR; rw [Real.arccos_neg_one]; exact div_self Real.pi_ne_zero]
        exact ⟨v1.1, zero_near _⟩
  · unfold acosF; dsimp only
    rw [ite_eq_right fun hc => dom hx ((lim_iff x).1 hc)]; exact nan32_isNaN

/-- `mathri_asinpif_p3`, for scalar code. -/
def asinpif_p3 : CertifiedAsinpif where
  fn := asinFnS "mathri_asinpif_p3" w0 (g4IR w0 w1 w2 w3 w4)
  p := 3
  theorem_ := "Mathri.Atanpi.F32.ArcInst.asinpif_p3"
  sound := by
    rw [show (asinFnS "mathri_asinpif_p3" w0 (g4IR w0 w1 w2 w3 w4)).run = _ from
      funext (asinFnS_run (g4IR_is w0 w1 w2 w3 w4) _ _)]
    exact asinS_spec

/-- `mathri_asinpif_p3`, for SPMD code. -/
def asinpif_p3V : CertifiedAsinpif where
  fn := asinFnV "mathri_asinpif_p3_v" (g4IR w0 w1 w2 w3 w4)
  p := 3
  theorem_ := "Mathri.Atanpi.F32.ArcInst.asinpif_p3V"
  sound := by
    rw [show (asinFnV "mathri_asinpif_p3_v" (g4IR w0 w1 w2 w3 w4)).run = _ from
      funext (asinFnV_run (g4IR_is w0 w1 w2 w3 w4) _)]
    exact asinV_spec

/-- `mathri_acospif_p3`, for scalar code. -/
def acospif_p3 : CertifiedAcospif where
  fn := acosFnS "mathri_acospif_p3" (g4IR w0 w1 w2 w3 w4)
  p := 3
  theorem_ := "Mathri.Atanpi.F32.ArcInst.acospif_p3"
  sound := by
    rw [show (acosFnS "mathri_acospif_p3" (g4IR w0 w1 w2 w3 w4)).run = _ from
      funext (acosFnS_run (g4IR_is w0 w1 w2 w3 w4) _)]
    exact acosF_spec false

/-- `mathri_acospif_p3`, for SPMD code. -/
def acospif_p3V : CertifiedAcospif where
  fn := acosFnV "mathri_acospif_p3_v" (g4IR w0 w1 w2 w3 w4)
  p := 3
  theorem_ := "Mathri.Atanpi.F32.ArcInst.acospif_p3V"
  sound := by
    rw [show (acosFnV "mathri_acospif_p3_v" (g4IR w0 w1 w2 w3 w4)).run = _ from
      funext (acosFnV_run (g4IR_is w0 w1 w2 w3 w4) _)]
    exact acosF_spec true

/-- With the `cr` programs outside round-to-nearest they keep their promise in every mode. -/
theorem asinpif_p3_any (m : IR.Mode) : AsinpiSpec32 (asinpif_p3.fn.runAlt asinpifCrFma.fn m) 3 :=
  asinpif_alt asinpif_p3 asinpifCrFma asinpifCrFma_any (by decide) m

theorem asinpif_p3V_any (m : IR.Mode) : AsinpiSpec32 (asinpif_p3V.fn.runAlt asinpifCrFma.fn m) 3 :=
  asinpif_alt asinpif_p3V asinpifCrFma asinpifCrFma_any (by decide) m

theorem acospif_p3V_any (m : IR.Mode) : AcospiSpec32 (acospif_p3V.fn.runAlt acospifCrFma.fn m) 3 :=
  acospif_alt acospif_p3V acospifCrFma acospifCrFma_any (by decide) m

theorem acospif_p3_any (m : IR.Mode) : AcospiSpec32 (acospif_p3.fn.runAlt acospifCrFma.fn m) 3 :=
  acospif_alt acospif_p3 acospifCrFma acospifCrFma_any (by decide) m

end Mathri.Atanpi.F32.ArcInst
