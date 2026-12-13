/-
`cosf_in` meets `CosSpec32In` (`cosInFn_spec`): the shell's strict enclosure
(`F32.absInShell_enclX`) with the tiny path `[1⁻, 1]` (`cosTiny_enclX`) and the kernel's value within `cosfB |x|` of `cos x`
(`crCosV_spec`, the binary64 half of `crCosMain_spec`); `cos x ≠ 0` on a binary32, as `π` is
irrational.
-/
module

public import Mathri.Cos.F32.IN.Fn
public import Mathri.Cos.F32.IN.TMD
public import Mathri.Sin.F32.IN.Spec
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (absInHardOK absInShell absInShellIR absInShellIR_eval absInShell_enclX
  absInShell_nan hardWords inMain)
open Mathri.F32 (endsW_eq ne_near_one word32_lit word_and_abs)

set_option maxRecDepth 8000

/-- The ends of `cosTinyF` at `x` enclose `cos t` for `|t| < 2^-12`, `t` zero exactly when `x` is. -/
private theorem cosTiny_encl_at {x : Binary32} (hx : F32.Fin32 x) {t : ℝ} (ht : |t| < 1 / 4096)
    (h0 : F32.val x = 0 ↔ t = 0) :
    F32.Encl (cosTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (cosTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Real.cos t) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨-, -, -, s4⟩ := F32.val_word_sign x hx
  obtain ⟨hof, hov⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  have hone : (0x3f800000#32).toNat = 0x3f800000 := rfl
  unfold cosTinyF
  rw [word_and_abs _ hw]
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, hone]
    rw [h0.1 (s4 hz), Real.cos_zero]
    have := F32.encl_self hof
    rwa [hov, Rat.cast_one] at this
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  simp only [hz', ite_false, endsW_eq, hone]
  obtain ⟨hpf, hpv⟩ := F32.of_decodes (w := 0x3f7fffff) (q := 1 - 1 / 2 ^ 24)
    (by decide +kernel)
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
  have hx2 : t ^ 2 < 1 / 2 ^ 24 := by
    rw [← sq_abs]
    calc |t| ^ 2 < (1 / 4096) ^ 2 := pow_lt_pow_left₀ ht (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 24 := by norm_num
  have := F32.encl_prev (f := Real.cos t) hof (by rw [hov]; norm_num)
    (by rw [hov]; push_cast; exact Real.cos_le_one _)
    (by rw [word32_lit _ (by norm_num), hpv]; push_cast; linarith)
  rwa [word32_lit _ (by norm_num)] at this

/-- The ends of `cosTinyF` at `x` enclose `cos t` strictly, as `cosTiny_encl_at`: `[1, 1]` at the
zeros, and elsewhere `1 - 2^-24 < cos t < 1`. -/
theorem cosTiny_enclX_at {x : Binary32} (hx : F32.Fin32 x) {t : ℝ} (ht : |t| < 1 / 4096)
    (h0 : F32.val x = 0 ↔ t = 0) :
    F32.EnclX (cosTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (cosTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Real.cos t) := by
  have hE := cosTiny_encl_at hx ht h0
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨-, -, s3, s4⟩ := F32.val_word_sign x hx
  obtain ⟨hof, hov⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  have hone : (0x3f800000#32).toNat = 0x3f800000 := rfl
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · unfold cosTinyF
    rw [word_and_abs _ hw]
    simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, hone]
    rw [h0.1 (s4 hz), Real.cos_zero]
    have := F32.enclX_self hof
    rwa [hov, Rat.cast_one] at this
  have hx0 : t ≠ 0 := fun e => s3 hz (h0.2 e)
  have hpi := Real.pi_gt_three
  have hax : 0 < |t| := abs_pos.2 hx0
  have h1 : Real.cos t < 1 := by
    rw [← Real.cos_abs, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith) hax
  have h2 := Real.one_sub_sq_div_two_lt_cos hx0
  have hx2 : t ^ 2 < 1 / 2 ^ 24 := by
    rw [← sq_abs]
    calc |t| ^ 2 < (1 / 4096) ^ 2 := pow_lt_pow_left₀ ht (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 24 := by norm_num
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  have h149 : (2 : ℝ) ^ (-149 : ℤ) < 1 / 2 := by norm_num
  refine F32.enclX_pos hE (h149.trans (by linarith only [h2, hx2]))
    fun _ => ne_near_one (.inr ⟨by rw [e24]; linarith only [h2, hx2], h1⟩)

/-- The ends of `cosTinyF` enclose `cos x` below `2^-12`. -/
private theorem cosTiny_encl {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.Encl (cosTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (cosTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Real.cos (F32.val x)) :=
  cosTiny_encl_at hx ht Iff.rfl

/-- The ends of `cosTinyF` enclose `cos x` strictly below `2^-12`. -/
private theorem cosTiny_enclX {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.EnclX (cosTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (cosTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Real.cos (F32.val x)) :=
  cosTiny_enclX_at hx ht Iff.rfl

private theorem cosfB_le_one (x : ℝ) : Mathri.TMD.cosfB |x| ≤ 1 := by
  unfold Mathri.TMD.cosfB
  have := Real.abs_cos_le_one |x|
  split_ifs with h
  · have : |x| / 2 ^ 80 ≤ 2 ^ 20 / 2 ^ 80 := by gcongr
    have : (2 : ℝ) ^ 20 / 2 ^ 80 ≤ 1 / 2 := by norm_num
    nlinarith [abs_nonneg (Real.cos |x|)]
  · nlinarith [abs_nonneg (Real.cos |x|)]

/-- The binary64 value of the kernel, on an input `|x| ≥ 2^-12`: within `cosfB |x|` of `cos x`. -/
private theorem crCosV_spec {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} (hP : P.ok = true)
    (hW : W.ok P hard = true)
    (hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
      Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ))
    (hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * W.qD0 + (Real.pi / 128) ^ 2 / 2) +
        S ^ 2 * (P.c0 * W.qD1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
          1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2))
    (hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * W.qS0 + (Real.pi / 128) ^ 2 / 6) +
        S ^ 2 * (P.s0 * W.qS1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
          1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6))
    (x : Binary32) (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (crCosVF W x) ∧
      |val (crCosVF W x) - Real.cos (F32.val x)| ≤ Mathri.TMD.cosfB |F32.val x| := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨h20f, h20v⟩ := F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  have hp := Real.pi_pos
  rw [← Real.cos_abs]
  unfold crCosVF
  by_cases hf : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32)
  · -- the fast path, on `x`
    simp only [hf, ite_true]
    have hxs : |F32.val x| < 2 ^ 20 := by
      have := (F32.lt_iff (F32.abs_fin hx) h20f).1 hf
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hidx, hfin, hT, htT⟩ := crRed_spec hx hlo hxs
    have hi : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32).toNat % 256 =
        (K % 256).toNat := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have h1 : ExecFloat.Binary.toNatBits (crRedF x).2 % 2 ^ 64 % 2 ^ 32 % 256 =
          ExecFloat.Binary.toNatBits (crRedF x).2 % 256 := by omega
      rw [h1]; omega
    have hδ : 1 / 2 ^ 77 * |F32.val x| ≤ 1 / 2 ^ 40 := by
      have : 1 / 2 ^ 77 * |F32.val x| ≤ 1 / 2 ^ 77 * 2 ^ 20 :=
        mul_le_mul_of_nonneg_left hxs.le (by positivity)
      linarith [show (1 : ℝ) / 2 ^ 77 * 2 ^ 20 ≤ 1 / 2 ^ 40 by norm_num]
    obtain ⟨hkf, hkb⟩ := crKer_cos hP hW hencl hoc hos (x := F32.val x) hi hfin (by positivity) hδ
      hT htT
    have hB : Mathri.TMD.cosfB |F32.val x| = 25 / 2 ^ 54 * |Real.cos (|F32.val x|)| +
        |F32.val x| / 2 ^ 80 := by
      unfold Mathri.TMD.cosfB; simp only [hxs, ↓reduceIte]
    rw [← Real.cos_abs] at hkb
    refine ⟨hkf, hkb.trans ?_⟩
    rw [hB]
    have : 3 * (Real.pi / 128 * (1 / 2 ^ 77 * |F32.val x|)) + 1 / 2 ^ 190 ≤ |F32.val x| / 2 ^ 80 := by
      have : (1 : ℝ) / 2 ^ 190 ≤ (1 / 4096) / 2 ^ 82 := by norm_num
      have : (1 / 4096) / 2 ^ 82 ≤ |F32.val x| / 2 ^ 82 := by gcongr
      nlinarith [Real.pi_lt_d2]
    linarith
  · -- the Payne–Hanek path, on `|x|`
    simp only [hf, ite_false]
    have hbig : 2 ^ 20 ≤ |F32.val x| := by
      have := not_lt.1 (fun h => hf ((F32.lt_iff (F32.abs_fin hx) h20f).2 h))
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hidx, hfin, hT, htT⟩ := crPH_spec Mathri.Real.piLo270_lt Mathri.Real.lt_piHi270 l0 l1 l2
      l3 hrows x hx hbig
    set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
    have hi : (crPHF W.T0 W.T1 W.T2 W.T3 ux).2.toNat % 256 = (K % 256).toNat := by
      have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
      omega
    obtain ⟨hkf, hkb⟩ := crKer_cos hP hW hencl hoc hos (x := |F32.val x|) hi hfin (by positivity)
      (by norm_num) (hT.trans (by norm_num)) htT
    have hB : Mathri.TMD.cosfB |F32.val x| = 25 / 2 ^ 54 * |Real.cos (|F32.val x|)| + 1 / 2 ^ 90 := by
      unfold Mathri.TMD.cosfB; simp only [not_lt.2 hbig, ↓reduceIte]
    refine ⟨hkf, hkb.trans ?_⟩
    rw [hB]
    have : 3 * (Real.pi / 128 * (1 / 2 ^ 95)) + 1 / 2 ^ 190 ≤ (1 : ℝ) / 2 ^ 90 := by
      nlinarith [Real.pi_lt_d2]
    linarith

private theorem cosInFn_run (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash)
    (x : Binary32) : (cosInFn W ex name H).run x =
      ((absInShell false cosTinyF (crCosVF W) ex x).1,
        (absInShell false cosTinyF (crCosVF W) ex x).2.1) := by
  rw [Fn1I.run, show (cosInFn W ex name H).body = absInShellIR false cosTinyIR (crCosVIR W) ex H from rfl,
    absInShellIR_eval false (fun x => cosTinyIR_eval _ x) (crCosVIR_eval W) ex H x]

/-- **The strict enclosure of `cos x`**, given the strict axiom, with its hard cases as exceptions. -/
theorem cosInFn_spec {P : CRTab} {W : CRWords} {hard0 : List (ℕ × ℕ)} (hP : P.ok = true)
    (hW : W.ok P hard0 = true)
    (hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
      Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ))
    (hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * W.qD0 + (Real.pi / 128) ^ 2 / 2) +
        S ^ 2 * (P.c0 * W.qD1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
          1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2))
    (hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * W.qS0 + (Real.pi / 128) ^ 2 / 6) +
        S ^ 2 * (P.s0 * W.qS1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
          1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6))
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.CosfInTMD hard)
    (hhard : absInHardOK false cosTinyF (crCosVF W) ex hard = true) :
    CosSpec32In (cosInFn W ex name H).run := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [cosInFn_run]
    refine absInShell_enclX (F := Real.cos) (B := Mathri.TMD.cosfInB)
      (fun t => by simp [Real.cos_neg]) (fun t => by simp [Mathri.TMD.cosfInB, abs_neg])
      (fun x hx ht => cosTiny_enclX hx ht) (fun x hx hlo hp => ?_) htmd hw hex hhard x hx
    obtain ⟨kf, kb⟩ := crCosV_spec hP hW hencl hoc hos x hx hlo
    exact inMain kf kb (cosfB_le_one _) (Real.abs_cos_le_one _)
      (cos_ne_zero_of_grid (F32.onGrid_val hx)) hp
  · rw [cosInFn_run]; exact absInShell_nan _ _ _ _ hx

end Mathri.Cos
