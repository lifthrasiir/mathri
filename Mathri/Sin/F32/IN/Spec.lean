/-
`sinf_in` against a strict enclosure (`F32.EnclX`) of `sin` (`sinInFn_spec`), through the
shell's `F32.absInShell_enclX`.

The kernel's value is within `sinfB |x|` of `sin x` (`crSinV_spec`, the binary64 half of
`crMain_spec`); the axiom's `2^-150` beyond that keeps `+0` away from `sin x`, so `|v| > 2^-150`
(`sin x ≠ 0` on a nonzero binary32, as `π` is irrational). Below `2^-12` the ends of
`F32.tinyBelowF` enclose `sin x` strictly (`sinTiny_enclX`).
-/
module

public import Mathri.Sin.F32.IN.Fn
public import Mathri.Sin.F32.IN.TMD
public import Mathri.Sin.F32.CR.Spec
public import Mathri.F32.InShellSpec
import Mathri.F32.Decode
import Mathri.Sin.F32.CR.Tiny

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (absInHardOK absInShell absInShellIR absInShellIR_eval absInShell_enclX
  absInShell_nan absInShell_zero hardWords inMain rn_side_dn rn_side_up tinyBelowF tinyBelowIR
  tinyBelowIR_eval)
open Mathri.F32 (Ends32 endsW_eq exNone exWordF exWordF_look word32_lit word_and_abs)
open Mathri.F32 (word32_toNat)

set_option maxRecDepth 8000

/-! ## Near zero -/

/-- The ends of `tinyBelowF` enclose `sin x` below `2^-12`. -/
private theorem sinTiny_encl {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.Encl (tinyBelowF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (tinyBelowF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Real.sin (F32.val x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x hx
  unfold tinyBelowF
  rw [word_and_abs _ hw, word32_toNat x]
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]
    rw [s4 hz, Real.sin_zero, ← s4 hz]
    exact F32.encl_self hx
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  have hx0 := s3 hz
  have hr := roundAt_sin_tiny (F32.onGrid_val hx) hx0 ht
  have hpos : 0 < ExecFloat.Binary.toNatBits x := by omega
  have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat =
      ExecFloat.Binary.toNatBits x - 1 := F32.word32_sub_one hpos hw
  simp only [hz', ite_false, endsW_eq, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits, e1]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hs' : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_true]
    have xp : 0 < F32.val x := lt_of_le_of_ne (s1 hs) (Ne.symm hx0)
    obtain ⟨fP, -, lP, aP⟩ := F32.prev_spec (.inl ⟨hx, xp⟩)
    exact F32.encl_dn hx (.inr ⟨fP, lP hx⟩) (fun z hz hzc => ⟨fP, aP z hz (.inr hzc)⟩)
      (Real.sin_le xp.le) (rn_side_dn hr)
  · have hs' : ¬ ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_false]
    have xn : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) hx0
    obtain ⟨fN, lN, aN⟩ := F32.next_neg hx xn
    have h1 : F32.val x ≤ Real.sin (F32.val x) := by
      have := Real.sin_le (x := -F32.val x) (by linarith)
      rw [Real.sin_neg] at this; linarith
    exact F32.encl_up hx (.inr ⟨fN, lN⟩) (fun z hz hcz => ⟨fN, aN z hz hcz⟩) h1 (rn_side_up hr)

/-- The ends of `tinyBelowF` enclose `sin x` strictly below `2^-12`: `[x, x]` at the zeros, and
elsewhere `sin x` rounds to nearest to `x ≠ sin x`; the inner end has the sign of `x`. -/
private theorem sinTiny_enclX {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.EnclX (tinyBelowF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (tinyBelowF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Real.sin (F32.val x)) := by
  have hE := sinTiny_encl hx ht
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x hx
  have hpi := Real.pi_gt_three
  unfold tinyBelowF at hE ⊢
  rw [word_and_abs _ hw, word32_toNat x] at hE ⊢
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]
    rw [s4 hz, Real.sin_zero, ← s4 hz]
    exact F32.enclX_self hx
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  have hx0 := s3 hz
  have hr := roundAt_sin_tiny (F32.onGrid_val hx) hx0 ht
  have hpos : 0 < ExecFloat.Binary.toNatBits x := by omega
  have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat =
      ExecFloat.Binary.toNatBits x - 1 := F32.word32_sub_one hpos hw
  simp only [hz', ite_false, endsW_eq, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits, e1] at hE ⊢
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hs' : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_true] at hE ⊢
    have xp : 0 < F32.val x := lt_of_le_of_ne (s1 hs) (Ne.symm hx0)
    refine F32.enclX_rn hE hr (Real.sin_lt xp).ne (fun _ _ _ => ?_) (fun hn => absurd hn ?_)
    · rw [F32.signBit_word _ (by omega)]; simp only [decide_eq_false_iff_not]; omega
    · exact not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi xp.le (by
        have := le_abs_self (F32.val x); linarith))
  · have hs' : ¬ ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_false] at hE ⊢
    have xn : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) hx0
    have hsx : F32.val x < Real.sin (F32.val x) := by
      have := Real.sin_lt (x := -F32.val x) (by linarith)
      rw [Real.sin_neg] at this; linarith
    refine F32.enclX_rn hE hr hsx.ne' (fun hp => absurd hp ?_) (fun _ _ _ => ?_)
    · exact not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le xn.le (by
        have := neg_abs_le (F32.val x); linarith))
    · rw [F32.signBit_word _ (by omega)]; simp only [decide_eq_true_eq]; omega

/-! ## The kernel -/

/-- `sin x ≠ 0` on a nonzero grid point: `π` is irrational. -/
theorem sin_ne_zero_of_grid {x : ℝ} (hg : F32.OnGrid x) (h0 : x ≠ 0) : Real.sin x ≠ 0 := by
  intro hs
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
  obtain ⟨m, e, rfl, -, -⟩ := hg
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hn; exact h0 hn.symm
  exact irrational_pi ⟨(m : ℚ) * 2 ^ e / n, by push_cast; field_simp; linarith⟩

/-- `cos x ≠ 0` on a grid point: `π` is irrational. -/
theorem cos_ne_zero_of_grid {x : ℝ} (hg : F32.OnGrid x) : Real.cos x ≠ 0 := by
  intro hc
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
  obtain ⟨m, e, rfl, -, -⟩ := hg
  have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by
    intro h
    have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  exact irrational_pi ⟨2 * (m : ℚ) * 2 ^ e / (2 * k + 1), by push_cast; field_simp; linarith⟩

/-- The binary64 value of the kernel, on an input `|x| ≥ 2^-12`: within `sinfB |x|` of `sin x`. -/
private theorem crSinV_spec {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} (hP : P.ok = true)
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
    Fin64 (crSinVF W x) ∧
      |val (crSinVF W x) - Real.sin (F32.val x)| ≤ Mathri.TMD.sinfB |F32.val x| := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨h20f, h20v⟩ := F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_d2
  unfold crSinVF
  by_cases hf : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32)
  · -- the fast path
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
    obtain ⟨hkf, hkb⟩ := crKer_spec hP hW hencl hoc hos (x := F32.val x) hi hfin (by positivity) hδ
      hT htT
    have hB : Mathri.TMD.sinfB |F32.val x| = 25 / 2 ^ 54 * |Real.sin (|F32.val x|)| +
        |F32.val x| / 2 ^ 80 := by
      unfold Mathri.TMD.sinfB; simp only [hxs, ↓reduceIte]
    have hsa : |Real.sin (|F32.val x|)| = |Real.sin (F32.val x)| := by
      rcases le_or_gt 0 (F32.val x) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, abs_neg]
    refine ⟨hkf, hkb.trans ?_⟩
    rw [hB, hsa]
    have : 3 * (Real.pi / 128 * (1 / 2 ^ 77 * |F32.val x|)) + 1 / 2 ^ 190 ≤ |F32.val x| / 2 ^ 80 := by
      have : (1 : ℝ) / 2 ^ 190 ≤ (1 / 4096) / 2 ^ 82 := by norm_num
      have : (1 / 4096) / 2 ^ 82 ≤ |F32.val x| / 2 ^ 82 := by gcongr
      nlinarith
    linarith
  · -- the Payne–Hanek path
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
    obtain ⟨hkf, hkb⟩ := crKer_spec hP hW hencl hoc hos (x := |F32.val x|) hi hfin (by positivity)
      (by norm_num) (hT.trans (by norm_num)) htT
    have hB : Mathri.TMD.sinfB |F32.val x| = 25 / 2 ^ 54 * |Real.sin (|F32.val x|)| + 1 / 2 ^ 90 := by
      unfold Mathri.TMD.sinfB; simp only [not_lt.2 hbig, ↓reduceIte]
    have hb : |val (crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2) -
        Real.sin (|F32.val x|)| ≤ Mathri.TMD.sinfB |F32.val x| := hkb.trans (by
      rw [hB]
      have : 3 * (Real.pi / 128 * (1 / 2 ^ 95)) + 1 / 2 ^ 190 ≤ (1 : ℝ) / 2 ^ 90 := by nlinarith
      linarith)
    obtain ⟨h0f, h0v⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    by_cases hn : x < (ExecFloat.Binary.ofNatBits 0 : Binary32)
    · simp only [hn, ite_true]
      have hneg : F32.val x < 0 := by
        have := (F32.lt_iff hx h0f).1 hn; rw [h0v] at this; push_cast at this; exact this
      refine ⟨F64.neg_fin hkf, ?_⟩
      rw [F64.val_neg hkf]
      rw [abs_of_neg hneg] at hb ⊢
      rw [Real.sin_neg] at hb
      rw [show -val (crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2) -
        Real.sin (F32.val x) = -(val (crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1
          (crPHF W.T0 W.T1 W.T2 W.T3 ux).2) - -Real.sin (F32.val x)) by ring, abs_neg]
      exact hb
    · simp only [hn, ite_false]
      have hpos : 0 ≤ F32.val x := not_lt.1 (fun h => hn ((F32.lt_iff hx h0f).2 (by
        rw [h0v]; push_cast; exact h)))
      rw [abs_of_nonneg hpos] at hb ⊢
      exact ⟨hkf, hb⟩

private theorem sinfB_le_one (x : ℝ) : Mathri.TMD.sinfB |x| ≤ 1 := by
  unfold Mathri.TMD.sinfB
  have := Real.abs_sin_le_one |x|
  split_ifs with h
  · have : |x| / 2 ^ 80 ≤ 2 ^ 20 / 2 ^ 80 := by gcongr
    have : (2 : ℝ) ^ 20 / 2 ^ 80 ≤ 1 / 2 := by norm_num
    nlinarith [abs_nonneg (Real.sin |x|)]
  · nlinarith [abs_nonneg (Real.sin |x|)]

/-! ## `sinf_in` -/

private theorem sinInFn_run (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash)
    (x : Binary32) : (sinInFn W ex name H).run x =
      ((absInShell true tinyBelowF (crSinVF W) ex x).1,
        (absInShell true tinyBelowF (crSinVF W) ex x).2.1) := by
  rw [Fn1I.run, show (sinInFn W ex name H).body = absInShellIR true tinyBelowIR (crSinVIR W) ex H from rfl,
    absInShellIR_eval true (fun x => tinyBelowIR_eval _ x) (crSinVIR_eval W) ex H x]

/-- **The strict enclosure of `sin x`**, given the strict axiom, with its hard cases as exceptions. -/
theorem sinInFn_spec {P : CRTab} {W : CRWords} {hard0 : List (ℕ × ℕ)} (hP : P.ok = true)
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
    (htmd : Mathri.TMD.SinfInTMD hard)
    (hhard : absInHardOK true tinyBelowF (crSinVF W) ex hard = true) :
    SinSpec32In (sinInFn W ex name H).run := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [sinInFn_run]
    refine absInShell_enclX (F := Real.sin) (B := Mathri.TMD.sinfInB)
      (fun t => by simp [Real.sin_neg]) (fun t => by simp [Mathri.TMD.sinfInB, abs_neg])
      (fun x hx ht => sinTiny_enclX hx ht) (fun x hx hlo hp => ?_) htmd hw hex hhard x hx
    obtain ⟨kf, kb⟩ := crSinV_spec hP hW hencl hoc hos x hx hlo
    have hx0 : F32.val x ≠ 0 := by
      intro h; rw [h, abs_zero] at hlo; norm_num at hlo
    exact inMain kf kb (sinfB_le_one _) (Real.abs_sin_le_one _)
      (sin_ne_zero_of_grid (F32.onGrid_val hx) hx0) hp
  · rw [sinInFn_run]; exact absInShell_nan _ _ _ _ hx
  · rw [sinInFn_run]
    refine absInShell_zero _ _ _ (fun x hx h0 => ?_) hx h0
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    obtain ⟨-, -, -, s4⟩ := F32.val_word_sign x hx
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
    unfold tinyBelowF
    rw [word_and_abs _ hw, hz]
    simp only [show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]

end Mathri.Sin
