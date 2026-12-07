/-
The correctly rounded binary32 `sin`: `crFn W` meets `SinSpecCR` for a checked table `P` and words
`W`, given the two polynomial obligations, the enclosures of `sin(jπ/128)`, the TMD axiom (as a
hypothesis `SinfTMD hard`) and the evaluation of the program on the hard cases.

On an input `x` with `|x| ≥ 2^-12` that is not hard, the binary64 result `r` is within
`(u + G)|sin x| + h ≤ b(|x|)` of `sin x` (`crCore`), and the axiom says all of `sin x ± b` round the
same way, so `rnd(r) = RN(sin x)` (`round_eq_of_tmd`).
-/
import Mathri.Sin.F32.CR.Fn
import Mathri.Sin.F32.Fn
import Mathri.Sin.Spec
import Mathri.Sin.F32.CR.TMD

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The checks on the words of an instance. -/
def CRWords.ok (W : CRWords) (P : CRTab) (hard : List (ℕ × ℕ)) : Bool :=
  F64.decodes W.wD0 W.qD0 && F64.decodes W.wD1 W.qD1 && F64.decodes W.wS0 W.qS0 &&
  F64.decodes W.wS1 W.qS1 && decide (|W.qD0| ≤ 1 / 2048) && decide (|W.qD1| ≤ 1 / 2 ^ 25) &&
  decide (|W.qS0| ≤ 1 / 8192) && decide (|W.qS1| ≤ 1 / 2 ^ 28) &&
  decide (W.SN.length = 256) && decide (W.CS.length = 256) && decide (W.T0.length = 256) &&
  decide (W.T1.length = 256) && decide (W.T2.length = 256) && decide (W.T3.length = 256) &&
  (List.range 256).all (fun i => F64.decodes (W.SN.getD i 0).toNat (P.snQ.getD i 0) &&
    F64.decodes (W.CS.getD i 0).toNat (P.csQ.getD i 0)) &&
  (List.range 256).all (fun b => decide (b < 147) || decide (254 < b) ||
    crRowOK Mathri.Real.piLo270 Mathri.Real.piHi270 W.T0 W.T1 W.T2 W.T3 b) &&
  W.ex.all (fun p => (hard.lookup p.1.toNat).isSome) &&
  decide (crUQ + P.G ≤ 25 / 2 ^ 54)

/-- The program on the hard cases, both signs. -/
def crHardOK (W : CRWords) (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits p.2 : Binary32) &&
    ExecFloat.Binary.toNatBits (crSinF W (ExecFloat.Binary.ofNatBits p.1)) == p.2 &&
    ExecFloat.Binary.toNatBits (crSinF W (-(ExecFloat.Binary.ofNatBits p.1 : Binary32))) ==
      ExecFloat.Binary.toNatBits (-(ExecFloat.Binary.ofNatBits p.2 : Binary32))

/-! ## Helpers -/

/-- If `a ± B` round the same way, so does everything within `B` of `a`. -/
theorem round_eq_of_tmd {a B v : ℝ} (hB : 0 ≤ B)
    (h : Model.roundAt F32.fmt (a - B) = Model.roundAt F32.fmt (a + B)) (hv : |v - a| ≤ B) :
    Model.roundAt F32.fmt v = Model.roundAt F32.fmt a := by
  have h1 := Model.roundAt_mono F32.fmt (show a - B ≤ v by linarith [(abs_le.1 hv).1])
  have h2 := Model.roundAt_mono F32.fmt (show v ≤ a + B by linarith [(abs_le.1 hv).2])
  have h3 := Model.roundAt_mono F32.fmt (show a - B ≤ a by linarith)
  have h4 := Model.roundAt_mono F32.fmt (show a ≤ a + B by linarith)
  rw [h] at h1 h3
  linarith

/-- The axiom's conclusion at `-a`. -/
theorem tmd_neg {a B : ℝ}
    (h : Model.roundAt F32.fmt (a - B) = Model.roundAt F32.fmt (a + B)) :
    Model.roundAt F32.fmt (-a - B) = Model.roundAt F32.fmt (-a + B) := by
  rw [show -a - B = -(a + B) by ring, show -a + B = -(a - B) by ring,
    Model.roundAt_neg_nearest, Model.roundAt_neg_nearest, h]

theorem lookup_mem {hard : List (ℕ × ℕ)} {w y : ℕ} (h : hard.lookup w = some y) : (w, y) ∈ hard := by
  induction hard with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hw : w = a
    · subst hw; simp [List.lookup] at h; subst h; simp
    · have : (w == a) = false := by simpa using hw
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem crExF_skip (l : List (BitVec 32 × BitVec 32)) (ux ax : BitVec 32) (d : Binary32)
    (h : ∀ p ∈ l, p.1 ≠ ax) : crExF l ux ax d = d := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w, y⟩ := p
    have hne : ax ^^^ w ≠ 0#32 := by
      intro h0
      have : ax = w := by
        have := congrArg (· ^^^ w) h0
        simpa [BitVec.xor_assoc] using this
      exact h (w, y) (by simp) this.symm
    have : ¬ (ax ^^^ w).toNat < (1#32).toNat := by
      intro hlt
      apply hne
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat] at hlt ⊢
      omega
    simp only [crExF, this, ite_false]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem toNat_xor_sign {w : ℕ} (hw : w < 2 ^ 31) :
    (BitVec.ofNat 32 w ^^^ 0x80000000#32).toNat = w + 2 ^ 31 := by
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change w ^^^ 2 ^ 31 = w + 2 ^ 31
  have hor : 2 ^ 31 * 1 + w = 2 ^ 31 * 1 ||| w := Nat.two_pow_add_eq_or_of_lt hw 1
  rw [show w + 2 ^ 31 = 2 ^ 31 * 1 + w by ring, hor]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_or, mul_one, Nat.testBit_two_pow]
  by_cases h : i = 31
  · subst h; simp [Nat.testBit_lt_two_pow hw]
  · simp [Ne.symm h]

/-! ## The main path -/

/-- The unpacked checks of the words. -/
theorem crWords_spec {W : CRWords} {P : CRTab} {hard : List (ℕ × ℕ)} (hW : W.ok P hard = true) :
    Fin64 (ExecFloat.Binary.ofNatBits W.wD0) ∧ val (ExecFloat.Binary.ofNatBits W.wD0) = W.qD0 ∧
    Fin64 (ExecFloat.Binary.ofNatBits W.wD1) ∧ val (ExecFloat.Binary.ofNatBits W.wD1) = W.qD1 ∧
    Fin64 (ExecFloat.Binary.ofNatBits W.wS0) ∧ val (ExecFloat.Binary.ofNatBits W.wS0) = W.qS0 ∧
    Fin64 (ExecFloat.Binary.ofNatBits W.wS1) ∧ val (ExecFloat.Binary.ofNatBits W.wS1) = W.qS1 ∧
    |(W.qD0 : ℝ)| ≤ 1 / 2048 ∧ |(W.qD1 : ℝ)| ≤ 1 / 2 ^ 25 ∧ |(W.qS0 : ℝ)| ≤ 1 / 8192 ∧
    |(W.qS1 : ℝ)| ≤ 1 / 2 ^ 28 ∧
    W.SN.length = 256 ∧ W.CS.length = 256 ∧ W.T0.length = 256 ∧ W.T1.length = 256 ∧
    W.T2.length = 256 ∧ W.T3.length = 256 ∧
    (∀ i < 256, Fin64 (ExecFloat.Binary.ofNatBits (W.SN.getD i 0).toNat) ∧
      val (ExecFloat.Binary.ofNatBits (W.SN.getD i 0).toNat) = P.snQ.getD i 0 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (W.CS.getD i 0).toNat) ∧
      val (ExecFloat.Binary.ofNatBits (W.CS.getD i 0).toNat) = P.csQ.getD i 0) ∧
    (∀ b, 147 ≤ b → b ≤ 254 →
      crRowOK Mathri.Real.piLo270 Mathri.Real.piHi270 W.T0 W.T1 W.T2 W.T3 b = true) ∧
    (∀ p ∈ W.ex, (hard.lookup p.1.toNat).isSome = true) ∧
    u + (P.G : ℝ) ≤ 25 / 2 ^ 54 := by
  simp only [CRWords.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc] at hW
  obtain ⟨h0, h1, h2, h3, a0, a1, a2, a3, l0, l1, l2, l3, l4, l5, hsc, hrows, hex, hG⟩ := hW
  obtain ⟨f0, v0⟩ := F64.of_decodes h0
  obtain ⟨f1, v1⟩ := F64.of_decodes h1
  obtain ⟨f2, v2⟩ := F64.of_decodes h2
  obtain ⟨f3, v3⟩ := F64.of_decodes h3
  refine ⟨f0, v0, f1, v1, f2, v2, f3, v3, ?_, ?_, ?_, ?_, l0, l1, l2, l3, l4, l5, ?_, ?_, hex, ?_⟩
  · have : ((|W.qD0| : ℚ) : ℝ) ≤ ((1 / 2048 : ℚ) : ℝ) := Rat.cast_le.2 a0
    push_cast at this; exact this
  · have : ((|W.qD1| : ℚ) : ℝ) ≤ ((1 / 2 ^ 25 : ℚ) : ℝ) := Rat.cast_le.2 a1
    push_cast at this; exact this
  · have : ((|W.qS0| : ℚ) : ℝ) ≤ ((1 / 8192 : ℚ) : ℝ) := Rat.cast_le.2 a2
    push_cast at this; exact this
  · have : ((|W.qS1| : ℚ) : ℝ) ≤ ((1 / 2 ^ 28 : ℚ) : ℝ) := Rat.cast_le.2 a3
    push_cast at this; exact this
  · intro i hi
    obtain ⟨hs, hc⟩ := hsc i hi
    obtain ⟨fs, vs⟩ := F64.of_decodes hs
    obtain ⟨fc, vc⟩ := F64.of_decodes hc
    exact ⟨fs, vs, fc, vc⟩
  · intro b h1 h2
    have := hrows b (by omega)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with (h | h) | h
    · omega
    · omega
    · exact h
  · have : ((crUQ + P.G : ℚ) : ℝ) ≤ ((25 / 2 ^ 54 : ℚ) : ℝ) := Rat.cast_le.2 hG
    push_cast at this; rw [crUQ_eq] at this; exact this

/-- The kernel at the index of a reduction. -/
theorem crKer_spec {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} (hP : P.ok = true)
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
    {x : ℝ} {K : ℤ} {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64}
    (ht : Fin64 t) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 40)
    (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ u * |x * (128 / Real.pi) - K| + δ) :
    Fin64 (crKerF W t i) ∧
      |val (crKerF W t i) - Real.sin x| ≤
        25 / 2 ^ 54 * |Real.sin x| + 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 190 := by
  obtain ⟨f0, v0, f1, v1, f2, v2, f3, v3, a0, a1, a2, a3, lSN, lCS, -, -, -, -, hsc, -, -, hG⟩ :=
    crWords_spec hW
  have hK : (K % 256).toNat < 256 := by
    have := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    have := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    omega
  obtain ⟨fs, vs, fc, vc⟩ := hsc _ hK
  unfold crKerF
  rw [lSN, lCS, hi]
  rw [← v0, ← v1] at hoc
  rw [← v2, ← v3] at hos
  obtain ⟨hfin, hb⟩ := crCore hP hencl f0 f1 f2 f3 (by rw [v0]; exact a0) (by rw [v1]; exact a1)
    (by rw [v2]; exact a2) (by rw [v3]; exact a3) hoc hos (x := x) (K := K) ⟨fs, vs⟩ ⟨fc, vc⟩ ht hδ0 hδ hT htT
  refine ⟨hfin, hb.trans ?_⟩
  have : (u + P.G) * |Real.sin x| ≤ 25 / 2 ^ 54 * |Real.sin x| :=
    mul_le_mul_of_nonneg_right hG (abs_nonneg _)
  linarith

/-- The final rounding: within `B` of `a` where `a ± B` round the same way. -/
theorem crRnd_spec {r : Binary64} (hr : Fin64 r) {a B : ℝ} (ha : |a| ≤ 1) (hB0 : 0 ≤ B) (hB : B ≤ 1)
    (h : |val r - a| ≤ B) (htmd : Model.roundAt F32.fmt (a - B) = Model.roundAt F32.fmt (a + B)) :
    F32.Fin32 (rndF r) ∧ F32.val (rndF r) = Model.roundAt F32.fmt a := by
  have hr2 : |val r| ≤ 2 ^ (127 : ℤ) := by
    have := abs_le_of_sub h
    have : (2 : ℝ) ≤ 2 ^ (127 : ℤ) := by
      calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
        _ ≤ 2 ^ (127 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  obtain ⟨f, v⟩ := rnd_spec hr hr2
  exact ⟨f, v.trans (round_eq_of_tmd hB0 htmd h)⟩

theorem sinfB_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Mathri.TMD.sinfB x := by
  unfold Mathri.TMD.sinfB; split_ifs <;> positivity

/-- The axiom at `sin x` from the axiom at `sin |x|`. -/
theorem tmd_abs {v : ℝ}
    (h : Model.roundAt F32.fmt (Real.sin |v| - Mathri.TMD.sinfB |v|) =
      Model.roundAt F32.fmt (Real.sin |v| + Mathri.TMD.sinfB |v|)) :
    Model.roundAt F32.fmt (Real.sin v - Mathri.TMD.sinfB |v|) =
      Model.roundAt F32.fmt (Real.sin v + Mathri.TMD.sinfB |v|) := by
  rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg hv] at h ⊢; exact h
  · have := tmd_neg h
    rw [abs_of_neg hv, Real.sin_neg, neg_neg] at this
    rw [abs_of_neg hv]; exact this

/-- The two reductions, the kernel and the rounding, on an input that is not hard. -/
theorem crMain_spec {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} (hP : P.ok = true)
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
    (x : Binary32) (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (htmd : Model.roundAt F32.fmt (Real.sin |F32.val x| - Mathri.TMD.sinfB |F32.val x|) =
      Model.roundAt F32.fmt (Real.sin |F32.val x| + Mathri.TMD.sinfB |F32.val x|)) :
    F32.Fin32 (crMainF W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      F32.val (crMainF W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) =
        Model.roundAt F32.fmt (Real.sin (F32.val x)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨h20f, h20v⟩ := Mathri.Sin.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_d2
  have hB0 := sinfB_nonneg (abs_nonneg (F32.val x))
  have hS1 := Real.abs_sin_le_one (F32.val x)
  unfold crMainF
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
    refine crRnd_spec hkf hS1 hB0 ?_ ?_ (tmd_abs htmd)
    · rw [hB]; have := Real.abs_sin_le_one |F32.val x|
      have : |F32.val x| / 2 ^ 80 ≤ 2 ^ 20 / 2 ^ 80 := by gcongr
      have : (2 : ℝ) ^ 20 / 2 ^ 80 ≤ 1 / 2 := by norm_num
      nlinarith
    · refine hkb.trans ?_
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
    have hSa := Real.abs_sin_le_one |F32.val x|
    obtain ⟨hyf, hyv⟩ := crRnd_spec hkf hSa hB0
      (by rw [hB]; nlinarith [abs_nonneg (Real.sin |F32.val x|)])
      (hkb.trans (by
        rw [hB]
        have : 3 * (Real.pi / 128 * (1 / 2 ^ 95)) + 1 / 2 ^ 190 ≤ (1 : ℝ) / 2 ^ 90 := by nlinarith
        linarith)) htmd
    obtain ⟨h0f, h0v⟩ := Mathri.Sin.of_decodes (w := 0) (q := 0) (by decide +kernel)
    by_cases hn : x < (ExecFloat.Binary.ofNatBits 0 : Binary32)
    · simp only [hn, ite_true]
      have hneg : F32.val x < 0 := by
        have := (F32.lt_iff hx h0f).1 hn; rw [h0v] at this; push_cast at this; exact this
      refine ⟨F32.neg_fin hyf, ?_⟩
      rw [F32.val_neg hyf, hyv, abs_of_neg hneg, Real.sin_neg, Model.roundAt_neg_nearest, neg_neg]
    · simp only [hn, ite_false]
      have hpos : 0 ≤ F32.val x := by
        have := not_lt.1 (fun h => hn ((F32.lt_iff hx h0f).2 (by rw [h0v]; push_cast; exact h)))
        exact this
      rw [abs_of_nonneg hpos] at hyv
      exact ⟨hyf, hyv⟩

/-! ## The whole function -/

theorem crFn_spec (P : CRTab) (W : CRWords) (name : String) {hard : List (ℕ × ℕ)}
    (hP : P.ok = true) (hW : W.ok P hard = true)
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
    (htmd : Mathri.TMD.SinfTMD hard) (hhard : crHardOK W hard = true) :
    SinSpecCR (crFn W name).run := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.Sin.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  have hfinlt : ∀ x : Binary32, F32.Fin32 x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by
    intro x hx
    have hfw := (F32.fin_iff_word x).1 hx
    have := hw x; omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [crFn_run]
    by_cases ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32)
    · -- tiny inputs
      unfold crSinF
      rw [word_abs_toNat _ (hw x), hinf]
      simp only [hfinlt x hx, ht, ite_true]
      refine ⟨hx, ?_⟩
      by_cases h0 : F32.val x = 0
      · rw [h0, Real.sin_zero, ← h0, F32.roundAt_of_onGrid (F32.onGrid_val hx)]
      · have : |F32.val x| < 1 / 4096 := by
          have := (F32.lt_iff (F32.abs_fin hx) htf).1 ht
          rw [F32.val_abs hx, htv] at this; push_cast at this; exact this
        exact (roundAt_sin_tiny (F32.onGrid_val hx) h0 this).symm
    have hlo : 1 / 4096 ≤ |F32.val x| := by
      by_contra hc
      push Not at hc
      apply ht
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv]; push_cast; exact hc
    obtain ⟨xa, hxa⟩ : ∃ xa, xa = ExecFloat.Binary.abs x := ⟨_, rfl⟩
    have fa : F32.Fin32 xa := hxa ▸ F32.abs_fin hx
    have va : F32.val xa = |F32.val x| := hxa ▸ F32.val_abs hx
    have hwa : ExecFloat.Binary.toNatBits xa = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
      hxa ▸ F32.toNatBits_abs32 x
    have h := htmd xa fa (by rw [va]; exact hlo)
    cases hl : hard.lookup (ExecFloat.Binary.toNatBits xa) with
    | none =>
      rw [hl] at h
      unfold crSinF
      rw [word_abs_toNat _ (hw x), hinf]
      simp only [hfinlt x hx, ↓reduceIte]
      simp only [ht, ↓reduceIte]
      rw [crExF_skip]
      · rw [va] at h
        exact crMain_spec hP hW hencl hoc hos x hx hlo h
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hex, -⟩ := crWords_spec hW
        intro p hp he
        have := hex p hp
        rw [he, word_abs_toNat _ (hw x), ← hwa, hl] at this
        simp at this
    | some y =>
      rw [hl] at h
      have hm := List.all_eq_true.1 hhard _ (lookup_mem hl)
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨hyf, hpos⟩, hneg⟩ := hm
      have hw31 : ExecFloat.Binary.toNatBits xa < 2 ^ 31 := by rw [hwa]; exact Nat.mod_lt _ (by norm_num)
      have hxa' : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits xa) : Binary32) = xa :=
        ExecFloat.Binary.ofNatBits_toNatBits xa
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · -- `x = |x|`
        have hxx : xa = x := by
          rw [← ExecFloat.Binary.ofNatBits_toNatBits xa, ← ExecFloat.Binary.ofNatBits_toNatBits x, hwa,
            Nat.mod_eq_of_lt hs]
        rw [hxa', hxx] at hpos
        have e : crSinF W x = ExecFloat.Binary.ofNatBits y := by
          rw [← hpos, ExecFloat.Binary.ofNatBits_toNatBits]
        rw [e]
        refine ⟨hyf, ?_⟩
        rw [← h, hxx]
      · -- `x = -|x|`
        have hxw : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits xa + 2 ^ 31 := by
          have := hw x; rw [hwa]; omega
        have hxn : x = -xa := by
          rw [← hxa', ← F32.ofNatBits_xor_sign, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by
            change ExecFloat.Binary.toNatBits xa < 2 ^ 32; omega), toNat_xor_sign hw31, ← hxw,
            ExecFloat.Binary.ofNatBits_toNatBits]
        rw [hxa', ← hxn] at hneg
        have e : crSinF W x = -(ExecFloat.Binary.ofNatBits y : Binary32) := by
          rw [← ExecFloat.Binary.ofNatBits_toNatBits (crSinF W x), hneg,
            ExecFloat.Binary.ofNatBits_toNatBits]
        rw [e]
        refine ⟨F32.neg_fin hyf, ?_⟩
        have hvx : F32.val x = -F32.val xa := by rw [hxn]; exact F32.val_neg fa
        rw [F32.val_neg hyf, ← h, hvx, Real.sin_neg, Model.roundAt_neg_nearest]
  · -- NaN and infinities
    intro x hx
    rw [crFn_run]
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((F32.fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold crSinF
    rw [word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide
  · -- signed zeros
    intro x hx h0
    rw [crFn_run]
    unfold crSinF
    rw [word_abs_toNat _ (hw x), hinf]
    have ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) := by
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, h0, abs_zero, htv]; norm_num
    simp only [hfinlt x hx, ht, ite_true]

end Mathri.Sin
