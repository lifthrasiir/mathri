/-
`mathri_cosf_p0_any` (`anyCosFnG`) is faithful in every rounding mode, with no axiom, with any
kernel `k` with the rounding error of `Mathri.Sin.crK_roundM` (`anyCosFnG_faithful`), as
`Mathri.Sin.anySinFnG_faithful` for `sin`: the kernel at the entry `K + 64` computes
`sin(x + π/2) = cos x` with the bound of `anyKerM_spec` (`anyKerM_cos`), and every binary32
`x` has `|cos x| ≥ 2^-31`. Tiny inputs return `1`, `RN(cos x)`.
-/
module

public import Mathri.Cos.F32.P0.AnyFn
import Mathri.Sin.F32.P0.AnySpec
public import Mathri.Cos.F32.CR.Faithful

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word_abs_toNat)

/-- **The kernel at the entry `K + 64` is a `cos`**, in the mode `m`. -/
private theorem anyKerM_cos {K7 : Ker7} (hKR : KRoundOK K7 (1 / 2 ^ 189)) {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)}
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
    {x : ℝ} {K : ℤ} {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64}
    (ht : Fin64 t) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 40)
    (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ 4 * u * |x * (128 / Real.pi) - K| + δ) :
    Fin64 (kerAt K7 W t (i + 64#32)) ∧
      |val (kerAt K7 W t (i + 64#32)) - Real.cos x| ≤
        200 / 2 ^ 54 * |Real.cos x| + 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 := by
  have e : (x + Real.pi / 2) * (128 / Real.pi) - ((K + 64 : ℤ) : ℝ) = x * (128 / Real.pi) - K := by
    have := Real.pi_pos.ne'
    push_cast; field_simp; ring
  have h := anyKerM_spec hKR hP hW hencl hoc hos (x := x + Real.pi / 2) (K := K + 64) (idx64 hi) ht
    hδ0 hδ (by rw [e]; exact hT) (by rw [e]; exact htT)
  rwa [Real.sin_add_pi_div_two] at h

/-- The fast path in the mode `m`. -/
private theorem anyCosFastG_faithful (m : Mode) {K7 : Ker7} (hKR : KRoundOK K7 (1 / 2 ^ 189))
    {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)}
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
    {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) (hxs : |F32.val x| < 2 ^ 20)
    (hs : 1 / 2 ^ 31 ≤ |Real.cos (F32.val x)|) :
    F32.Fin32 (F32.rndBF m (kerAt K7 W (crRedNM m x).1 ((crRedNM m x).2 + 64#32))) ∧
      |F32.val (F32.rndBF m (kerAt K7 W (crRedNM m x).1 ((crRedNM m x).2 + 64#32))) -
        Real.cos (F32.val x)| ≤ F32.ulp (Real.cos (F32.val x)) := by
  obtain ⟨K, δ, hi, hfin, hT, hδ0, hδ1, hδ2, htT⟩ := crRedNM_spec m hx hlo hxs
  obtain ⟨hkf, hkb⟩ := anyKerM_cos hKR hP hW hencl hoc hos (x := F32.val x) hi hfin hδ0
    (hδ1.trans (by norm_num)) hT (red_4u htT)
  refine rndB_faithful m hkf (Real.abs_cos_le_one _) (hkb.trans ?_)
  have hp4 := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  by_cases hX7 : 1 / 128 ≤ |F32.val x|
  · refine anyKerG_rel hs le_rfl ?_
    have h1 : δ ≤ 1 / 2 ^ 54 := by
      have := hδ2 hX7
      have : |F32.val x| / 2 ^ 74 ≤ 2 ^ 20 / 2 ^ 74 := by gcongr
      linarith [show (2 : ℝ) ^ 20 / 2 ^ 74 = 1 / 2 ^ 54 by norm_num]
    have : Real.pi / 128 * δ ≤ 3.15 / 128 * (1 / 2 ^ 54) :=
      mul_le_mul (by linarith) h1 hδ0 (by norm_num)
    linarith
  · have hc : 1 / 2 ≤ |Real.cos (F32.val x)| := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := F32.val x)
      have h2 : F32.val x ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (F32.val x), not_le.1 hX7]
      exact le_trans (by linarith) (le_abs_self _)
    refine anyKerG_rel (D := 1 / 2) hc (by norm_num) ?_
    have : Real.pi / 128 * δ ≤ 4 / 128 * (1 / 2 ^ 47) :=
      mul_le_mul (by linarith) hδ1 hδ0 (by norm_num)
    linarith

/-- The Payne–Hanek path in the mode `m`, on `|x|`. -/
private theorem anyCosSlowG_faithful (m : Mode) {K7 : Ker7} (hKR : KRoundOK K7 (1 / 2 ^ 189))
    {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)}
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
    {x : Binary32} (hx : F32.Fin32 x) (hbig : 2 ^ 20 ≤ |F32.val x|)
    (hs : 1 / 2 ^ 31 ≤ |Real.cos (|F32.val x|)|) :
    F32.Fin32 (F32.rndBF m (kerAt K7 W
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        ((crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2 + 64#32))) ∧
      |F32.val (F32.rndBF m (kerAt K7 W
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        ((crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2 + 64#32))) -
        Real.cos (|F32.val x|)| ≤ F32.ulp (Real.cos (|F32.val x|)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨K, hidx, hfin, hT, htT⟩ := crPHM_spec m Mathri.Real.piLo270_lt Mathri.Real.lt_piHi270
    l0 l1 l2 l3 hrows x hx hbig
  set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  have hi : (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2.toNat % 256 = (K % 256).toNat := by
    have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    omega
  obtain ⟨hkf, hkb⟩ := anyKerM_cos hKR hP hW hencl hoc hos (x := |F32.val x|) hi hfin
    (by positivity) (by norm_num) (hT.trans (by norm_num)) (red_4u htT)
  refine rndB_faithful m hkf (Real.abs_cos_le_one _) (hkb.trans (anyKerG_rel hs le_rfl ?_))
  have : Real.pi / 128 * (1 / 2 ^ 94) ≤ 4 / 128 * (1 / 2 ^ 94) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by norm_num)
  linarith

/-- **`mathri_cosf_p0_any` is faithful in every rounding mode**, given the distance `2^-30` from
binary32 values to the odd multiples of π/2. -/
theorem anyCosFnG_faithful (k : KerImpl) (P : CRTab) (W : CRWords) (name : String) {hard : List (ℕ × ℕ)}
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
    (hdist : ∀ x : Binary32, F32.Fin32 x → ∀ k : ℤ, k % 2 = 1 →
      (1 / 2 ^ 30 : ℝ) ≤ |F32.val x - k * (Real.pi / 2)|)
    (m : Mode) : CosSpecFull ((anyCosFnG k W name).runM m) 0 := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  obtain ⟨h1f, h1v⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  obtain ⟨h20f, h20v⟩ := Mathri.F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  have hfinlt : ∀ x : Binary32, F32.Fin32 x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by
    intro x hx
    have hfw := (F32.fin_iff_word x).1 hx
    have := hw x; omega
  have hrun : (anyCosFnG k W name).runM m = anyCosFG m (k.F m) W :=
    funext (anyCosFnG_runM m k W name)
  rw [hrun]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [zpow_zero, one_mul]
    unfold anyCosFG
    rw [word_abs_toNat _ (hw x), hinf]
    simp only [hfinlt x hx, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32)
    · -- tiny inputs: `1 = RN(cos x)`
      simp only [ht, ite_true]
      refine ⟨h1f, ?_⟩
      have : |F32.val x| < 1 / 4096 := by
        have := (F32.lt_iff (F32.abs_fin hx) htf).1 ht
        rw [F32.val_abs hx, htv] at this; push_cast at this; exact this
      have e := roundAt_cos_tiny this
      rw [h1v, show ((1 : ℚ) : ℝ) = 1 by norm_num, ← e]
      exact F32.faithful (by rw [sub_self, abs_zero]; linarith [ulp_nonneg32 (Real.cos (F32.val x))])
    have hlo : 1 / 4096 ≤ |F32.val x| := by
      by_contra hc
      push Not at hc
      apply ht
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv]; push_cast; exact hc
    simp only [ht, ↓reduceIte]
    have hs : 1 / 2 ^ 31 ≤ |Real.cos (F32.val x)| := by
      have h := abs_cos_ge_of_dist (x := F32.val x) (δ := 1 / 2 ^ 30) (hdist x hx)
      have : (1 : ℝ) / 2 ^ 31 ≤ 2 / Real.pi * (1 / 2 ^ 30) := by
        rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
        nlinarith [Real.pi_lt_d2]
      linarith
    by_cases hf : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32)
    · simp only [hf, ite_true]
      have hxs : |F32.val x| < 2 ^ 20 := by
        have := (F32.lt_iff (F32.abs_fin hx) h20f).1 hf
        rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
      exact anyCosFastG_faithful m (k.round m) hP hW hencl hoc hos hx hlo hxs hs
    · simp only [hf, ite_false]
      have hbig : 2 ^ 20 ≤ |F32.val x| := by
        have := not_lt.1 (fun h => hf ((F32.lt_iff (F32.abs_fin hx) h20f).2 h))
        rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
      rw [← Real.cos_abs] at hs ⊢
      exact anyCosSlowG_faithful m (k.round m) hP hW hencl hoc hos hx hbig hs
  · -- NaN and infinities
    intro x hx
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((F32.fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold anyCosFG
    rw [word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide

/-- The same in round-to-nearest. -/
theorem anyCosFnG_faithful_rn (k : KerImpl) (P : CRTab) (W : CRWords) (name : String) {hard : List (ℕ × ℕ)}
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
    (hdist : ∀ x : Binary32, F32.Fin32 x → ∀ k : ℤ, k % 2 = 1 →
      (1 / 2 ^ 30 : ℝ) ≤ |F32.val x - k * (Real.pi / 2)|) :
    CosSpecFull (anyCosFnG k W name).run 0 := by
  have h := anyCosFnG_faithful k P W name hP hW hencl hoc hos hdist .nearest
  rwa [show (anyCosFnG k W name).runM .nearest = (anyCosFnG k W name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Cos
