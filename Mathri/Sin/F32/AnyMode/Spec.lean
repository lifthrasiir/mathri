/-
`mathri_sinf_p0_any` (`anySinFn`) is faithful in every rounding mode, with no axiom
(`anySinFn_faithful`): in the mode `m` both reductions and the kernel compute `sin x` within
`2^-47.3·|sin x|` plus a small absolute error (`crRedM_spec`, `crPHM_spec`, `crKerM_spec`), every
binary32 `x` with `|x| ≥ 2^-12` has `|sin x| ≥ 2^-30`, so the binary64 result is within half an ulp of
`sin x`, and the last rounding, on the words, is at least as close as rounding to nearest
(`Mathri.F32.rndWF_spec`, `Mathri.F32.faithful_of_le`). Tiny inputs return `x`, `RN(sin x)`.
-/
import Mathri.Sin.F32.AnyMode.Fn
import Mathri.Sin.F32.CR.Faithful

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A binary64 `r` within `2^-25·|s|` of `s`, `|s| ≤ 1`, rounds on the words within one ulp of `s`. -/
theorem rndW_faithful {r : Binary64} (hr : Fin64 r) {s : ℝ} (hs1 : |s| ≤ 1)
    (h : |val r - s| ≤ 2 ^ (-25 : ℤ) * |s|) :
    F32.Fin32 (F32.rndWF r) ∧ |F32.val (F32.rndWF r) - s| ≤ F32.ulp s := by
  have hr2 : |val r| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq]
    have h1 := abs_le_of_sub h
    have h2 : (2 : ℝ) ^ (-25 : ℤ) * |s| ≤ 1 := by
      rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
      nlinarith [abs_nonneg s]
    have h3 : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith
  obtain ⟨f, hw⟩ := F32.rndWF_spec hr hr2
  exact ⟨f, F32.faithful_of_le hw (h.trans (half_ulp_rel s))⟩

/-- The absolute part of the kernel's bound, against `2^-25·|s|`. -/
theorem anyKer_rel {s δ D : ℝ} (hs : D ≤ |s|) (hD : 1 / 2 ^ 31 ≤ D)
    (hδ : 4 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 ≤ D / 2 ^ 26) :
    100 / 2 ^ 54 * |s| + 4 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 ≤ 2 ^ (-25 : ℤ) * |s| := by
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
  have : D / 2 ^ 26 ≤ |s| / 2 ^ 26 := by gcongr
  linarith

/-- `|sin x| ≥ |x|/2` below `1/128`. -/
theorem abs_sin_ge_small {x : ℝ} (hx : |x| < 1 / 128) : |x| / 2 ≤ |Real.sin x| := by
  have hp := Real.pi_gt_three
  have h := abs_sin_ge_of_dist (x := x) (δ := |x|) le_rfl (fun k hk => by
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    have h1 : Real.pi ≤ |(k : ℝ) * Real.pi| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    have h2 := abs_sub_abs_le_abs_sub ((k : ℝ) * Real.pi) x
    rw [abs_sub_comm] at h2
    linarith)
  have : |x| / 2 ≤ 2 / Real.pi * |x| := by
    have h4 := Real.pi_lt_four
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith [abs_nonneg x]
  linarith

/-- The fast path in the mode `m`. -/
theorem anyFast_faithful (m : Mode) {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)}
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
    (hs : 1 / 2 ^ 30 ≤ |Real.sin (F32.val x)|) :
    F32.Fin32 (F32.rndWF (crKerFM m W (crRedFM m x).1 (crRedFM m x).2)) ∧
      |F32.val (F32.rndWF (crKerFM m W (crRedFM m x).1 (crRedFM m x).2)) -
        Real.sin (F32.val x)| ≤ F32.ulp (Real.sin (F32.val x)) := by
  obtain ⟨K, δ, hi, hfin, hT, hδ0, hδ1, hδ2, htT⟩ := crRedM_spec m hx hlo hxs
  obtain ⟨hkf, hkb⟩ := crKerM_spec m hP hW hencl hoc hos (x := F32.val x) hi hfin hδ0
    (hδ1.trans (by norm_num)) hT htT
  refine rndW_faithful hkf (Real.abs_sin_le_one _) (hkb.trans ?_)
  have hp4 := Real.pi_lt_four
  have hp0 := Real.pi_pos
  by_cases hX7 : 1 / 128 ≤ |F32.val x|
  · refine anyKer_rel hs (by norm_num) ?_
    have h1 : δ ≤ 1 / 2 ^ 54 := by
      have := hδ2 hX7
      have : |F32.val x| / 2 ^ 74 ≤ 2 ^ 20 / 2 ^ 74 := by gcongr
      linarith [show (2 : ℝ) ^ 20 / 2 ^ 74 = 1 / 2 ^ 54 by norm_num]
    have : Real.pi / 128 * δ ≤ 4 / 128 * (1 / 2 ^ 54) :=
      mul_le_mul (by linarith) h1 hδ0 (by norm_num)
    linarith
  · have hsm := abs_sin_ge_small (not_le.1 hX7)
    refine anyKer_rel (D := 1 / 8192) (by linarith) (by norm_num) ?_
    have : Real.pi / 128 * δ ≤ 4 / 128 * (1 / 2 ^ 47) :=
      mul_le_mul (by linarith) hδ1 hδ0 (by norm_num)
    linarith

/-- The Payne–Hanek path in the mode `m`. -/
theorem anySlow_faithful (m : Mode) {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)}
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
    {x : Binary32} (hx : F32.Fin32 x) (hbig : 2 ^ 20 ≤ |F32.val x|) (hs : 1 / 2 ^ 31 ≤ |Real.sin (|F32.val x|)|) :
    F32.Fin32 (F32.rndWF (crKerFM m W
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2)) ∧
      |F32.val (F32.rndWF (crKerFM m W
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2)) -
        Real.sin (|F32.val x|)| ≤ F32.ulp (Real.sin (|F32.val x|)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨K, hidx, hfin, hT, htT⟩ := crPHM_spec m Mathri.Real.piLo270_lt Mathri.Real.lt_piHi270
    l0 l1 l2 l3 hrows x hx hbig
  set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  have hi : (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2.toNat % 256 = (K % 256).toNat := by
    have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    omega
  obtain ⟨hkf, hkb⟩ := crKerM_spec m hP hW hencl hoc hos (x := |F32.val x|) hi hfin
    (by positivity) (by norm_num) (hT.trans (by norm_num)) htT
  refine rndW_faithful hkf (Real.abs_sin_le_one _) (hkb.trans (anyKer_rel hs le_rfl ?_))
  have : Real.pi / 128 * (1 / 2 ^ 94) ≤ 4 / 128 * (1 / 2 ^ 94) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by norm_num)
  linarith

/-- **`mathri_sinf_p0_any` is faithful in every rounding mode**, given the distance `2^-29` from
binary32 values to the nonzero multiples of π. -/
theorem anySinFn_faithful (P : CRTab) (W : CRWords) (name : String) {hard : List (ℕ × ℕ)}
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
    (hdist : ∀ x : Binary32, F32.Fin32 x → ∀ k : ℤ, k ≠ 0 →
      (1 / 2 ^ 29 : ℝ) ≤ |F32.val x - k * Real.pi|)
    (m : Mode) : SinSpecFull ((anySinFn W name).runM m) 0 := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.Sin.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  obtain ⟨h20f, h20v⟩ := Mathri.Sin.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  obtain ⟨h0f, h0v⟩ := Mathri.Sin.of_decodes (w := 0) (q := 0) (by decide +kernel)
  have hfinlt : ∀ x : Binary32, F32.Fin32 x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by
    intro x hx
    have hfw := (F32.fin_iff_word x).1 hx
    have := hw x; omega
  have hrun : (anySinFn W name).runM m = anySinF m W := funext (anySinFn_runM m W name)
  rw [hrun]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [zpow_zero, one_mul]
    unfold anySinF
    rw [word_abs_toNat _ (hw x), hinf]
    simp only [hfinlt x hx, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32)
    · -- tiny inputs: `x` is `RN(sin x)`
      simp only [ht, ite_true]
      refine ⟨hx, ?_⟩
      by_cases h0 : F32.val x = 0
      · rw [h0, Real.sin_zero, sub_zero, abs_zero]; exact ulp_nonneg32 0
      · have : |F32.val x| < 1 / 4096 := by
          have := (F32.lt_iff (F32.abs_fin hx) htf).1 ht
          rw [F32.val_abs hx, htv] at this; push_cast at this; exact this
        have e := roundAt_sin_tiny (F32.onGrid_val hx) h0 this
        nth_rewrite 1 [← e]
        exact F32.faithful (by rw [sub_self, abs_zero]; linarith [ulp_nonneg32 (Real.sin (F32.val x))])
    have hlo : 1 / 4096 ≤ |F32.val x| := by
      by_contra hc
      push Not at hc
      apply ht
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv]; push_cast; exact hc
    simp only [ht, ↓reduceIte]
    have hs : 1 / 2 ^ 30 ≤ |Real.sin (F32.val x)| := by
      have h := abs_sin_ge_of_dist (x := F32.val x) (δ := 1 / 2 ^ 29)
        (le_trans (by norm_num) hlo) (hdist x hx)
      have : (1 : ℝ) / 2 ^ 30 ≤ 2 / Real.pi * (1 / 2 ^ 29) := by
        rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
        nlinarith [Real.pi_lt_d2]
      linarith
    by_cases hf : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32)
    · simp only [hf, ite_true]
      have hxs : |F32.val x| < 2 ^ 20 := by
        have := (F32.lt_iff (F32.abs_fin hx) h20f).1 hf
        rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
      exact anyFast_faithful m hP hW hencl hoc hos hx hlo hxs hs
    · simp only [hf, ite_false]
      have hbig : 2 ^ 20 ≤ |F32.val x| := by
        have := not_lt.1 (fun h => hf ((F32.lt_iff (F32.abs_fin hx) h20f).2 h))
        rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
      have hsa : |Real.sin (|F32.val x|)| = |Real.sin (F32.val x)| := by
        rcases le_or_gt 0 (F32.val x) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.sin_neg, abs_neg]
      obtain ⟨hyf, hyv⟩ := anySlow_faithful m hP hW hencl hoc hos hx hbig
        (by rw [hsa]; linarith [show (1 : ℝ) / 2 ^ 31 ≤ 1 / 2 ^ 30 by norm_num])
      by_cases hn : x < (ExecFloat.Binary.ofNatBits 0 : Binary32)
      · simp only [hn, ite_true]
        have hneg : F32.val x < 0 := by
          have := (F32.lt_iff hx h0f).1 hn; rw [h0v] at this; push_cast at this; exact this
        refine ⟨F32.neg_fin hyf, ?_⟩
        rw [abs_of_neg hneg, Real.sin_neg] at hyv
        rw [F32.val_neg hyf, Mathri.Sin.ulp_neg] at *
        rw [show -F32.val (F32.rndWF _) - Real.sin (F32.val x) =
          -(F32.val (F32.rndWF _) - -Real.sin (F32.val x)) by ring, abs_neg]
        exact hyv
      · simp only [hn, ite_false]
        have hpos : 0 ≤ F32.val x :=
          not_lt.1 (fun h => hn ((F32.lt_iff hx h0f).2 (by rw [h0v]; push_cast; exact h)))
        rw [abs_of_nonneg hpos] at hyv
        exact ⟨hyf, hyv⟩
  · -- NaN and infinities
    intro x hx
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((F32.fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold anySinF
    rw [word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide
  · -- signed zeros
    intro x hx h0
    unfold anySinF
    rw [word_abs_toNat _ (hw x), hinf]
    have ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) := by
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, h0, abs_zero, htv]; norm_num
    simp only [hfinlt x hx, ht, ite_true]

/-- The same in round-to-nearest. -/
theorem anySinFn_faithful_rn (P : CRTab) (W : CRWords) (name : String) {hard : List (ℕ × ℕ)}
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
    (hdist : ∀ x : Binary32, F32.Fin32 x → ∀ k : ℤ, k ≠ 0 →
      (1 / 2 ^ 29 : ℝ) ≤ |F32.val x - k * Real.pi|) :
    SinSpecFull (anySinFn W name).run 0 := by
  have h := anySinFn_faithful P W name hP hW hencl hoc hos hdist .nearest
  rwa [show (anySinFn W name).runM .nearest = (anySinFn W name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Sin
