/-
`mathri_sinf_p0_any` (`anySinFnG`) is faithful in every rounding mode, with no axiom, with any
kernel `k` with the rounding error of `Mathri.Sin.crK_roundM` (`anySinFnG_faithful`): with FMA and
without. In the mode `m` both reductions and the kernel compute `sin x` within
`2^-46.3·|sin x|` plus a small absolute error (`crRedNM_spec`, `crPHM_spec`, `anyKerM_spec`), every
binary32 `x` with `|x| ≥ 2^-12` has `|sin x| ≥ 2^-30`, so the binary64 result is within half an ulp of
`sin x`, and the last rounding is at least as close as rounding to nearest
(`Mathri.F32.rndBF_spec`, `Mathri.F32.faithful_of_le`). Tiny inputs return `x`, `RN(sin x)`.
-/
module

public import Mathri.Sin.F32.P0.AnyFn
import Mathri.Sin.F32.CR.Faithful
import Mathri.Sin.F32.CR.Tiny
import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word_abs_toNat)

/-- **The fast reduction in any mode** (`crRedNM`): `t` within `2u·|T| + δ` of the exact
`T = x·128/π - K`, `|T| ≤ 1/2 + 2^-20`, `K ≡ index (mod 256)`, `δ ≤ 2^-47`, and `δ ≤ 2^-74·|x|`;
from `Mathri.Sin.crRed_spec` in round-to-nearest and `Mathri.Tan.tfRedM_spec` in the other modes. -/
theorem crRedNM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (hhi : |F32.val x| < 2 ^ 20) :
    ∃ K : ℤ, ∃ δ : ℝ, (crRedNM m x).2.toNat % 256 = (K % 256).toNat ∧
      Fin64 (crRedNM m x).1 ∧ |F32.val x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20 ∧
      0 ≤ δ ∧ δ ≤ 1 / 2 ^ 47 ∧ (1 / 128 ≤ |F32.val x| → δ ≤ |F32.val x| / 2 ^ 74) ∧
      |val (crRedNM m x).1 - (F32.val x * (128 / Real.pi) - K)| ≤
        2 * u * |F32.val x * (128 / Real.pi) - K| + δ := by
  have hX0 := abs_nonneg (F32.val x)
  have hX20 : 3 / 2 ^ 78 * |F32.val x| ≤ 3 / 2 ^ 78 * 2 ^ 20 := by gcongr
  by_cases hm : m = .nearest
  · subst hm
    obtain ⟨K, hi, hf, hT, ht⟩ := crRed_spec hx hlo hhi
    have hu : 0 ≤ u * |F32.val x * (128 / Real.pi) - K| :=
      mul_nonneg (by rw [u_eq]; norm_num) (abs_nonneg _)
    refine ⟨K, 1 / 2 ^ 77 * |F32.val x|, ?_, hf, hT, by positivity, ?_, fun _ => ?_, ?_⟩
    · have e : (crRedNM .nearest x).2 =
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32 := rfl
      rw [e, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      generalize ExecFloat.Binary.toNatBits (crRedF x).2 = n at hi ⊢
      omega
    · have : 1 / 2 ^ 77 * |F32.val x| ≤ 1 / 2 ^ 77 * 2 ^ 20 := by gcongr
      linarith only [this]
    · linarith only [hX0]
    · show |val (crRedF x).1 - _| ≤ _
      linarith only [ht, hu]
  · obtain ⟨K, hi, hf, hT, ht⟩ := Tan.tfRedM_spec m hx hlo hhi
    simp only [crRedNM, ite_eq_right hm]
    refine ⟨K, 3 / 2 ^ 78 * |F32.val x|, hi, hf, hT, by positivity, ?_, fun _ => ?_, ht⟩
    · linarith only [hX20]
    · linarith only [hX0]

/-- A binary64 `r` within `2^-25·|s|` of `s`, `|s| ≤ 1`, rounds by `rndBF` within one ulp of `s`. -/
theorem rndB_faithful (m : Mode) {r : Binary64} (hr : Fin64 r) {s : ℝ} (hs1 : |s| ≤ 1)
    (h : |val r - s| ≤ 2 ^ (-25 : ℤ) * |s|) :
    F32.Fin32 (F32.rndBF m r) ∧ |F32.val (F32.rndBF m r) - s| ≤ F32.ulp s := by
  have hr2 : |val r| ≤ 16777215 * 2 ^ (104 : ℤ) := by
    have h1 := abs_le_of_sub h
    have h2 : (2 : ℝ) ^ (-25 : ℤ) * |s| ≤ 1 := by
      rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
      nlinarith [abs_nonneg s]
    have h3 : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith
  obtain ⟨f, hw⟩ := F32.rndBF_spec m hr (by rw [F32.posMax_eq]; exact hr2)
  exact ⟨f, F32.faithful_of_le hw (h.trans (F32.half_ulp_rel s))⟩

/-- A reduction error with `2u` is one with `4u`. -/
theorem red_4u {a T δ : ℝ} (h : |a - T| ≤ 2 * u * |T| + δ) : |a - T| ≤ 4 * u * |T| + δ := by
  have hu0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have := mul_le_mul_of_nonneg_right (show 2 * u ≤ 4 * u by linarith only [hu0]) (abs_nonneg T)
  linarith only [this, h]

/-- The absolute part of the kernel's bound, against `2^-25·|s|`. -/
theorem anyKerG_rel {s δ D : ℝ} (hs : D ≤ |s|) (hD : 1 / 2 ^ 31 ≤ D)
    (hδ : 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 ≤ D / 2 ^ 26) :
    200 / 2 ^ 54 * |s| + 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 ≤ 2 ^ (-25 : ℤ) * |s| := by
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
  have : D / 2 ^ 26 ≤ |s| / 2 ^ 26 := by gcongr
  linarith

/-- `|sin x| ≥ |x|/2` below `1/128`. -/
private theorem abs_sin_ge_small {x : ℝ} (hx : |x| < 1 / 128) : |x| / 2 ≤ |Real.sin x| := by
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
private theorem anyFastG_faithful (m : Mode) {K7 : Ker7} (hKR : KRoundOK K7 (1 / 2 ^ 189))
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
    (hs : 1 / 2 ^ 30 ≤ |Real.sin (F32.val x)|) :
    F32.Fin32 (F32.rndBF m (kerAt K7 W (crRedNM m x).1 (crRedNM m x).2)) ∧
      |F32.val (F32.rndBF m (kerAt K7 W (crRedNM m x).1 (crRedNM m x).2)) -
        Real.sin (F32.val x)| ≤ F32.ulp (Real.sin (F32.val x)) := by
  obtain ⟨K, δ, hi, hfin, hT, hδ0, hδ1, hδ2, htT⟩ := crRedNM_spec m hx hlo hxs
  obtain ⟨hkf, hkb⟩ := anyKerM_spec hKR hP hW hencl hoc hos (x := F32.val x) hi hfin hδ0
    (hδ1.trans (by norm_num)) hT (red_4u htT)
  refine rndB_faithful m hkf (Real.abs_sin_le_one _) (hkb.trans ?_)
  have hp4 := Real.pi_lt_four
  have hp0 := Real.pi_pos
  by_cases hX7 : 1 / 128 ≤ |F32.val x|
  · refine anyKerG_rel hs (by norm_num) ?_
    have h1 : δ ≤ 1 / 2 ^ 54 := by
      have := hδ2 hX7
      have : |F32.val x| / 2 ^ 74 ≤ 2 ^ 20 / 2 ^ 74 := by gcongr
      linarith [show (2 : ℝ) ^ 20 / 2 ^ 74 = 1 / 2 ^ 54 by norm_num]
    have : Real.pi / 128 * δ ≤ 4 / 128 * (1 / 2 ^ 54) :=
      mul_le_mul (by linarith) h1 hδ0 (by norm_num)
    linarith
  · have hsm := abs_sin_ge_small (not_le.1 hX7)
    refine anyKerG_rel (D := 1 / 8192) (by linarith) (by norm_num) ?_
    have : Real.pi / 128 * δ ≤ 4 / 128 * (1 / 2 ^ 47) :=
      mul_le_mul (by linarith) hδ1 hδ0 (by norm_num)
    linarith

/-- The Payne–Hanek path in the mode `m`. -/
private theorem anySlowG_faithful (m : Mode) {K7 : Ker7} (hKR : KRoundOK K7 (1 / 2 ^ 189))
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
    {x : Binary32} (hx : F32.Fin32 x) (hbig : 2 ^ 20 ≤ |F32.val x|) (hs : 1 / 2 ^ 31 ≤ |Real.sin (|F32.val x|)|) :
    F32.Fin32 (F32.rndBF m (kerAt K7 W
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (crPHFM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2)) ∧
      |F32.val (F32.rndBF m (kerAt K7 W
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
  obtain ⟨hkf, hkb⟩ := anyKerM_spec hKR hP hW hencl hoc hos (x := |F32.val x|) hi hfin
    (by positivity) (by norm_num) (hT.trans (by norm_num)) (red_4u htT)
  refine rndB_faithful m hkf (Real.abs_sin_le_one _) (hkb.trans (anyKerG_rel hs le_rfl ?_))
  have : Real.pi / 128 * (1 / 2 ^ 94) ≤ 4 / 128 * (1 / 2 ^ 94) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by norm_num)
  linarith

/-- **`mathri_sinf_p0_any` is faithful in every rounding mode**, given the distance `2^-29` from
binary32 values to the nonzero multiples of π. -/
theorem anySinFnG_faithful (k : KerImpl) (P : CRTab) (W : CRWords) (name : String) {hard : List (ℕ × ℕ)}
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
    (m : Mode) : SinSpecFull ((anySinFnG k W name).runM m) 0 := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  obtain ⟨h20f, h20v⟩ := Mathri.F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  obtain ⟨h0f, h0v⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  have hfinlt : ∀ x : Binary32, F32.Fin32 x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by
    intro x hx
    have hfw := (F32.fin_iff_word x).1 hx
    have := hw x; omega
  have hrun : (anySinFnG k W name).runM m = anySinFG m (k.F m) W :=
    funext (anySinFnG_runM m k W name)
  rw [hrun]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [zpow_zero, one_mul]
    unfold anySinFG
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
      exact anyFastG_faithful m (k.round m) hP hW hencl hoc hos hx hlo hxs hs
    · simp only [hf, ite_false]
      have hbig : 2 ^ 20 ≤ |F32.val x| := by
        have := not_lt.1 (fun h => hf ((F32.lt_iff (F32.abs_fin hx) h20f).2 h))
        rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
      have hsa : |Real.sin (|F32.val x|)| = |Real.sin (F32.val x)| := by
        rcases le_or_gt 0 (F32.val x) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.sin_neg, abs_neg]
      obtain ⟨hyf, hyv⟩ := anySlowG_faithful m (k.round m) hP hW hencl hoc hos hx hbig
        (by rw [hsa]; linarith [show (1 : ℝ) / 2 ^ 31 ≤ 1 / 2 ^ 30 by norm_num])
      by_cases hn : x < (ExecFloat.Binary.ofNatBits 0 : Binary32)
      · simp only [hn, ite_true]
        have hneg : F32.val x < 0 := by
          have := (F32.lt_iff hx h0f).1 hn; rw [h0v] at this; push_cast at this; exact this
        refine ⟨F32.neg_fin hyf, ?_⟩
        rw [abs_of_neg hneg, Real.sin_neg] at hyv
        rw [F32.val_neg hyf, Mathri.Sin.ulp_neg] at *
        rw [show -F32.val (F32.rndBF m _) - Real.sin (F32.val x) =
          -(F32.val (F32.rndBF m _) - -Real.sin (F32.val x)) by ring, abs_neg]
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
    unfold anySinFG
    rw [word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide
  · -- signed zeros
    intro x hx h0
    unfold anySinFG
    rw [word_abs_toNat _ (hw x), hinf]
    have ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) := by
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, h0, abs_zero, htv]; norm_num
    simp only [hfinlt x hx, ht, ite_true]

/-- The same in round-to-nearest. -/
theorem anySinFnG_faithful_rn (k : KerImpl) (P : CRTab) (W : CRWords) (name : String) {hard : List (ℕ × ℕ)}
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
    SinSpecFull (anySinFnG k W name).run 0 := by
  have h := anySinFnG_faithful k P W name hP hW hencl hoc hos hdist .nearest
  rwa [show (anySinFnG k W name).runM .nearest = (anySinFnG k W name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Sin
