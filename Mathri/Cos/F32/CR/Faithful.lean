/-
The correctly rounded binary32 `cos` program, without its hard cases, is faithful (within one ulp)
with no axiom: `crCosNF_spec`, as `Mathri.Sin.crNF_spec` for `sin`. Its paths compute `cos x` in
binary64 within `2^-49.3·|cos x|` plus a tiny absolute error (`crKer_cos`), and every binary32 `x`
has `|cos x| ≥ 2^-31` (its distance to the odd multiples of π/2, `abs_cos_ge_of_dist`), so the
binary64 result is within half an ulp of `cos x` before its final rounding to binary32.

The program uses no FMA: it is the binary32 `cos` for targets without one, in every accuracy.
-/
module

public import Mathri.Cos.F32.CR.Fn
public import Mathri.Sin.F32.CR.Faithful

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word_abs_toNat)

/-- `|cos x| ≥ 2δ/π` when `x` is at least `δ` from every odd multiple of π/2. -/
theorem abs_cos_ge_of_dist {x δ : ℝ}
    (hd : ∀ k : ℤ, k % 2 = 1 → δ ≤ |x - k * (Real.pi / 2)|) : 2 / Real.pi * δ ≤ |Real.cos x| := by
  have h := abs_sin_ge_of_dist (x := x + Real.pi / 2) (δ := δ) ?_ ?_
  · rwa [Real.sin_add_pi_div_two] at h
  · have := hd (-1) (by decide)
    rwa [show x - ((-1 : ℤ) : ℝ) * (Real.pi / 2) = x + Real.pi / 2 by push_cast; ring] at this
  · intro k _
    have := hd (2 * k - 1) (by omega)
    rwa [show x - ((2 * k - 1 : ℤ) : ℝ) * (Real.pi / 2) = x + Real.pi / 2 - k * Real.pi by
      push_cast; ring] at this

/-- The two reductions, the kernel and the rounding are faithful where `|cos x| ≥ 2^-31`. -/
private theorem crCosMain_faithful {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} (hP : P.ok = true)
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
    (hs : 1 / 2 ^ 31 ≤ |Real.cos (F32.val x)|) :
    F32.Fin32 (crCosMainF W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |F32.val (crCosMainF W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) -
        Real.cos (F32.val x)| ≤ F32.ulp (Real.cos (F32.val x)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨h20f, h20v⟩ := Mathri.F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_d2
  have h25 : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
  rw [← Real.cos_abs] at hs ⊢
  have hC1 := Real.abs_cos_le_one |F32.val x|
  unfold crCosMainF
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
    rw [← Real.cos_abs] at hkb
    refine rnd_faithful hkf hC1 (hkb.trans ?_)
    have ha : Real.pi / 128 * (1 / 2 ^ 77 * |F32.val x|) ≤ 3.15 / 128 * (1 / 2 ^ 77 * 2 ^ 20) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hxs.le (by positivity)) (by positivity)
        (by norm_num)
    rw [h25]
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
    exact rnd_faithful hkf hC1 (hkb.trans (by
      rw [h25]
      have : 3 * (Real.pi / 128 * (1 / 2 ^ 95)) + 1 / 2 ^ 190 ≤ (1 : ℝ) / 2 ^ 90 := by nlinarith
      linarith))

/-- Without its hard cases the correctly rounded program is within `2^p` ulp of `cos` for every
`p ≥ 0`, given the distance `2^-30` from binary32 values to the odd multiples of π/2. -/
theorem crCosNF_spec (P : CRTab) (W : CRWords) (name : String) {hard : List (ℕ × ℕ)}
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
    (p : ℤ) (hp : 0 ≤ p) :
    CosSpecFull (crCosFn W.noEx name).run p := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  obtain ⟨h1f, h1v⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  have hfinlt : ∀ x : Binary32, F32.Fin32 x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by
    intro x hx
    have hfw := (F32.fin_iff_word x).1 hx
    have := hw x; omega
  have hpow : ∀ v : ℝ, F32.ulp v ≤ 2 ^ p * F32.ulp v := fun v =>
    le_mul_of_one_le_left (ulp_nonneg32 v) (one_le_zpow₀ (by norm_num) hp)
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [crCosFn_run]
    unfold crCosF
    rw [word_abs_toNat _ (hw x), hinf]
    simp only [hfinlt x hx, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32)
    · -- tiny inputs: `1 = RN(cos x)`
      simp only [ht, ite_true]
      refine ⟨h1f, le_trans ?_ (hpow _)⟩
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
    obtain ⟨h1, h2⟩ := crCosMain_faithful hP hW hencl hoc hos x hx hlo hs
    exact ⟨h1, h2.trans (hpow _)⟩
  · -- NaN and infinities
    intro x hx
    rw [crCosFn_run]
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((F32.fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold crCosF
    rw [word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide

/-- Every finite input, every domain. -/
theorem cosSpec_of_full {f : Binary32 → Binary32} {p : ℤ} (h : CosSpecFull f p) (M : ℝ) :
    CosSpec f M p := fun x hx _ => h.1 x hx

end Mathri.Cos
