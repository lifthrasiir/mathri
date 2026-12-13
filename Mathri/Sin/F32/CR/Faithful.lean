/-
The correctly rounded binary32 program, without its hard cases, is faithful (within one ulp) with
no axiom: `crNF_spec`. Its fast path and its Payne–Hanek path compute `sin x` in binary64 within
`2^-49.3·|sin x|` plus a tiny absolute error (`crKer_spec`), and every binary32 `x` with
`|x| ≥ 2^-12` has `|sin x| ≥ 2^-30` (its distance to the nonzero multiples of π, `hdist`), so the
binary64 result is within half an ulp of `sin x` before its final rounding to binary32.

The program uses no FMA: it is the binary32 `sin` for targets without one, in every accuracy.
-/
module

public import Mathri.Sin.F32.CR.Spec
import Mathri.Sin.F32.P0.CW
public import Mathri.F32.Decode
import Mathri.Sin.F32.CR.Tiny

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word_abs_toNat)

/-- `|sin x| ≥ 2δ/π` when `x` is at least `δ` from every multiple of π (zero included). -/
theorem abs_sin_ge_of_dist {x δ : ℝ} (hx : δ ≤ |x|)
    (hd : ∀ k : ℤ, k ≠ 0 → δ ≤ |x - k * Real.pi|) : 2 / Real.pi * δ ≤ |Real.sin x| := by
  have hp := Real.pi_pos
  obtain ⟨K, h1, h2⟩ : ∃ K : ℤ, (K : ℝ) ≤ x / Real.pi + 1 / 2 ∧ x / Real.pi + 1 / 2 < K + 1 :=
    ⟨⌊x / Real.pi + 1 / 2⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  have h1' : K * Real.pi ≤ x + Real.pi / 2 := by
    have := mul_le_mul_of_nonneg_right h1 hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne'] at this; linarith
  have h2' : x + Real.pi / 2 < K * Real.pi + Real.pi := by
    have := mul_lt_mul_of_pos_right h2 hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne', add_mul] at this; linarith
  set ρ := x - K * Real.pi with hρ
  have hρ1 : |ρ| ≤ Real.pi / 2 := by rw [abs_le]; constructor <;> linarith
  have hδρ : δ ≤ |ρ| := by
    by_cases hK : K = 0
    · rw [hρ, hK]; simpa using hx
    · exact hd K hK
  have hs : |Real.sin x| = |Real.sin ρ| := by
    have : x = ρ + K * Real.pi := by rw [hρ]; ring
    rw [this, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hsρ : 2 / Real.pi * |ρ| ≤ |Real.sin ρ| := by
    rcases le_or_gt 0 ρ with h | h
    · rw [abs_of_nonneg h] at hρ1 ⊢
      exact (Real.mul_le_sin h hρ1).trans (le_abs_self _)
    · rw [abs_of_neg h] at hρ1 ⊢
      have := Real.mul_le_sin (x := -ρ) (by linarith) hρ1
      rw [Real.sin_neg] at this
      exact this.trans (neg_le_abs _)
  rw [hs]
  exact (mul_le_mul_of_nonneg_left hδρ (by positivity)).trans hsρ

/-- A binary64 `r` within `2^-25·|s|` of `s`, `|s| ≤ 1`, rounds to binary32 within one ulp of `s`. -/
theorem rnd_faithful {r : Binary64} (hr : Fin64 r) {s : ℝ} (hs1 : |s| ≤ 1)
    (h : |val r - s| ≤ 2 ^ (-25 : ℤ) * |s|) :
    F32.Fin32 (rndF r) ∧ |F32.val (rndF r) - s| ≤ F32.ulp s := by
  have hr2 : |val r| ≤ 2 ^ (127 : ℤ) := by
    have h1 := abs_sub_abs_le_abs_sub (val r) s
    have h2 : (2 : ℝ) ^ (-25 : ℤ) * |s| ≤ 1 := by
      rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
      nlinarith [abs_nonneg s]
    have h3 : (2 : ℝ) ≤ 2 ^ (127 : ℤ) := by
      calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
        _ ≤ 2 ^ (127 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  obtain ⟨f, v⟩ := rnd_spec hr hr2
  exact ⟨f, v ▸ F32.faithful (h.trans (F32.half_ulp_rel s))⟩

theorem ulp_nonneg32 (v : ℝ) : 0 ≤ F32.ulp v :=
  le_trans (by positivity) (F32.ulp_ge v)

/-- The two reductions, the kernel and the rounding are faithful where `|sin x| ≥ 2^-30`. -/
private theorem crMain_faithful {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} (hP : P.ok = true)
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
    (hs : 1 / 2 ^ 30 ≤ |Real.sin (F32.val x)|) :
    F32.Fin32 (crMainF W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |F32.val (crMainF W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) -
        Real.sin (F32.val x)| ≤ F32.ulp (Real.sin (F32.val x)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨h20f, h20v⟩ := Mathri.F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_d2
  have hS1 := Real.abs_sin_le_one (F32.val x)
  have h25 : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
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
    refine rnd_faithful hkf hS1 (hkb.trans ?_)
    have ha : Real.pi / 128 * (1 / 2 ^ 77 * |F32.val x|) ≤ 3.15 / 128 * (1 / 2 ^ 77 * 2 ^ 20) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hxs.le (by positivity)) (by positivity)
        (by norm_num)
    rw [h25]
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
    have hsa : |Real.sin (|F32.val x|)| = |Real.sin (F32.val x)| := by
      rcases le_or_gt 0 (F32.val x) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, abs_neg]
    obtain ⟨hyf, hyv⟩ := rnd_faithful hkf (Real.abs_sin_le_one _) (hkb.trans (by
      rw [h25, hsa]
      have : 3 * (Real.pi / 128 * (1 / 2 ^ 95)) + 1 / 2 ^ 190 ≤ (1 : ℝ) / 2 ^ 90 := by nlinarith
      linarith))
    obtain ⟨h0f, h0v⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    by_cases hn : x < (ExecFloat.Binary.ofNatBits 0 : Binary32)
    · simp only [hn, ite_true]
      have hneg : F32.val x < 0 := by
        have := (F32.lt_iff hx h0f).1 hn; rw [h0v] at this; push_cast at this; exact this
      refine ⟨F32.neg_fin hyf, ?_⟩
      rw [abs_of_neg hneg, Real.sin_neg] at hyv
      rw [F32.val_neg hyf, Mathri.Sin.ulp_neg] at *
      rw [show -F32.val (rndF _) - Real.sin (F32.val x) =
        -(F32.val (rndF _) - -Real.sin (F32.val x)) by ring, abs_neg]
      exact hyv
    · simp only [hn, ite_false]
      have hpos : 0 ≤ F32.val x :=
        not_lt.1 (fun h => hn ((F32.lt_iff hx h0f).2 (by rw [h0v]; push_cast; exact h)))
      rw [abs_of_nonneg hpos] at hyv
      exact ⟨hyf, hyv⟩

/-- The program without its hard cases. -/
def CRWords.noEx (W : CRWords) : CRWords := { W with ex := [] }

/-- Without its hard cases the correctly rounded program is within `2^p` ulp for every `p ≥ 0`,
given the distance `2^-29` from binary32 values to the nonzero multiples of π. -/
theorem crNF_spec (P : CRTab) (W : CRWords) (name : String) {hard : List (ℕ × ℕ)}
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
    (p : ℤ) (hp : 0 ≤ p) :
    SinSpecFull (crFn W.noEx name).run p := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  have hfinlt : ∀ x : Binary32, F32.Fin32 x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by
    intro x hx
    have hfw := (F32.fin_iff_word x).1 hx
    have := hw x; omega
  have hpow : ∀ v : ℝ, F32.ulp v ≤ 2 ^ p * F32.ulp v := fun v =>
    le_mul_of_one_le_left (ulp_nonneg32 v) (one_le_zpow₀ (by norm_num) hp)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [crFn_run]
    unfold crSinF
    rw [word_abs_toNat _ (hw x), hinf]
    simp only [hfinlt x hx, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32)
    · -- tiny inputs
      simp only [ht, ite_true]
      refine ⟨hx, le_trans ?_ (hpow _)⟩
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
    obtain ⟨h1, h2⟩ := crMain_faithful hP hW hencl hoc hos x hx hlo hs
    exact ⟨h1, h2.trans (hpow _)⟩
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

/-- Every finite input, every domain. -/
theorem sinSpec_of_full {f : Binary32 → Binary32} {p : ℤ} (h : SinSpecFull f p) (M : ℝ) :
    SinSpec f M p := fun x hx _ => h.1 x hx

end Mathri.Sin
