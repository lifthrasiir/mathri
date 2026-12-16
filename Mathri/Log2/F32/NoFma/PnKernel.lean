/-
The FMA-free binary32 `pN` kernels of `log2f` and `logf` (`Mathri.Log2.F32.NoFma.PnFn`): the
obligations of an instance (`LPN32Inst`), and Horner's scheme with each product and sum rounded
(`lpn32Horn_spec`).

An instance takes the obligations of the FMA program (`Mathri.Log2.LP32Inst`) for its words and
fit `φ`, at any tier `M`, and its own bound: the roundings the FMA saved cost `2^-21` more.
-/
module

public import Mathri.Log2.F32.NoFma.PnFn
public import Mathri.Log2.F32.NoFma.Step
public import Mathri.Log2.F32.PnKernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats

/-- The obligations of an FMA-free instance within `2^N` ulp: those of an FMA instance with the
same words and fit (at a tier `M`), and the bound of the FMA-free error. -/
structure LPN32Inst (b2 : Bool) (P : LP32Words) (ch : ℚ) (cs : List ℚ) (φ : ℚ) (N M : ℕ) :
    Prop where
  base : LP32Inst b2 P ch cs φ M
  bound : 107 / 100 * (φ + 1 / 2 ^ 21) + 3 / 2 ^ 21 ≤ 2 ^ N / 2 ^ 24
  hN : N ≤ 19

/-- **Horner's scheme** without FMA, on `|f| ≤ 0.41`: within `7u` of `P(f)`, `|P(f)| ≤ 3`. -/
theorem lpn32Horn_spec {f : Binary32} (ff : Fin32 f) (hf : |val f| ≤ 41 / 100) :
    ∀ (ws : List Nat) (qs : List ℚ), ws ≠ [] → lp32Dec ws qs = true →
      Fin32 (lpn32Horn f ws) ∧
        |val (lpn32Horn f ws) - hornR (qs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 7 / 2 ^ 24 ∧
        |hornR (qs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 3
  | [], _, h, _ => absurd rfl h
  | [_], [], _, hd => by simp [lp32Dec] at hd
  | [w], q :: qs, _, hd => by
    simp only [lp32Dec, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨hw, hq⟩, hr⟩ := hd
    have hqs : qs = [] := by cases qs <;> simp_all [lp32Dec]
    subst hqs
    obtain ⟨fw, vw⟩ := F32.of_decodes hw
    have hq' : |(q : ℝ)| ≤ 3 / 2 := by
      have h : ((|q| : ℚ) : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hq
      simpa [Rat.cast_abs] using h
    refine ⟨fw, ?_, ?_⟩
    · simp only [lpn32Horn, d32, vw, List.map_cons, List.map_nil, hornR, mul_zero, add_zero,
        sub_self, abs_zero]
      norm_num
    · simp only [List.map_cons, List.map_nil, hornR, mul_zero, add_zero]
      linarith only [hq']
  | _ :: _ :: _, [], _, hd => by simp [lp32Dec] at hd
  | w :: w' :: ws, q :: qs, _, hd => by
    simp only [lp32Dec, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨hw, hq⟩, hr⟩ := hd
    obtain ⟨fp, ep, bp⟩ := lpn32Horn_spec ff hf (w' :: ws) qs (List.cons_ne_nil _ _) hr
    obtain ⟨fw, vw⟩ := F32.of_decodes hw
    have hq' : |(q : ℝ)| ≤ 3 / 2 := by
      have h : ((|q| : ℚ) : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hq
      simpa [Rat.cast_abs] using h
    set Q := hornR (qs.map (fun q : ℚ => (q : ℝ))) (val f)
    set p := lpn32Horn f (w' :: ws)
    have hpb : |val p| ≤ 3 + 7 / 2 ^ 24 := by
      have := abs_sub_abs_le_abs_sub (val p) Q
      linarith only [this, ep, bp]
    have hfp : |val f * val p| ≤ 124 / 100 := by
      rw [abs_mul]
      have := mul_le_mul hf hpb (abs_nonneg _) (by norm_num)
      linarith only [this]
    obtain ⟨fx, ex⟩ := mul_stepN32 ff fp hfp (by norm_num)
    set x := f * p
    have hxb : |val x| ≤ 125 / 100 := by
      have := abs_sub_abs_le_abs_sub (val x) (val f * val p)
      linarith only [this, ex, hfp]
    have hX : |val x + val (d32 w)| ≤ 275 / 100 := by
      have := abs_add_le (val x) (val (d32 w))
      simp only [d32] at this ⊢
      rw [vw] at this ⊢
      linarith only [this, hxb, hq']
    obtain ⟨fy, ey⟩ := add_stepN32 fx fw hX (by norm_num)
    have hfQ : |val f * val p - val f * Q| ≤ 41 / 100 * (7 / 2 ^ 24) := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul hf ep (abs_nonneg _) (by norm_num)
    have hfQ' : |val f * Q| ≤ 41 / 100 * 3 := by
      rw [abs_mul]
      exact mul_le_mul hf bp (abs_nonneg _) (by norm_num)
    have e2 : hornR ((q :: qs).map (fun q : ℚ => (q : ℝ))) (val f) = q + val f * Q := by
      simp only [List.map_cons, hornR, Q]
    refine ⟨fy, ?_, ?_⟩
    · rw [e2]
      show |val (x + d32 w) - _| ≤ _
      simp only [d32] at ey ⊢
      rw [vw] at ey
      have e3 : val (x + ExecFloat.Binary.ofNatBits w) - (↑q + val f * Q) =
          (val (x + ExecFloat.Binary.ofNatBits w) - (val x + ↑q)) + (val x - val f * val p) +
            (val f * val p - val f * Q) := by ring
      rw [e3]
      have a1 := abs_add_le ((val (x + ExecFloat.Binary.ofNatBits w) - (val x + ↑q)) +
        (val x - val f * val p)) (val f * val p - val f * Q)
      have a2 := abs_add_le (val (x + ExecFloat.Binary.ofNatBits w) - (val x + ↑q))
        (val x - val f * val p)
      simp only [d32] at hX
      rw [vw] at hX
      linarith only [a1, a2, ey, ex, hfQ, hX, hfp]
    · rw [e2]
      have := abs_add_le (q : ℝ) (val f * Q)
      linarith only [this, hq', hfQ']

end Mathri.Log2
