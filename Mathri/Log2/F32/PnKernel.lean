/-
The binary32 `pN` kernels of `log2f` and `logf` (`Mathri.Log2.F32.PnFn`): the obligations of an
instance (`LP32Inst`), Horner's scheme in binary32 (`lp32Horn_spec`), and the polynomial against
`log(1 + f)/L` on the whole range of `f = z - 1` (`lp32Approx`).

The polynomial is checked by `interval` against the series to degree `18`, relatively: on
`[-153/512, 103/256]`, `|P - S| ≤ φ·S` for the partial sum `S` of `log(1 + f)/(L·f)`; the
remainder of the series adds at most `2^-21` relatively (`lp32Approx`).
-/
module

public import Mathri.Log2.F32.PnFn
public import Mathri.Log2.P1.Poly
public import Mathri.Log2.P1.Table
public import Mathri.F32.Decode
import Mathri.Real.Log2
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The coefficient words decode to the values `qs`, each at most `3/2`. -/
def lp32Dec : List Nat → List ℚ → Bool
  | [], [] => true
  | w :: ws, q :: qs => F32.decodes w q && decide (|q| ≤ 3 / 2) && lp32Dec ws qs
  | _, _ => false

/-- The obligations of an instance within `2^N` ulp, in base `b2`, with the values of its words:
`C = ch`, the coefficients `cs`, and the fit `φ` against the series. -/
structure LP32Inst (b2 : Bool) (P : LP32Words) (ch : ℚ) (cs : List ℚ) (φ : ℚ) (N : ℕ) :
    Prop where
  dec : (F32.decodes P.wCH ch && lp32Dec P.cs cs) = true
  ne : P.cs ≠ []
  base : |(ch : ℝ) - Real.log 2 / baseL b2| ≤ Real.log 2 / baseL b2 / 2 ^ 25
  poly : ∀ w ∈ Set.Icc (-(153 / 512) : ℝ) (103 / 256),
    |hornR (subCoefs (cs.map (fun q : ℚ => (q : ℝ))) (logCoefs (baseL b2) 0 18)) w| ≤
      φ * hornR (logCoefs (baseL b2) 0 18) w
  phi0 : 0 ≤ φ
  bound : 107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 20 ≤ 2 ^ N / 2 ^ 24
  hN : N ≤ 20

/-! ## Horner's scheme -/

/-- **Horner's scheme** in binary32, on `|f| ≤ 1/2`: within `2^-21` of `P(f)`, `|P(f)| ≤ 3`. -/
theorem lp32Horn_spec {f : Binary32} (ff : Fin32 f) (hf : |val f| ≤ 1 / 2) :
    ∀ (ws : List Nat) (qs : List ℚ), ws ≠ [] → lp32Dec ws qs = true →
      Fin32 (lp32Horn f ws) ∧
        |val (lp32Horn f ws) - hornR (qs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 1 / 2 ^ 21 ∧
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
    · simp only [lp32Horn, d32, vw, List.map_cons, List.map_nil, hornR, mul_zero, add_zero,
        sub_self, abs_zero]
      norm_num
    · simp only [List.map_cons, List.map_nil, hornR, mul_zero, add_zero]
      linarith only [hq']
  | _ :: _ :: _, [], _, hd => by simp [lp32Dec] at hd
  | w :: w' :: ws, q :: qs, _, hd => by
    simp only [lp32Dec, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨hw, hq⟩, hr⟩ := hd
    obtain ⟨fp, ep, bp⟩ := lp32Horn_spec ff hf (w' :: ws) qs (List.cons_ne_nil _ _) hr
    obtain ⟨fw, vw⟩ := F32.of_decodes hw
    have hq' : |(q : ℝ)| ≤ 3 / 2 := by
      have h : ((|q| : ℚ) : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hq
      simpa [Rat.cast_abs] using h
    set Q := hornR (qs.map (fun q : ℚ => (q : ℝ))) (val f)
    set p := lp32Horn f (w' :: ws)
    have hpb : |val p| ≤ 3 + 1 / 2 ^ 21 := by
      have := abs_sub_abs_le_abs_sub (val p) Q
      linarith only [this, ep, bp]
    have hfp : |val f * val p| ≤ 151 / 100 := by
      rw [abs_mul]
      have := mul_le_mul hf hpb (abs_nonneg _) (by norm_num)
      linarith only [this]
    have hX : |val f * val p + q| ≤ 301 / 100 := by
      have := abs_add_le (val f * val p) q
      linarith only [this, hfp, hq']
    have fr := fma_fin ff fp fw (by rw [vw]; exact hX.trans (by norm_num))
    have er := fma_err fr
    rw [vw] at er
    have hfQ : |val f * val p - val f * Q| ≤ 1 / 2 / 2 ^ 21 := by
      rw [← mul_sub, abs_mul]
      have := mul_le_mul hf ep (abs_nonneg _) (by norm_num)
      linarith only [this]
    have hfQ' : |val f * Q| ≤ 3 / 2 := by
      rw [abs_mul]
      have := mul_le_mul hf bp (abs_nonneg _) (by norm_num)
      linarith only [this]
    have e2 : hornR ((q :: qs).map (fun q : ℚ => (q : ℝ))) (val f) = q + val f * Q := by
      simp only [List.map_cons, hornR, Q]
    refine ⟨fr, ?_, ?_⟩
    · rw [e2]
      show |val (ExecFloat.Binary.fma f p (d32 w)) - _| ≤ _
      have h1 : u * |val f * val p + q| ≤ u * (301 / 100) := mul_le_mul_of_nonneg_left hX (by norm_num [u])
      have := abs_sub_le (val (ExecFloat.Binary.fma f p (d32 w))) (val f * val p + q) (q + val f * Q)
      have h2 : |val f * val p + q - (q + val f * Q)| = |val f * val p - val f * Q| := by ring_nf
      simp only [d32] at this ⊢
      norm_num [u, η] at h1 er ⊢
      linarith only [this, er, h1, h2, hfQ]
    · rw [e2]
      have := abs_add_le (q : ℝ) (val f * Q)
      linarith only [this, hq', hfQ']

/-! ## The polynomial against `log(1 + f)/L` -/

/-- `|log(1 + w)| ≥ 0.7·|w|` on the range of `f`. -/
theorem lp32_log_ge {w : ℝ} (h1 : -(153 / 512) ≤ w) (h2 : w ≤ 103 / 256) :
    7 / 10 * |w| ≤ |Real.log (1 + w)| := by
  have hp : (0 : ℝ) < 1 + w := by linarith only [h1]
  rcases le_or_gt 0 w with h0 | h0
  · have := Real.one_sub_inv_le_log_of_pos hp
    have hl : w / (1 + w) ≤ Real.log (1 + w) := by
      have e : w / (1 + w) = 1 - (1 + w)⁻¹ := by field_simp; ring
      rw [e]; exact this
    have hw : 7 / 10 * w ≤ w / (1 + w) := by
      rw [le_div_iff₀ hp]; nlinarith only [h0, h2]
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith only [hl, hw, h0])]
    linarith only [hl, hw]
  · have := Real.log_le_sub_one_of_pos hp
    rw [abs_of_neg h0, abs_of_neg (by linarith only [this, h0])]
    linarith only [this, h0]

private theorem hornR_neg' (w : ℝ) : ∀ bs : List ℝ, hornR (bs.map (fun b => -b)) w = -hornR bs w
  | [] => by simp [hornR]
  | b :: bs => by simp only [List.map_cons, hornR, hornR_neg' w bs]; ring

private theorem hornR_sub (w : ℝ) : ∀ xs bs : List ℝ,
    hornR (subCoefs xs bs) w = hornR xs w - hornR bs w
  | [], bs => by simp only [subCoefs, hornR_neg', hornR]; ring
  | a :: xs, [] => by simp only [subCoefs, hornR]; ring
  | a :: xs, b :: bs => by simp only [subCoefs, hornR, hornR_sub w xs bs]; ring

/-- **The approximation**: `f·P(f)` within `(φ + 2^-21)·|log(1 + f)/L|` of `log(1 + f)/L`. -/
theorem lp32Approx {L φ : ℝ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 1) (hφ0 : 0 ≤ φ) (hφ : φ ≤ 1 / 10)
    {cs : List ℝ}
    (hob : ∀ w ∈ Set.Icc (-(153 / 512) : ℝ) (103 / 256),
      |hornR (subCoefs cs (logCoefs L 0 18)) w| ≤ φ * hornR (logCoefs L 0 18) w)
    {w : ℝ} (hw : w ∈ Set.Icc (-(153 / 512) : ℝ) (103 / 256)) :
    |w * hornR cs w - Real.log (1 + w) / L| ≤ (φ + 1 / 2 ^ 21) * |Real.log (1 + w) / L| := by
  have hL0 : 0 < L := by linarith only [hL1]
  have h := hob w hw
  rw [hornR_sub] at h
  set S := hornR (logCoefs L 0 18) w with hSd
  set P := hornR cs w
  set g := Real.log (1 + w) / L with hgd
  have hW : |w| ≤ 103 / 256 := abs_le.2 ⟨by linarith only [hw.1], hw.2⟩
  have hw0 := abs_nonneg w
  -- the series
  have hS := hornR_logCoefs L w 18 0
  simp only [zero_add, pow_one, Nat.cast_zero] at hS
  have hT := Mathri.Real.log_one_add_taylor (hW.trans_lt (by norm_num)) 18
  set Sg := ∑ i ∈ Finset.range 18, (-1 : ℝ) ^ i * w ^ (i + 1) / (i + 1) with hSgd
  have hSL : w * S = Sg / L := by
    rw [hS, hSgd, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hR : |w| ^ (18 + 1) / (1 - |w|) ≤ |w| * (1 / 2 ^ 22 * (69 / 100)) := by
    have hp : |w| ^ 18 ≤ (103 / 256 : ℝ) ^ 18 := pow_le_pow_left₀ hw0 hW 18
    have h1 : (153 / 256 : ℝ) ≤ 1 - |w| := by linarith only [hW]
    rw [div_le_iff₀ (by linarith only [h1]), pow_succ]
    have h3 : |w| ^ 18 * |w| ≤ (103 / 256 : ℝ) ^ 18 * |w| := mul_le_mul_of_nonneg_right hp hw0
    have h4 : |w| * (1 / 2 ^ 22 * (69 / 100)) * (153 / 256) ≤
        |w| * (1 / 2 ^ 22 * (69 / 100)) * (1 - |w|) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : (103 / 256 : ℝ) ^ 18 ≤ 1 / 2 ^ 22 * (69 / 100) * (153 / 256) := by
      norm_num
    nlinarith only [h3, h4, h5, hw0]
  have hTg : |w * S - g| ≤ |w| * (1 / 2 ^ 22) := by
    rw [hSL, hgd, ← sub_div, abs_div, abs_of_pos hL0, abs_sub_comm, div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ |w| * (1 / 2 ^ 22))
    linarith only [hT, hR, this]
  -- `|g| ≥ 0.7·|w|`
  have hlg := lp32_log_ge hw.1 hw.2
  have hg : 7 / 10 * |w| ≤ |g| := by
    rw [hgd, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ 7 / 10 * |w|)
    linarith only [hlg, this]
  -- assemble
  have hPS : |w| * |P - S| ≤ φ * |w * S| := by
    have h1 := mul_le_mul_of_nonneg_left h hw0
    have h2 : |w| * S ≤ |w * S| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self S) hw0
    have := mul_le_mul_of_nonneg_left h2 hφ0
    linarith only [h1, this]
  have hwS : |w * S| ≤ |g| + |w| * (1 / 2 ^ 22) := by
    have := abs_sub_abs_le_abs_sub (w * S) g; linarith only [this, hTg]
  have e : w * P - g = w * (P - S) + (w * S - g) := by ring
  rw [e]
  have h1 := abs_add_le (w * (P - S)) (w * S - g)
  rw [abs_mul] at h1
  have h2 : φ * |w * S| ≤ φ * (|g| + |w| * (1 / 2 ^ 22)) :=
    mul_le_mul_of_nonneg_left hwS hφ0
  have h3 : φ * (|w| * (1 / 2 ^ 22)) ≤ 1 / 10 * (|w| * (1 / 2 ^ 22)) :=
    mul_le_mul_of_nonneg_right hφ (by positivity)
  nlinarith only [h1, hPS, h2, h3, hTg, hg, hw0]

/-- `|log z|` on the range of `z`. -/
theorem lp32_abs_log_le {z : ℝ} (h1 : 359 / 512 ≤ z) (h2 : z ≤ 359 / 256) :
    |Real.log z| ≤ 3556 / 10000 := by
  have hz : (0 : ℝ) < z := by linarith only [h1]
  have a1 : Real.log (359 / 256) ≤ 3556 / 10000 := by interval
  have a2 : -(3556 / 10000) ≤ Real.log (359 / 512) := by interval
  have l1 := Real.log_le_log hz h2
  have l2 := Real.log_le_log (by norm_num) h1
  rw [abs_le]; constructor <;> linarith only [a1, a2, l1, l2]

end Mathri.Log2
