/-
`Mathri.Real.lgTM1` and `Mathri.Real.zTM` with the terms of the Hurwitz `ζ(k, c)` summed at `2^-B`
instead of `2^-100` (`lgTM1K`, `zTMK`): the relative Taylor models of `log Γ(c + h) - log Γ(c)`
and of `log |Γ(c + h)| - log |Γ(c)|` to `2^-140` and below, for the accurate path of the correctly
rounded binary64 `tgamma` and `lgamma`. The proofs are those of
`Mathri/Real/LogGammaTM1.lean` with `B` for `100`.
-/
module

public import Mathri.Real.LogGammaTMK
public import Mathri.Real.LogGammaTM1

@[expose] public section

namespace Mathri.Real

open Finset FloatLib.Numerics

/-! ## `log Γ` around a positive rational -/

/-- The polynomial of `lgTM`, its error relative to the argument. -/
def lgTM1K (B : ℕ) (c r : ℚ) (hc : 0 < c) (N n K : ℕ) : TMod :=
  ⟨(lgTMK B c r hc N n K).p,
    (imid K (Enclosure.digamma c n)).2 +
      ((List.range N).map fun j => (lgCoefK B c hc n K j).2 * r ^ (j + 1)).sum +
      r ^ (N + 1) * (zEnclK B c hc n (N + 2)).hi / (1 - r / c)⟩

private theorem sum_map_range1 (f : ℕ → ℚ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ j ∈ range N, f j := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem tm1_lgTM1K (B : ℕ) {c r : ℚ} (hc : 0 < c) (hr : 0 ≤ r) (hrc : r < c) (N n K : ℕ) :
    TM1 r (fun h => Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c)) (lgTM1K B c r hc N n
        K) := by
  intro h hh
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hrcR : (r : ℝ) < c := by exact_mod_cast hrc
  have hrR : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hha := abs_nonneg h
  have hhr : |h| ≤ r := hh
  have hexp := abs_logGamma_expand_le hcR (le_refl |h|) (hhr.trans_lt hrcR) N
  have hpole : ∀ m : ℕ, c ≠ -(m : ℚ) := fun m e => by
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m; linarith
  have hd := abs_sub_imid (K := K) (Enclosure.digamma_spec hpole n).1
  set d := imid K (Enclosure.digamma c n) with hdd
  have hzj : ∀ j : ℕ, |(-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoefK B c hc n K j).1 : ℝ)| ≤
      (lgCoefK B c hc n K j).2 := by
    intro j
    have hzz := abs_sub_imid (K := K) (zEnclK_contains B hc n (k := j + 2) (by omega))
    simp only [lgCoefK]
    push_cast
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have e : (-1 : ℝ) ^ j * hz (j + 2) c / (j + 2) -
        (-1) ^ j * ((imid K (zEnclK B c hc n (j + 2))).1 : ℝ) / (j + 2) =
        (-1) ^ j * (hz (j + 2) c - (imid K (zEnclK B c hc n (j + 2))).1) / (j + 2) := by ring
    rw [e, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hj]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hzz) hj.le
  have hpv : pv (lgTM1K B c r hc N n K).p h = (d.1 : ℝ) * h +
      ∑ j ∈ range N, ((lgCoefK B c hc n K j).1 : ℝ) * h ^ (j + 2) := by
    have hs : h * (h * ∑ i ∈ range N, ((lgCoefK B c hc n K i).1 : ℝ) * h ^ i) =
        ∑ i ∈ range N, ((lgCoefK B c hc n K i).1 : ℝ) * h ^ (i + 2) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [lgTM1K, lgTMK, pv_cons, List.map_map]
    rw [← hdd]
    have := pv_map_range (fun j => (lgCoefK B c hc n K j).1) h N
    simp only [Function.comp_def] at this ⊢
    rw [this]
    push_cast
    linear_combination hs
  rw [hpv]
  -- the remainder, relative to `|h|`
  have hz0 : 0 ≤ hz (N + 2) c := hz_nonneg _ hcR
  have hzN : hz (N + 2) c ≤ (zEnclK B c hc n (N + 2)).hi := (zEnclK_contains B hc n (by omega)).2
  have hden : (0 : ℝ) < 1 - r / c := by
    have : (r : ℝ) / c < 1 := (div_lt_one hcR).2 hrcR; linarith
  have hden' : 1 - r / c ≤ 1 - |h| / c := by
    have : |h| / c ≤ (r : ℝ) / c := div_le_div_of_nonneg_right hhr hcR.le
    linarith
  have hpowN : |h| ^ (N + 1) ≤ (r : ℝ) ^ (N + 1) := pow_le_pow_left₀ hha hhr _
  have hrem : |h| ^ (N + 2) * hz (N + 2) c / (1 - |h| / c) ≤
      |h| * ((r : ℝ) ^ (N + 1) * (zEnclK B c hc n (N + 2)).hi / (1 - r / c)) := by
    have e : |h| ^ (N + 2) * hz (N + 2) c / (1 - |h| / c) =
        |h| * (|h| ^ (N + 1) * hz (N + 2) c / (1 - |h| / c)) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hha
    calc |h| ^ (N + 1) * hz (N + 2) c / (1 - |h| / c)
        ≤ (r : ℝ) ^ (N + 1) * hz (N + 2) c / (1 - r / c) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hpowN hz0) hden hden'
      _ ≤ (r : ℝ) ^ (N + 1) * (zEnclK B c hc n (N + 2)).hi / (1 - r / c) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzN (by positivity)) hden.le
  have t1 : |(FloatLib.Numerics.digamma c - d.1) * h| ≤ d.2 * |h| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hha
  have t2 : |∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoefK B c hc n K j).1 : ℝ)) *
      h ^ (j + 2)| ≤ |h| * ∑ j ∈ range N, ((lgCoefK B c hc n K j).2 : ℝ) * r ^ (j + 1) := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_pow]
    have hp : |h| ^ (j + 2) ≤ |h| * (r : ℝ) ^ (j + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hha hhr _) hha
    have hc0 := (abs_nonneg _).trans (hzj j)
    calc |(-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoefK B c hc n K j).1 : ℝ)| * |h| ^ (j + 2)
        ≤ (lgCoefK B c hc n K j).2 * (|h| * (r : ℝ) ^ (j + 1)) :=
          mul_le_mul (hzj j) hp (by positivity) hc0
      _ = |h| * (((lgCoefK B c hc n K j).2 : ℝ) * r ^ (j + 1)) := by ring
  simp only [lgTM1K]
  rw [sum_map_range1, ← hdd]
  push_cast
  have e : Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      ((d.1 : ℝ) * h + ∑ j ∈ range N, ((lgCoefK B c hc n K j).1 : ℝ) * h ^ (j + 2)) =
      (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) - FloatLib.Numerics.digamma c * h -
        ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2)) +
      (FloatLib.Numerics.digamma c - d.1) * h +
      ∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoefK B c hc n K j).1 : ℝ)) *
        h ^ (j + 2) := by
    simp only [sub_mul, sum_sub_distrib]; ring
  rw [e]
  have a1 := abs_add_le (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      FloatLib.Numerics.digamma c * h - ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j +
          2))
    ((FloatLib.Numerics.digamma c - d.1) * h)
  have a2 := abs_add_le (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      FloatLib.Numerics.digamma c * h - ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j +
          2) +
      (FloatLib.Numerics.digamma c - d.1) * h)
    (∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoefK B c hc n K j).1 : ℝ)) * h ^ (j +
        2))
  have e2 : ((d.2 : ℝ) + ∑ j ∈ range N, ((lgCoefK B c hc n K j).2 : ℝ) * r ^ (j + 1) +
      r ^ (N + 1) * (zEnclK B c hc n (N + 2)).hi / (1 - r / c)) * |h| =
      |h| * (r ^ (N + 1) * (zEnclK B c hc n (N + 2)).hi / (1 - r / c)) + d.2 * |h| +
      |h| * ∑ j ∈ range N, ((lgCoefK B c hc n K j).2 : ℝ) * r ^ (j + 1) := by ring
  rw [e2]
  linarith only [hexp, hrem, t1, t2, a1, a2]

/-- The Taylor model of `log |Γ(c + h)| - log |Γ(c)|`: `lgTM1` at `c + m` and `lnTM1` at each
`c + j`, `j < m`. -/
def zTMK (B : ℕ) (c r : ℚ) (m : ℕ) (hcm : 0 < c + m) (N n K N' : ℕ) : TMod :=
  (List.range m).foldl (fun T (j : ℕ) => tmAdd T (tmSmul (-1) (lnTM1 (c + (j : ℚ)) r N')))
    (lgTM1K B (c + m) r hcm N n K)

private theorem tm1_fold {r c : ℚ} (N' : ℕ) (hr : 0 ≤ r) :
    ∀ (k : ℕ) (T : TMod) (f : ℝ → ℝ), (∀ j < k, r < |c + j|) → TM1 r f T →
      TM1 r (fun h => f h - ∑ j ∈ range k, Real.log (1 + h / ((c + j : ℚ) : ℝ)))
        ((List.range k).foldl (fun T (j : ℕ) => tmAdd T (tmSmul (-1) (lnTM1 (c + (j : ℚ)) r N'))) T)
  | 0, T, f, _, hT => by simpa using hT
  | k + 1, T, f, hk, hT => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have ih := tm1_fold N' hr k T f (fun j hj => hk j (by omega)) hT
    have hck : r < |c + k| := hk k (by omega)
    have ha : c + k ≠ 0 := fun h0 => by rw [h0, abs_zero] at hck; linarith
    have hl := tm1_smul (-1) (tm1_lnTM1 ha hr hck N')
    have hs := tm1_add ih hl
    intro h hh
    have := hs h hh
    simp only at this ⊢
    rw [sum_range_succ]
    push_cast at this ⊢
    convert this using 2
    ring

/-- **`zTM` is a Taylor model of `log |Γ(c + h)| - log |Γ(c)|`**, relative to `h`, where `c + m`
lies beyond `r` and every `c + j`, `j < m`, beyond `r` from `0`. -/
theorem tm1_zTMK (B : ℕ) {c r : ℚ} {m : ℕ} (hcm : 0 < c + m) (hr : 0 ≤ r) (hrm : r < c + m)
    (hj : ∀ j < m, r < |c + j|) (N n K N' : ℕ) :
    TM1 r (fun h => Real.log |Real.Gamma (c + h)| - Real.log |Real.Gamma c|)
      (zTMK B c r m hcm N n K N') := by
  have hT := tm1_fold (c := c) N' hr m _ _ hj (tm1_lgTM1K B hcm hr hrm N n K)
  intro h hh
  have := hT h hh
  have hhr : |h| ≤ r := hh
  have hcmR : ((c : ℝ) + m) = ((c + m : ℚ) : ℝ) := by push_cast; ring
  have hjR : ∀ j < m, (r : ℝ) < |(c : ℝ) + j| := fun j hj' => by
    have := hj j hj'; exact_mod_cast this
  have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hcj : ∀ j < m, (c : ℝ) + j ≠ 0 := fun j hj' h0 => by
    have h1 := hjR j hj'; rw [h0, abs_zero] at h1; linarith only [h1, hr0]
  have hchj : ∀ j < m, (c : ℝ) + h + j ≠ 0 := fun j hj' h0 => by
    have := hjR j hj'
    have e : (c : ℝ) + j = -h := by linarith
    rw [e, abs_neg] at this; linarith
  have hpos1 : 0 < (c : ℝ) + h + m := by
    have : (r : ℝ) < c + m := by rw [hcmR]; exact_mod_cast hrm
    have := neg_abs_le h; linarith
  have hpos0 : 0 < (c : ℝ) + m := by rw [hcmR]; exact_mod_cast hcm
  simp only at this ⊢
  rw [lgam_shift hpos1 hchj, lgam_shift hpos0 hcj]
  have hlog : ∀ j ∈ range m, Real.log |(c : ℝ) + h + j| - Real.log |(c : ℝ) + j| =
      Real.log (1 + h / ((c + j : ℚ) : ℝ)) := by
    intro j hjm
    have hj' := mem_range.1 hjm
    have h0 := hcj j hj'
    have h1 := hjR j hj'
    have hq : |h / ((c : ℝ) + j)| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.2 h0)]; linarith
    have hpos : 0 < 1 + h / ((c : ℝ) + j) := by
      have := neg_abs_le (h / ((c : ℝ) + j)); linarith
    have e : |(c : ℝ) + h + j| = |(c : ℝ) + j| * (1 + h / ((c : ℝ) + j)) := by
      rw [show (c : ℝ) + h + j = ((c : ℝ) + j) * (1 + h / ((c : ℝ) + j)) by field_simp; ring,
        abs_mul, abs_of_pos hpos]
    rw [e, Real.log_mul (abs_ne_zero.2 h0) hpos.ne']
    push_cast; ring
  have e : Real.log (Real.Gamma (c + h + m)) - ∑ j ∈ range m, Real.log |(c : ℝ) + h + j| -
      (Real.log (Real.Gamma (c + m)) - ∑ j ∈ range m, Real.log |(c : ℝ) + j|) =
      Real.log (Real.Gamma (((c + m : ℚ) : ℝ) + h)) - Real.log (Real.Gamma ((c + m : ℚ) : ℝ)) -
        ∑ j ∈ range m, Real.log (1 + h / ((c + j : ℚ) : ℝ)) := by
    rw [← sum_congr rfl hlog, sum_sub_distrib]; push_cast; ring_nf
  rw [e]
  exact this

end Mathri.Real
