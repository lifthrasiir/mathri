/-
Taylor models on `[-r, r]` whose error is relative to the argument, `|f x - pv p x| ≤ e·|x|`
(`TM1`), for functions that vanish at `0`: the expansions of `log |Γ|` around its zeros.

* `lgTM1`: `log Γ(c + h) - log Γ(c)` at a rational `c > 0`, the polynomial of `lgTM` with its
  error divided by `r` (`tm1_lgTM1`);
* `lnTM1`: `log (1 + h/a)`, the first `N` terms of its series (`tm1_lnTM1`);
* `zTM`: `log |Γ(c + h)| - log |Γ(c)|` at any rational `c` that is not a pole, from
  `log |Γ(x)| = log Γ(x + m) - Σ_{j<m} log |x + j|` (`lgam_shift`, `tm1_zTM`).
-/
module

public import Mathri.Real.LogGammaTM
public import Mathri.Real.GammaShift
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Real

open Finset FloatLib.Numerics

/-- `T` is a Taylor model of `f` on `[-r, r]` with an error relative to the argument. -/
def TM1 (r : ℚ) (f : ℝ → ℝ) (T : TMod) : Prop :=
  ∀ x : ℝ, |x| ≤ r → |f x - pv T.p x| ≤ T.e * |x|

theorem tm1_add {r : ℚ} {f g : ℝ → ℝ} {A B : TMod} (hA : TM1 r f A) (hB : TM1 r g B) :
    TM1 r (fun x => f x + g x) (tmAdd A B) := by
  intro x hx
  simp only [tmAdd, pv_padd]; push_cast
  have e : f x + g x - (pv A.p x + pv B.p x) = (f x - pv A.p x) + (g x - pv B.p x) := by ring
  rw [e, add_mul]; exact (abs_add_le _ _).trans (by linarith [hA x hx, hB x hx])

theorem tm1_smul {r : ℚ} {f : ℝ → ℝ} {A : TMod} (a : ℚ) (hA : TM1 r f A) :
    TM1 r (fun x => a * f x) (tmSmul a A) := by
  intro x hx
  simp only [tmSmul, pv_psmul]; push_cast
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA x hx) (abs_nonneg _)

theorem tm1_up {r : ℚ} {f : ℝ → ℝ} {T : TMod} (h : TM1 r f T) (K : ℕ) : TM1 r f (tmUp K T) := by
  intro x hx
  have h1 := h x hx
  have h2 : (T.e : ℝ) ≤ (ruK K T.e : ℚ) := by exact_mod_cast le_ruK K T.e
  simp only [tmUp]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg x))

/-! ## `log Γ` around a positive rational -/

/-- The polynomial of `lgTM`, its error relative to the argument. -/
def lgTM1 (c r : ℚ) (hc : 0 < c) (N n K : ℕ) : TMod :=
  ⟨(lgTM c r hc N n K).p,
    (imid K (Enclosure.digamma c n)).2 +
      ((List.range N).map fun j => (lgCoef c hc n K j).2 * r ^ (j + 1)).sum +
      r ^ (N + 1) * (zEncl c hc n (N + 2)).hi / (1 - r / c)⟩

private theorem sum_map_range1 (f : ℕ → ℚ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ j ∈ range N, f j := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem tm1_lgTM1 {c r : ℚ} (hc : 0 < c) (hr : 0 ≤ r) (hrc : r < c) (N n K : ℕ) :
    TM1 r (fun h => Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c)) (lgTM1 c r hc N n K) := by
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
  have hzj : ∀ j : ℕ, |(-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoef c hc n K j).1 : ℝ)| ≤
      (lgCoef c hc n K j).2 := by
    intro j
    have hzz := abs_sub_imid (K := K) (zEncl_contains hc n (k := j + 2) (by omega))
    simp only [lgCoef]
    push_cast
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have e : (-1 : ℝ) ^ j * hz (j + 2) c / (j + 2) -
        (-1) ^ j * ((imid K (zEncl c hc n (j + 2))).1 : ℝ) / (j + 2) =
        (-1) ^ j * (hz (j + 2) c - (imid K (zEncl c hc n (j + 2))).1) / (j + 2) := by ring
    rw [e, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hj]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hzz) hj.le
  have hpv : pv (lgTM1 c r hc N n K).p h = (d.1 : ℝ) * h +
      ∑ j ∈ range N, ((lgCoef c hc n K j).1 : ℝ) * h ^ (j + 2) := by
    have hs : h * (h * ∑ i ∈ range N, ((lgCoef c hc n K i).1 : ℝ) * h ^ i) =
        ∑ i ∈ range N, ((lgCoef c hc n K i).1 : ℝ) * h ^ (i + 2) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [lgTM1, lgTM, pv_cons, List.map_map]
    rw [← hdd]
    have := pv_map_range (fun j => (lgCoef c hc n K j).1) h N
    simp only [Function.comp_def] at this ⊢
    rw [this]
    push_cast
    linear_combination hs
  rw [hpv]
  -- the remainder, relative to `|h|`
  have hz0 : 0 ≤ hz (N + 2) c := hz_nonneg _ hcR
  have hzN : hz (N + 2) c ≤ (zEncl c hc n (N + 2)).hi := (zEncl_contains hc n (by omega)).2
  have hden : (0 : ℝ) < 1 - r / c := by
    have : (r : ℝ) / c < 1 := (div_lt_one hcR).2 hrcR; linarith
  have hden' : 1 - r / c ≤ 1 - |h| / c := by
    have : |h| / c ≤ (r : ℝ) / c := div_le_div_of_nonneg_right hhr hcR.le
    linarith
  have hpowN : |h| ^ (N + 1) ≤ (r : ℝ) ^ (N + 1) := pow_le_pow_left₀ hha hhr _
  have hrem : |h| ^ (N + 2) * hz (N + 2) c / (1 - |h| / c) ≤
      |h| * ((r : ℝ) ^ (N + 1) * (zEncl c hc n (N + 2)).hi / (1 - r / c)) := by
    have e : |h| ^ (N + 2) * hz (N + 2) c / (1 - |h| / c) =
        |h| * (|h| ^ (N + 1) * hz (N + 2) c / (1 - |h| / c)) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hha
    calc |h| ^ (N + 1) * hz (N + 2) c / (1 - |h| / c)
        ≤ (r : ℝ) ^ (N + 1) * hz (N + 2) c / (1 - r / c) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hpowN hz0) hden hden'
      _ ≤ (r : ℝ) ^ (N + 1) * (zEncl c hc n (N + 2)).hi / (1 - r / c) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzN (by positivity)) hden.le
  have t1 : |(FloatLib.Numerics.digamma c - d.1) * h| ≤ d.2 * |h| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hha
  have t2 : |∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoef c hc n K j).1 : ℝ)) *
      h ^ (j + 2)| ≤ |h| * ∑ j ∈ range N, ((lgCoef c hc n K j).2 : ℝ) * r ^ (j + 1) := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_pow]
    have hp : |h| ^ (j + 2) ≤ |h| * (r : ℝ) ^ (j + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hha hhr _) hha
    have hc0 := (abs_nonneg _).trans (hzj j)
    calc |(-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoef c hc n K j).1 : ℝ)| * |h| ^ (j + 2)
        ≤ (lgCoef c hc n K j).2 * (|h| * (r : ℝ) ^ (j + 1)) :=
          mul_le_mul (hzj j) hp (by positivity) hc0
      _ = |h| * (((lgCoef c hc n K j).2 : ℝ) * r ^ (j + 1)) := by ring
  simp only [lgTM1]
  rw [sum_map_range1, ← hdd]
  push_cast
  have e : Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      ((d.1 : ℝ) * h + ∑ j ∈ range N, ((lgCoef c hc n K j).1 : ℝ) * h ^ (j + 2)) =
      (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) - FloatLib.Numerics.digamma c * h -
        ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2)) +
      (FloatLib.Numerics.digamma c - d.1) * h +
      ∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoef c hc n K j).1 : ℝ)) *
        h ^ (j + 2) := by
    simp only [sub_mul, sum_sub_distrib]; ring
  rw [e]
  have a1 := abs_add_le (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      FloatLib.Numerics.digamma c * h - ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2))
    ((FloatLib.Numerics.digamma c - d.1) * h)
  have a2 := abs_add_le (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      FloatLib.Numerics.digamma c * h - ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2) +
      (FloatLib.Numerics.digamma c - d.1) * h)
    (∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoef c hc n K j).1 : ℝ)) * h ^ (j + 2))
  have e2 : ((d.2 : ℝ) + ∑ j ∈ range N, ((lgCoef c hc n K j).2 : ℝ) * r ^ (j + 1) +
      r ^ (N + 1) * (zEncl c hc n (N + 2)).hi / (1 - r / c)) * |h| =
      |h| * (r ^ (N + 1) * (zEncl c hc n (N + 2)).hi / (1 - r / c)) + d.2 * |h| +
      |h| * ∑ j ∈ range N, ((lgCoef c hc n K j).2 : ℝ) * r ^ (j + 1) := by ring
  rw [e2]
  linarith only [hexp, hrem, t1, t2, a1, a2]

/-! ## `log (1 + h/a)` -/

/-- The first `N` terms of `log (1 + h/a) = Σ (-1)^i h^(i+1)/((i+1)·a^(i+1))`, with the error
relative to `h`. -/
def lnTM1 (a r : ℚ) (N : ℕ) : TMod :=
  ⟨0 :: (List.range N).map (fun i : ℕ => (-1) ^ i / (((i : ℚ) + 1) * a ^ (i + 1))),
    (r / |a|) ^ N / (|a| * (1 - r / |a|))⟩

theorem tm1_lnTM1 {a r : ℚ} (ha : a ≠ 0) (hr : 0 ≤ r) (hra : r < |a|) (N : ℕ) :
    TM1 r (fun h => Real.log (1 + h / a)) (lnTM1 a r N) := by
  intro h hh
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have haa : (0 : ℝ) < |(a : ℝ)| := abs_pos.2 haR
  have hraR : (r : ℝ) < |(a : ℝ)| := by rw [← Rat.cast_abs]; exact_mod_cast hra
  have hrR : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hha := abs_nonneg h
  have hhr : |h| ≤ r := hh
  set x : ℝ := -h / a with hxd
  have hxa : |x| = |h| / |(a : ℝ)| := by rw [hxd, abs_div, abs_neg]
  have hq : (r : ℝ) / |(a : ℝ)| < 1 := (div_lt_one haa).2 hraR
  have hxr : |x| ≤ r / |(a : ℝ)| := by rw [hxa]; exact div_le_div_of_nonneg_right hhr haa.le
  have hx1 : |x| < 1 := hxr.trans_lt hq
  have hb := Real.abs_log_sub_add_sum_range_le hx1 N
  have hlog : Real.log (1 - x) = Real.log (1 + h / a) := by rw [hxd]; ring_nf
  rw [hlog] at hb
  have hpv : pv (lnTM1 a r N).p h =
      -∑ i ∈ range N, x ^ (i + 1) / ((i : ℝ) + 1) := by
    simp only [lnTM1, pv_cons]
    have := pv_map_range (fun i : ℕ => (-1 : ℚ) ^ i / (((i : ℚ) + 1) * a ^ (i + 1))) h N
    rw [this, mul_sum, ← Finset.sum_neg_distrib (f := fun i : ℕ => x ^ (i + 1) / ((i : ℝ) + 1))]
    rw [Rat.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun (i : ℕ) _ => ?_
    rw [hxd]
    have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
    have hai : (a : ℝ) ^ (i + 1) ≠ 0 := pow_ne_zero _ haR
    push_cast
    rw [neg_pow]
    field_simp
    have e1 : (a : ℝ) * (a : ℝ)⁻¹ = 1 := mul_inv_cancel₀ haR
    have e2 : (a : ℝ) ^ i * (a : ℝ)⁻¹ ^ i = 1 := by rw [← mul_pow, e1, one_pow]
    linear_combination (-(h * h ^ i * (-1) ^ i * ((a : ℝ) ^ i * (a : ℝ)⁻¹ ^ i))) * e1 +
      (-(h * h ^ i * (-1) ^ i)) * e2
  rw [hpv, sub_neg_eq_add, add_comm]
  refine hb.trans ?_
  have hden : 0 < 1 - (r : ℝ) / |(a : ℝ)| := by linarith
  have hden' : 1 - (r : ℝ) / |(a : ℝ)| ≤ 1 - |x| := by linarith
  have hpN : |x| ^ N ≤ ((r : ℝ) / |(a : ℝ)|) ^ N := pow_le_pow_left₀ (abs_nonneg _) hxr _
  simp only [lnTM1]
  push_cast
  rw [pow_succ', hxa]
  calc |h| / |(a : ℝ)| * (|h| / |(a : ℝ)|) ^ N / (1 - |h| / |(a : ℝ)|)
      = |h| * ((|h| / |(a : ℝ)|) ^ N / (|(a : ℝ)| * (1 - |h| / |(a : ℝ)|))) := by
        have : 1 - |h| / |(a : ℝ)| ≠ 0 := by rw [← hxa]; linarith
        field_simp
    _ ≤ |h| * (((r : ℝ) / |(a : ℝ)|) ^ N / (|(a : ℝ)| * (1 - (r : ℝ) / |(a : ℝ)|))) := by
        refine mul_le_mul_of_nonneg_left ?_ hha
        rw [← hxa]
        exact div_le_div₀ (by positivity) hpN (mul_pos haa hden)
          (mul_le_mul_of_nonneg_left hden' haa.le)
    _ = ((r : ℝ) / |(a : ℝ)|) ^ N / (|(a : ℝ)| * (1 - (r : ℝ) / |(a : ℝ)|)) * |h| := by ring

/-! ## `log |Γ|` around any rational that is not a pole -/

/-- **The recurrence for `log |Γ|`**: `log |Γ(x)| = log Γ(x + m) - Σ_{j<m} log |x + j|`. -/
theorem lgam_shift {x : ℝ} {m : ℕ} (hm : 0 < x + m) (hx : ∀ j < m, x + j ≠ 0) :
    Real.log |Real.Gamma x| = Real.log (Real.Gamma (x + m)) - ∑ j ∈ range m, Real.log |x + j| := by
  have hs := gamma_shift x m hx
  have hp : ∏ j ∈ range m, (x + j) ≠ 0 := prod_ne_zero_iff.2 fun j hj => hx j (mem_range.1 hj)
  have hG : Real.Gamma x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs; exact (Real.Gamma_pos_of_pos hm).ne' hs
  have hpos : 0 < Real.Gamma (x + m) := Real.Gamma_pos_of_pos hm
  have e : Real.log (Real.Gamma (x + m)) = Real.log |Real.Gamma x| + ∑ j ∈ range m, Real.log |x + j| := by
    rw [← Real.log_abs (Real.Gamma (x + m)), hs, abs_mul, abs_prod,
      Real.log_mul (abs_ne_zero.2 hG) (by rw [← abs_prod]; exact abs_ne_zero.2 hp),
      Real.log_prod (fun j hj => abs_ne_zero.2 (hx j (mem_range.1 hj)))]
  linarith only [e]

/-- The Taylor model of `log |Γ(c + h)| - log |Γ(c)|`: `lgTM1` at `c + m` and `lnTM1` at each
`c + j`, `j < m`. -/
def zTM (c r : ℚ) (m : ℕ) (hcm : 0 < c + m) (N n K N' : ℕ) : TMod :=
  (List.range m).foldl (fun T (j : ℕ) => tmAdd T (tmSmul (-1) (lnTM1 (c + (j : ℚ)) r N')))
    (lgTM1 (c + m) r hcm N n K)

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
theorem tm1_zTM {c r : ℚ} {m : ℕ} (hcm : 0 < c + m) (hr : 0 ≤ r) (hrm : r < c + m)
    (hj : ∀ j < m, r < |c + j|) (N n K N' : ℕ) :
    TM1 r (fun h => Real.log |Real.Gamma (c + h)| - Real.log |Real.Gamma c|)
      (zTM c r m hcm N n K N') := by
  have hT := tm1_fold (c := c) N' hr m _ _ hj (tm1_lgTM1 hcm hr hrm N n K)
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
