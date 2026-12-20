/-
A Taylor model of `log Γ(c + h) - log Γ(c)` on `|h| ≤ r < c`, at a rational `c > 0`, from the
expansion `Mathri.Real.abs_logGamma_expand_le` and FloatLib's enclosures of `ψ(c)` and of
`ζ(k, c)` at precision `n` (`lgTM`, `tm_lgTM`): the coefficients are the enclosures' midpoints
rounded to multiples of `2^-K`, and the error holds their radii and the remainder of the expansion.
-/
module

public import Mathri.Real.LogGamma
public import Mathri.Real.TaylorModel
public import FloatLib.Numerics.Enclosure.Special.Zeta

@[expose] public section

namespace Mathri.Real

open Finset FloatLib.Numerics

/-- A midpoint of an enclosure, a multiple of `2^-K`, and the radius around it. -/
def imid (K : ℕ) (I : RationalInterval) : ℚ × ℚ :=
  let m := rdK K ((I.lo + I.hi) / 2)
  (m, max (I.hi - m) (m - I.lo))

theorem abs_sub_imid {K : ℕ} {I : RationalInterval} {x : ℝ} (h : I.Contains x) :
    |x - (imid K I).1| ≤ (imid K I).2 := by
  obtain ⟨h1, h2⟩ := h
  simp only [imid]
  push_cast
  rw [abs_le]; constructor
  · have := le_max_right ((I.hi : ℝ) - (rdK K ((I.lo + I.hi) / 2) : ℚ))
      ((rdK K ((I.lo + I.hi) / 2) : ℚ) - I.lo)
    linarith
  · have := le_max_left ((I.hi : ℝ) - (rdK K ((I.lo + I.hi) / 2) : ℚ))
      ((rdK K ((I.lo + I.hi) / 2) : ℚ) - I.lo)
    linarith

theorem rdK_le (K : ℕ) (q : ℚ) : rdK K q ≤ q := by
  unfold rdK
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem lt_rdK_add (K : ℕ) (q : ℚ) : q < rdK K q + 1 / 2 ^ K := by
  unfold rdK
  have h := Int.lt_floor_add_one (q * 2 ^ K)
  have h2 : (0 : ℚ) < 2 ^ K := by positivity
  rw [← add_div, lt_div_iff₀ h2]
  linarith

/-- The shift that carries `c` past `k + 2·(n/5 + 2)`, where FloatLib's enclosure of `ζ(k, c + S)`
needs no terms of its own. -/
def zShift (c : ℚ) (n k : ℕ) : ℕ := (⌈(k : ℚ) + 2 * ((n / 5 + 2 : ℕ) : ℚ) - c⌉).toNat

/-- The enclosure of `ζ(k, c)`: the first `S` terms, each rounded down to a multiple of `2^-100`, and
FloatLib's enclosure of `ζ(k, c + S)`. -/
def zEncl (c : ℚ) (hc : 0 < c) (n k : ℕ) : RationalInterval :=
  let S := zShift c n k
  let s := ((List.range S).map fun j : ℕ => rdK 100 (1 / (c + (j : ℚ)) ^ k)).sum
  let Z := Enclosure.zeta (k : ℚ) (c + S) (add_pos_of_pos_of_nonneg hc (Nat.cast_nonneg S)) n
  ⟨s + Z.lo, s + S / 2 ^ 100 + Z.hi⟩

private theorem sum_map_range'' (f : ℕ → ℚ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ j ∈ range N, f j := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem zEncl_contains {c : ℚ} (hc : 0 < c) (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (zEncl c hc n k).Contains (hz k c) := by
  set S := zShift c n k
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hs : (1 : ℚ) < k := by exact_mod_cast hk
  have hcS : (0 : ℚ) < c + S := add_pos_of_pos_of_nonneg hc (Nat.cast_nonneg S)
  have hZ := (Enclosure.zeta_spec hs hcS n).1
  have hcS' : (0 : ℝ) < ((c + S : ℚ) : ℝ) := by exact_mod_cast hcS
  have hk' : ((k : ℚ) : ℝ) = ((k : ℕ) : ℝ) := by push_cast; rfl
  rw [hk', ← hz_eq_zeta k hcS'] at hZ
  push_cast at hZ
  -- hz k c = Σ_{j<S} + hz k (c + S)
  have hsplit : hz k c = ∑ j ∈ range S, 1 / ((c : ℝ) + j) ^ k + hz k ((c : ℝ) + S) := by
    unfold hz
    rw [← (summable_hz hk hcR).sum_add_tsum_nat_add S]
    congr 1
    refine tsum_congr fun i => ?_
    push_cast; ring_nf
  -- the rounded terms
  have hlo : ∀ j ∈ range S, ((rdK 100 (1 / (c + j) ^ k) : ℚ) : ℝ) ≤ 1 / ((c : ℝ) + j) ^ k := by
    intro j _
    have h1 := (Rat.cast_le (K := ℝ)).2 (rdK_le 100 (1 / (c + j) ^ k))
    push_cast at h1 ⊢
    exact h1
  have hhi : ∀ j ∈ range S, 1 / ((c : ℝ) + j) ^ k ≤ ((rdK 100 (1 / (c + j) ^ k) : ℚ) : ℝ) + 1 / 2 ^ 100 := by
    intro j _
    have h1 := (Rat.cast_le (K := ℝ)).2 (lt_rdK_add 100 (1 / (c + j) ^ k)).le
    push_cast at h1 ⊢
    exact h1
  have s1 := sum_le_sum hlo
  have s2 := sum_le_sum hhi
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at s2
  unfold zEncl RationalInterval.Contains
  simp only []
  rw [sum_map_range'']
  push_cast
  rw [hsplit]
  obtain ⟨z1, z2⟩ := hZ
  constructor
  · linarith
  · have : (S : ℝ) * (1 / 2 ^ 100) = S / 2 ^ 100 := by ring
    linarith

/-- The coefficient `(-1)^j ζ(j+2, c)/(j+2)` from its enclosure: midpoint and radius. -/
def lgCoef (c : ℚ) (hc : 0 < c) (n K j : ℕ) : ℚ × ℚ :=
  let z := imid K (zEncl c hc n (j + 2))
  ((-1) ^ j * z.1 / (j + 2), z.2 / (j + 2))

/-- The Taylor model of `log Γ(c + h) - log Γ(c)` on `[-r, r]`, from `N` terms of the expansion
and enclosures at precision `n`. -/
def lgTM (c r : ℚ) (hc : 0 < c) (N n K : ℕ) : TMod :=
  let d := imid K (Enclosure.digamma c n)
  let cs := (List.range N).map (lgCoef c hc n K)
  ⟨0 :: d.1 :: cs.map Prod.fst,
    r * d.2 + ((List.range N).map fun j => (lgCoef c hc n K j).2 * r ^ (j + 2)).sum +
      r ^ (N + 2) * (zEncl c hc n (N + 2)).hi / (1 - r / c)⟩

private theorem sum_map_range' (f : ℕ → ℚ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ j ∈ range N, f j := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem tm_lgTM {c r : ℚ} (hc : 0 < c) (hr : 0 ≤ r) (hrc : r < c) (N n K : ℕ) :
    TM r (fun h => Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c)) (lgTM c r hc N n K) := by
  intro h hh
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hrcR : (r : ℝ) < c := by exact_mod_cast hrc
  have hrR : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hexp := abs_logGamma_expand_le hcR hh hrcR N
  -- ψ(c)
  have hpole : ∀ m : ℕ, c ≠ -(m : ℚ) := fun m e => by
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m; linarith
  have hd := abs_sub_imid (K := K) (Enclosure.digamma_spec hpole n).1
  set d := imid K (Enclosure.digamma c n) with hdd
  -- ζ(j+2, c)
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
  -- the polynomial
  have hpv : pv (lgTM c r hc N n K).p h = (d.1 : ℝ) * h +
      ∑ j ∈ range N, ((lgCoef c hc n K j).1 : ℝ) * h ^ (j + 2) := by
    have hs : h * (h * ∑ i ∈ range N, ((lgCoef c hc n K i).1 : ℝ) * h ^ i) =
        ∑ i ∈ range N, ((lgCoef c hc n K i).1 : ℝ) * h ^ (i + 2) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [lgTM, pv_cons, List.map_map]
    rw [← hdd]
    have := pv_map_range (fun j => (lgCoef c hc n K j).1) h N
    simp only [Function.comp_def] at this ⊢
    rw [this]
    push_cast
    linear_combination hs
  rw [hpv]
  -- the bound
  have hzN : hz (N + 2) c ≤ (zEncl c hc n (N + 2)).hi := (zEncl_contains hc n (by omega)).2
  have hden : (0 : ℝ) < 1 - r / c := by
    have : (r : ℝ) / c < 1 := (div_lt_one hcR).2 hrcR; linarith
  have hrem : (r : ℝ) ^ (N + 2) * hz (N + 2) c / (1 - r / c) ≤
      (r : ℝ) ^ (N + 2) * (zEncl c hc n (N + 2)).hi / (1 - r / c) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzN (by positivity)) hden.le
  have hhr : |h| ≤ r := hh
  have t1 : |(FloatLib.Numerics.digamma c - d.1) * h| ≤ r * d.2 := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hhr (by exact_mod_cast hd) (abs_nonneg _) hrR
  have t2 : |∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoef c hc n K j).1 : ℝ)) *
      h ^ (j + 2)| ≤ ∑ j ∈ range N, ((lgCoef c hc n K j).2 : ℝ) * r ^ (j + 2) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hzj j) (pow_le_pow_left₀ (abs_nonneg h) hhr _) (by positivity)
      ((abs_nonneg _).trans (hzj j))
  simp only [lgTM]
  rw [sum_map_range', ← hdd]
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
  have t3 := abs_add_le (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      FloatLib.Numerics.digamma c * h - ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2))
    ((FloatLib.Numerics.digamma c - d.1) * h)
  have t4 := abs_add_le (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) -
      FloatLib.Numerics.digamma c * h - ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2) +
      (FloatLib.Numerics.digamma c - d.1) * h)
    (∑ j ∈ range N, ((-1) ^ j * hz (j + 2) c / (j + 2) - ((lgCoef c hc n K j).1 : ℝ)) * h ^ (j + 2))
  linarith only [t3, t4, t1, t2, hexp, hrem]

end Mathri.Real
