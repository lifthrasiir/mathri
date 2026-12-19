/-
The Horner kernels of the coarse binary32 tiers of `exp10f` (`p7`, `p16`, and `p6`, `p16` without
FMA): `p = 1 + r·(c1 + r·(c2 + …)) ≈ 10^r` on `|r| ≤ 0.15052`, the kernels of `exp2f`'s tiers
(`Mathri.Exp2.e2pK` with FMA, `Mathri.Exp2.e2pKN` without) on coefficients up to `3`
(`c_i ≈ log^i 10/i!`, `c2 ≈ 2.65`) and a narrower argument.

* `horner_le3`, `hornerN3_spec`: on `|r| ≤ 1/6` with coefficients of magnitude up to `3`, every
  step stays below `4` with an error below `1` (`Mathri.Exp2.horner_le2` and
  `Mathri.Exp2.hornerN_spec` on `|r| ≤ 1/2` and coefficients up to `2`).
* `e10pKL_rel`, `e10pKNL_rel`: the kernel's relative error against `10^r`, from one inequality in
  `r` that an instance checks with `interval`, against the Taylor polynomial `e10T 10` of
  `exp(r·log 10)`.
-/
module

public import Mathri.Exp2.F32.NoFma.PnPoly
public import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10

open Mathri.F32 Mathri.Kernel Mathri.Exp2 FloatLib.Floats Finset

/-- The Taylor terms of `10^r = exp(r·log 10)` below degree `N`. -/
noncomputable def e10T (N : ℕ) (r : ℝ) : ℝ :=
  ∑ i ∈ range N, (r * Real.log 10) ^ i / (i.factorial : ℝ)

/-- `e10T 10` is within `2^-36` of `10^r` on `|r| ≤ 0.15052`. -/
theorem e10T_near {r : ℝ} (hr : |r| ≤ 3763 / 25000) : |(10 : ℝ) ^ r - e10T 10 r| ≤ 1 / 2 ^ 36 := by
  obtain ⟨-, hL⟩ := ln10_mem
  have hL0 := log10_pos
  have hLh : Real.log 10 ≤ 230259 / 100000 := by
    have : (ln10Hi : ℝ) ≤ 230259 / 100000 := by unfold ln10Hi; norm_num
    linarith only [this, hL]
  have ht : |r * Real.log 10| ≤ 1733 / 5000 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |r| * Real.log 10 ≤ 3763 / 25000 * (230259 / 100000) :=
          mul_le_mul hr hLh hL0.le (by norm_num)
      _ ≤ 1733 / 5000 := by norm_num
  have hb := Real.exp_bound (x := r * Real.log 10) (ht.trans (by norm_num)) (n := 10) (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 10)]
  refine hb.trans ?_
  have hp : |r * Real.log 10| ^ 10 ≤ (1733 / 5000) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) ht 10
  calc |r * Real.log 10| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℕ)))
      ≤ (1733 / 5000) ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℕ))) := by gcongr
    _ ≤ 1 / 2 ^ 36 := by norm_num [Nat.factorial]

/-! ## Horner's rule with FMA -/

/-- On `|S| ≤ 1/6` with coefficients of magnitude at most `3` and an exact argument, Horner stays
within `4` with an error below `1`, and no step overflows. -/
theorem horner_le3 {S : ℝ} (hS : |S| ≤ 1 / 6) :
    ∀ (c : ℝ) (cs : List ℝ), |c| ≤ 3 → (∀ d ∈ cs, |d| ≤ 3) →
      |hornerR S c cs| ≤ 4 ∧ hornerE S 0 c cs ≤ 1 ∧ hornerSafe S 0 c cs
  | c, [], hc, _ => ⟨by simp only [hornerR]; linarith only [hc], by simp [hornerE], trivial⟩
  | c, d :: ds, hc, hds => by
    obtain ⟨hR, hE, hsafe⟩ := horner_le3 hS d ds (hds d (by simp))
      (fun e he => hds e (by simp [he]))
    have hE0 := hornerE_nonneg S 0 le_rfl d ds
    have hu : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
    have hη : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
    have hSR : |S * hornerR S d ds + c| ≤ 4 := by
      calc |S * hornerR S d ds + c| ≤ |S| * |hornerR S d ds| + |c| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul]
        _ ≤ 1 / 6 * 4 + 3 := by gcongr
        _ ≤ 4 := by norm_num
    have hX : (|S| + 0) * hornerE S 0 d ds + 0 * |hornerR S d ds| ≤ 1 / 6 := by
      rw [add_zero, zero_mul, add_zero]
      calc |S| * hornerE S 0 d ds ≤ 1 / 6 * 1 := mul_le_mul hS hE hE0 (by norm_num)
        _ = 1 / 6 := by norm_num
    have hX0 : 0 ≤ (|S| + 0) * hornerE S 0 d ds + 0 * |hornerR S d ds| := by positivity
    refine ⟨?_, ?_, hsafe, ?_⟩
    · simp only [hornerR]; exact hSR
    · simp only [hornerE]
      have : u * (|S * hornerR S d ds + c| +
          ((|S| + 0) * hornerE S 0 d ds + 0 * |hornerR S d ds|)) ≤ 1 / 1000 * 5 :=
        mul_le_mul hu (by linarith only [hSR, hX]) (by positivity) (by norm_num)
      generalize u = U at this ⊢
      generalize η = E at hη ⊢
      linarith only [this, hX, hη]
    · have : (5 : ℝ) ≤ 2 ^ (127 : ℤ) := by rw [Mathri.F32.two_127]; norm_num
      linarith only [hSR, hX, this]

/-- The distance of a kernel value `v` to `10^r`, through the exact polynomial and `e10T 10`. -/
private theorem e10p_chain {v P r : ℝ} (hr : |r| ≤ 3763 / 25000) :
    |v - (10 : ℝ) ^ r| ≤ |v - P| + (|P - e10T 10 r| + 1 / 2 ^ 36) := by
  have hT := e10T_near hr
  have := abs_sub_le v P ((10 : ℝ) ^ r)
  have h2 := abs_sub_le P (e10T 10 r) ((10 : ℝ) ^ r)
  rw [abs_sub_comm (e10T 10 r)] at h2
  linarith only [this, h2, hT]

/-- **The kernel's relative error** with FMA, coefficients up to `3`, from one inequality in `r`
that an instance checks with `interval`. -/
theorem e10pKL_rel {cs : List Binary32} (hcs : ∀ d ∈ cs, Fin32 d) (hc3 : ∀ d ∈ cs, |val d| ≤ 3)
    {ε : ℝ}
    (hnum : ∀ r ∈ Set.Icc (-3763 / 25000 : ℝ) (3763 / 25000),
      hornerE r 0 1 (cs.map val) + (|hornerR r 1 (cs.map val) - e10T 10 r| + 1 / 2 ^ 36) ≤
        ε * (10 : ℝ) ^ r)
    {r : Binary32} (hr : Fin32 r) (h : |val r| ≤ 3763 / 25000) :
    Fin32 (e2pK cs r) ∧ |val (e2pK cs r) - (10 : ℝ) ^ val r| ≤ ε * (10 : ℝ) ^ val r := by
  obtain ⟨hONE, hONEv⟩ := e2ONE_dec
  have hsafe : hornerSafe (val r) 0 (val e2ONE) (cs.map val) := by
    rw [hONEv]
    refine (horner_le3 (h.trans (by norm_num)) 1 _ (by norm_num) ?_).2.2
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact hc3 d' hd'
  obtain ⟨hfin, herr⟩ := horner_spec r (val r) 0 hr (by rw [sub_self, abs_zero]) e2ONE cs hONE
    hcs hsafe
  rw [hONEv] at herr
  refine ⟨hfin, ?_⟩
  have hn := hnum (val r) ⟨by linarith only [(abs_le.1 h).1], (abs_le.1 h).2⟩
  have hc := e10p_chain (v := val (e2pK cs r)) (P := hornerR (val r) 1 (cs.map val)) h
  unfold e2pK at hc ⊢
  linarith only [hc, herr, hn]

/-! ## Horner's rule without FMA -/

/-- **Horner's rule without FMA** on `|s| ≤ 1/6` with coefficients of magnitude at most `3`:
finite, within `hornerNE` of the exact polynomial, which stays within `4`, with an error below
`1`. -/
theorem hornerN3_spec (s : Binary32) (hs : Fin32 s) (hS : |val s| ≤ 1 / 6) :
    ∀ (c : Binary32) (cs : List Binary32), Fin32 c → |val c| ≤ 3 →
      (∀ d ∈ cs, Fin32 d ∧ |val d| ≤ 3) →
      Fin32 (hornerNF s c cs) ∧
        |val (hornerNF s c cs) - hornerR (val s) (val c) (cs.map val)| ≤
          hornerNE (val s) (val c) (cs.map val) ∧
        |hornerR (val s) (val c) (cs.map val)| ≤ 4 ∧ hornerNE (val s) (val c) (cs.map val) ≤ 1
  | c, [], hc, hc3, _ => ⟨hc, by simp [hornerNF, hornerR, hornerNE],
      by simp only [List.map_nil, hornerR]; linarith only [hc3], by simp [hornerNE]⟩
  | c, d :: ds, hc, hc3, hcs => by
    obtain ⟨hdf, hd3⟩ := hcs d (by simp)
    obtain ⟨hq, he, hQ4, hE1⟩ := hornerN3_spec s hs hS d ds hdf hd3
      (fun e he => hcs e (by simp [he]))
    simp only [List.map_cons, hornerNF, hornerR, hornerNE]
    generalize hornerNF s d ds = q at hq he
    generalize hornerR (val s) (val d) (ds.map val) = Q at he hQ4 ⊢
    generalize hornerNE (val s) (val d) (ds.map val) = E at he hE1 ⊢
    have hE0 : 0 ≤ E := (abs_nonneg _).trans he
    have hu : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
    have hu0 : 0 ≤ u := by rw [u_eq]; norm_num
    have hη : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
    set S := val s with hSd
    have hS0 := abs_nonneg S
    -- the product
    have hsq : |S * val q - S * Q| ≤ |S| * E := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left he hS0
    have hsqa : |S * val q| ≤ |S * Q| + |S| * E := by
      have := abs_sub_abs_le_abs_sub (S * val q) (S * Q); linarith only [this, hsq]
    have hSQ : |S * Q| ≤ 2 / 3 := by
      rw [abs_mul]
      calc |S| * |Q| ≤ 1 / 6 * 4 := mul_le_mul hS hQ4 (abs_nonneg _) (by norm_num)
        _ = 2 / 3 := by norm_num
    have hSE : |S| * E ≤ 1 / 6 := by
      calc |S| * E ≤ 1 / 6 * 1 := mul_le_mul hS hE1 hE0 (by norm_num)
        _ = 1 / 6 := by norm_num
    have h127 : (5 : ℝ) ≤ 2 ^ (127 : ℤ) := by rw [Mathri.F32.two_127]; norm_num
    have hpf : Fin32 (s * q) := mul_fin hs hq (by linarith only [hsqa, hSQ, hSE, h127])
    have hpe := mul_err hpf
    rw [← hSd] at hpe
    have hD : |val (s * q) - S * Q| ≤ hornerND S E Q := by
      unfold hornerND
      have h1 : u * |S * val q| ≤ u * (|S * Q| + |S| * E) := mul_le_mul_of_nonneg_left hsqa hu0
      have := abs_sub_le (val (s * q)) (S * val q) (S * Q)
      linarith only [this, hpe, hsq, h1]
    have hD1 : hornerND S E Q ≤ 1 / 6 + 3 / 1000 := by
      unfold hornerND
      have h1 : u * (|S * Q| + |S| * E) ≤ 1 / 1000 * 1 :=
        mul_le_mul hu (by linarith only [hSQ, hSE]) (by positivity) (by norm_num)
      linarith only [hSE, h1, hη]
    -- the sum
    have hSQc : |S * Q + val c| ≤ 4 := by
      have := abs_add_le (S * Q) (val c); linarith only [this, hSQ, hc3]
    have hza : |val (s * q) + val c| ≤ |S * Q + val c| + hornerND S E Q := by
      have := abs_sub_abs_le_abs_sub (val (s * q) + val c) (S * Q + val c)
      have e : val (s * q) + val c - (S * Q + val c) = val (s * q) - S * Q := by ring
      rw [e] at this; linarith only [this, hD]
    have hzf : Fin32 (s * q + c) := add_fin hpf hc (by linarith only [hza, hSQc, hD1, h127])
    have hze : |val (s * q + c) - (val (s * q) + val c)| ≤ u * |val (s * q) + val c| + η :=
      (ExecFloat.Binary.abs_toReal_add_sub_le hzf).trans (halfUlp_le _)
    refine ⟨hzf, ?_, hSQc, ?_⟩
    · have h1 : u * |val (s * q) + val c| ≤ u * (|S * Q + val c| + hornerND S E Q) :=
        mul_le_mul_of_nonneg_left hza hu0
      have := abs_sub_le (val (s * q + c)) (val (s * q) + val c) (S * Q + val c)
      have e : val (s * q) + val c - (S * Q + val c) = val (s * q) - S * Q := by ring
      rw [e] at this
      linarith only [this, hze, hD, h1]
    · have h1 : u * (|S * Q + val c| + hornerND S E Q) ≤ 1 / 1000 * 5 :=
        mul_le_mul hu (by linarith only [hSQc, hD1])
          (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans hD)) (by norm_num)
      generalize u = U at h1 ⊢
      generalize η = H at hη ⊢
      linarith only [hD1, h1, hη]

/-- **The kernel's relative error** without FMA, coefficients up to `3`, from one inequality in
`r` that an instance checks with `interval`. -/
theorem e10pKNL_rel {cs : List Binary32} (hcs : ∀ d ∈ cs, Fin32 d) (hc3 : ∀ d ∈ cs, |val d| ≤ 3)
    {ε : ℝ}
    (hnum : ∀ r ∈ Set.Icc (-3763 / 25000 : ℝ) (3763 / 25000),
      hornerNE r 1 (cs.map val) + (|hornerR r 1 (cs.map val) - e10T 10 r| + 1 / 2 ^ 36) ≤
        ε * (10 : ℝ) ^ r)
    {r : Binary32} (hr : Fin32 r) (h : |val r| ≤ 3763 / 25000) :
    Fin32 (e2pKN cs r) ∧ |val (e2pKN cs r) - (10 : ℝ) ^ val r| ≤ ε * (10 : ℝ) ^ val r := by
  obtain ⟨hONE, hONEv⟩ := e2ONE_dec
  obtain ⟨hfin, herr, -, -⟩ := hornerN3_spec r hr (h.trans (by norm_num)) e2ONE cs hONE
    (by rw [hONEv]; norm_num) (fun d hd => ⟨hcs d hd, hc3 d hd⟩)
  rw [hONEv] at herr
  refine ⟨hfin, ?_⟩
  have hn := hnum (val r) ⟨by linarith only [(abs_le.1 h).1], (abs_le.1 h).2⟩
  have hc := e10p_chain (v := val (e2pKN cs r)) (P := hornerR (val r) 1 (cs.map val)) h
  unfold e2pKN at hc ⊢
  linarith only [hc, herr, hn]

end Mathri.Exp10
