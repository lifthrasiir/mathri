/-
The kernel `K(r) = r · P(r·r)` of `Mathri.Pi.F32.Mod1.Fn` against `sin(πr)` on `|r| ≤ 1/2`:

    |K(r) - sin(πr)| ≤ ε·|sin(πr)| + η

from one inequality in `S = r² ∈ [0, 1/4]` that an instance checks with `interval`: the rounding
of `r·r`, of Horner (`hornerE`) and of the last product, plus `|P(S) - sin(π√S)/√S|` through the
Taylor terms `piSinT N` and their remainder, below `ε·π·L(π²S) ≤ ε·|sin(πr)|/|r|`.
The absolute `η` is the last product's underflow: half an ulp of any nonzero binary32.
-/
module

public import Mathri.Pi.F32.Mod1.Fn
public import Mathri.Pi.F32.Poly
import Mathri.Sin.OddPolyApprox

@[expose] public section

namespace Mathri.Pi.Mod1

open Mathri.F32 Mathri.Kernel Mathri.Pi FloatLib.Floats
open Finset (range sum_range_succ sum_range_succ' mul_sum sum_congr)

private theorem two_127_eq : (2 : ℝ) ^ (127 : ℤ) = 134217728 * 2 ^ (100 : ℤ) := by
  rw [show (127 : ℤ) = 27 + 100 by norm_num, zpow_add₀ (by norm_num)]; norm_num

private theorem one_le_two_100 : (1 : ℝ) ≤ 2 ^ (100 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)

theorem kEs_nonneg' (S : ℝ) (hS : 0 ≤ S) : 0 ≤ kEs S := by
  unfold kEs; have : (0 : ℝ) ≤ u := by positivity
  have : (0 : ℝ) ≤ η := by positivity
  positivity

/-- On `0 ≤ S ≤ 1/4` with coefficients of magnitude at most 8, Horner stays below 16 with an error
below 1, and no step overflows. -/
theorem horner_le8q {S : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 1 / 4) :
    ∀ (c : ℝ) (cs : List ℝ), |c| ≤ 8 → (∀ d ∈ cs, |d| ≤ 8) →
      |hornerR S c cs| ≤ 16 ∧ hornerE S (kEs S) c cs ≤ 1 ∧ hornerSafe S (kEs S) c cs
  | c, [], hc, _ => ⟨by simp only [hornerR]; linarith only [hc], by simp [hornerE], trivial⟩
  | c, d :: ds, hc, hds => by
    obtain ⟨hR, hE, hsafe⟩ := horner_le8q hS0 hS d ds (hds d (by simp))
      (fun e he => hds e (by simp [he]))
    have hes0 : 0 ≤ kEs S := kEs_nonneg' S hS0
    have hes : kEs S ≤ 1 / 1000 := by unfold kEs; rw [u_eq, η_eq]; nlinarith only [hS0, hS]
    have hE0 := hornerE_nonneg S (kEs S) hes0 d ds
    have hu : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
    have hu0 : 0 ≤ u := by rw [u_eq]; norm_num
    have hη : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
    have hSR : |S * hornerR S d ds + c| ≤ 12 := by
      calc |S * hornerR S d ds + c| ≤ S * |hornerR S d ds| + |c| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg hS0]
        _ ≤ 1 / 4 * 16 + 8 := by gcongr
        _ = 12 := by norm_num
    have hX : (|S| + kEs S) * hornerE S (kEs S) d ds + kEs S * |hornerR S d ds| ≤ 3 / 10 := by
      rw [abs_of_nonneg hS0]
      have h1 : (S + kEs S) * hornerE S (kEs S) d ds ≤ (1 / 4 + 1 / 1000) * 1 :=
        mul_le_mul (by linarith only [hS, hes]) hE hE0 (by norm_num)
      have h2 : kEs S * |hornerR S d ds| ≤ 1 / 1000 * 16 :=
        mul_le_mul hes hR (abs_nonneg _) (by norm_num)
      linarith only [h1, h2]
    have hX0 : 0 ≤ (|S| + kEs S) * hornerE S (kEs S) d ds + kEs S * |hornerR S d ds| := by
      positivity
    refine ⟨?_, ?_, hsafe, ?_⟩
    · simp only [hornerR]; linarith only [hSR]
    · simp only [hornerE]
      have : u * (|S * hornerR S d ds + c| +
          ((|S| + kEs S) * hornerE S (kEs S) d ds + kEs S * |hornerR S d ds|)) ≤ 1 / 1000 * 13 :=
        mul_le_mul hu (by linarith only [hSR, hX]) (by positivity) (by norm_num)
      generalize u = U at this ⊢
      generalize η = E at hη ⊢
      linarith only [this, hX, hη]
    · have : (13 : ℝ) ≤ 2 ^ (127 : ℤ) := by
        rw [two_127_eq]; linarith only [one_le_two_100]
      linarith only [hSR, hX, this]

/-- `x·P + x³·Q(x²)` against `sin(πx)`, for `|x| ≤ 1/2`. -/
theorem sinP_approx2 (P : ℝ) (c : ℝ) (cs : List ℝ) (N : ℕ) (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |x * P + x ^ 2 * x * hornerR (x ^ 2) c cs - Real.sin (Real.pi * x)| ≤
      |x| * (|P - Real.pi + (x ^ 2 * hornerR (x ^ 2) c cs - piSinT N (x ^ 2))| +
        Real.pi ^ (2 * N + 3) * (1 / 4) ^ (N + 1) / ((2 * N + 3).factorial : ℝ)) := by
  have hT := Mathri.Real.abs_sin_sub_taylor_le (Real.pi * x) (2 * N + 2)
  rw [sum_range_succ, sin_taylor_odd] at hT
  have h0 : iteratedDeriv (2 * N + 2) Real.sin 0 = 0 := by
    rw [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    unfold FloatLib.Numerics.Enclosure.sinCoefficient; rw [ite_eq_left (by omega)]; simp
  rw [h0, zero_mul, zero_div, add_zero] at hT
  have hs : ∑ j ∈ range (N + 1),
      (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * (Real.pi * x) ^ (2 * j + 1) =
        Real.pi * x + x * piSinT N (x ^ 2) := by
    rw [sum_range_succ', add_comm]; unfold piSinT; rw [mul_sum]
    congr 1
    · simp
    · exact sum_congr rfl fun j _ => by rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring]; ring
  rw [hs, abs_sub_comm] at hT
  have hpi := Real.pi_pos
  have hrem : |Real.pi * x| ^ (2 * N + 2 + 1) / ((2 * N + 2 + 1).factorial : ℝ) ≤
      |x| * (Real.pi ^ (2 * N + 3) * (1 / 4) ^ (N + 1) / ((2 * N + 3).factorial : ℝ)) := by
    rw [show 2 * N + 2 + 1 = 2 * N + 3 by ring, abs_mul, abs_of_pos hpi,
      show (Real.pi * |x|) ^ (2 * N + 3) / ((2 * N + 3).factorial : ℝ) =
        |x| * (Real.pi ^ (2 * N + 3) * (|x| ^ 2) ^ (N + 1) / ((2 * N + 3).factorial : ℝ)) by ring,
      sq_abs]
    have : x ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    gcongr
  have key : x * P + x ^ 2 * x * hornerR (x ^ 2) c cs - Real.sin (Real.pi * x) =
      x * (P - Real.pi + (x ^ 2 * hornerR (x ^ 2) c cs - piSinT N (x ^ 2))) +
        (Real.pi * x + x * piSinT N (x ^ 2) - Real.sin (Real.pi * x)) := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (le_refl _) (hT.trans hrem)).trans (le_of_eq ?_)
  rw [abs_mul]; ring

/-- The Taylor part of the kernel's error at `S`. -/
noncomputable def kTay (c d : ℝ) (ds : List ℝ) (N : ℕ) (S : ℝ) : ℝ :=
  |c - Real.pi + (S * hornerR S d ds - piSinT N S)| +
    Real.pi ^ (2 * N + 3) * (1 / 4) ^ (N + 1) / ((2 * N + 3).factorial : ℝ)

/-- The rounding part of the kernel's error at `S`, relative to `|r|`. -/
noncomputable def kRnd (c : ℝ) (cs : List ℝ) (S : ℝ) : ℝ :=
  u * (|hornerR S c cs| + hornerE S (kEs S) c cs) + hornerE S (kEs S) c cs

/-- **The kernel's error**, from `hnum` on `S ∈ [0, 1/4]`. -/
theorem kK_err {c d : Binary32} {ds : List Binary32} (hc : Fin32 c) (hd : Fin32 d)
    (hds : ∀ e ∈ ds, Fin32 e) (hc8 : |val c| ≤ 8) (hd8 : |val d| ≤ 8)
    (hds8 : ∀ e ∈ ds.map val, |e| ≤ 8) {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 4),
      kRnd (val c) (val d :: ds.map val) S + kTay (val c) (val d) (ds.map val) N S ≤
        ε * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)))
    {r : Binary32} (hr : Fin32 r) (h2 : |val r| ≤ 1 / 2) :
    Fin32 (kK false c (d :: ds) r) ∧
      |val (kK false c (d :: ds) r) - Real.sin (Real.pi * val r)| ≤
        ε * |Real.sin (Real.pi * val r)| + η := by
  have hS0 : 0 ≤ val r ^ 2 := sq_nonneg _
  have hS4 : val r ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith only [abs_nonneg (val r), h2]
  have hcs8 : ∀ e ∈ (d :: ds).map val, |e| ≤ 8 := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hd8
    · exact hds8 e he
  obtain ⟨hR, hE1, hsafe⟩ := horner_le8q hS0 hS4 (val c) ((d :: ds).map val) hc8 hcs8
  have hcs : ∀ e ∈ d :: ds, Fin32 e := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hd
    · exact hds e he
  -- `s = r·r`
  have hsf : Fin32 (r * r) := mul_fin hr hr (by
    rw [← sq, abs_of_nonneg hS0, two_127_eq]; linarith only [hS4, one_le_two_100])
  have hes : |val (r * r) - val r ^ 2| ≤ kEs (val r ^ 2) := by
    have := mul_err hsf
    rw [← sq, abs_of_nonneg hS0] at this; unfold kEs; exact this
  obtain ⟨hHf, hHe⟩ := horner_spec (r * r) (val r ^ 2) (kEs (val r ^ 2)) hsf hes c (d :: ds) hc hcs
    hsafe
  set H := hornerF (r * r) c (d :: ds) with hH
  set P := hornerR (val r ^ 2) (val c) ((d :: ds).map val) with hP
  set E := hornerE (val r ^ 2) (kEs (val r ^ 2)) (val c) ((d :: ds).map val) with hEdef
  have hE0 : 0 ≤ E := hornerE_nonneg _ _ (kEs_nonneg' _ hS0) _ _
  have hHb : |val H| ≤ |P| + E := by
    have := abs_sub_abs_le_abs_sub (val H) P; linarith only [this, hHe]
  have hrH : |val r * val H| ≤ |val r| * (|P| + E) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hHb (abs_nonneg _)
  have hKf : Fin32 (r * H) := mul_fin hr hHf (by
    refine hrH.trans ?_
    have : |val r| * (|P| + E) ≤ 1 / 2 * (16 + 1) :=
      mul_le_mul h2 (by linarith only [hR, hE1]) (by positivity) (by norm_num)
    rw [two_127_eq]; linarith only [this, one_le_two_100])
  refine ⟨hKf, ?_⟩
  have hKe := mul_err hKf
  -- the polynomial against `sin(πr)`
  have hap := sinP_approx2 (val c) (val d) (ds.map val) N (val r) h2
  have hPe : val r * P = val r * val c + val r ^ 2 * val r * hornerR (val r ^ 2) (val d) (ds.map val) := by
    rw [hP]; simp only [List.map_cons, hornerR]; ring
  rw [← hPe] at hap
  have hn := hnum _ ⟨hS0, hS4⟩
  unfold kRnd kTay at hn
  rw [← List.map_cons, ← hP, ← hEdef] at hn
  have hL := Mathri.Real.abs_sin_ge' (Real.pi * val r)
  rw [abs_mul, abs_of_pos Real.pi_pos, mul_pow] at hL
  -- the sum
  have h1 : |val r * val H - val r * P| ≤ |val r| * E := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hHe (abs_nonneg _)
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have h3 : u * |val r * val H| ≤ |val r| * (u * (|P| + E)) := by
    have := mul_le_mul_of_nonneg_left hrH hu0; linarith only [this]
  have htot : |val (r * H) - Real.sin (Real.pi * val r)| ≤
      |val r| * (u * (|P| + E) + E + (|val c - Real.pi +
        (val r ^ 2 * hornerR (val r ^ 2) (val d) (ds.map val) - piSinT N (val r ^ 2))| +
        Real.pi ^ (2 * N + 3) * (1 / 4) ^ (N + 1) / ((2 * N + 3).factorial : ℝ))) + η := by
    have t1 := abs_sub_le (val (r * H)) (val r * val H) (Real.sin (Real.pi * val r))
    have t2 := abs_sub_le (val r * val H) (val r * P) (Real.sin (Real.pi * val r))
    generalize u = U at *; generalize η = Y at *
    nlinarith only [t1, t2, hKe, h1, h3, hap]
  refine htot.trans ?_
  have h4 := mul_le_mul_of_nonneg_left hn (abs_nonneg (val r))
  have h5 := mul_le_mul_of_nonneg_left hL hε
  have e : |val r| * (ε * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * val r ^ 2))) =
      ε * (Real.pi * |val r| * Mathri.Real.sinL (Real.pi ^ 2 * val r ^ 2)) := by ring
  linarith only [h4, h5, e]

end Mathri.Pi.Mod1
