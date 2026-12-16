/-
The kernel `K(r) = r · P(r·r)` of `Mathri.Pi.F32.Mod1.Fn` without FMA (`kK true`, Horner with a
product and a sum per step, `hornerMA`) against `sin(πr)` on `|r| ≤ 1/2`:

    |K(r) - sin(πr)| ≤ ε·|sin(πr)| + η

from one inequality in `S = r² ∈ [0, 1/4]` that an instance checks with `interval`, as with FMA
(`Mathri.Pi.Mod1.kK_err`): the rounding error of Horner is `hornerME` in place of `hornerE`.
-/
module

public import Mathri.Pi.F32.Mod1.Kernel

@[expose] public section

namespace Mathri.Pi.Mod1

open Mathri.F32 Mathri.Kernel Mathri.Pi FloatLib.Floats

private theorem two_127_eq : (2 : ℝ) ^ (127 : ℤ) = 134217728 * 2 ^ (100 : ℤ) := by
  rw [show (127 : ℤ) = 27 + 100 by norm_num, zpow_add₀ (by norm_num)]; norm_num

private theorem one_le_two_100 : (1 : ℝ) ≤ 2 ^ (100 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)

/-- The rounding part of the kernel's error at `S` without FMA, relative to `|r|`. -/
noncomputable def kRndM (c : ℝ) (cs : List ℝ) (S : ℝ) : ℝ :=
  u * (|hornerR S c cs| + hornerME S (kEs S) c cs) + hornerME S (kEs S) c cs

/-- The error of `r·r` against `r²`. -/
private theorem sq_step {r : Binary32} (hr : Fin32 r) (h2 : |val r| ≤ 1 / 2) :
    Fin32 (r * r) ∧ |val (r * r) - val r ^ 2| ≤ kEs (val r ^ 2) ∧ 0 ≤ val r ^ 2 ∧
      val r ^ 2 ≤ 1 / 4 ∧ 0 ≤ kEs (val r ^ 2) ∧ kEs (val r ^ 2) ≤ 1 / 1000 := by
  have hS0 : 0 ≤ val r ^ 2 := sq_nonneg _
  have hS4 : val r ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith only [abs_nonneg (val r), h2]
  have hsf : Fin32 (r * r) := mul_fin hr hr (by
    rw [← sq, abs_of_nonneg hS0, two_127_eq]; linarith only [hS4, one_le_two_100])
  have hes : |val (r * r) - val r ^ 2| ≤ kEs (val r ^ 2) := by
    have := mul_err hsf
    rw [← sq, abs_of_nonneg hS0] at this; unfold kEs; exact this
  refine ⟨hsf, hes, hS0, hS4, kEs_nonneg' _ hS0, ?_⟩
  unfold kEs; rw [u_eq, η_eq]; nlinarith only [hS0, hS4]

/-- **The kernel's error without FMA**, from `hnum` on `S ∈ [0, 1/4]`. -/
theorem kK_err_nf {c d : Binary32} {ds : List Binary32} (hc : Fin32 c) (hd : Fin32 d)
    (hds : ∀ e ∈ ds, Fin32 e) (hc8 : |val c| ≤ 8) (hd8 : |val d| ≤ 8)
    (hds8 : ∀ e ∈ ds.map val, |e| ≤ 8) {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 4),
      kRndM (val c) (val d :: ds.map val) S + kTay (val c) (val d) (ds.map val) N S ≤
        ε * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)))
    {r : Binary32} (hr : Fin32 r) (h2 : |val r| ≤ 1 / 2) :
    Fin32 (kK true c (d :: ds) r) ∧
      |val (kK true c (d :: ds) r) - Real.sin (Real.pi * val r)| ≤
        ε * |Real.sin (Real.pi * val r)| + η := by
  obtain ⟨hsf, hes, hS0, hS4, hes0, hes1⟩ := sq_step hr h2
  have hcs : ∀ e ∈ d :: ds, Fin32 e := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hd
    · exact hds e he
  have hcs8 : ∀ e ∈ d :: ds, |val e| ≤ 8 := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hd8
    · exact hds8 _ (List.mem_map_of_mem he)
  obtain ⟨hHf, hHe, hR, hE0, hE1⟩ :=
    hornerMA_spec (r * r) hsf hes hS0 hS4 hes0 hes1 c (d :: ds) hc hcs hc8 hcs8
  set H := hornerMA (r * r) c (d :: ds) with hH
  set P := hornerR (val r ^ 2) (val c) ((d :: ds).map val) with hP
  set E := hornerME (val r ^ 2) (kEs (val r ^ 2)) (val c) ((d :: ds).map val) with hEdef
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
  have hPe : val r * P =
      val r * val c + val r ^ 2 * val r * hornerR (val r ^ 2) (val d) (ds.map val) := by
    rw [hP]; simp only [List.map_cons, hornerR]; ring
  rw [← hPe] at hap
  have hn := hnum _ ⟨hS0, hS4⟩
  unfold kRndM kTay at hn
  rw [← List.map_cons, ← hP, ← hEdef] at hn
  have hL := Mathri.Real.abs_sin_ge' (Real.pi * val r)
  rw [abs_mul, abs_of_pos Real.pi_pos, mul_pow] at hL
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
