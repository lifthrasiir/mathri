/-
The FMA-free kernels `sinNK` and `cosNK` (`Mathri.Pi.F32.NoFma.Kernel`) against `sin(πr)` and
`cos(πr)`, exact at `r = 0`, and `PQKerOK` from three inequalities in `S = r²` that an instance
checks with `interval` (`pqKerOK_ma`).
-/
module

public import Mathri.Pi.F32.NoFma.Kernel
import Mathri.Sin.OddPolyApprox
import Mathri.Real.CosTaylor

@[expose] public section

namespace Mathri.Pi

open Mathri.F32 Mathri.Kernel FloatLib.Floats

private theorem kEs_small {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1 / 16) : 0 ≤ kEs S ∧ kEs S ≤ 1 / 1000 := by
  unfold kEs; rw [u_eq, η_eq]; constructor <;> nlinarith

private theorem sq_le {x : ℝ} (hx : |x| ≤ 1 / 4) : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 / 16 :=
  ⟨sq_nonneg _, by rw [← sq_abs]; nlinarith [abs_nonneg x]⟩

/-- **The relative error of `sinNK`**, from one inequality in `S = r²`. -/
theorem sinNK_rel {PI c : Binary32} {cs : List Binary32} (hPI : Fin32 PI) (hPI4 : |val PI| ≤ 4)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc8 : |val c| ≤ 8) (hcs8 : ∀ d ∈ cs, |val d| ≤ 8)
    {N : ℕ} {rlo εk : ℝ} (hrlo : 0 < rlo) (hεk : 0 ≤ εk)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      nA (val PI) (hornerR S (val c) (cs.map val)) (hornerME S (kEs S) (val c) (cs.map val)) S +
          nB (hornerR S (val c) (cs.map val)) (hornerME S (kEs S) (val c) (cs.map val)) / rlo +
        (|val PI - Real.pi| + |S * hornerR S (val c) (cs.map val) - piSinT N S| +
          Real.pi ^ (2 * N + 3) * (1 / 16) ^ (N + 1) / ((2 * N + 3).factorial : ℝ)) ≤
        εk * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)))
    {r : Binary32} (hr : Fin32 r) (hlo : rlo ≤ |val r|) (hhi : |val r| ≤ 1 / 4) :
    Fin32 (sinNK PI c cs r) ∧
      |val (sinNK PI c cs r) - Real.sin (Real.pi * val r)| ≤ εk * |Real.sin (Real.pi * val r)| := by
  obtain ⟨hS0, hS1⟩ := sq_le hhi
  obtain ⟨hfin, herr⟩ := sinNK_spec hPI hPI4 hc hcs hc8 hcs8 hr hhi
  refine ⟨hfin, ?_⟩
  have ha := sinP_approx (val PI) (val c) (cs.map val) N (val r) hhi
  have hn := hnum _ ⟨hS0, hS1⟩
  have hL := Mathri.Real.abs_sin_ge' (Real.pi * val r)
  rw [abs_mul, abs_of_pos Real.pi_pos, mul_pow] at hL
  have hB0 : 0 ≤ nB (hornerR (val r ^ 2) (val c) (cs.map val))
      (hornerME (val r ^ 2) (kEs (val r ^ 2)) (val c) (cs.map val)) := by
    obtain ⟨hes0, hes1⟩ := kEs_small hS0 hS1
    obtain ⟨hsfin, hes⟩ := sq_near32 hr hhi
    obtain ⟨-, -, -, hE0, -⟩ := hornerMA_spec (r * r) hsfin hes hS0 (hS1.trans (by norm_num)) hes0 hes1 c cs hc hcs hc8
      hcs8
    unfold nB sTBq
    have : (0 : ℝ) ≤ η := by positivity
    have : (0 : ℝ) ≤ u := by positivity
    positivity
  generalize nA (val PI) (hornerR (val r ^ 2) (val c) (cs.map val))
    (hornerME (val r ^ 2) (kEs (val r ^ 2)) (val c) (cs.map val)) (val r ^ 2) = A at herr hn
  generalize nB (hornerR (val r ^ 2) (val c) (cs.map val))
    (hornerME (val r ^ 2) (kEs (val r ^ 2)) (val c) (cs.map val)) = Bk at herr hn hB0
  generalize |val PI - Real.pi| +
      |val r ^ 2 * hornerR (val r ^ 2) (val c) (cs.map val) - piSinT N (val r ^ 2)| +
      Real.pi ^ (2 * N + 3) * (1 / 16) ^ (N + 1) / ((2 * N + 3).factorial : ℝ) = Ea at ha hn
  generalize val (sinNK PI c cs r) = y at herr ⊢
  generalize val r * val PI + val r ^ 2 * val r * hornerR (val r ^ 2) (val c) (cs.map val) = P
    at herr ha
  have hkb : Bk ≤ |val r| * (Bk / rlo) := by
    rw [mul_div_assoc', le_div_iff₀ hrlo]
    nlinarith [mul_le_mul_of_nonneg_left hlo hB0]
  calc |y - Real.sin (Real.pi * val r)|
      ≤ |y - P| + |P - Real.sin (Real.pi * val r)| := abs_sub_le _ _ _
    _ ≤ (|val r| * A + |val r| * (Bk / rlo)) + |val r| * Ea :=
        add_le_add (herr.trans (add_le_add (le_refl _) hkb)) ha
    _ = |val r| * (A + Bk / rlo + Ea) := by ring
    _ ≤ |val r| * (εk * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * val r ^ 2))) :=
        mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    _ = εk * (Real.pi * |val r| * Mathri.Real.sinL (Real.pi ^ 2 * val r ^ 2)) := by ring
    _ ≤ εk * |Real.sin (Real.pi * val r)| := mul_le_mul_of_nonneg_left hL hεk

/-- `cosNK` against `1 + S·Q(S)`, and that against `cos(πr)`. -/
private theorem cosNK_err {ONE c : Binary32} {cs : List Binary32} (hONE : Fin32 ONE)
    (hONEv : val ONE = 1) (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc8 : |val c| ≤ 8)
    (hcs8 : ∀ d ∈ cs, |val d| ≤ 8) (N : ℕ) {r : Binary32} (hr : Fin32 r) (hhi : |val r| ≤ 1 / 4) :
    Fin32 (cosNK ONE c cs r) ∧
      |val (cosNK ONE c cs r) - Real.cos (Real.pi * val r)| ≤
        hornerME (val r ^ 2) (kEs (val r ^ 2)) 1 (val c :: cs.map val) +
          (|val r ^ 2 * hornerR (val r ^ 2) (val c) (cs.map val) - piCosT N (val r ^ 2)| +
            Real.pi ^ (2 * N + 2) * (1 / 16) ^ (N + 1) / ((2 * N + 2).factorial : ℝ)) := by
  obtain ⟨hS0, hS1⟩ := sq_le hhi
  obtain ⟨hes0, hes1⟩ := kEs_small hS0 hS1
  obtain ⟨hsfin, hes⟩ := sq_near32 hr hhi
  have hcs' : ∀ d ∈ c :: cs, Fin32 d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hcs d hd
  have hcs8' : ∀ d ∈ c :: cs, |val d| ≤ 8 := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc8
    · exact hcs8 d hd
  obtain ⟨hfin, herr, -⟩ := hornerMA_spec (r * r) hsfin hes hS0 (hS1.trans (by norm_num)) hes0 hes1 ONE (c :: cs) hONE
    hcs' (by rw [hONEv]; norm_num) hcs8'
  refine ⟨hfin, ?_⟩
  rw [List.map_cons, hONEv] at herr
  have ha := cosP_approx (val c) (cs.map val) N (val r) hhi
  unfold cosNK
  calc |val (hornerMA (r * r) ONE (c :: cs)) - Real.cos (Real.pi * val r)|
      ≤ |val (hornerMA (r * r) ONE (c :: cs)) - hornerR (val r ^ 2) 1 (val c :: cs.map val)| +
          |hornerR (val r ^ 2) 1 (val c :: cs.map val) - Real.cos (Real.pi * val r)| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add herr ha

/-! ## At `r = 0` the kernels are exact -/

theorem sinNK_zero {PI c : Binary32} {cs : List Binary32} (hPI : Fin32 PI) (hc : Fin32 c)
    (hcs : ∀ d ∈ cs, Fin32 d) (hc8 : |val c| ≤ 8) (hcs8 : ∀ d ∈ cs, |val d| ≤ 8) {r : Binary32}
    (hr : Fin32 r) (h0 : val r = 0) : Fin32 (sinNK PI c cs r) ∧ val (sinNK PI c cs r) = 0 := by
  obtain ⟨h1, h1v⟩ := mul_zero_val32 hr hr h0
  obtain ⟨h2, h2v⟩ := mul_zero_val32 hr h1 h0
  obtain ⟨hq, -⟩ := hornerMA_zero h1 h1v c cs hc hcs hc8 hcs8
  obtain ⟨h3, h3v⟩ := mul_zero_val32 h2 hq h2v
  obtain ⟨h4, h4v⟩ := mul_zero_val32 hr hPI h0
  have hf : Fin32 (r * PI + r * (r * r) * hornerMA (r * r) c cs) :=
    add_fin h4 h3 (by rw [h4v, h3v, add_zero, abs_zero]; positivity)
  refine ⟨hf, ?_⟩
  show val (r * PI + r * (r * r) * hornerMA (r * r) c cs) = 0
  rw [add_val hf, h4v, h3v, add_zero]
  exact roundAt_of_onGrid ⟨0, 0, by simp, by norm_num, by norm_num⟩

theorem cosNK_zero {ONE c : Binary32} {cs : List Binary32} (hONE : Fin32 ONE) (hONEv : val ONE = 1)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc8 : |val c| ≤ 8) (hcs8 : ∀ d ∈ cs, |val d| ≤ 8)
    {r : Binary32} (hr : Fin32 r) (h0 : val r = 0) : val (cosNK ONE c cs r) = 1 := by
  obtain ⟨h1, h1v⟩ := mul_zero_val32 hr hr h0
  have hcs' : ∀ d ∈ c :: cs, Fin32 d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hcs d hd
  have hcs8' : ∀ d ∈ c :: cs, |val d| ≤ 8 := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc8
    · exact hcs8 d hd
  rw [← hONEv]
  exact (hornerMA_zero h1 h1v ONE (c :: cs) hONE hcs' (by rw [hONEv]; norm_num) hcs8').2

/-! ## `PQKerOK` -/

/-- `sinNK` and `cosNK` meet `PQKerOK` given the three `interval` checks (`hsin`, `hcr`, `hca`)
and coefficients of magnitude at most 8. -/
theorem pqKerOK_ma {PI c c' : Binary32} {cs cs' : List Binary32} (hPI : Fin32 PI)
    (hPI4 : |val PI| ≤ 4) (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc' : Fin32 c')
    (hcs' : ∀ d ∈ cs', Fin32 d)
    (h8 : |val c| ≤ 8 ∧ (∀ d ∈ cs, |val d| ≤ 8) ∧ |val c'| ≤ 8 ∧ ∀ d ∈ cs', |val d| ≤ 8)
    {N M : ℕ} {εs εc εa : ℝ} (hεs : 0 ≤ εs ∧ εs ≤ 2 ^ (-20 : ℤ))
    (hεc : 0 ≤ εc ∧ εc ≤ 2 ^ (-20 : ℤ)) (hεa : 0 ≤ εa)
    (hsin : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      nA (val PI) (hornerR S (val c) (cs.map val)) (hornerME S (kEs S) (val c) (cs.map val)) S +
          nB (hornerR S (val c) (cs.map val)) (hornerME S (kEs S) (val c) (cs.map val)) /
            (1 / 549755813888) +
        (|val PI - Real.pi| + |S * hornerR S (val c) (cs.map val) - piSinT N S| +
          Real.pi ^ (2 * N + 3) * (1 / 16) ^ (N + 1) / ((2 * N + 3).factorial : ℝ)) ≤
        εs * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)))
    (hcr : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      hornerME S (kEs S) 1 (val c' :: cs'.map val) +
        (|S * hornerR S (val c') (cs'.map val) - piCosT M S| +
          Real.pi ^ (2 * M + 2) * (1 / 16) ^ (M + 1) / ((2 * M + 2).factorial : ℝ)) ≤
        εc * (1 - Real.pi ^ 2 * S / 2))
    (hca : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      hornerME S (kEs S) 1 (val c' :: cs'.map val) +
        (|S * hornerR S (val c') (cs'.map val) - piCosT M S| +
          Real.pi ^ (2 * M + 2) * (1 / 16) ^ (M + 1) / ((2 * M + 2).factorial : ℝ)) ≤ εa) :
    PQKerOK (sinNK PI c cs) (cosNK (ExecFloat.Binary.ofNatBits 0x3f800000) c' cs') εs εc εa := by
  obtain ⟨hONE, hONEv⟩ := one_decodes
  push_cast at hONEv
  obtain ⟨h8c, h8cs, h8c', h8cs'⟩ := h8
  refine ⟨fun r hr h0 => sinNK_zero hPI hc hcs h8c h8cs hr h0,
    fun r hr hlo hhi => sinNK_rel hPI hPI4 hc hcs h8c h8cs (rlo := 1 / 549755813888)
      (by norm_num) hεs.1 hsin hr (by
        rw [show (2 : ℝ) ^ (-39 : ℤ) = 1 / 549755813888 by norm_num] at hlo; exact hlo) hhi,
    fun r hr hhi => ?_, fun r hr h0 => cosNK_zero hONE hONEv hc' hcs' h8c' h8cs' hr h0, hεs.1,
    hεs.2, hεc.1, hεc.2, hεa⟩
  obtain ⟨hf, he⟩ := cosNK_err hONE hONEv hc' hcs' h8c' h8cs' M hr hhi
  obtain ⟨hl0, hl⟩ := cos_lb32 hhi
  obtain ⟨hS0, hS1⟩ := sq_le hhi
  refine ⟨hf, he.trans ((hcr _ ⟨hS0, hS1⟩).trans ?_), he.trans (hca _ ⟨hS0, hS1⟩)⟩
  rw [abs_of_nonneg (hl0.trans hl)]
  exact mul_le_mul_of_nonneg_left hl hεc.1

end Mathri.Pi
