/-
The binary64 kernel of the CellPoly `sinpif` and `cospif` (`mathri_sinpif_cr`, `mathri_cospif_cr`;
docs/pif.md, "CellPoly") in any rounding mode `m`: on a reduced `0 < r ≤ 1/2`,

    s = r·r,   q = c₀ + s·(c₁ + s·(… + s·cₙ)),   y = r·q

every operation rounded in `m` (`pcKer`). `pcHorner_spec` bounds the error of Horner's rule by an
explicit real function of `S = r²` (`pcHE`, linear in the error of the inner steps), and
`pcKer_spec` the error of `y` against `r·P(r²)` by `r·pcKE(S) + 2η`. With `pcApprox` (the Taylor
remainder of `sin(πr)` on `|r| ≤ 1/2`), an instance checks inequalities in `S` alone with
`interval`.
-/
module

public import Mathri.F64.Mode
public import Mathri.Pi.F32.Poly
import Mathri.Sin.OddPolyApprox

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.Kernel FloatLib.Floats Finset
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## Horner's rule in the mode `m` -/

/-- `c + s·(d + s·(…))` in the mode `m`: a product and a sum per step. -/
def pcHorner (m : Mode) (s : Binary64) : Binary64 → List Binary64 → Binary64
  | c, [] => c
  | c, d :: ds => add64M m c (mul64M m s (pcHorner m s d ds))

/-- A bound on the error of `pcHorner` when `|s - S| ≤ es`: each step adds `2u` of its exact
result and `2η` per operation (`Mathri.F64.roundAtM_err`). -/
noncomputable def pcHE (S es : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | c, d :: ds =>
    (1 + 2 * u) * ((1 + 2 * u) * ((|S| + es) * pcHE S es d ds + es * |hornerR S d ds|) +
      2 * u * (|S| * |hornerR S d ds|) + 2 * η) + 2 * u * |S * hornerR S d ds + c| + 2 * η

theorem pcHE_nonneg (S es : ℝ) (hes : 0 ≤ es) : ∀ (c : ℝ) (cs : List ℝ), 0 ≤ pcHE S es c cs
  | _, [] => le_refl _
  | _, d :: ds => by
    have := pcHE_nonneg S es hes d ds
    unfold pcHE
    have : (0 : ℝ) ≤ u := by positivity
    have : (0 : ℝ) ≤ η := by positivity
    positivity

/-- One step of `pcHorner` on reals. -/
private theorem pc_step {S es Q E c sv qv mv av U H : ℝ} (hU : 0 ≤ U) (hes0 : 0 ≤ es)
    (hs : |sv - S| ≤ es) (hq : |qv - Q| ≤ E)
    (hm : |mv - sv * qv| ≤ U * |sv * qv| + H) (ha : |av - (c + mv)| ≤ U * |c + mv| + H) :
    |av - (S * Q + c)| ≤
      (1 + U) * ((1 + U) * ((|S| + es) * E + es * |Q|) + U * (|S| * |Q|) + H) +
        U * |S * Q + c| + H := by
  have hsv : |sv| ≤ |S| + es := by
    have := abs_sub_abs_le_abs_sub sv S; linarith only [this, hs]
  have h1 : |sv| * |qv - Q| ≤ (|S| + es) * E :=
    mul_le_mul hsv hq (abs_nonneg _) (by positivity)
  have h2 : |sv - S| * |Q| ≤ es * |Q| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have e1 : |sv * qv - S * Q| ≤ (|S| + es) * E + es * |Q| := by
    rw [show sv * qv - S * Q = sv * (qv - Q) + (sv - S) * Q by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]; linarith only [h1, h2]
  have hSQ : |S * Q| = |S| * |Q| := abs_mul _ _
  have hp : |sv * qv| ≤ |S| * |Q| + ((|S| + es) * E + es * |Q|) := by
    have := abs_sub_abs_le_abs_sub (sv * qv) (S * Q); linarith only [this, e1, hSQ]
  have hp' := mul_le_mul_of_nonneg_left hp hU
  have e2 : |mv - S * Q| ≤ (1 + U) * ((|S| + es) * E + es * |Q|) + U * (|S| * |Q|) + H := by
    have := abs_sub_le mv (sv * qv) (S * Q); linarith only [this, hm, hp', e1]
  have hc : |c + mv| ≤ |S * Q + c| + |mv - S * Q| := by
    rw [show c + mv = (S * Q + c) + (mv - S * Q) by ring]; exact abs_add_le _ _
  have hc' := mul_le_mul_of_nonneg_left (hc.trans (add_le_add (le_refl _) e2)) hU
  have := abs_sub_le av (c + mv) (S * Q + c)
  have e3 : |c + mv - (S * Q + c)| = |mv - S * Q| := by ring_nf
  linarith only [this, ha, hc', e2, e3]

/-- **Horner's rule in the mode `m`**: for coefficients of magnitude at most 16 and `|S| ≤ 1/4`,
within `pcHE` of the exact polynomial, which stays below 22. -/
theorem pcHorner_spec (m : Mode) {s : Binary64} (hs : Fin64 s) {S es : ℝ}
    (hse : |val s - S| ≤ es) (hS : |S| ≤ 1 / 4) (hes0 : 0 ≤ es) (hes1 : es ≤ 1 / 2 ^ 50) :
    ∀ (c : Binary64) (cs : List Binary64), Fin64 c → |val c| ≤ 16 →
      (∀ d ∈ cs, Fin64 d ∧ |val d| ≤ 16) →
      Fin64 (pcHorner m s c cs) ∧
        |val (pcHorner m s c cs) - hornerR S (val c) (cs.map val)| ≤
          pcHE S es (val c) (cs.map val) ∧
        |hornerR S (val c) (cs.map val)| ≤ 22 ∧ pcHE S es (val c) (cs.map val) ≤ 1
  | c, [], hc, hc16, _ => by
    simp only [pcHorner, List.map_nil, hornerR, pcHE, sub_self, abs_zero, le_refl, true_and]
    exact ⟨hc, by linarith only [hc16], by norm_num⟩
  | c, d :: ds, hc, hc16, hcs => by
    obtain ⟨hd, hd16⟩ := hcs d (by simp)
    obtain ⟨hq, hqe, hQ, hE1⟩ :=
      pcHorner_spec m hs hse hS hes0 hes1 d ds hd hd16 (fun e he => hcs e (by simp [he]))
    simp only [pcHorner, List.map_cons, hornerR, pcHE, add64M, mul64M]
    generalize pcHorner m s d ds = q at hq hqe
    generalize hQd : hornerR S (val d) (ds.map val) = Q at hqe hQ
    generalize hEd : pcHE S es (val d) (ds.map val) = E at hqe hE1
    have hE0 : 0 ≤ E := hEd ▸ pcHE_nonneg S es hes0 _ _
    have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
    have hη : 2 * η ≤ 1 / 2 ^ 100 := by norm_num
    have hsv : |val s| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (val s) S; linarith only [this, hse, hS, hes1]
    have hqv : |val q| ≤ 23 := by
      have := abs_sub_abs_le_abs_sub (val q) Q; linarith only [this, hqe, hQ, hE1]
    have hsq : |val s * val q| ≤ 23 := by
      rw [abs_mul]; nlinarith [abs_nonneg (val s), abs_nonneg (val q)]
    have b1023 : (23 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num
    obtain ⟨hmf, hme⟩ := mulM_err m hs hq (hsq.trans b1023)
    generalize ExecFloat.Binary.mul s q m = mm at hmf hme ⊢
    have hmv : |val mm| ≤ 24 := by
      have := abs_sub_abs_le_abs_sub (val mm) (val s * val q)
      have h2 : 2 * u * |val s * val q| ≤ 1 / 2 ^ 52 * 23 := by
        rw [hu]; exact mul_le_mul_of_nonneg_left hsq (by norm_num)
      generalize 2 * u = U at hme h2
      generalize 2 * η = H at hme hη
      linarith only [this, hme, h2, hsq, hη]
    have hcm : |val c + val mm| ≤ 40 := (abs_add_le _ _).trans (by linarith only [hc16, hmv])
    obtain ⟨haf, hae⟩ := addM_err m hc hmf (hcm.trans (by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num))
    refine ⟨haf, pc_step (by positivity) hes0 hse hqe hme hae, ?_, ?_⟩
    · have h1 := abs_add_le (S * Q) (val c)
      rw [abs_mul] at h1
      have h2 := mul_le_mul hS hQ (abs_nonneg _) (by norm_num)
      linarith only [h1, h2, hc16]
    · have hQ0 := abs_nonneg Q
      have hS0 := abs_nonneg S
      have hSQ : |S * Q + val c| ≤ 22 := by
        have h1 := abs_add_le (S * Q) (val c)
        rw [abs_mul] at h1
        have h2 := mul_le_mul hS hQ hQ0 (by norm_num)
        linarith only [h1, h2, hc16]
      rw [hu]
      have k1 : (|S| + es) * E ≤ (1 / 4 + 1 / 2 ^ 50) * 1 :=
        mul_le_mul (by linarith only [hS, hes1]) hE1 hE0 (by positivity)
      have k2 : es * |Q| ≤ 1 / 2 ^ 50 * 22 := mul_le_mul hes1 hQ hQ0 (by norm_num)
      have k3 : |S| * |Q| ≤ 1 / 4 * 22 := mul_le_mul hS hQ hQ0 (by norm_num)
      generalize (|S| + es) * E = A at k1
      generalize es * |Q| = B at k2
      generalize |S| * |Q| = C at k3
      generalize |S * Q + val c| = D at hSQ
      generalize 2 * η = H at hη ⊢
      linarith only [k1, k2, k3, hSQ, hη]

/-! ## The kernel -/

/-- `y = r·q`, `q` the polynomial at `s = r·r`, all in the mode `m`. -/
def pcKer (m : Mode) (c : Binary64) (cs : List Binary64) (r : Binary64) : Binary64 :=
  mul64M m r (pcHorner m (mul64M m r r) c cs)

/-- The error of `s = r·r` against `S = r²`. -/
noncomputable def pcES (S : ℝ) : ℝ := 2 * u * S + 2 * η

/-- The error of `y` against `r·P(r²)`, per unit of `r`, without the absolute `2η` of the last
product. -/
noncomputable def pcKE (S c : ℝ) (cs : List ℝ) : ℝ :=
  pcHE S (pcES S) c cs + 2 * u * (|hornerR S c cs| + pcHE S (pcES S) c cs)

/-- Coefficients of magnitude at most 16. -/
def PCCoeffs (c : Binary64) (cs : List Binary64) : Prop :=
  Fin64 c ∧ |val c| ≤ 16 ∧ ∀ d ∈ cs, Fin64 d ∧ |val d| ≤ 16

/-- **The kernel in the mode `m`** against the real value of its polynomial. -/
theorem pcKer_spec (m : Mode) {c : Binary64} {cs : List Binary64} (hc : PCCoeffs c cs)
    {r : Binary64} (hr : Fin64 r) (h0 : 0 ≤ val r) (h1 : val r ≤ 1 / 2) :
    Fin64 (pcKer m c cs r) ∧
      |val (pcKer m c cs r) - val r * hornerR (val r ^ 2) (val c) (cs.map val)| ≤
        val r * pcKE (val r ^ 2) (val c) (cs.map val) + 2 * η := by
  obtain ⟨hcf, hc16, hcs⟩ := hc
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 100 := by norm_num
  have b1023 : (12 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num
  have hS0 : 0 ≤ val r ^ 2 := sq_nonneg _
  have hS1 : val r ^ 2 ≤ 1 / 4 := by nlinarith
  have hrr : |val r * val r| ≤ 12 := by
    rw [abs_of_nonneg (mul_nonneg h0 h0)]; nlinarith
  obtain ⟨hsf, hse⟩ := mulM_err m hr hr (hrr.trans b1023)
  rw [← sq, abs_of_nonneg hS0] at hse
  have hes1 : pcES (val r ^ 2) ≤ 1 / 2 ^ 50 := by
    unfold pcES; rw [hu]
    have := mul_le_mul_of_nonneg_left hS1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    generalize 2 * η = H at hη ⊢
    linarith only [this, hη]
  have hes0 : 0 ≤ pcES (val r ^ 2) := by unfold pcES; positivity
  obtain ⟨hqf, hqe, hP, hE1⟩ := pcHorner_spec m hsf (S := val r ^ 2) (es := pcES (val r ^ 2))
    (by unfold pcES; exact hse) (by rw [abs_of_nonneg hS0]; exact hS1) hes0 hes1 c cs hcf hc16 hcs
  unfold pcKer pcKE
  generalize pcHorner m (mul64M m r r) c cs = q at hqf hqe
  generalize hornerR (val r ^ 2) (val c) (cs.map val) = P at hqe hP
  generalize pcHE (val r ^ 2) (pcES (val r ^ 2)) (val c) (cs.map val) = E at hqe hE1
  have hq : |val q| ≤ 23 := by
    have := abs_sub_abs_le_abs_sub (val q) P; linarith only [this, hqe, hP, hE1]
  have hrq : |val r * val q| ≤ |val r| * (|P| + E) := by
    rw [abs_mul]
    have := abs_sub_abs_le_abs_sub (val q) P
    exact mul_le_mul_of_nonneg_left (by linarith only [this, hqe]) (abs_nonneg _)
  have hrq12 : |val r * val q| ≤ 12 := by
    rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg (val q)]
  obtain ⟨hyf, hye⟩ := mulM_err m hr hqf (hrq12.trans b1023)
  refine ⟨hyf, ?_⟩
  rw [abs_of_nonneg h0] at hrq
  have h2 := mul_le_mul_of_nonneg_left hrq (by positivity : (0 : ℝ) ≤ 2 * u)
  have h3 : |val r * val q - val r * P| ≤ val r * E := by
    rw [← mul_sub, abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hqe h0
  have := abs_sub_le (val (ExecFloat.Binary.mul r q m)) (val r * val q) (val r * P)
  generalize val (ExecFloat.Binary.mul r q m) = y at this hye ⊢
  generalize 2 * u = U at h2 hye ⊢
  generalize 2 * η = H at hye ⊢
  linarith only [this, hye, h2, h3]

/-! ## Against `sin(πr)` -/

/-- `r·P(r²)` against `sin(πr)`, for `|r| ≤ 1/2`: the coefficients against Taylor's through
`S^N`, and the remainder. -/
theorem pcApprox (c : ℝ) (cs : List ℝ) (N : ℕ) (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |x * hornerR (x ^ 2) c cs - Real.sin (Real.pi * x)| ≤
      |x| * (|hornerR (x ^ 2) c cs - Real.pi - piSinT N (x ^ 2)| +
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
  have key : x * hornerR (x ^ 2) c cs - Real.sin (Real.pi * x) =
      x * (hornerR (x ^ 2) c cs - Real.pi - piSinT N (x ^ 2)) +
        (Real.pi * x + x * piSinT N (x ^ 2) - Real.sin (Real.pi * x)) := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (le_refl _) (hT.trans hrem)).trans (le_of_eq ?_)
  rw [abs_mul]; ring

/-- What an instance checks with `interval`: the kernel's error relative to `r·P(r²)` (`ε`, for
the inputs near the grid), and its error with the polynomial's relative to `sin(πr)`
(`2^-49`, the axiom's margin), on `rlo ≤ r ≤ 1/2`. -/
structure PCKerOK (c : Binary64) (cs : List Binary64) (N : ℕ) (rlo ε : ℝ) : Prop where
  coeffs : PCCoeffs c cs
  rlo_pos : 0 < rlo
  rel : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 4),
    pcKE S (val c) (cs.map val) + 2 * η / rlo ≤ ε * hornerR S (val c) (cs.map val)
  abs : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 4),
    pcKE S (val c) (cs.map val) + 2 * η / rlo +
        (|hornerR S (val c) (cs.map val) - Real.pi - piSinT N S| +
          Real.pi ^ (2 * N + 3) * (1 / 4) ^ (N + 1) / ((2 * N + 3).factorial : ℝ)) ≤
      1 / 2 ^ 49 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S))

/-- **The kernel's errors**: within `ε` of `Q = r·P(r²)`, and within `2^-49` of `sin(πr)`. -/
theorem pcKer_rel (m : Mode) {c : Binary64} {cs : List Binary64} {N : ℕ} {rlo ε : ℝ}
    (hK : PCKerOK c cs N rlo ε) {r : Binary64} (hr : Fin64 r) (hlo : rlo ≤ val r)
    (h1 : val r ≤ 1 / 2) :
    Fin64 (pcKer m c cs r) ∧
      |val (pcKer m c cs r) - val r * hornerR (val r ^ 2) (val c) (cs.map val)| ≤
        ε * (val r * hornerR (val r ^ 2) (val c) (cs.map val)) ∧
      |val (pcKer m c cs r) - Real.sin (Real.pi * val r)| ≤
        1 / 2 ^ 49 * Real.sin (Real.pi * val r) := by
  have h0 : 0 < val r := lt_of_lt_of_le hK.rlo_pos hlo
  obtain ⟨hf, he⟩ := pcKer_spec m hK.coeffs hr h0.le h1
  have hS : val r ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨sq_nonneg _, by nlinarith⟩
  have hη : 2 * η ≤ val r * (2 * η / rlo) := by
    rw [mul_div_assoc', le_div_iff₀ hK.rlo_pos]
    have : (0 : ℝ) ≤ 2 * η := by positivity
    nlinarith
  have hrel := hK.rel _ hS
  have habs := hK.abs _ hS
  have ha := pcApprox (val c) (cs.map val) N (val r) (by rw [abs_of_pos h0]; exact h1)
  rw [abs_of_pos h0] at ha
  have hL := Mathri.Real.abs_sin_ge' (Real.pi * val r)
  rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos h0, mul_pow] at hL
  have hsin : 0 ≤ Real.sin (Real.pi * val r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [abs_of_nonneg hsin] at hL
  generalize 2 * η = H at he hη hrel habs
  refine ⟨hf, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hrel h0.le
    linarith only [he, hη, this]
  · have := mul_le_mul_of_nonneg_left habs h0.le
    have := abs_sub_le (val (pcKer m c cs r)) (val r * hornerR (val r ^ 2) (val c) (cs.map val))
      (Real.sin (Real.pi * val r))
    generalize val (pcKer m c cs r) = y at *
    generalize pcKE (val r ^ 2) (val c) (cs.map val) = K at *
    generalize |hornerR (val r ^ 2) (val c) (cs.map val) - Real.pi - piSinT N (val r ^ 2)| +
      Real.pi ^ (2 * N + 3) * (1 / 4) ^ (N + 1) / ((2 * N + 3).factorial : ℝ) = A at *
    linarith

end Mathri.Pi
