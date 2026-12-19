/-
The kernel of the binary32 `expm1f` tiers in binary32 arithmetic (`p3`, `p14`):
`q ≈ e^r - 1` on `|r| ≤ 0.3466`, with FMA

    q = fma(r·r, P(r), r),    P(r) = c0 + r·(c1 + r·(…))     (Horner's scheme with FMA)

and without FMA (`em1KN`) `q = (r·r)·P(r) + r`, `P` with a rounded product and a rounded sum per
step (`Mathri.Exp2.hornerNF`). The rounding error splits into a part proportional to `|r|` and an
absolute part below the underflow unit (`em1K_spec`, `em1KN_spec`): `|q - (r + r²·P(r))| ≤
|r|·A(r) + 8η`. `e^r - 1 = r·g(r)` with `g` within `2^-38` of its Taylor polynomial `gT` of
degree 9, so one inequality in `r` that an instance checks with `interval`,

    A(r) + |1 + r·P(r) - gT(r)| + 2^-38 ≤ ε·(gT(r) - 2^-38),

gives `|q - (e^r - 1)| ≤ ε·|e^r - 1| + 8η` (`em1K_rel`, `em1KN_rel`). The absolute part matters
only where `e^r - 1` is subnormal.
-/
module

public import Mathri.Exp2.F32.NoFma.PnPoly
public import Mathlib.Analysis.Complex.Exponential
import Mathri.Expm1.Real

@[expose] public section

namespace Mathri.Expm1

open Mathri.F32 Mathri.Kernel Mathri.Exp2 FloatLib.Floats

/-! ## The kernels -/

/-- With FMA: `fma(r·r, P(r), r)`, `P = c + r·(cs…)` by Horner's scheme with FMA. -/
def em1K (c : Binary32) (cs : List Binary32) (r : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (r * r) (hornerF r c cs) r

/-- Without FMA: `(r·r)·P(r) + r`, `P` by `Mathri.Exp2.hornerNF`. -/
def em1KN (c : Binary32) (cs : List Binary32) (r : Binary32) : Binary32 :=
  r * r * hornerNF r c cs + r

/-- The Taylor polynomial of degree 9 of `(e^x - 1)/x`. -/
noncomputable def gT (x : ℝ) : ℝ :=
  1 + x / 2 + x ^ 2 / 6 + x ^ 3 / 24 + x ^ 4 / 120 + x ^ 5 / 720 + x ^ 6 / 5040 +
    x ^ 7 / 40320 + x ^ 8 / 362880 + x ^ 9 / 3628800

/-- The rounding error of `em1K` proportional to `|r|`, for `P = hornerR x c cs` within
`hornerE x 0 c cs`. -/
noncomputable def em1KA (x c : ℝ) (cs : List ℝ) : ℝ :=
  u * |1 + x * hornerR x c cs| +
    (1 + u) * (|x| * (u * (|hornerR x c cs| + hornerE x 0 c cs) + hornerE x 0 c cs))

/-- The same for `em1KN`, `P` within `hornerNE x c cs`. -/
noncomputable def em1KNA (x c : ℝ) (cs : List ℝ) : ℝ :=
  u * |1 + x * hornerR x c cs| +
    (1 + u) ^ 2 * (|x| * (u * (|hornerR x c cs| + hornerNE x c cs) + hornerNE x c cs)) +
    (1 + u) * u * (|x| * |hornerR x c cs|)

/-! ## `e^x - 1` against `x·gT(x)` -/

/-- `e^x - 1` is `x·gT(x)` within `|x|·2^-38` on `|x| ≤ 0.3466`. -/
theorem expm1_gT {x : ℝ} (hx : |x| ≤ 1733 / 5000) :
    |Real.exp x - 1 - x * gT x| ≤ |x| * (1 / 2 ^ 38) := by
  have h := Real.exp_bound (x := x) (hx.trans (by norm_num)) (n := 11) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have e : Real.exp x - 1 - x * gT x =
      Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
        x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800) := by
    unfold gT; ring
  rw [e]
  refine (le_of_eq_of_le (by congr 1) h).trans ?_
  have hp : |x| ^ 10 ≤ (1733 / 5000) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hx 10
  have e2 : |x| ^ 11 = |x| * |x| ^ 10 := by ring
  rw [e2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |x| ^ 10 * (1 / 36590400) ≤ (1733 / 5000) ^ 10 * (1 / 36590400) := by gcongr
    _ ≤ 1 / 2 ^ 38 := by norm_num

/-- **Relative error from the split bound**: a kernel value `q` within `|x|·A + B` of
`x + x²·P` is within `ε·|e^x - 1| + B` of `e^x - 1` where the certificate holds at `x`. -/
theorem em1_rel_of_split {x Q A B P ε : ℝ} (hx : |x| ≤ 1733 / 5000) (hε : 0 ≤ ε)
    (hq : |Q - (x + x ^ 2 * P)| ≤ |x| * A + B)
    (hnum : A + |1 + x * P - gT x| + 1 / 2 ^ 38 ≤ ε * (gT x - 1 / 2 ^ 38)) :
    |Q - (Real.exp x - 1)| ≤ ε * |Real.exp x - 1| + B := by
  have hT := expm1_gT hx
  -- `|e^x - 1| ≥ |x|·(gT - 2^-38)`
  have hlo : |x| * (gT x - 1 / 2 ^ 38) ≤ |Real.exp x - 1| := by
    have h1 : |x * gT x| - |Real.exp x - 1 - x * gT x| ≤ |Real.exp x - 1| := by
      have := abs_sub_abs_le_abs_sub (x * gT x) (-(Real.exp x - 1 - x * gT x))
      rw [abs_neg, show x * gT x - -(Real.exp x - 1 - x * gT x) = Real.exp x - 1 by ring] at this
      linarith only [this]
    have h2 : |x| * gT x ≤ |x * gT x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
    nlinarith only [h1, h2, hT]
  have happ : |x + x ^ 2 * P - (Real.exp x - 1)| ≤ |x| * (|1 + x * P - gT x| + 1 / 2 ^ 38) := by
    have e : x + x ^ 2 * P - (Real.exp x - 1) =
        x * (1 + x * P - gT x) - (Real.exp x - 1 - x * gT x) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]; linarith only [hT]
  calc |Q - (Real.exp x - 1)| ≤ |Q - (x + x ^ 2 * P)| + |x + x ^ 2 * P - (Real.exp x - 1)| :=
        abs_sub_le _ _ _
    _ ≤ (|x| * A + B) + |x| * (|1 + x * P - gT x| + 1 / 2 ^ 38) := add_le_add hq happ
    _ = |x| * (A + |1 + x * P - gT x| + 1 / 2 ^ 38) + B := by ring
    _ ≤ |x| * (ε * (gT x - 1 / 2 ^ 38)) + B := by
        gcongr
    _ = ε * (|x| * (gT x - 1 / 2 ^ 38)) + B := by ring
    _ ≤ ε * |Real.exp x - 1| + B := by gcongr

/-! ## The kernel with FMA -/

private theorem sq_le {x : ℝ} (hx : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
  have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [this]; nlinarith [abs_nonneg x]

/-- **The kernel's rounding error** with FMA, on `|r| ≤ 1/2` with coefficients up to `2`. -/
theorem em1K_spec (c : Binary32) (cs : List Binary32) (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d)
    (hc2 : |val c| ≤ 2) (hcs2 : ∀ d ∈ cs, |val d| ≤ 2) (r : Binary32) (hr : Fin32 r)
    (hx : |val r| ≤ 1 / 2) :
    Fin32 (em1K c cs r) ∧
      |val (em1K c cs r) - (val r + val r ^ 2 * hornerR (val r) (val c) (cs.map val))| ≤
        |val r| * em1KA (val r) (val c) (cs.map val) + 8 * η := by
  have hcs2' : ∀ d ∈ cs.map val, |d| ≤ 2 := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact hcs2 d' hd'
  obtain ⟨hR4, hE1, hsafe⟩ := horner_le2 hx (val c) (cs.map val) hc2 hcs2'
  obtain ⟨hpf, hpe⟩ := horner_spec r (val r) 0 hr (by simp) c cs hc hcs hsafe
  unfold em1K em1KA
  generalize hornerF r c cs = p at hpf hpe
  generalize hornerR (val r) (val c) (cs.map val) = PR at hpe hR4 ⊢
  generalize hornerE (val r) 0 (val c) (cs.map val) = E at hpe hE1 ⊢
  generalize hX : val r = x at hx hpe ⊢
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hpe
  have hu : (0 : ℝ) ≤ u := by positivity
  have hu1 : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
  have hη : (0 : ℝ) ≤ η := by positivity
  have hη1 : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
  have hS := sq_le hx
  have hS0 : 0 ≤ x ^ 2 := sq_nonneg x
  -- r2 = fl(r·r)
  have hxx : val r * val r = x ^ 2 := by rw [hX]; ring
  have hr2f : Fin32 (r * r) := mul_fin hr hr (by
    rw [hxx, abs_of_nonneg hS0]
    exact hS.trans (by rw [two_127]; norm_num))
  have hr2 := mul_err hr2f
  rw [hxx, abs_of_nonneg hS0] at hr2
  set s2 := val (r * r) with hs2
  have hpa : |val p| ≤ |PR| + E := by
    have := abs_sub_abs_le_abs_sub (val p) PR; linarith only [this, hpe]
  -- the exact argument of the last FMA
  have hD : |s2 * val p + x - (x + x ^ 2 * PR)| ≤
      (u * x ^ 2 + η) * (|PR| + E) + x ^ 2 * E := by
    have e : s2 * val p + x - (x + x ^ 2 * PR) = (s2 - x ^ 2) * val p + x ^ 2 * (val p - PR) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hS0]
    exact add_le_add (mul_le_mul hr2 hpa (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hpe hS0)
  have hP : |x + x ^ 2 * PR| = |x| * |1 + x * PR| := by
    rw [← abs_mul]; congr 1; ring
  have hz : |s2 * val p + x| ≤ |x| * |1 + x * PR| + ((u * x ^ 2 + η) * (|PR| + E) + x ^ 2 * E) := by
    have := abs_sub_abs_le_abs_sub (s2 * val p + x) (x + x ^ 2 * PR)
    rw [hP] at this; linarith only [this, hD]
  have hR4' : |PR| + E ≤ 5 := by linarith only [hR4, hE1]
  have hbig : |x| * |1 + x * PR| + ((u * x ^ 2 + η) * (|PR| + E) + x ^ 2 * E) ≤ 2 ^ (127 : ℤ) := by
    have h1 : |1 + x * PR| ≤ 3 := by
      have : |x * PR| ≤ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg PR]
      have := abs_add_le 1 (x * PR); rw [abs_one] at this; linarith
    have h2 : |x| * |1 + x * PR| ≤ 2 := by nlinarith [abs_nonneg x, abs_nonneg (1 + x * PR)]
    have h3 : (u * x ^ 2 + η) * (|PR| + E) ≤ 1 := by
      have : u * x ^ 2 + η ≤ 1 / 100 := by nlinarith
      have := mul_le_mul this hR4' (by linarith [abs_nonneg PR]) (by norm_num)
      lin
    have h4 : x ^ 2 * E ≤ 1 := by nlinarith
    rw [two_127]; linarith
  have hqf : Fin32 (ExecFloat.Binary.fma (r * r) p r) := by
    refine fma_fin hr2f hpf hr ?_
    rw [hX]
    exact hz.trans hbig
  refine ⟨hqf, ?_⟩
  have herr := fma_err hqf
  rw [hX] at herr
  have hB : (1 + u) * (η * (|PR| + E)) + η ≤ 8 * η := by
    have h5 : η * (|PR| + E) ≤ η * 5 := mul_le_mul_of_nonneg_left hR4' hη
    have h6 : (1 + u) * (η * (|PR| + E)) ≤ (1 + 1 / 1000) * (η * 5) :=
      mul_le_mul (by linarith) h5 (mul_nonneg hη (by linarith [abs_nonneg PR])) (by norm_num)
    lin
  calc |val (ExecFloat.Binary.fma (r * r) p r) - (x + x ^ 2 * PR)|
      ≤ |val (ExecFloat.Binary.fma (r * r) p r) - (s2 * val p + x)| +
          |s2 * val p + x - (x + x ^ 2 * PR)| := abs_sub_le _ _ _
    _ ≤ (u * |s2 * val p + x| + η) + ((u * x ^ 2 + η) * (|PR| + E) + x ^ 2 * E) :=
        add_le_add herr hD
    _ ≤ (u * (|x| * |1 + x * PR| + ((u * x ^ 2 + η) * (|PR| + E) + x ^ 2 * E)) + η) +
          ((u * x ^ 2 + η) * (|PR| + E) + x ^ 2 * E) := by gcongr
    _ = |x| * (u * |1 + x * PR| + (1 + u) * (|x| * (u * (|PR| + E) + E))) +
          ((1 + u) * (η * (|PR| + E)) + η) := by
        rw [show x ^ 2 = |x| * |x| by rw [abs_mul_abs_self]; ring]; ring
    _ ≤ _ := by gcongr

/-- **The kernel's relative error** with FMA, from the certificate `hnum`. -/
theorem em1K_rel (c : Binary32) (cs : List Binary32) (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d)
    (hc2 : |val c| ≤ 2) (hcs2 : ∀ d ∈ cs, |val d| ≤ 2) {ε : ℝ} (hε : 0 ≤ ε)
    (hnum : ∀ x ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
      em1KA x (val c) (cs.map val) + |1 + x * hornerR x (val c) (cs.map val) - gT x| +
        1 / 2 ^ 38 ≤ ε * (gT x - 1 / 2 ^ 38))
    (r : Binary32) (hr : Fin32 r) (hx : |val r| ≤ 1733 / 5000) :
    Fin32 (em1K c cs r) ∧
      |val (em1K c cs r) - (Real.exp (val r) - 1)| ≤ ε * |Real.exp (val r) - 1| + 8 * η := by
  obtain ⟨hf, he⟩ := em1K_spec c cs hc hcs hc2 hcs2 r hr (hx.trans (by norm_num))
  exact ⟨hf, em1_rel_of_split hx hε he
    (hnum _ ⟨by linarith only [(abs_le.1 hx).1], (abs_le.1 hx).2⟩)⟩

/-! ## The kernel without FMA -/

/-- **The kernel's rounding error** without FMA, on `|r| ≤ 1/2` with coefficients up to `2`. -/
theorem em1KN_spec (c : Binary32) (cs : List Binary32) (hc : Fin32 c) (hc2 : |val c| ≤ 2)
    (hcs : ∀ d ∈ cs, Fin32 d ∧ |val d| ≤ 2) (r : Binary32) (hr : Fin32 r)
    (hx : |val r| ≤ 1 / 2) :
    Fin32 (em1KN c cs r) ∧
      |val (em1KN c cs r) - (val r + val r ^ 2 * hornerR (val r) (val c) (cs.map val))| ≤
        |val r| * em1KNA (val r) (val c) (cs.map val) + 8 * η := by
  obtain ⟨hpf, hpe, hR4, hE1⟩ := hornerN_spec r hr hx c cs hc hc2 hcs
  unfold em1KN em1KNA
  generalize hornerNF r c cs = p at hpf hpe
  generalize hornerR (val r) (val c) (cs.map val) = PR at hpe hR4 ⊢
  generalize hornerNE (val r) (val c) (cs.map val) = E at hpe hE1 ⊢
  generalize hX : val r = x at hx hpe ⊢
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hpe
  have hu : (0 : ℝ) ≤ u := by positivity
  have hu1 : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
  have hη : (0 : ℝ) ≤ η := by positivity
  have hη1 : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
  have hS := sq_le hx
  have hS0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hxx : val r * val r = x ^ 2 := by rw [hX]; ring
  have hr2f : Fin32 (r * r) := mul_fin hr hr (by
    rw [hxx, abs_of_nonneg hS0]
    exact hS.trans (by rw [two_127]; norm_num))
  have hr2 := mul_err hr2f
  rw [hxx, abs_of_nonneg hS0] at hr2
  have hpa : |val p| ≤ |PR| + E := by
    have := abs_sub_abs_le_abs_sub (val p) PR; linarith only [this, hpe]
  set s2 := val (r * r) with hs2
  -- the product `w0 = s2·p`
  set D := (u * x ^ 2 + η) * (|PR| + E) + x ^ 2 * E with hDd
  have hD : |s2 * val p - x ^ 2 * PR| ≤ D := by
    have e : s2 * val p - x ^ 2 * PR = (s2 - x ^ 2) * val p + x ^ 2 * (val p - PR) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hS0]
    exact add_le_add (mul_le_mul hr2 hpa (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hpe hS0)
  have hR4' : |PR| + E ≤ 5 := by linarith only [hR4, hE1]
  have hD1 : D ≤ 1 / 2 := by
    have : u * x ^ 2 + η ≤ 1 / 100 := by nlinarith
    have h3 : (u * x ^ 2 + η) * (|PR| + E) ≤ 1 / 100 * 5 :=
      mul_le_mul this hR4' (by linarith [abs_nonneg PR]) (by norm_num)
    have h4 : x ^ 2 * E ≤ 1 / 4 * 1 := mul_le_mul hS hE1 hE0 (by norm_num)
    rw [hDd]; linarith only [h3, h4]
  have hD0 : 0 ≤ D := by
    rw [hDd]; have := abs_nonneg PR; positivity
  have hw0 : |s2 * val p| ≤ x ^ 2 * |PR| + D := by
    have := abs_sub_abs_le_abs_sub (s2 * val p) (x ^ 2 * PR)
    rw [abs_mul (x ^ 2), abs_of_nonneg hS0] at this; linarith only [this, hD]
  have hPR1 : x ^ 2 * |PR| ≤ 1 / 4 * 4 := mul_le_mul hS hR4 (abs_nonneg _) (by norm_num)
  have hwf : Fin32 (r * r * p) := mul_fin hr2f hpf (hw0.trans (by rw [two_127]; linarith))
  have hw := mul_err hwf
  set w := val (r * r * p) with hwd
  -- `w + x` against `x + x²·P`
  set D' := (1 + u) * D + u * (x ^ 2 * |PR|) + η with hD'd
  have hwx : |w + x - (x + x ^ 2 * PR)| ≤ D' := by
    have e : w + x - (x + x ^ 2 * PR) = (w - s2 * val p) + (s2 * val p - x ^ 2 * PR) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 : |w - s2 * val p| ≤ u * (x ^ 2 * |PR| + D) + η :=
      hw.trans (by gcongr)
    have h2 : u * (x ^ 2 * |PR| + D) = u * (x ^ 2 * |PR|) + u * D := by ring
    rw [hD'd]; linarith only [h1, hD, h2]
  have hP : |x + x ^ 2 * PR| = |x| * |1 + x * PR| := by
    rw [← abs_mul]; congr 1; ring
  have hz : |w + x| ≤ |x| * |1 + x * PR| + D' := by
    have := abs_sub_abs_le_abs_sub (w + x) (x + x ^ 2 * PR)
    rw [hP] at this; linarith only [this, hwx]
  have hbig : |x| * |1 + x * PR| + D' ≤ 2 ^ (127 : ℤ) := by
    have h1 : |1 + x * PR| ≤ 3 := by
      have : |x * PR| ≤ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg PR]
      have := abs_add_le 1 (x * PR); rw [abs_one] at this; linarith
    have h2 : |x| * |1 + x * PR| ≤ 2 := by nlinarith [abs_nonneg x, abs_nonneg (1 + x * PR)]
    have h3 : D' ≤ 2 := by
      have h5 : (1 + u) * D ≤ (1 + 1 / 1000) * (1 / 2) :=
        mul_le_mul (by linarith) hD1 hD0 (by norm_num)
      have h6 : u * (x ^ 2 * |PR|) ≤ 1 / 1000 * (1 / 4 * 4) :=
        mul_le_mul hu1 hPR1 (by positivity) (by norm_num)
      rw [hD'd]; lin
    rw [two_127]; linarith
  have hqf : Fin32 (r * r * p + r) := add_fin hwf hr (by rw [hX]; exact hz.trans hbig)
  refine ⟨hqf, ?_⟩
  have herr : |val (r * r * p + r) - (w + x)| ≤ u * |w + x| + η := by
    have := (ExecFloat.Binary.abs_toReal_add_sub_le hqf).trans (halfUlp_le _)
    rw [← hX]; exact this
  have hB : (1 + u) * ((1 + u) * (η * (|PR| + E)) + η) + η ≤ 8 * η := by
    have h5 : η * (|PR| + E) ≤ η * 5 := mul_le_mul_of_nonneg_left hR4' hη
    have hPE0 : 0 ≤ η * (|PR| + E) := mul_nonneg hη (by linarith [abs_nonneg PR])
    have h6 : (1 + u) * (η * (|PR| + E)) ≤ (1 + 1 / 1000) * (η * 5) :=
      mul_le_mul (by linarith) h5 hPE0 (by norm_num)
    have h7 : (1 + u) * ((1 + u) * (η * (|PR| + E)) + η) ≤
        (1 + 1 / 1000) * ((1 + 1 / 1000) * (η * 5) + η) :=
      mul_le_mul (by linarith) (by linarith) (add_nonneg (mul_nonneg (by linarith) hPE0) hη)
        (by norm_num)
    lin
  calc |val (r * r * p + r) - (x + x ^ 2 * PR)|
      ≤ |val (r * r * p + r) - (w + x)| + |w + x - (x + x ^ 2 * PR)| := abs_sub_le _ _ _
    _ ≤ (u * |w + x| + η) + D' := add_le_add herr hwx
    _ ≤ (u * (|x| * |1 + x * PR| + D') + η) + D' := by gcongr
    _ = |x| * (u * |1 + x * PR| +
          (1 + u) ^ 2 * (|x| * (u * (|PR| + E) + E)) + (1 + u) * u * (|x| * |PR|)) +
          ((1 + u) * ((1 + u) * (η * (|PR| + E)) + η) + η) := by
        rw [hD'd, hDd, show x ^ 2 = |x| * |x| by rw [abs_mul_abs_self]; ring]; ring
    _ ≤ _ := by gcongr

/-- **The kernel's relative error** without FMA, from the certificate `hnum`. -/
theorem em1KN_rel (c : Binary32) (cs : List Binary32) (hc : Fin32 c) (hc2 : |val c| ≤ 2)
    (hcs : ∀ d ∈ cs, Fin32 d ∧ |val d| ≤ 2) {ε : ℝ} (hε : 0 ≤ ε)
    (hnum : ∀ x ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
      em1KNA x (val c) (cs.map val) + |1 + x * hornerR x (val c) (cs.map val) - gT x| +
        1 / 2 ^ 38 ≤ ε * (gT x - 1 / 2 ^ 38))
    (r : Binary32) (hr : Fin32 r) (hx : |val r| ≤ 1733 / 5000) :
    Fin32 (em1KN c cs r) ∧
      |val (em1KN c cs r) - (Real.exp (val r) - 1)| ≤ ε * |Real.exp (val r) - 1| + 8 * η := by
  obtain ⟨hf, he⟩ := em1KN_spec c cs hc hc2 hcs r hr (hx.trans (by norm_num))
  exact ⟨hf, em1_rel_of_split hx hε he
    (hnum _ ⟨by linarith only [(abs_le.1 hx).1], (abs_le.1 hx).2⟩)⟩

end Mathri.Expm1
