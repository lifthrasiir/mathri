/-
The kernel of the binary32 `exp10m1f` tiers in binary32 arithmetic (`p4`, `p14`): `q ≈ 10^r - 1`
on `|r| ≤ 0.15052`, the kernel of the `exp2m1f` tiers (`Mathri.Exp2m1.e2m1K` with FMA,
`Mathri.Exp2m1.e2m1KN` without) with `C1` the binary32 `log 10`,

    q = fma(r·r, P(r), r·C1)        with FMA
    q = (r·r)·P(r) + r·C1           without

on a narrower argument (`|r| ≤ 1/6`) and with larger coefficients (up to `3`: `c0 ≈ log² 10/2 ≈
2.65`), through `Mathri.Exp10.horner_le3` and `Mathri.Exp10.hornerN3_spec`. The rounding error splits
as in `exp2m1f` (`e10m1K_spec`, `e10m1KN_spec`): `|q - (r·C1 + r²·P(r))| ≤ |r|·A(r) + 9η`, with the
same `A` (`Mathri.Exp2m1.e2m1KA`, `e2m1KNA`). `10^r - 1 = r·hT(r)` within `|r|·2^-36`,
`hT(r) = log 10·gT(r·log 10)` (`Mathri.Expm1.expm1_gT` at `r·log 10`), so one inequality in `r`
that an instance checks with `interval`,

    A(r) + |C1 + r·P(r) - hT(r)| + 2^-36 ≤ ε·(hT(r) - 2^-36),

gives `|q - (10^r - 1)| ≤ ε·|10^r - 1| + 9η` (`e10m1K_rel`, `e10m1KN_rel`).
-/
module

public import Mathri.Exp2m1.F32.PnKer
public import Mathri.Exp10.F32.PnPoly
import Mathri.Exp10m1.Real

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F32 Mathri.Kernel Mathri.Exp2 Mathri.Expm1 Mathri.Exp2m1 FloatLib.Floats

/-- `(10^x - 1)/x` to degree 9: `log 10·gT(x·log 10)`. -/
noncomputable def hT (x : ℝ) : ℝ := Real.log 10 * gT (x * Real.log 10)

/-! ## `10^x - 1` against `x·hT(x)` -/

/-- `10^x - 1` is `x·hT(x)` within `|x|·2^-36` on `|x| ≤ 0.15052`. -/
theorem exp10m1_hT {x : ℝ} (hx : |x| ≤ 3763 / 25000) :
    |(10 : ℝ) ^ x - 1 - x * hT x| ≤ |x| * (1 / 2 ^ 36) := by
  have hL0 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hL1 : Real.log 10 < 2302586 / 1000000 := ln10_lt
  have hy : |x * Real.log 10| ≤ 1733 / 5000 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |x| * Real.log 10 ≤ 3763 / 25000 * (2302586 / 1000000) :=
          mul_le_mul hx hL1.le hL0.le (by norm_num)
      _ ≤ 1733 / 5000 := by norm_num
  have h := expm1_gT hy
  have e : (10 : ℝ) ^ x - 1 - x * hT x =
      Real.exp (x * Real.log 10) - 1 - x * Real.log 10 * gT (x * Real.log 10) := by
    rw [rpow10_eq]; unfold hT; ring
  rw [e]
  refine h.trans ?_
  rw [abs_mul, abs_of_pos hL0]
  have hx0 := abs_nonneg x
  calc |x| * Real.log 10 * (1 / 2 ^ 38) ≤ |x| * 4 * (1 / 2 ^ 38) := by
        gcongr; linarith only [hL1]
    _ = |x| * (1 / 2 ^ 36) := by ring

/-- **Relative error from the split bound**: a kernel value `q` within `|x|·A + B` of
`x·C + x²·P` is within `ε·|10^x - 1| + B` of `10^x - 1` where the certificate holds at `x`. -/
theorem e10m1_rel_of_split {x Q A B C P ε : ℝ} (hx : |x| ≤ 3763 / 25000) (hε : 0 ≤ ε)
    (hq : |Q - (x * C + x ^ 2 * P)| ≤ |x| * A + B)
    (hnum : A + |C + x * P - hT x| + 1 / 2 ^ 36 ≤ ε * (hT x - 1 / 2 ^ 36)) :
    |Q - ((10 : ℝ) ^ x - 1)| ≤ ε * |(10 : ℝ) ^ x - 1| + B := by
  have hT' := exp10m1_hT hx
  have hlo : |x| * (hT x - 1 / 2 ^ 36) ≤ |(10 : ℝ) ^ x - 1| := by
    have h1 : |x * hT x| - |(10 : ℝ) ^ x - 1 - x * hT x| ≤ |(10 : ℝ) ^ x - 1| := by
      have := abs_sub_abs_le_abs_sub (x * hT x) (-((10 : ℝ) ^ x - 1 - x * hT x))
      rw [abs_neg, show x * hT x - -((10 : ℝ) ^ x - 1 - x * hT x) = (10 : ℝ) ^ x - 1 by ring]
        at this
      linarith only [this]
    have h2 : |x| * hT x ≤ |x * hT x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
    nlinarith only [h1, h2, hT']
  have happ : |x * C + x ^ 2 * P - ((10 : ℝ) ^ x - 1)| ≤
      |x| * (|C + x * P - hT x| + 1 / 2 ^ 36) := by
    have e : x * C + x ^ 2 * P - ((10 : ℝ) ^ x - 1) =
        x * (C + x * P - hT x) - ((10 : ℝ) ^ x - 1 - x * hT x) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]; linarith only [hT']
  calc |Q - ((10 : ℝ) ^ x - 1)|
      ≤ |Q - (x * C + x ^ 2 * P)| + |x * C + x ^ 2 * P - ((10 : ℝ) ^ x - 1)| := abs_sub_le _ _ _
    _ ≤ (|x| * A + B) + |x| * (|C + x * P - hT x| + 1 / 2 ^ 36) := add_le_add hq happ
    _ = |x| * (A + |C + x * P - hT x| + 1 / 2 ^ 36) + B := by ring
    _ ≤ |x| * (ε * (hT x - 1 / 2 ^ 36)) + B := by gcongr
    _ = ε * (|x| * (hT x - 1 / 2 ^ 36)) + B := by ring
    _ ≤ ε * |(10 : ℝ) ^ x - 1| + B := by gcongr

/-! ## The kernel with FMA -/

private theorem sq_le {x : ℝ} (hx : |x| ≤ 1 / 6) : x ^ 2 ≤ 1 / 36 := by
  have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [this]; nlinarith [abs_nonneg x]

/-- `r·c1` with `|r| ≤ 1/6`, `|c1| ≤ 3`: finite, within `u·|r·c1| + η`. -/
private theorem rc_spec {r c1 : Binary32} (hr : Fin32 r) (hc1 : Fin32 c1) (hx : |val r| ≤ 1 / 6)
    (hC : |val c1| ≤ 3) :
    Fin32 (r * c1) ∧ |val (r * c1) - val r * val c1| ≤ u * (|val r| * |val c1|) + η := by
  have hf : Fin32 (r * c1) := mul_fin hr hc1 (by
    rw [abs_mul]
    calc |val r| * |val c1| ≤ 1 / 6 * 3 := mul_le_mul hx hC (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ (127 : ℤ) := by rw [two_127]; norm_num)
  refine ⟨hf, ?_⟩
  have := mul_err hf
  rwa [abs_mul] at this

/-- **The kernel's rounding error** with FMA, on `|r| ≤ 1/6` with `|c1| ≤ 3` and coefficients up
to `3`. -/
theorem e10m1K_spec (c1 c : Binary32) (cs : List Binary32) (hc1 : Fin32 c1) (hC : |val c1| ≤ 3)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc3 : |val c| ≤ 3) (hcs3 : ∀ d ∈ cs, |val d| ≤ 3)
    (r : Binary32) (hr : Fin32 r) (hx : |val r| ≤ 1 / 6) :
    Fin32 (e2m1K c1 c cs r) ∧
      |val (e2m1K c1 c cs r) -
          (val r * val c1 + val r ^ 2 * hornerR (val r) (val c) (cs.map val))| ≤
        |val r| * e2m1KA (val r) (val c1) (val c) (cs.map val) + 9 * η := by
  have hcs3' : ∀ d ∈ cs.map val, |d| ≤ 3 := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact hcs3 d' hd'
  obtain ⟨hR4, hE1, hsafe⟩ := Mathri.Exp10.horner_le3 hx (val c) (cs.map val) hc3 hcs3'
  obtain ⟨hpf, hpe⟩ := horner_spec r (val r) 0 hr (by simp) c cs hc hcs hsafe
  obtain ⟨hmf, hme⟩ := rc_spec hr hc1 hx hC
  unfold e2m1K e2m1KA
  generalize hornerF r c cs = p at hpf hpe
  generalize hornerR (val r) (val c) (cs.map val) = PR at hpe hR4 ⊢
  generalize hornerE (val r) 0 (val c) (cs.map val) = E at hpe hE1 ⊢
  generalize hCd : val c1 = C at hme hC ⊢
  generalize hX : val r = x at hx hpe hme ⊢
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
  set s2 := val (r * r) with hs2
  set m := val (r * c1) with hmd
  have hpa : |val p| ≤ |PR| + E := by
    have := abs_sub_abs_le_abs_sub (val p) PR; linarith only [this, hpe]
  set D := (u * x ^ 2 + η) * (|PR| + E) + x ^ 2 * E + (u * (|x| * |C|) + η) with hDd
  have hD : |s2 * val p + m - (x * C + x ^ 2 * PR)| ≤ D := by
    have e : s2 * val p + m - (x * C + x ^ 2 * PR) =
        (s2 - x ^ 2) * val p + x ^ 2 * (val p - PR) + (m - x * C) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) hme)
    rw [abs_mul, abs_mul, abs_of_nonneg hS0]
    exact add_le_add (mul_le_mul hr2 hpa (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hpe hS0)
  have hP : |x * C + x ^ 2 * PR| = |x| * |C + x * PR| := by
    rw [← abs_mul]; congr 1; ring
  have hz : |s2 * val p + m| ≤ |x| * |C + x * PR| + D := by
    have := abs_sub_abs_le_abs_sub (s2 * val p + m) (x * C + x ^ 2 * PR)
    rw [hP] at this; linarith only [this, hD]
  have hR4' : |PR| + E ≤ 5 := by linarith only [hR4, hE1]
  have hx0 := abs_nonneg x
  have hbig : |x| * |C + x * PR| + D ≤ 2 ^ (127 : ℤ) := by
    have h1 : |C + x * PR| ≤ 4 := by
      have h0 : |x * PR| ≤ 1 / 6 * 4 := by
        rw [abs_mul]; exact mul_le_mul hx hR4 (abs_nonneg _) (by norm_num)
      have := abs_add_le C (x * PR); linarith only [this, h0, hC]
    have h2 : |x| * |C + x * PR| ≤ 1 := by
      have := mul_le_mul hx h1 (abs_nonneg _) (by norm_num); linarith only [this]
    have h3 : (u * x ^ 2 + η) * (|PR| + E) ≤ 1 := by
      have : u * x ^ 2 + η ≤ 1 / 100 := by
        have := mul_le_mul hu1 hS hS0 (by norm_num); linarith only [this, hη1]
      have := mul_le_mul this hR4' (by linarith [abs_nonneg PR]) (by norm_num)
      lin
    have h4 : x ^ 2 * E ≤ 1 / 36 * 1 := mul_le_mul hS hE1 hE0 (by norm_num)
    have h5 : u * (|x| * |C|) ≤ 1 / 1000 * (1 / 6 * 3) :=
      mul_le_mul hu1 (mul_le_mul hx hC (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
    rw [hDd, two_127]; clear_value D s2 m; lin
  have hqf : Fin32 (ExecFloat.Binary.fma (r * r) p (r * c1)) := by
    refine fma_fin hr2f hpf hmf ?_
    exact hz.trans hbig
  refine ⟨hqf, ?_⟩
  have herr := fma_err hqf
  have hB : (1 + u) * (η * (|PR| + E) + η) + η ≤ 9 * η := by
    have h5 : η * (|PR| + E) ≤ η * 5 := mul_le_mul_of_nonneg_left hR4' hη
    have h6 : (1 + u) * (η * (|PR| + E) + η) ≤ (1 + 1 / 1000) * (η * 5 + η) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    lin
  calc |val (ExecFloat.Binary.fma (r * r) p (r * c1)) - (x * C + x ^ 2 * PR)|
      ≤ |val (ExecFloat.Binary.fma (r * r) p (r * c1)) - (s2 * val p + m)| +
          |s2 * val p + m - (x * C + x ^ 2 * PR)| := abs_sub_le _ _ _
    _ ≤ (u * |s2 * val p + m| + η) + D := add_le_add herr hD
    _ ≤ (u * (|x| * |C + x * PR| + D) + η) + D := by gcongr
    _ = |x| * (u * |C + x * PR| +
          (1 + u) * (|x| * (u * (|PR| + E) + E) + u * |C|)) +
          ((1 + u) * (η * (|PR| + E) + η) + η) := by
        rw [hDd, show x ^ 2 = |x| * |x| by rw [abs_mul_abs_self]; ring]; ring
    _ ≤ _ := by gcongr

/-- **The kernel's relative error** with FMA, from the certificate `hnum`. -/
theorem e10m1K_rel (c1 c : Binary32) (cs : List Binary32) (hc1 : Fin32 c1) (hC : |val c1| ≤ 3)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc3 : |val c| ≤ 3) (hcs3 : ∀ d ∈ cs, |val d| ≤ 3)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hnum : ∀ x ∈ Set.Icc (-3763 / 25000 : ℝ) (3763 / 25000),
      e2m1KA x (val c1) (val c) (cs.map val) +
        |val c1 + x * hornerR x (val c) (cs.map val) - hT x| + 1 / 2 ^ 36 ≤
          ε * (hT x - 1 / 2 ^ 36))
    (r : Binary32) (hr : Fin32 r) (hx : |val r| ≤ 3763 / 25000) :
    Fin32 (e2m1K c1 c cs r) ∧
      |val (e2m1K c1 c cs r) - ((10 : ℝ) ^ val r - 1)| ≤
        ε * |(10 : ℝ) ^ val r - 1| + 9 * η := by
  obtain ⟨hf, he⟩ := e10m1K_spec c1 c cs hc1 hC hc hcs hc3 hcs3 r hr (hx.trans (by norm_num))
  exact ⟨hf, e10m1_rel_of_split hx hε he
    (hnum _ ⟨by linarith only [(abs_le.1 hx).1], (abs_le.1 hx).2⟩)⟩

/-! ## The kernel without FMA -/

/-- **The kernel's rounding error** without FMA, on `|r| ≤ 1/6` with `|c1| ≤ 3` and coefficients
up to `3`. -/
theorem e10m1KN_spec (c1 c : Binary32) (cs : List Binary32) (hc1 : Fin32 c1) (hC : |val c1| ≤ 3)
    (hc : Fin32 c) (hc3 : |val c| ≤ 3) (hcs : ∀ d ∈ cs, Fin32 d ∧ |val d| ≤ 3)
    (r : Binary32) (hr : Fin32 r) (hx : |val r| ≤ 1 / 6) :
    Fin32 (e2m1KN c1 c cs r) ∧
      |val (e2m1KN c1 c cs r) -
          (val r * val c1 + val r ^ 2 * hornerR (val r) (val c) (cs.map val))| ≤
        |val r| * e2m1KNA (val r) (val c1) (val c) (cs.map val) + 9 * η := by
  obtain ⟨hpf, hpe, hR4, hE1⟩ := Mathri.Exp10.hornerN3_spec r hr hx c cs hc hc3 hcs
  obtain ⟨hmf, hme⟩ := rc_spec hr hc1 hx hC
  unfold e2m1KN e2m1KNA
  generalize hornerNF r c cs = p at hpf hpe
  generalize hornerR (val r) (val c) (cs.map val) = PR at hpe hR4 ⊢
  generalize hornerNE (val r) (val c) (cs.map val) = E at hpe hE1 ⊢
  generalize hCd : val c1 = C at hme hC ⊢
  generalize hX : val r = x at hx hpe hme ⊢
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hpe
  have hu : (0 : ℝ) ≤ u := by positivity
  have hu1 : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
  have hη : (0 : ℝ) ≤ η := by positivity
  have hη1 : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
  have hS := sq_le hx
  have hS0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx0 := abs_nonneg x
  have hxx : val r * val r = x ^ 2 := by rw [hX]; ring
  have hr2f : Fin32 (r * r) := mul_fin hr hr (by
    rw [hxx, abs_of_nonneg hS0]
    exact hS.trans (by rw [two_127]; norm_num))
  have hr2 := mul_err hr2f
  rw [hxx, abs_of_nonneg hS0] at hr2
  have hpa : |val p| ≤ |PR| + E := by
    have := abs_sub_abs_le_abs_sub (val p) PR; linarith only [this, hpe]
  set s2 := val (r * r) with hs2
  set m := val (r * c1) with hmd
  -- the product `w = s2·p`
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
    have : u * x ^ 2 + η ≤ 1 / 100 := by
      have := mul_le_mul hu1 hS hS0 (by norm_num); linarith only [this, hη1]
    have h3 : (u * x ^ 2 + η) * (|PR| + E) ≤ 1 / 100 * 5 :=
      mul_le_mul this hR4' (by linarith [abs_nonneg PR]) (by norm_num)
    have h4 : x ^ 2 * E ≤ 1 / 36 * 1 := mul_le_mul hS hE1 hE0 (by norm_num)
    rw [hDd]; linarith only [h3, h4]
  have hD0 : 0 ≤ D := by
    rw [hDd]; have := abs_nonneg PR; positivity
  have hw0 : |s2 * val p| ≤ x ^ 2 * |PR| + D := by
    have := abs_sub_abs_le_abs_sub (s2 * val p) (x ^ 2 * PR)
    rw [abs_mul (x ^ 2), abs_of_nonneg hS0] at this; linarith only [this, hD]
  have hPR1 : x ^ 2 * |PR| ≤ 1 / 36 * 4 := mul_le_mul hS hR4 (abs_nonneg _) (by norm_num)
  have hwf : Fin32 (r * r * p) := mul_fin hr2f hpf (hw0.trans (by rw [two_127]; linarith))
  have hw := mul_err hwf
  set w := val (r * r * p) with hwd
  -- `w + m` against `x·C + x²·P`
  set D' := (1 + u) * D + u * (x ^ 2 * |PR|) + u * (|x| * |C|) + 2 * η with hD'd
  have hwx : |w + m - (x * C + x ^ 2 * PR)| ≤ D' := by
    have e : w + m - (x * C + x ^ 2 * PR) =
        (w - s2 * val p) + (s2 * val p - x ^ 2 * PR) + (m - x * C) := by ring
    rw [e]
    have h1 : |w - s2 * val p| ≤ u * (x ^ 2 * |PR| + D) + η :=
      hw.trans (by gcongr)
    have h2 : u * (x ^ 2 * |PR| + D) = u * (x ^ 2 * |PR|) + u * D := by ring
    have h3 := abs_add_le (w - s2 * val p + (s2 * val p - x ^ 2 * PR)) (m - x * C)
    have h4 := abs_add_le (w - s2 * val p) (s2 * val p - x ^ 2 * PR)
    rw [hD'd]; linarith only [h1, h2, h3, h4, hD, hme]
  have hP : |x * C + x ^ 2 * PR| = |x| * |C + x * PR| := by
    rw [← abs_mul]; congr 1; ring
  have hz : |w + m| ≤ |x| * |C + x * PR| + D' := by
    have := abs_sub_abs_le_abs_sub (w + m) (x * C + x ^ 2 * PR)
    rw [hP] at this; linarith only [this, hwx]
  have hbig : |x| * |C + x * PR| + D' ≤ 2 ^ (127 : ℤ) := by
    have h1 : |C + x * PR| ≤ 4 := by
      have h0 : |x * PR| ≤ 1 / 6 * 4 := by
        rw [abs_mul]; exact mul_le_mul hx hR4 (abs_nonneg _) (by norm_num)
      have := abs_add_le C (x * PR); linarith only [this, h0, hC]
    have h2 : |x| * |C + x * PR| ≤ 1 := by
      have := mul_le_mul hx h1 (abs_nonneg _) (by norm_num); linarith only [this]
    have h3 : D' ≤ 2 := by
      have h5 : (1 + u) * D ≤ (1 + 1 / 1000) * (1 / 2) :=
        mul_le_mul (by linarith) hD1 hD0 (by norm_num)
      have h6 : u * (x ^ 2 * |PR|) ≤ 1 / 1000 * (1 / 36 * 4) :=
        mul_le_mul hu1 hPR1 (by positivity) (by norm_num)
      have h7 : u * (|x| * |C|) ≤ 1 / 1000 * (1 / 6 * 3) :=
        mul_le_mul hu1 (mul_le_mul hx hC (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
      rw [hD'd]; lin
    rw [two_127]; linarith only [h2, h3]
  have hqf : Fin32 (r * r * p + r * c1) := add_fin hwf hmf (hz.trans hbig)
  refine ⟨hqf, ?_⟩
  have herr : |val (r * r * p + r * c1) - (w + m)| ≤ u * |w + m| + η :=
    (ExecFloat.Binary.abs_toReal_add_sub_le hqf).trans (halfUlp_le _)
  have hB : (1 + u) * ((1 + u) * (η * (|PR| + E)) + 2 * η) + η ≤ 9 * η := by
    have h5 : η * (|PR| + E) ≤ η * 5 := mul_le_mul_of_nonneg_left hR4' hη
    have hPE0 : 0 ≤ η * (|PR| + E) := mul_nonneg hη (by linarith [abs_nonneg PR])
    have h6 : (1 + u) * (η * (|PR| + E)) ≤ (1 + 1 / 1000) * (η * 5) :=
      mul_le_mul (by linarith) h5 hPE0 (by norm_num)
    have h7 : (1 + u) * ((1 + u) * (η * (|PR| + E)) + 2 * η) ≤
        (1 + 1 / 1000) * ((1 + 1 / 1000) * (η * 5) + 2 * η) :=
      mul_le_mul (by linarith) (by linarith) (add_nonneg (mul_nonneg (by linarith) hPE0)
        (by positivity)) (by norm_num)
    lin
  calc |val (r * r * p + r * c1) - (x * C + x ^ 2 * PR)|
      ≤ |val (r * r * p + r * c1) - (w + m)| + |w + m - (x * C + x ^ 2 * PR)| := abs_sub_le _ _ _
    _ ≤ (u * |w + m| + η) + D' := add_le_add herr hwx
    _ ≤ (u * (|x| * |C + x * PR| + D') + η) + D' := by gcongr
    _ = |x| * (u * |C + x * PR| +
          (1 + u) * ((1 + u) * (|x| * (u * (|PR| + E) + E)) + u * (|x| * |PR|) + u * |C|)) +
          ((1 + u) * ((1 + u) * (η * (|PR| + E)) + 2 * η) + η) := by
        rw [hD'd, hDd, show x ^ 2 = |x| * |x| by rw [abs_mul_abs_self]; ring]; ring
    _ ≤ _ := by gcongr

/-- **The kernel's relative error** without FMA, from the certificate `hnum`. -/
theorem e10m1KN_rel (c1 c : Binary32) (cs : List Binary32) (hc1 : Fin32 c1) (hC : |val c1| ≤ 3)
    (hc : Fin32 c) (hc3 : |val c| ≤ 3) (hcs : ∀ d ∈ cs, Fin32 d ∧ |val d| ≤ 3) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hnum : ∀ x ∈ Set.Icc (-3763 / 25000 : ℝ) (3763 / 25000),
      e2m1KNA x (val c1) (val c) (cs.map val) +
        |val c1 + x * hornerR x (val c) (cs.map val) - hT x| + 1 / 2 ^ 36 ≤
          ε * (hT x - 1 / 2 ^ 36))
    (r : Binary32) (hr : Fin32 r) (hx : |val r| ≤ 3763 / 25000) :
    Fin32 (e2m1KN c1 c cs r) ∧
      |val (e2m1KN c1 c cs r) - ((10 : ℝ) ^ val r - 1)| ≤
        ε * |(10 : ℝ) ^ val r - 1| + 9 * η := by
  obtain ⟨hf, he⟩ := e10m1KN_spec c1 c cs hc1 hC hc hc3 hcs r hr (hx.trans (by norm_num))
  exact ⟨hf, e10m1_rel_of_split hx hε he
    (hnum _ ⟨by linarith only [(abs_le.1 hx).1], (abs_le.1 hx).2⟩)⟩

end Mathri.Exp10m1
