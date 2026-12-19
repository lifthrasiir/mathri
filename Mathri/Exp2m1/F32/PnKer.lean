/-
The kernel of the binary32 `exp2m1f` tiers in binary32 arithmetic (`p3`, `p14`): `q ≈ 2^r - 1` on
`|r| ≤ 1/2`, with FMA

    q = fma(r·r, P(r), r·C1),    P(r) = c0 + r·(c1 + r·(…))     (Horner's scheme with FMA)

and without FMA (`e2m1KN`) `q = (r·r)·P(r) + r·C1`, `P` with a rounded product and a rounded sum
per step (`Mathri.Exp2.hornerNF`). `C1` is the binary32 `log 2`. The rounding error splits into a
part proportional to `|r|` and an absolute part below the underflow unit (`e2m1K_spec`,
`e2m1KN_spec`): `|q - (r·C1 + r²·P(r))| ≤ |r|·A(r) + 9η`. `2^r - 1 = r·hT(r)` within `|r|·2^-38`,
`hT(r) = log 2·gT(r·log 2)` (`Mathri.Expm1.expm1_gT` at `r·log 2`), so one inequality in `r` that an
instance checks with `interval`,

    A(r) + |C1 + r·P(r) - hT(r)| + 2^-38 ≤ ε·(hT(r) - 2^-38),

gives `|q - (2^r - 1)| ≤ ε·|2^r - 1| + 9η` (`e2m1K_rel`, `e2m1KN_rel`).
-/
module

public import Mathri.Exp2.F32.NoFma.PnPoly
public import Mathri.Expm1.F32.PnKer
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F32 Mathri.Kernel Mathri.Exp2 Mathri.Expm1 FloatLib.Floats

/-! ## The kernels -/

/-- With FMA: `fma(r·r, P(r), r·c1)`, `P = c + r·(cs…)` by Horner's scheme with FMA. -/
noncomputable def e2m1K (c1 c : Binary32) (cs : List Binary32) (r : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (r * r) (hornerF r c cs) (r * c1)

/-- Without FMA: `(r·r)·P(r) + r·c1`, `P` by `Mathri.Exp2.hornerNF`. -/
noncomputable def e2m1KN (c1 c : Binary32) (cs : List Binary32) (r : Binary32) : Binary32 :=
  r * r * hornerNF r c cs + r * c1

/-- `(2^x - 1)/x` to degree 9: `log 2·gT(x·log 2)`. -/
noncomputable def hT (x : ℝ) : ℝ := Real.log 2 * gT (x * Real.log 2)

/-- The rounding error of `e2m1K` proportional to `|r|`, for `P = hornerR x c cs` within
`hornerE x 0 c cs` and `C = C1`. -/
noncomputable def e2m1KA (x C c : ℝ) (cs : List ℝ) : ℝ :=
  u * |C + x * hornerR x c cs| +
    (1 + u) * (|x| * (u * (|hornerR x c cs| + hornerE x 0 c cs) + hornerE x 0 c cs) + u * |C|)

/-- The same for `e2m1KN`, `P` within `hornerNE x c cs`. -/
noncomputable def e2m1KNA (x C c : ℝ) (cs : List ℝ) : ℝ :=
  u * |C + x * hornerR x c cs| +
    (1 + u) * ((1 + u) * (|x| * (u * (|hornerR x c cs| + hornerNE x c cs) + hornerNE x c cs)) +
      u * (|x| * |hornerR x c cs|) + u * |C|)

/-! ## `2^x - 1` against `x·hT(x)` -/

/-- `2^x - 1` is `x·hT(x)` within `|x|·2^-38` on `|x| ≤ 1/2`. -/
theorem exp2m1_hT {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(2 : ℝ) ^ x - 1 - x * hT x| ≤ |x| * (1 / 2 ^ 38) := by
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : Real.log 2 ≤ 6932 / 10000 := by
    have h := Mathri.Real.ln2_mem.2
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 6932 / 10000 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith only [h, this]
  have hy : |x * Real.log 2| ≤ 1733 / 5000 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |x| * Real.log 2 ≤ 1 / 2 * (6932 / 10000) := mul_le_mul hx hL1 hL0.le (by norm_num)
      _ = 1733 / 5000 := by norm_num
  have h := expm1_gT hy
  have e : (2 : ℝ) ^ x - 1 - x * hT x =
      Real.exp (x * Real.log 2) - 1 - x * Real.log 2 * gT (x * Real.log 2) := by
    rw [Mathri.Real.two_rpow_eq]; unfold hT; ring
  rw [e]
  refine h.trans ?_
  rw [abs_mul, abs_of_pos hL0]
  have hx0 := abs_nonneg x
  calc |x| * Real.log 2 * (1 / 2 ^ 38) ≤ |x| * 1 * (1 / 2 ^ 38) := by
        gcongr; linarith only [hL1]
    _ = |x| * (1 / 2 ^ 38) := by ring

/-- **Relative error from the split bound**: a kernel value `q` within `|x|·A + B` of
`x·C + x²·P` is within `ε·|2^x - 1| + B` of `2^x - 1` where the certificate holds at `x`. -/
theorem e2m1_rel_of_split {x Q A B C P ε : ℝ} (hx : |x| ≤ 1 / 2) (hε : 0 ≤ ε)
    (hq : |Q - (x * C + x ^ 2 * P)| ≤ |x| * A + B)
    (hnum : A + |C + x * P - hT x| + 1 / 2 ^ 38 ≤ ε * (hT x - 1 / 2 ^ 38)) :
    |Q - ((2 : ℝ) ^ x - 1)| ≤ ε * |(2 : ℝ) ^ x - 1| + B := by
  have hT' := exp2m1_hT hx
  have hlo : |x| * (hT x - 1 / 2 ^ 38) ≤ |(2 : ℝ) ^ x - 1| := by
    have h1 : |x * hT x| - |(2 : ℝ) ^ x - 1 - x * hT x| ≤ |(2 : ℝ) ^ x - 1| := by
      have := abs_sub_abs_le_abs_sub (x * hT x) (-((2 : ℝ) ^ x - 1 - x * hT x))
      rw [abs_neg, show x * hT x - -((2 : ℝ) ^ x - 1 - x * hT x) = (2 : ℝ) ^ x - 1 by ring] at this
      linarith only [this]
    have h2 : |x| * hT x ≤ |x * hT x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
    nlinarith only [h1, h2, hT']
  have happ : |x * C + x ^ 2 * P - ((2 : ℝ) ^ x - 1)| ≤ |x| * (|C + x * P - hT x| + 1 / 2 ^ 38) := by
    have e : x * C + x ^ 2 * P - ((2 : ℝ) ^ x - 1) =
        x * (C + x * P - hT x) - ((2 : ℝ) ^ x - 1 - x * hT x) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]; linarith only [hT']
  calc |Q - ((2 : ℝ) ^ x - 1)| ≤ |Q - (x * C + x ^ 2 * P)| + |x * C + x ^ 2 * P - ((2 : ℝ) ^ x - 1)| :=
        abs_sub_le _ _ _
    _ ≤ (|x| * A + B) + |x| * (|C + x * P - hT x| + 1 / 2 ^ 38) := add_le_add hq happ
    _ = |x| * (A + |C + x * P - hT x| + 1 / 2 ^ 38) + B := by ring
    _ ≤ |x| * (ε * (hT x - 1 / 2 ^ 38)) + B := by gcongr
    _ = ε * (|x| * (hT x - 1 / 2 ^ 38)) + B := by ring
    _ ≤ ε * |(2 : ℝ) ^ x - 1| + B := by gcongr

/-! ## The kernel with FMA -/

private theorem sq_le {x : ℝ} (hx : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
  have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [this]; nlinarith [abs_nonneg x]

/-- `r·c1` with `|r| ≤ 1/2`, `|c1| ≤ 1`: finite, within `u·|r·c1| + η`. -/
private theorem rc_spec {r c1 : Binary32} (hr : Fin32 r) (hc1 : Fin32 c1) (hx : |val r| ≤ 1 / 2)
    (hC : |val c1| ≤ 1) :
    Fin32 (r * c1) ∧ |val (r * c1) - val r * val c1| ≤ u * (|val r| * |val c1|) + η := by
  have hf : Fin32 (r * c1) := mul_fin hr hc1 (by
    rw [abs_mul]
    calc |val r| * |val c1| ≤ 1 / 2 * 1 := mul_le_mul hx hC (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ (127 : ℤ) := by rw [two_127]; norm_num)
  refine ⟨hf, ?_⟩
  have := mul_err hf
  rwa [abs_mul] at this

/-- **The kernel's rounding error** with FMA, on `|r| ≤ 1/2` with `|c1| ≤ 1` and coefficients up
to `2`. -/
theorem e2m1K_spec (c1 c : Binary32) (cs : List Binary32) (hc1 : Fin32 c1) (hC : |val c1| ≤ 1)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc2 : |val c| ≤ 2) (hcs2 : ∀ d ∈ cs, |val d| ≤ 2)
    (r : Binary32) (hr : Fin32 r) (hx : |val r| ≤ 1 / 2) :
    Fin32 (e2m1K c1 c cs r) ∧
      |val (e2m1K c1 c cs r) -
          (val r * val c1 + val r ^ 2 * hornerR (val r) (val c) (cs.map val))| ≤
        |val r| * e2m1KA (val r) (val c1) (val c) (cs.map val) + 9 * η := by
  have hcs2' : ∀ d ∈ cs.map val, |d| ≤ 2 := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact hcs2 d' hd'
  obtain ⟨hR4, hE1, hsafe⟩ := horner_le2 hx (val c) (cs.map val) hc2 hcs2'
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
    have h1 : |C + x * PR| ≤ 3 := by
      have h0 : |x * PR| ≤ 1 / 2 * 4 := by
        rw [abs_mul]; exact mul_le_mul hx hR4 (abs_nonneg _) (by norm_num)
      have := abs_add_le C (x * PR); linarith only [this, h0, hC]
    have h2 : |x| * |C + x * PR| ≤ 2 := by
      have := mul_le_mul hx h1 (abs_nonneg _) (by norm_num); linarith only [this]
    have h3 : (u * x ^ 2 + η) * (|PR| + E) ≤ 1 := by
      have : u * x ^ 2 + η ≤ 1 / 100 := by
        have := mul_le_mul hu1 hS hS0 (by norm_num); linarith only [this, hη1]
      have := mul_le_mul this hR4' (by linarith [abs_nonneg PR]) (by norm_num)
      lin
    have h4 : x ^ 2 * E ≤ 1 / 4 * 1 := mul_le_mul hS hE1 hE0 (by norm_num)
    have h5 : u * (|x| * |C|) ≤ 1 / 1000 * (1 / 2 * 1) :=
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
theorem e2m1K_rel (c1 c : Binary32) (cs : List Binary32) (hc1 : Fin32 c1) (hC : |val c1| ≤ 1)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc2 : |val c| ≤ 2) (hcs2 : ∀ d ∈ cs, |val d| ≤ 2)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hnum : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      e2m1KA x (val c1) (val c) (cs.map val) +
        |val c1 + x * hornerR x (val c) (cs.map val) - hT x| + 1 / 2 ^ 38 ≤
          ε * (hT x - 1 / 2 ^ 38))
    (r : Binary32) (hr : Fin32 r) (hx : |val r| ≤ 1 / 2) :
    Fin32 (e2m1K c1 c cs r) ∧
      |val (e2m1K c1 c cs r) - ((2 : ℝ) ^ val r - 1)| ≤
        ε * |(2 : ℝ) ^ val r - 1| + 9 * η := by
  obtain ⟨hf, he⟩ := e2m1K_spec c1 c cs hc1 hC hc hcs hc2 hcs2 r hr hx
  exact ⟨hf, e2m1_rel_of_split hx hε he
    (hnum _ ⟨by linarith only [(abs_le.1 hx).1], (abs_le.1 hx).2⟩)⟩

/-! ## The kernel without FMA -/

/-- **The kernel's rounding error** without FMA, on `|r| ≤ 1/2` with `|c1| ≤ 1` and coefficients
up to `2`. -/
theorem e2m1KN_spec (c1 c : Binary32) (cs : List Binary32) (hc1 : Fin32 c1) (hC : |val c1| ≤ 1)
    (hc : Fin32 c) (hc2 : |val c| ≤ 2) (hcs : ∀ d ∈ cs, Fin32 d ∧ |val d| ≤ 2)
    (r : Binary32) (hr : Fin32 r) (hx : |val r| ≤ 1 / 2) :
    Fin32 (e2m1KN c1 c cs r) ∧
      |val (e2m1KN c1 c cs r) -
          (val r * val c1 + val r ^ 2 * hornerR (val r) (val c) (cs.map val))| ≤
        |val r| * e2m1KNA (val r) (val c1) (val c) (cs.map val) + 9 * η := by
  obtain ⟨hpf, hpe, hR4, hE1⟩ := hornerN_spec r hr hx c cs hc hc2 hcs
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
    have h1 : |C + x * PR| ≤ 3 := by
      have h0 : |x * PR| ≤ 1 / 2 * 4 := by
        rw [abs_mul]; exact mul_le_mul hx hR4 (abs_nonneg _) (by norm_num)
      have := abs_add_le C (x * PR); linarith only [this, h0, hC]
    have h2 : |x| * |C + x * PR| ≤ 2 := by
      have := mul_le_mul hx h1 (abs_nonneg _) (by norm_num); linarith only [this]
    have h3 : D' ≤ 2 := by
      have h5 : (1 + u) * D ≤ (1 + 1 / 1000) * (1 / 2) :=
        mul_le_mul (by linarith) hD1 hD0 (by norm_num)
      have h6 : u * (x ^ 2 * |PR|) ≤ 1 / 1000 * (1 / 4 * 4) :=
        mul_le_mul hu1 hPR1 (by positivity) (by norm_num)
      have h7 : u * (|x| * |C|) ≤ 1 / 1000 * (1 / 2 * 1) :=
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
theorem e2m1KN_rel (c1 c : Binary32) (cs : List Binary32) (hc1 : Fin32 c1) (hC : |val c1| ≤ 1)
    (hc : Fin32 c) (hc2 : |val c| ≤ 2) (hcs : ∀ d ∈ cs, Fin32 d ∧ |val d| ≤ 2) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hnum : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      e2m1KNA x (val c1) (val c) (cs.map val) +
        |val c1 + x * hornerR x (val c) (cs.map val) - hT x| + 1 / 2 ^ 38 ≤
          ε * (hT x - 1 / 2 ^ 38))
    (r : Binary32) (hr : Fin32 r) (hx : |val r| ≤ 1 / 2) :
    Fin32 (e2m1KN c1 c cs r) ∧
      |val (e2m1KN c1 c cs r) - ((2 : ℝ) ^ val r - 1)| ≤
        ε * |(2 : ℝ) ^ val r - 1| + 9 * η := by
  obtain ⟨hf, he⟩ := e2m1KN_spec c1 c cs hc1 hC hc hc2 hcs r hr hx
  exact ⟨hf, e2m1_rel_of_split hx hε he
    (hnum _ ⟨by linarith only [(abs_le.1 hx).1], (abs_le.1 hx).2⟩)⟩

end Mathri.Exp2m1
