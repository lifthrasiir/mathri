/-
The binary32 kernels of `sinpi` and `cospi` on a reduced argument `|r| ≤ 1/4`, in binary32 with
FMA, π folded into the coefficients:

    s = r·r
    sinPK:  fma(r, PH, fma(r, PL, (r·s)·Q(s)))     ≈ sin(πr), PH + PL ≈ π, Q(S) ≈ (sin(π√S)/√S - π)/S
    cosPK:  fma(s, Q(s), 1)                        ≈ cos(πr), Q(S) ≈ (cos(π√S) - 1)/S

with `Q` by FMA Horner (`Mathri.Kernel.hornerF`). Each kernel's rounding error is an explicit real
function of `S = r²` (`sA`, `sB`; `hornerE`), so an instance checks one inequality in `S` with
`interval` (π is an atom it bounds) to get the relative error against `sin(πr)` or `cos(πr)`.
-/
module

public import Mathri.Sin.F32.OddPoly
import Mathri.Sin.OddPolyApprox
import Mathri.Real.CosTaylor

@[expose] public section

namespace Mathri.Pi

open Mathri.F32 Mathri.Kernel FloatLib.Floats Finset

/-! ## The programs -/

/-- `sin(πr)`: `fma(r, PH, fma(r, PL, (r·s)·Q(s)))` with `s = r·r`. -/
def sinPK (PH PL c : Binary32) (cs : List Binary32) (r : Binary32) : Binary32 :=
  ExecFloat.Binary.fma r PH (ExecFloat.Binary.fma r PL ((r * (r * r)) * hornerF (r * r) c cs))

/-- `cos(πr)`: `fma(s, Q(s), 1)` with `s = r·r`, i.e. Horner on `1, c, cs…`. -/
def cosPK (ONE c : Binary32) (cs : List Binary32) (r : Binary32) : Binary32 :=
  hornerF (r * r) ONE (c :: cs)

/-! ## The rounding error of `sinPK`

With `S = r²`, `es = kEs S`, `E = hornerE S es c cs`, `Q = hornerR S c cs` and
`γ = u·(S + es) + es` (as in `Mathri.Kernel.oddPoly_spec`):

* `|fl(r·s) - S·r| ≤ |r|·γ + η`, so `|fl(r·s)| ≤ |r|·(S + γ) + η`;
* `t = fl(fl(r·s)·q)` is within `|r|·tA + tB` of `S·r·Q`;
* the two FMAs add `u` of their exact results and `η` each. -/

/-- `γ`: the relative error allowance of `fl(r·s)` against `S·r`, per unit of `|r|`. -/
noncomputable def sG (S : ℝ) : ℝ := u * (S + kEs S) + kEs S

/-- The part of `|t - S·r·Q|` proportional to `|r|`. -/
noncomputable def sTA (c : ℝ) (cs : List ℝ) (S : ℝ) : ℝ :=
  (S + sG S) * hornerE S (kEs S) c cs + sG S * |hornerR S c cs| +
    u * ((S + sG S) * (|hornerR S c cs| + hornerE S (kEs S) c cs))

/-- The absolute part of `|t - S·r·Q|`. -/
noncomputable def sTB (c : ℝ) (cs : List ℝ) (S : ℝ) : ℝ :=
  (1 + u) * η * (hornerE S (kEs S) c cs + |hornerR S c cs|) + η

/-- The part of the kernel's rounding error proportional to `|r|`. -/
noncomputable def sA (PH PL c : ℝ) (cs : List ℝ) (S : ℝ) : ℝ :=
  u * (|PH| + (1 + u) * (|PL| + S * |hornerR S c cs| + sTA c cs S)) +
    u * (|PL| + S * |hornerR S c cs| + sTA c cs S) + sTA c cs S

/-- The absolute part of the kernel's rounding error. -/
noncomputable def sB (c : ℝ) (cs : List ℝ) (S : ℝ) : ℝ :=
  u * ((1 + u) * sTB c cs S + η) + η + (u * sTB c cs S + η) + sTB c cs S

/-- No operation of `sinPK` overflows, for `|r| ≤ 1/4`. -/
def sSafe (c : ℝ) (cs : List ℝ) (S : ℝ) : Prop :=
  hornerSafe S (kEs S) c cs ∧ |hornerR S c cs| + hornerE S (kEs S) c cs ≤ 2 ^ (100 : ℤ)

theorem two_127_eq : (2 : ℝ) ^ (127 : ℤ) = 134217728 * 2 ^ (100 : ℤ) := by
  rw [show (127 : ℤ) = 27 + 100 by norm_num, zpow_add₀ (by norm_num)]; norm_num

theorem one_le_two_100 : (1 : ℝ) ≤ 2 ^ (100 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)

private theorem u_le : u ≤ 1 / 16 := by rw [u_eq]; norm_num

private theorem η_le : η ≤ 1 := by rw [η_eq]; norm_num

/-- A rounded product whose exact value is within `e` of `Z`. -/
theorem mul_near32 {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) {Z e : ℝ}
    (he : |val a * val b - Z| ≤ e) (hbig : |Z| + e ≤ 2 ^ (127 : ℤ)) :
    Fin32 (a * b) ∧ |val (a * b) - Z| ≤ u * (|Z| + e) + η + e := by
  have hz : |val a * val b| ≤ |Z| + e := by
    have := abs_sub_abs_le_abs_sub (val a * val b) Z; linarith only [this, he]
  have hfin := mul_fin ha hb (hz.trans hbig)
  refine ⟨hfin, ?_⟩
  have herr := mul_err hfin
  have h1 := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ u)
  have h2 := abs_sub_le (val (a * b)) (val a * val b) Z
  generalize u = U at *; generalize η = H at *
  linarith only [herr, he, h1, h2]

/-- A rounded FMA whose exact value is within `e` of `Z`. -/
private theorem fma_near {a b c : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hc : Fin32 c) {Z e : ℝ}
    (he : |val a * val b + val c - Z| ≤ e) (hbig : |Z| + e ≤ 2 ^ (127 : ℤ)) :
    Fin32 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - Z| ≤ u * (|Z| + e) + η + e := by
  have hz : |val a * val b + val c| ≤ |Z| + e := by
    have := abs_sub_abs_le_abs_sub (val a * val b + val c) Z; linarith only [this, he]
  have hfin := fma_fin ha hb hc (hz.trans hbig)
  refine ⟨hfin, ?_⟩
  have herr := fma_err hfin
  have h1 := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ u)
  have h2 := abs_sub_le (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c) Z
  generalize u = U at *; generalize η = H at *
  linarith only [herr, he, h1, h2]

private theorem near_mono {d Z e B U H : ℝ} (h : d ≤ U * (|Z| + e) + H + e) (hZ : |Z| ≤ B) (hU : 0 ≤ U) :
    d ≤ U * (B + e) + H + e := by
  have := mul_le_mul_of_nonneg_left (add_le_add hZ (le_refl e)) hU
  linarith only [h, this]

/-- `fl(r·r)`, for `|r| ≤ 1/4`. -/
theorem sq_near32 {r : Binary32} (hr : Fin32 r) (hx : |val r| ≤ 1 / 4) :
    Fin32 (r * r) ∧ |val (r * r) - val r ^ 2| ≤ kEs (val r ^ 2) := by
  have hS0 : 0 ≤ val r ^ 2 := sq_nonneg _
  have hS1 : val r ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (val r)]
  obtain ⟨h1, h2⟩ := mul_near32 hr hr (Z := val r ^ 2) (e := 0) (by rw [← sq, sub_self, abs_zero])
    (by rw [abs_of_nonneg hS0, two_127_eq]; linarith only [hS1, one_le_two_100])
  refine ⟨h1, ?_⟩
  unfold kEs; rw [abs_of_nonneg hS0] at h2; linarith only [h2]

/-- Bounds on `sTA` and `sTB` from `sSafe`. -/
private theorem sT_le {c : ℝ} {cs : List ℝ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1 / 16)
    (hQE : |hornerR S c cs| + hornerE S (kEs S) c cs ≤ 2 ^ (100 : ℤ)) :
    0 ≤ sTA c cs S ∧ sTA c cs S ≤ 16 * 2 ^ (100 : ℤ) ∧ 0 ≤ sTB c cs S ∧
      sTB c cs S ≤ 4 * 2 ^ (100 : ℤ) := by
  obtain ⟨hes0, hes1⟩ := kEs_le hS0 (by linarith only [hS1])
  have hE0 := hornerE_nonneg S (kEs S) hes0 c cs
  unfold sTA sTB sG
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hu1 := u_le
  have hη1 := η_le
  have hM := one_le_two_100
  generalize hornerR S c cs = Q at *
  generalize hornerE S (kEs S) c cs = E at *
  generalize kEs S = es at *
  generalize (2 : ℝ) ^ (100 : ℤ) = M at *
  generalize u = U at *; generalize η = H at *
  have hQ0 := abs_nonneg Q
  have hγ0 : 0 ≤ U * (S + es) + es := by positivity
  have hγ : U * (S + es) + es ≤ 2 := by nlinarith
  have hSγ0 : 0 ≤ S + (U * (S + es) + es) := by positivity
  have hSγ : S + (U * (S + es) + es) ≤ 3 := by linarith
  have hK0 : 0 ≤ |Q| + E := by positivity
  have h1 := mul_le_mul hSγ (le_refl E) hE0 (by norm_num)
  have h2 := mul_le_mul hγ (le_refl |Q|) hQ0 (by norm_num)
  have h3 := mul_le_mul hSγ hQE hK0 (by norm_num)
  have h4 : U * ((S + (U * (S + es) + es)) * (|Q| + E)) ≤ 1 * (3 * M) :=
    mul_le_mul (by linarith) (h3) (by positivity) (by norm_num)
  have h5 : (1 + U) * H * (E + |Q|) ≤ 2 * 1 * M :=
    mul_le_mul (mul_le_mul (by linarith) hη1 hη0 (by norm_num)) (by linarith) (by positivity)
      (by norm_num)
  refine ⟨by positivity, by linarith, by positivity, by linarith⟩

/-- `sTA` on any `Q` within `E` of `q`. -/
noncomputable def sTAq (Q E S : ℝ) : ℝ :=
  (S + sG S) * E + sG S * |Q| + u * ((S + sG S) * (|Q| + E))

/-- `sTB` on any `Q` within `E` of `q`. -/
noncomputable def sTBq (Q E : ℝ) : ℝ := (1 + u) * η * (E + |Q|) + η

/-- `t = fl(fl(r·s)·q)` against `S·r·Q`, for any `q` within `E` of `Q`. -/
theorem sinT_near {q : Binary32} (hq : Fin32 q) {Q E : ℝ} (hqe : |val q - Q| ≤ E)
    (hQE : |Q| + E ≤ 2 ^ (100 : ℤ)) {r : Binary32} (hr : Fin32 r) (hx : |val r| ≤ 1 / 4) :
    Fin32 (r * (r * r) * q) ∧ |val (r * (r * r) * q) - val r ^ 2 * val r * Q| ≤
      |val r| * sTAq Q E (val r ^ 2) + sTBq Q E := by
  obtain ⟨hsfin, hes⟩ := sq_near32 hr hx
  have hS0 : 0 ≤ val r ^ 2 := sq_nonneg _
  have hS1 : val r ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (val r)]
  obtain ⟨hes0, hes1⟩ := kEs_le hS0 (by linarith only [hS1])
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hqe
  unfold sTAq sTBq sG
  generalize kEs (val r ^ 2) = es at hes hes0 hes1 ⊢
  generalize hS : val r ^ 2 = S at hes hS0 hS1 hQE ⊢
  have hax0 := abs_nonneg (val r)
  -- m = fl(r·s)
  have hm1 : |val r * val (r * r) - S * val r| ≤ |val r| * es := by
    rw [show val r * val (r * r) - S * val r = val r * (val (r * r) - S) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hes hax0
  have hm2 : |S * val r| + |val r| * es ≤ 2 ^ (127 : ℤ) := by
    rw [abs_mul, abs_of_nonneg hS0, two_127_eq]
    have h1 := mul_le_mul hS1 hx hax0 (by norm_num)
    have h2 := mul_le_mul hx hes1 hes0 (by norm_num)
    linarith only [h1, h2, one_le_two_100]
  obtain ⟨hmfin, hm⟩ := mul_near32 hr hsfin hm1 hm2
  rw [abs_mul, abs_of_nonneg hS0] at hm
  generalize hmv : val (r * (r * r)) = m at hm
  -- t = fl(m·q)
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hQ0 := abs_nonneg Q
  have hu1 := u_le
  have hη1 := η_le
  generalize hγ : u * (S + es) + es = γ
  have hγ0 : 0 ≤ γ := by rw [← hγ]; positivity
  have hγ2 : γ ≤ 2 := by
    rw [← hγ]
    have := mul_le_mul hu1 (show S + es ≤ 2 by linarith only [hS1, hes1]) (by positivity)
      (by norm_num)
    generalize u = U at *
    linarith only [this, hes1]
  have hme : |m - S * val r| ≤ |val r| * γ + η := by
    rw [← hγ]; exact hm.trans (le_of_eq (by ring))
  have hmabs : |m| ≤ S * |val r| + |val r| * γ + η := by
    have := abs_sub_abs_le_abs_sub m (S * val r)
    rw [abs_mul, abs_of_nonneg hS0] at this; linarith only [this, hme]
  have ht1 : |m * val q - S * val r * Q| ≤
      (S * |val r| + |val r| * γ + η) * E + (|val r| * γ + η) * |Q| := by
    rw [show m * val q - S * val r * Q = m * (val q - Q) + (m - S * val r) * Q by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hmabs hqe (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right hme hQ0)
  have hSxQ : |S * val r * Q| = S * |val r| * |Q| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hS0]
  have ht2 : |S * val r * Q| + ((S * |val r| + |val r| * γ + η) * E + (|val r| * γ + η) * |Q|)
      ≤ 2 ^ (127 : ℤ) := by
    rw [hSxQ, two_127_eq]
    have hK : 0 ≤ |Q| + E := by positivity
    have hc2 : S * |val r| + |val r| * γ + η ≤ 2 := by
      have := mul_le_mul hS1 hx hax0 (by norm_num)
      have := mul_le_mul hx hγ2 hγ0 (by norm_num)
      linarith
    have h3 := mul_le_mul hc2 hQE hK (by norm_num)
    have hM := one_le_two_100
    rw [show S * |val r| * |Q| + ((S * |val r| + |val r| * γ + η) * E + (|val r| * γ + η) * |Q|)
      = (S * |val r| + |val r| * γ + η) * (|Q| + E) by ring]
    linarith only [h3, hM]
  rw [← hmv] at ht1
  obtain ⟨htfin, ht⟩ := mul_near32 hmfin hq ht1 ht2
  refine ⟨htfin, ?_⟩
  rw [hSxQ] at ht
  exact ht.trans (le_of_eq (by ring))

/-- `t = fl(fl(r·s)·q)` against `S·r·Q`. -/
private theorem sinT_spec {c : Binary32} {cs : List Binary32} (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d)
    {r : Binary32} (hr : Fin32 r) (hx : |val r| ≤ 1 / 4)
    (hsafe : sSafe (val c) (cs.map val) (val r ^ 2)) :
    Fin32 (r * (r * r) * hornerF (r * r) c cs) ∧
      |val (r * (r * r) * hornerF (r * r) c cs) -
          val r ^ 2 * val r * hornerR (val r ^ 2) (val c) (cs.map val)| ≤
        |val r| * sTA (val c) (cs.map val) (val r ^ 2) + sTB (val c) (cs.map val) (val r ^ 2) := by
  obtain ⟨hhs, hQE⟩ := hsafe
  obtain ⟨hsfin, hes⟩ := sq_near32 hr hx
  obtain ⟨hq, hqe⟩ := horner_spec (r * r) _ _ hsfin hes c cs hc hcs hhs
  exact sinT_near hq hqe hQE hr hx

private theorem sinPK_spec {PH PL c : Binary32} {cs : List Binary32} (hPH : Fin32 PH) (hPL : Fin32 PL)
    (hPH4 : |val PH| ≤ 4) (hPL1 : |val PL| ≤ 1) (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d)
    {r : Binary32} (hr : Fin32 r) (hx : |val r| ≤ 1 / 4)
    (hsafe : sSafe (val c) (cs.map val) (val r ^ 2)) :
    Fin32 (sinPK PH PL c cs r) ∧
      |val (sinPK PH PL c cs r) - (val r * (val PH + val PL) +
          val r ^ 2 * val r * hornerR (val r ^ 2) (val c) (cs.map val))| ≤
        |val r| * sA (val PH) (val PL) (val c) (cs.map val) (val r ^ 2) +
          sB (val c) (cs.map val) (val r ^ 2) := by
  obtain ⟨ht, hte⟩ := sinT_spec hc hcs hr hx hsafe
  have hS0 : 0 ≤ val r ^ 2 := sq_nonneg _
  have hS1 : val r ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (val r)]
  obtain ⟨hA0, hA1, hB0, hB1⟩ := sT_le hS0 hS1 hsafe.2
  have hQ : |hornerR (val r ^ 2) (val c) (cs.map val)| ≤ 2 ^ (100 : ℤ) := by
    have := hornerE_nonneg (val r ^ 2) (kEs (val r ^ 2))
      (kEs_le hS0 (by linarith only [hS1])).1 (val c) (cs.map val)
    linarith only [this, hsafe.2]
  unfold sinPK sA sB
  generalize sTA (val c) (cs.map val) (val r ^ 2) = tA at hte hA0 hA1 ⊢
  generalize sTB (val c) (cs.map val) (val r ^ 2) = tB at hte hB0 hB1 ⊢
  generalize hornerR (val r ^ 2) (val c) (cs.map val) = Q at hte hQ ⊢
  generalize r * (r * r) * hornerF (r * r) c cs = t at ht hte ⊢
  generalize val r ^ 2 = S at hS0 hS1 hte ⊢
  clear hsafe
  have hax0 := abs_nonneg (val r)
  have hM := one_le_two_100
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hu1 := u_le
  have hη1 := η_le
  -- a = fma(r, PL, t)
  have hZ4 : |val r * val PL + S * val r * Q| ≤ |val r| * (|val PL| + S * |Q|) := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hS0]; ring
  have he4 : |val r * val PL + val t - (val r * val PL + S * val r * Q)| ≤ |val r| * tA + tB := by
    rw [show val r * val PL + val t - (val r * val PL + S * val r * Q) = val t - S * val r * Q by
      ring]
    exact hte
  have hSQ : S * |Q| ≤ 1 / 16 * 2 ^ (100 : ℤ) := mul_le_mul hS1 hQ (abs_nonneg _) (by norm_num)
  have hb4 : |val r| * (|val PL| + S * |Q|) + (|val r| * tA + tB) ≤ 2 ^ (127 : ℤ) := by
    rw [two_127_eq]
    generalize (2 : ℝ) ^ (100 : ℤ) = M at *
    have h2 : |val r| * (|val PL| + S * |Q| + tA) ≤ 1 / 4 * (1 + 1 / 16 * M + 16 * M) :=
      mul_le_mul hx (by linarith only [hPL1, hSQ, hA1]) (by positivity) (by norm_num)
    rw [show |val r| * (|val PL| + S * |Q|) + (|val r| * tA + tB) =
      |val r| * (|val PL| + S * |Q| + tA) + tB by ring]
    linarith only [h2, hB1, hM]
  have hb4' := (add_le_add hZ4 (le_refl (|val r| * tA + tB))).trans hb4
  obtain ⟨hafin, ha⟩ := fma_near hr hPL ht he4 hb4'
  have ha' : |val (ExecFloat.Binary.fma r PL t) - (val r * val PL + S * val r * Q)| ≤
      |val r| * (u * (|val PL| + S * |Q| + tA) + tA) + (u * tB + η + tB) := by
    refine (near_mono ha hZ4 hu0).trans (le_of_eq ?_)
    generalize u = U; generalize η = H
    ring
  generalize ExecFloat.Binary.fma r PL t = a at hafin ha'
  clear ha he4 hte ht hb4
  -- the final FMA
  have hZ5 : |val r * val PH + (val r * val PL + S * val r * Q)| ≤
      |val r| * |val PH| + |val r| * (|val PL| + S * |Q|) := by
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_mul _ _)) hZ4)
  have he5 : |val r * val PH + val a - (val r * val PH + (val r * val PL + S * val r * Q))| ≤
      |val r| * (u * (|val PL| + S * |Q| + tA) + tA) + (u * tB + η + tB) := by
    rw [show val r * val PH + val a - (val r * val PH + (val r * val PL + S * val r * Q)) =
      val a - (val r * val PL + S * val r * Q) by ring]
    exact ha'
  have hb5 : |val r| * |val PH| + |val r| * (|val PL| + S * |Q|) +
      (|val r| * (u * (|val PL| + S * |Q| + tA) + tA) + (u * tB + η + tB)) ≤ 2 ^ (127 : ℤ) := by
    rw [two_127_eq]
    generalize (2 : ℝ) ^ (100 : ℤ) = M at *
    generalize u = U at *; generalize η = H at *
    have hA1' : |val PL| + S * |Q| + tA ≤ 18 * M := by
      linarith only [hPL1, hSQ, hA1, hM]
    have h1 : U * (|val PL| + S * |Q| + tA) ≤ 1 * (18 * M) :=
      mul_le_mul (by linarith only [hu1]) hA1' (by positivity) (by norm_num)
    have h2 : |val r| * (|val PH| + (|val PL| + S * |Q|) + (U * (|val PL| + S * |Q| + tA) + tA))
        ≤ 1 / 4 * (4 + 18 * M + 1 * (18 * M) + 16 * M) :=
      mul_le_mul hx (by linarith only [hPH4, hA1', h1, hA1, hA0]) (by positivity) (by norm_num)
    have h3 : U * tB ≤ 1 * (4 * M) :=
      mul_le_mul (by linarith only [hu1]) hB1 hB0 (by norm_num)
    rw [show |val r| * |val PH| + |val r| * (|val PL| + S * |Q|) +
      (|val r| * (U * (|val PL| + S * |Q| + tA) + tA) + (U * tB + H + tB)) =
      |val r| * (|val PH| + (|val PL| + S * |Q|) + (U * (|val PL| + S * |Q| + tA) + tA)) +
        (U * tB + H + tB) by ring]
    linarith only [h2, h3, hη1, hB1, hM]
  have hb5' := (add_le_add hZ5
    (le_refl (|val r| * (u * (|val PL| + S * |Q| + tA) + tA) + (u * tB + η + tB)))).trans hb5
  obtain ⟨hfin, hf⟩ := fma_near hr hPH hafin he5 hb5'
  refine ⟨hfin, ?_⟩
  rw [show val r * (val PH + val PL) + S * val r * Q =
    val r * val PH + (val r * val PL + S * val r * Q) by ring]
  refine (near_mono hf hZ5 hu0).trans (le_of_eq ?_)
  generalize u = U; generalize η = H
  ring

/-! ## Against `sin(πr)` -/

/-- The Taylor terms of `sin(πr)/r - π` from `S = r²` on, through `S^N`. -/
noncomputable def piSinT (N : ℕ) (S : ℝ) : ℝ :=
  ∑ j ∈ range N, (-1 : ℝ) ^ (j + 1) * Real.pi ^ (2 * j + 3) / ((2 * j + 3).factorial : ℝ) * S ^ (j + 1)

/-- `r·(PH + PL) + r³·Q(r²)` against `sin(πr)`, for `|r| ≤ 1/4`. -/
theorem sinP_approx (P : ℝ) (c : ℝ) (cs : List ℝ) (N : ℕ) (x : ℝ) (hx : |x| ≤ 1 / 4) :
    |x * P + x ^ 2 * x * hornerR (x ^ 2) c cs - Real.sin (Real.pi * x)| ≤
      |x| * (|P - Real.pi| + |x ^ 2 * hornerR (x ^ 2) c cs - piSinT N (x ^ 2)| +
        Real.pi ^ (2 * N + 3) * (1 / 16) ^ (N + 1) / ((2 * N + 3).factorial : ℝ)) := by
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
      |x| * (Real.pi ^ (2 * N + 3) * (1 / 16) ^ (N + 1) / ((2 * N + 3).factorial : ℝ)) := by
    rw [show 2 * N + 2 + 1 = 2 * N + 3 by ring, abs_mul, abs_of_pos hpi,
      show (Real.pi * |x|) ^ (2 * N + 3) / ((2 * N + 3).factorial : ℝ) =
        |x| * (Real.pi ^ (2 * N + 3) * (|x| ^ 2) ^ (N + 1) / ((2 * N + 3).factorial : ℝ)) by ring,
      sq_abs]
    have : x ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    gcongr
  have key : x * P + x ^ 2 * x * hornerR (x ^ 2) c cs - Real.sin (Real.pi * x) =
      x * (P - Real.pi) + x * (x ^ 2 * hornerR (x ^ 2) c cs - piSinT N (x ^ 2)) +
        (Real.pi * x + x * piSinT N (x ^ 2) - Real.sin (Real.pi * x)) := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (hT.trans hrem)).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul]; ring

/-- **The `sinpi` kernel's relative error**, from one inequality in `S = r²` that an instance
checks with `interval`. -/
theorem sinPK_rel {PH PL c : Binary32} {cs : List Binary32} (hPH : Fin32 PH) (hPL : Fin32 PL)
    (hPH4 : |val PH| ≤ 4) (hPL1 : |val PL| ≤ 1) (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d)
    {N : ℕ} {rlo εk : ℝ} (hrlo : 0 < rlo) (hεk : 0 ≤ εk)
    (hsafe : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16), sSafe (val c) (cs.map val) S)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      sA (val PH) (val PL) (val c) (cs.map val) S + sB (val c) (cs.map val) S / rlo +
        (|val PH + val PL - Real.pi| + |S * hornerR S (val c) (cs.map val) - piSinT N S| +
          Real.pi ^ (2 * N + 3) * (1 / 16) ^ (N + 1) / ((2 * N + 3).factorial : ℝ)) ≤
        εk * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)))
    {r : Binary32} (hr : Fin32 r) (hlo : rlo ≤ |val r|) (hhi : |val r| ≤ 1 / 4) :
    Fin32 (sinPK PH PL c cs r) ∧
      |val (sinPK PH PL c cs r) - Real.sin (Real.pi * val r)| ≤
        εk * |Real.sin (Real.pi * val r)| := by
  have hS : val r ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 16) :=
    ⟨sq_nonneg _, by rw [← sq_abs]; nlinarith [abs_nonneg (val r)]⟩
  obtain ⟨hfin, herr⟩ := sinPK_spec hPH hPL hPH4 hPL1 hc hcs hr hhi (hsafe _ hS)
  refine ⟨hfin, ?_⟩
  have ha := sinP_approx (val PH + val PL) (val c) (cs.map val) N (val r) hhi
  have hn := hnum _ hS
  have hL := Mathri.Real.abs_sin_ge' (Real.pi * val r)
  rw [abs_mul, abs_of_pos Real.pi_pos, mul_pow] at hL
  have hB0 : 0 ≤ sB (val c) (cs.map val) (val r ^ 2) := by
    have := (sT_le hS.1 hS.2 (hsafe _ hS).2).2.2.1
    unfold sB
    have : (0 : ℝ) ≤ η := by positivity
    have : (0 : ℝ) ≤ u := by positivity
    positivity
  generalize sA (val PH) (val PL) (val c) (cs.map val) (val r ^ 2) = A at herr hn
  generalize sB (val c) (cs.map val) (val r ^ 2) = Bk at herr hn hB0
  generalize |val PH + val PL - Real.pi| +
      |val r ^ 2 * hornerR (val r ^ 2) (val c) (cs.map val) - piSinT N (val r ^ 2)| +
      Real.pi ^ (2 * N + 3) * (1 / 16) ^ (N + 1) / ((2 * N + 3).factorial : ℝ) = Ea at ha hn
  generalize val (sinPK PH PL c cs r) = y at herr ⊢
  generalize val r * (val PH + val PL) +
      val r ^ 2 * val r * hornerR (val r ^ 2) (val c) (cs.map val) = P at herr ha
  have hx0 : 0 < |val r| := lt_of_lt_of_le hrlo hlo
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

/-! ## Against `cos(πr)` -/

/-- The Taylor terms of `cos(πr) - 1` from `S = r²` on, through `S^N`. -/
noncomputable def piCosT (N : ℕ) (S : ℝ) : ℝ :=
  ∑ j ∈ range N, (-1 : ℝ) ^ (j + 1) * Real.pi ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ) * S ^ (j + 1)

/-- `cos(πr) ≥ 1 - π²r²/2 ≥ 0` for `|r| ≤ 1/4`. -/
theorem cos_lb32 {x : ℝ} (hx : |x| ≤ 1 / 4) :
    0 ≤ 1 - Real.pi ^ 2 * x ^ 2 / 2 ∧ 1 - Real.pi ^ 2 * x ^ 2 / 2 ≤ Real.cos (Real.pi * x) := by
  have hS1 : x ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  refine ⟨?_, ?_⟩
  · have h4 := Real.pi_le_four
    have h0 := Real.pi_pos
    have : Real.pi ^ 2 ≤ 16 := by nlinarith
    have := mul_le_mul this hS1 (sq_nonneg _) (by norm_num)
    linarith
  · have := Real.one_sub_sq_div_two_le_cos (x := Real.pi * x)
    rwa [mul_pow] at this

/-- `1 + S·Q(S)` against `cos(πr)`, for `|r| ≤ 1/4`. -/
theorem cosP_approx (c : ℝ) (cs : List ℝ) (N : ℕ) (x : ℝ) (hx : |x| ≤ 1 / 4) :
    |hornerR (x ^ 2) 1 (c :: cs) - Real.cos (Real.pi * x)| ≤
      |x ^ 2 * hornerR (x ^ 2) c cs - piCosT N (x ^ 2)| +
        Real.pi ^ (2 * N + 2) * (1 / 16) ^ (N + 1) / ((2 * N + 2).factorial : ℝ) := by
  have hT := Mathri.Real.abs_cos_sub_taylor_le (Real.pi * x) (2 * N + 1)
  rw [show 2 * N + 1 + 1 = 2 * N + 2 by ring, Mathri.Real.cos_taylor_even] at hT
  have hs : ∑ j ∈ range (N + 1),
      (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * (Real.pi * x) ^ (2 * j) =
        1 + piCosT N (x ^ 2) := by
    rw [sum_range_succ', add_comm]; unfold piCosT
    congr 1
    · simp
    · exact sum_congr rfl fun j _ => by rw [show 2 * (j + 1) = 2 * j + 2 by ring]; ring
  rw [hs, abs_sub_comm] at hT
  have hpi := Real.pi_pos
  have hrem : |Real.pi * x| ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ) ≤
      Real.pi ^ (2 * N + 2) * (1 / 16) ^ (N + 1) / ((2 * N + 2).factorial : ℝ) := by
    rw [abs_mul, abs_of_pos hpi,
      show (Real.pi * |x|) ^ (2 * N + 2) = Real.pi ^ (2 * N + 2) * (|x| ^ 2) ^ (N + 1) by ring,
      sq_abs]
    have : x ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    gcongr
  have key : hornerR (x ^ 2) 1 (c :: cs) - Real.cos (Real.pi * x) =
      (x ^ 2 * hornerR (x ^ 2) c cs - piCosT N (x ^ 2)) +
        (1 + piCosT N (x ^ 2) - Real.cos (Real.pi * x)) := by simp only [hornerR]; ring
  rw [key]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (hT.trans hrem))

/-- **The `cospi` kernel's relative error**, from one inequality in `S = r²` that an instance
checks with `interval`. -/
theorem cosPK_rel {ONE c : Binary32} {cs : List Binary32} (hONE : Fin32 ONE) (hONEv : val ONE = 1)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) {N : ℕ} {εk : ℝ} (hεk : 0 ≤ εk)
    (hsafe : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16), hornerSafe S (kEs S) 1 (val c :: cs.map val))
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      hornerE S (kEs S) 1 (val c :: cs.map val) +
        (|S * hornerR S (val c) (cs.map val) - piCosT N S| +
          Real.pi ^ (2 * N + 2) * (1 / 16) ^ (N + 1) / ((2 * N + 2).factorial : ℝ)) ≤
        εk * (1 - Real.pi ^ 2 * S / 2))
    {r : Binary32} (hr : Fin32 r) (hhi : |val r| ≤ 1 / 4) :
    Fin32 (cosPK ONE c cs r) ∧
      |val (cosPK ONE c cs r) - Real.cos (Real.pi * val r)| ≤
        εk * |Real.cos (Real.pi * val r)| := by
  have hS1 : val r ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (val r)]
  have hS : val r ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 16) := ⟨sq_nonneg _, hS1⟩
  obtain ⟨hsfin, hes⟩ := sq_near32 hr hhi
  have hcs' : ∀ d ∈ c :: cs, Fin32 d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hcs d hd
  have hsafe' := hsafe _ hS
  rw [← hONEv] at hsafe'
  obtain ⟨hfin, herr⟩ := horner_spec (r * r) _ _ hsfin hes ONE (c :: cs) hONE hcs' hsafe'
  refine ⟨hfin, ?_⟩
  rw [List.map_cons, hONEv] at herr
  have ha := cosP_approx (val c) (cs.map val) N (val r) hhi
  have hn := hnum _ hS
  have hcos : 1 - Real.pi ^ 2 * val r ^ 2 / 2 ≤ Real.cos (Real.pi * val r) := by
    have := Real.one_sub_sq_div_two_le_cos (x := Real.pi * val r)
    rwa [mul_pow] at this
  have hpos : 0 ≤ 1 - Real.pi ^ 2 * val r ^ 2 / 2 := by
    have h4 := Real.pi_le_four
    have h0 := Real.pi_pos
    have : Real.pi ^ 2 ≤ 16 := by nlinarith
    have := mul_le_mul this hS1 (sq_nonneg _) (by norm_num)
    linarith
  rw [abs_of_nonneg (hpos.trans hcos)]
  unfold cosPK
  calc |val (hornerF (r * r) ONE (c :: cs)) - Real.cos (Real.pi * val r)|
      ≤ |val (hornerF (r * r) ONE (c :: cs)) - hornerR (val r ^ 2) 1 (val c :: cs.map val)| +
          |hornerR (val r ^ 2) 1 (val c :: cs.map val) - Real.cos (Real.pi * val r)| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add herr ha
    _ ≤ εk * (1 - Real.pi ^ 2 * val r ^ 2 / 2) := hn
    _ ≤ _ := mul_le_mul_of_nonneg_left hcos hεk

/-- The absolute error of the `cospi` kernel, from one inequality in `S = r²`. -/
theorem cosPK_abs {ONE c : Binary32} {cs : List Binary32} (hONE : Fin32 ONE) (hONEv : val ONE = 1)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) {N : ℕ} {εa : ℝ}
    (hsafe : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16), hornerSafe S (kEs S) 1 (val c :: cs.map val))
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      hornerE S (kEs S) 1 (val c :: cs.map val) +
        (|S * hornerR S (val c) (cs.map val) - piCosT N S| +
          Real.pi ^ (2 * N + 2) * (1 / 16) ^ (N + 1) / ((2 * N + 2).factorial : ℝ)) ≤ εa)
    {r : Binary32} (hr : Fin32 r) (hhi : |val r| ≤ 1 / 4) :
    Fin32 (cosPK ONE c cs r) ∧
      |val (cosPK ONE c cs r) - Real.cos (Real.pi * val r)| ≤ εa := by
  have hS1 : val r ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (val r)]
  have hS : val r ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 16) := ⟨sq_nonneg _, hS1⟩
  obtain ⟨hsfin, hes⟩ := sq_near32 hr hhi
  have hcs' : ∀ d ∈ c :: cs, Fin32 d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hcs d hd
  have hsafe' := hsafe _ hS
  rw [← hONEv] at hsafe'
  obtain ⟨hfin, herr⟩ := horner_spec (r * r) _ _ hsfin hes ONE (c :: cs) hONE hcs' hsafe'
  refine ⟨hfin, ?_⟩
  rw [List.map_cons, hONEv] at herr
  have ha := cosP_approx (val c) (cs.map val) N (val r) hhi
  unfold cosPK
  calc |val (hornerF (r * r) ONE (c :: cs)) - Real.cos (Real.pi * val r)|
      ≤ |val (hornerF (r * r) ONE (c :: cs)) - hornerR (val r ^ 2) 1 (val c :: cs.map val)| +
          |hornerR (val r ^ 2) 1 (val c :: cs.map val) - Real.cos (Real.pi * val r)| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add herr ha
    _ ≤ εa := hnum _ hS

/-! ## At `r = 0` the kernels are exact -/

private theorem kEs_nonneg (S : ℝ) (hS : 0 ≤ S) : 0 ≤ kEs S := by
  unfold kEs; positivity

/-- Horner at `s = 0` gives its constant term. -/
private theorem hornerF_zero {s : Binary32} (hs : Fin32 s) (h0 : val s = 0) {es : ℝ} (hes : 0 ≤ es) :
    ∀ (c : Binary32) (cs : List Binary32), Fin32 c → (∀ d ∈ cs, Fin32 d) →
      hornerSafe 0 es (val c) (cs.map val) →
      Fin32 (hornerF s c cs) ∧ val (hornerF s c cs) = val c
  | c, [], hc, _, _ => ⟨hc, rfl⟩
  | c, d :: ds, hc, hcs, hsafe => by
    obtain ⟨hsafe', hz⟩ := hsafe
    obtain ⟨hq, -⟩ := hornerF_zero hs h0 hes d ds (hcs d (by simp))
      (fun e he => hcs e (by simp [he])) hsafe'
    have hE := hornerE_nonneg 0 es hes (val d) (ds.map val)
    have hc127 : |val c| ≤ 2 ^ (127 : ℤ) := by
      rw [zero_mul, zero_add, abs_zero, zero_add] at hz
      have : 0 ≤ es * hornerE 0 es (val d) (ds.map val) + es * |hornerR 0 (val d) (ds.map val)| :=
        add_nonneg (mul_nonneg hes hE) (mul_nonneg hes (abs_nonneg _))
      linarith only [hz, this]
    have hf : Fin32 (ExecFloat.Binary.fma s (hornerF s d ds) c) :=
      fma_fin hs hq hc (by rw [h0, zero_mul, zero_add]; exact hc127)
    refine ⟨hf, ?_⟩
    show val (ExecFloat.Binary.fma s (hornerF s d ds) c) = val c
    rw [fma_exact hf (by rw [h0, zero_mul, zero_add]; exact onGrid_val hc), h0, zero_mul, zero_add]

theorem mul_zero_val32 {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (h0 : val a = 0) :
    Fin32 (a * b) ∧ val (a * b) = 0 := by
  have hf : Fin32 (a * b) := mul_fin ha hb (by rw [h0, zero_mul, abs_zero]; positivity)
  exact ⟨hf, by rw [mul_val hf, h0, zero_mul]; exact roundAt_of_onGrid ⟨0, 0, by simp, by norm_num, by norm_num⟩⟩

private theorem fma_zero_val {a b c : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hc : Fin32 c) (h0 : val a = 0)
    (hc0 : val c = 0) : Fin32 (ExecFloat.Binary.fma a b c) ∧ val (ExecFloat.Binary.fma a b c) = 0 := by
  have hf : Fin32 (ExecFloat.Binary.fma a b c) :=
    fma_fin ha hb hc (by rw [h0, hc0, zero_mul, add_zero, abs_zero]; positivity)
  exact ⟨hf, by rw [fma_exact hf (by rw [h0, hc0, zero_mul, zero_add]; exact ⟨0, 0, by simp, by norm_num, by norm_num⟩), h0, hc0]; ring⟩

theorem sinPK_zero {PH PL c : Binary32} {cs : List Binary32} (hPH : Fin32 PH) (hPL : Fin32 PL)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hsafe : sSafe (val c) (cs.map val) 0)
    {r : Binary32} (hr : Fin32 r) (h0 : val r = 0) :
    Fin32 (sinPK PH PL c cs r) ∧ val (sinPK PH PL c cs r) = 0 := by
  obtain ⟨h1, h1v⟩ := mul_zero_val32 hr hr h0
  obtain ⟨h2, h2v⟩ := mul_zero_val32 hr h1 h0
  obtain ⟨hq, -⟩ := hornerF_zero h1 h1v (kEs_nonneg 0 le_rfl) c cs hc hcs hsafe.1
  obtain ⟨h3, h3v⟩ := mul_zero_val32 h2 hq h2v
  obtain ⟨h4, h4v⟩ := fma_zero_val hr hPL h3 h0 h3v
  exact fma_zero_val hr hPH h4 h0 h4v

theorem cosPK_zero {ONE c : Binary32} {cs : List Binary32} (hONE : Fin32 ONE) (hc : Fin32 c)
    (hcs : ∀ d ∈ cs, Fin32 d) (hsafe : hornerSafe 0 (kEs 0) (val ONE) (val c :: cs.map val))
    {r : Binary32} (hr : Fin32 r) (h0 : val r = 0) :
    Fin32 (cosPK ONE c cs r) ∧ val (cosPK ONE c cs r) = val ONE := by
  obtain ⟨h1, h1v⟩ := mul_zero_val32 hr hr h0
  exact hornerF_zero h1 h1v (kEs_nonneg 0 le_rfl) ONE (c :: cs) hONE (by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hcs d hd) hsafe

/-! ## No overflow for small coefficients -/

/-- On `0 ≤ S ≤ 1/16` with coefficients of magnitude at most 8, Horner stays below 16 with an error
below 1, and no step overflows. -/
theorem horner_le8 {S : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 1 / 16) :
    ∀ (c : ℝ) (cs : List ℝ), |c| ≤ 8 → (∀ d ∈ cs, |d| ≤ 8) →
      |hornerR S c cs| ≤ 16 ∧ hornerE S (kEs S) c cs ≤ 1 ∧ hornerSafe S (kEs S) c cs
  | c, [], hc, _ => ⟨by simp only [hornerR]; linarith only [hc], by simp [hornerE], trivial⟩
  | c, d :: ds, hc, hds => by
    obtain ⟨hR, hE, hsafe⟩ := horner_le8 hS0 hS d ds (hds d (by simp))
      (fun e he => hds e (by simp [he]))
    have hes0 : 0 ≤ kEs S := kEs_nonneg S hS0
    have hes : kEs S ≤ 1 / 1000 := by unfold kEs; rw [u_eq, η_eq]; nlinarith only [hS0, hS]
    have hE0 := hornerE_nonneg S (kEs S) hes0 d ds
    have hu : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
    have hu0 : 0 ≤ u := by rw [u_eq]; norm_num
    have hη : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
    have hSR : |S * hornerR S d ds + c| ≤ 9 := by
      calc |S * hornerR S d ds + c| ≤ S * |hornerR S d ds| + |c| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg hS0]
        _ ≤ 1 / 16 * 16 + 8 := by gcongr
        _ = 9 := by norm_num
    have hX : (|S| + kEs S) * hornerE S (kEs S) d ds + kEs S * |hornerR S d ds| ≤ 1 / 10 := by
      rw [abs_of_nonneg hS0]
      have h1 : (S + kEs S) * hornerE S (kEs S) d ds ≤ (1 / 16 + 1 / 1000) * 1 :=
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
          ((|S| + kEs S) * hornerE S (kEs S) d ds + kEs S * |hornerR S d ds|)) ≤ 1 / 1000 * 10 :=
        mul_le_mul hu (by linarith only [hSR, hX]) (by positivity) (by norm_num)
      generalize u = U at this ⊢
      generalize η = E at hη ⊢
      linarith only [this, hX, hη]
    · have : (10 : ℝ) ≤ 2 ^ (127 : ℤ) := by
        rw [two_127_eq]; linarith only [one_le_two_100]
      linarith only [hSR, hX, this]

theorem sSafe_of_le8 {c : ℝ} {cs : List ℝ} (hc : |c| ≤ 8) (hcs : ∀ d ∈ cs, |d| ≤ 8) {S : ℝ}
    (hS0 : 0 ≤ S) (hS : S ≤ 1 / 16) : sSafe c cs S := by
  obtain ⟨hR, hE, hsafe⟩ := horner_le8 hS0 hS c cs hc hcs
  exact ⟨hsafe, by linarith only [hR, hE, one_le_two_100]⟩

end Mathri.Pi
