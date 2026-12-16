/-
The FMA-free binary32 kernels of `sinpi` and `cospi` on a reduced argument `|r| ≤ 1/4`: those of
`Mathri.Pi.F32.Poly` with each FMA a product and a sum, and `π` in one word `PI`:

    s = r·r
    sinNK:  r·PI + (r·s)·Q(s)     ≈ sin(πr), Q(S) ≈ (sin(π√S)/√S - π)/S
    cosNK:  1 + s·Q(s)            ≈ cos(πr), Q(S) ≈ (cos(π√S) - 1)/S

with `Q` by `hornerMA` (`Mathri.Pi.F32.NoFma.Poly`). As there, each kernel's rounding error is an
explicit real function of `S = r²` (`nA`, `nB`; `hornerME`), so an instance checks one inequality
in `S` with `interval`; `pqKerOK_ma` (`Mathri.Pi.F32.NoFma.KerOK`) gives `PQKerOK` from those checks.
-/
module

public import Mathri.Pi.F32.NoFma.Poly
import Mathri.Sin.OddPolyApprox

@[expose] public section

namespace Mathri.Pi

open Mathri.F32 Mathri.Kernel FloatLib.Floats

/-! ## The programs -/

/-- `sin(πr)`: `r·PI + (r·s)·Q(s)` with `s = r·r`. -/
def sinNK (PI c : Binary32) (cs : List Binary32) (r : Binary32) : Binary32 :=
  r * PI + r * (r * r) * hornerMA (r * r) c cs

/-- `cos(πr)`: `1 + s·Q(s)` with `s = r·r`, i.e. Horner on `1, c, cs…`. -/
def cosNK (ONE c : Binary32) (cs : List Binary32) (r : Binary32) : Binary32 :=
  hornerMA (r * r) ONE (c :: cs)

/-! ## The rounding error of `sinNK`

With `t = fl(fl(r·s)·q)` within `|r|·sTAq + sTBq` of `S·r·Q` (`sinT_near`), the product `r·PI`
and the last sum add `u` of their exact results and `η` each. -/

/-- The part of the rounding error of `sinNK` proportional to `|r|`, with `Q` the polynomial and `E`
its error bound. -/
noncomputable def nA (P Q E S : ℝ) : ℝ :=
  u * |P| + sTAq Q E S + u * (|P| + S * |Q| + u * |P| + sTAq Q E S)

/-- The absolute part of the rounding error of `sinNK`. -/
noncomputable def nB (Q E : ℝ) : ℝ := η + sTBq Q E + u * (η + sTBq Q E) + η

private theorem u_small : 0 ≤ u ∧ u ≤ 1 / 1000 := ⟨by positivity, by rw [u_eq]; norm_num⟩
private theorem η_small : 0 ≤ η ∧ η ≤ 1 / 1000 := ⟨by positivity, by rw [η_eq]; norm_num⟩
private theorem ten_le : (10 : ℝ) ≤ 2 ^ (127 : ℤ) := by rw [two_127]; norm_num

private theorem kEs_small {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1 / 16) : 0 ≤ kEs S ∧ kEs S ≤ 1 / 1000 := by
  unfold kEs; rw [u_eq, η_eq]; constructor <;> nlinarith

/-- `sTAq` and `sTBq` for `|Q| ≤ 16` and `0 ≤ E ≤ 1`. -/
private theorem sT_small {Q E S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1 / 16) (hR : |Q| ≤ 16) (hE0 : 0 ≤ E)
    (hE1 : E ≤ 1) : 0 ≤ sTAq Q E S ∧ sTAq Q E S ≤ 1 ∧ 0 ≤ sTBq Q E ∧ sTBq Q E ≤ 1 := by
  obtain ⟨hes0, hes1⟩ := kEs_small hS0 hS1
  obtain ⟨hU0, hU1⟩ := u_small
  obtain ⟨hH0, hH1⟩ := η_small
  unfold sTAq sTBq sG
  generalize kEs S = es at *
  generalize u = U at *; generalize η = H at *
  have hQ0 := abs_nonneg Q
  have hg0 : 0 ≤ U * (S + es) + es := by positivity
  have hg1 : U * (S + es) + es ≤ 1 / 500 := by nlinarith
  have h1 : (S + (U * (S + es) + es)) * E ≤ (1 / 16 + 1 / 500) * 1 :=
    mul_le_mul (by linarith only [hS1, hg1]) hE1 hE0 (by norm_num)
  have h2 : (U * (S + es) + es) * |Q| ≤ 1 / 500 * 16 := mul_le_mul hg1 hR hQ0 (by norm_num)
  have h3 : U * ((S + (U * (S + es) + es)) * (|Q| + E)) ≤ 1 / 1000 * ((1 / 16 + 1 / 500) * 17) :=
    mul_le_mul hU1 (mul_le_mul (by linarith only [hS1, hg1]) (by linarith only [hR, hE1])
      (by positivity) (by norm_num)) (by positivity) (by norm_num)
  have h4 : (1 + U) * H * (E + |Q|) ≤ 2 * (1 / 1000) * 17 :=
    mul_le_mul (mul_le_mul (by linarith only [hU1]) hH1 hH0 (by norm_num)) (by linarith only [hR, hE1])
      (by positivity) (by norm_num)
  refine ⟨by positivity, by linarith only [h1, h2, h3], by positivity, by linarith only [h4, hH1]⟩

/-- The last two roundings of `sinNK`, on real numbers. -/
private theorem sin_real {x P p t A B Q S y U H : ℝ} (hU0 : 0 ≤ U) (hS0 : 0 ≤ S)
    (hp : |p - x * P| ≤ U * |x * P| + H) (ht : |t - S * x * Q| ≤ |x| * A + B)
    (hy : |y - (p + t)| ≤ U * |p + t| + H) :
    |y - (x * P + S * x * Q)| ≤
      |x| * (U * |P| + A + U * (|P| + S * |Q| + U * |P| + A)) + (H + B + U * (H + B) + H) := by
  have hxP : |x * P| = |x| * |P| := abs_mul _ _
  have e1 : |p + t - (x * P + S * x * Q)| ≤ |x| * (U * |P| + A) + (H + B) := by
    have := abs_add_le (p - x * P) (t - S * x * Q)
    rw [show p - x * P + (t - S * x * Q) = p + t - (x * P + S * x * Q) by ring] at this
    rw [hxP] at hp
    linarith only [this, hp, ht]
  have hZ : |x * P + S * x * Q| ≤ |x| * (|P| + S * |Q|) := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hS0]; ring
  have hpt : |p + t| ≤ |x| * (|P| + S * |Q|) + (|x| * (U * |P| + A) + (H + B)) := by
    have := abs_sub_abs_le_abs_sub (p + t) (x * P + S * x * Q); linarith only [this, e1, hZ]
  have h2 := mul_le_mul_of_nonneg_left hpt hU0
  have h3 := abs_sub_le y (p + t) (x * P + S * x * Q)
  have key : |x| * (U * |P| + A + U * (|P| + S * |Q| + U * |P| + A)) + (H + B + U * (H + B) + H) =
      (U * (|x| * (|P| + S * |Q|) + (|x| * (U * |P| + A) + (H + B))) + H) +
        (|x| * (U * |P| + A) + (H + B)) := by ring
  rw [key]
  linarith only [h2, h3, hy, e1]

/-- The rounding error of `sinNK`. -/
theorem sinNK_spec {PI c : Binary32} {cs : List Binary32} (hPI : Fin32 PI) (hPI4 : |val PI| ≤ 4)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc8 : |val c| ≤ 8) (hcs8 : ∀ d ∈ cs, |val d| ≤ 8)
    {r : Binary32} (hr : Fin32 r) (hx : |val r| ≤ 1 / 4) :
    Fin32 (sinNK PI c cs r) ∧
      |val (sinNK PI c cs r) - (val r * val PI +
          val r ^ 2 * val r * hornerR (val r ^ 2) (val c) (cs.map val))| ≤
        |val r| * nA (val PI) (hornerR (val r ^ 2) (val c) (cs.map val))
            (hornerME (val r ^ 2) (kEs (val r ^ 2)) (val c) (cs.map val)) (val r ^ 2) +
          nB (hornerR (val r ^ 2) (val c) (cs.map val))
            (hornerME (val r ^ 2) (kEs (val r ^ 2)) (val c) (cs.map val)) := by
  obtain ⟨hsfin, hes⟩ := sq_near32 hr hx
  have hS0 : 0 ≤ val r ^ 2 := sq_nonneg _
  have hS1 : val r ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (val r)]
  obtain ⟨hes0, hes1⟩ := kEs_small hS0 hS1
  obtain ⟨hq, hqe, hR, hE0, hE1⟩ := hornerMA_spec (r * r) hsfin hes hS0 (hS1.trans (by norm_num)) hes0 hes1 c cs hc hcs
    hc8 hcs8
  obtain ⟨ht, hte⟩ := sinT_near hq hqe (by linarith only [hR, hE1, one_le_two_100]) hr hx
  obtain ⟨hA0, hA1, hB0, hB1⟩ := sT_small hS0 hS1 hR hE0 hE1
  unfold sinNK nA nB
  generalize hornerMA (r * r) c cs = q at *
  generalize hornerR (val r ^ 2) (val c) (cs.map val) = Q at *
  generalize hornerME (val r ^ 2) (kEs (val r ^ 2)) (val c) (cs.map val) = E at *
  generalize sTAq Q E (val r ^ 2) = A at *
  generalize sTBq Q E = B at *
  generalize r * (r * r) * q = t at *
  have hax0 := abs_nonneg (val r)
  -- p = fl(r·PI)
  have hrP : |val r * val PI| ≤ 1 := by
    rw [abs_mul]; have := mul_le_mul hx hPI4 (abs_nonneg _) (by norm_num); linarith only [this]
  have hpf : Fin32 (r * PI) := mul_fin hr hPI (hrP.trans (by linarith only [ten_le]))
  have hp := mul_err hpf
  -- the sum
  have hSQ : |val r ^ 2 * val r * Q| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hS0]
    have h1 := mul_le_mul hS1 hx hax0 (by norm_num)
    have h2 := mul_le_mul h1 hR (abs_nonneg _) (by norm_num)
    linarith only [h2]
  have htb : |val t| ≤ 3 := by
    have h1 := abs_sub_abs_le_abs_sub (val t) (val r ^ 2 * val r * Q)
    have h2 := mul_le_mul hx hA1 hA0 (by norm_num)
    linarith only [h1, h2, hte, hSQ, hB1]
  have hpb : |val (r * PI)| ≤ 3 := by
    have h1 := abs_sub_abs_le_abs_sub (val (r * PI)) (val r * val PI)
    obtain ⟨hU0, hU1⟩ := u_small
    obtain ⟨-, hH1⟩ := η_small
    have h2 := mul_le_mul hU1 hrP (abs_nonneg _) (by norm_num)
    generalize u = U at *; generalize η = H at *
    linarith only [h1, h2, hp, hrP, hH1]
  have hyf : Fin32 (r * PI + t) := add_fin hpf ht (by
    have := abs_add_le (val (r * PI)) (val t); linarith only [this, htb, hpb, ten_le])
  have hy : |val (r * PI + t) - (val (r * PI) + val t)| ≤ u * |val (r * PI) + val t| + η := by
    rw [add_val hyf]; exact round_err _
  refine ⟨hyf, ?_⟩
  exact sin_real u_small.1 hS0 hp hte hy

end Mathri.Pi
