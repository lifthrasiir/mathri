/-
The last steps of the CellPoly kernel of `sinhf`, `coshf` and `tanhf` in any rounding mode, from
`em` within `ρ·E` of `E = e^z - 1` (sinh, tanh) or `e` within `ρ·E` of `E = e^z` (cosh):

    sinh: y = ±1/2·(em + em/(em + 1))    within (ρ + 2.1·2^-52)·g(E),  g(E) = E + E/(E + 1)
    tanh: y = (±em)/(em + 2)             within (ρ + 2.1·2^-52)·E/(E + 2)
    cosh: y = 1/2·(e + 1/e)              within (ρ + 1.6·2^-52)·(E + 1/E)

(`hcpSinhFin_err`, `hcpTanhFin_err`, `hcpCoshFin_err`). The functions `g`, `E/(E + 2)` and
`E + 1/E` (from `E ≥ 1`) change by at most `ρ` relatively when `E` does.
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Fn
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem two_eta : 2 * η = 1 / 2 ^ 1074 := by norm_num

private theorem two_u : 2 * u = 1 / 2 ^ 52 := by norm_num

private theorem h1023 : (2 : ℝ) ^ 140 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 140 = 2 ^ (140 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem hcpW1 : Fin64 (f64w wH1) ∧ val (f64w wH1) = 1 := by
  have := of_decodes (w := wH1) (q := 1) (by decide +kernel); simpa using this

theorem hcpW2 : Fin64 (f64w wH2) ∧ val (f64w wH2) = 2 := by
  have := of_decodes (w := wH2) (q := 2) (by decide +kernel); simpa using this

theorem hcpWHalf : Fin64 (f64w wHHalf) ∧ val (f64w wHHalf) = 1 / 2 := by
  have := of_decodes (w := wHHalf) (q := 1 / 2) (by decide +kernel); simpa using this

theorem hcpWNHalf : Fin64 (f64w wHNHalf) ∧ val (f64w wHNHalf) = -(1 / 2) := by
  have := of_decodes (w := wHNHalf) (q := -(1 / 2)) (by decide +kernel); simpa using this

set_option maxRecDepth 10000 in
/-- Half a grid point of at least `2^-100` is a grid point. -/
theorem hcp_onGrid_half {v : ℝ} (hv : OnGrid v) (hE : (2 : ℝ) ^ (-100 : ℤ) ≤ |v|) :
    OnGrid (v * (1 / 2)) := by
  obtain ⟨m, e, rfl, hm, he⟩ := hv
  have he' : -160 ≤ e := by
    by_contra h
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-161 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    rw [abs_mul, abs_of_pos (two_zpow_pos e)] at hE
    have h3a := mul_le_mul_of_nonneg_left h1 (abs_nonneg (m : ℝ))
    have h3b := mul_lt_mul_of_pos_right h2 (two_zpow_pos (-161))
    have h4 : (2 : ℝ) ^ 53 * 2 ^ (-161 : ℤ) = 2 ^ (-108 : ℤ) := by
      rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    have h5 : (2 : ℝ) ^ (-108 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  refine ⟨m, e - 1, ?_, hm, by omega⟩
  rw [zpow_sub₀ (by norm_num), zpow_one]; ring

/-- `x/d` against `x/D` when `d` is `D ≥ 1` rounded once. -/
private theorem div_dev {x d D : ℝ} (hx : 0 ≤ x) (hD : 1 ≤ D)
    (hd : |d - D| ≤ 1 / 2 ^ 52 * D + 1 / 2 ^ 1074) :
    0 < d ∧ |x / d - x / D| ≤ (1 / 2 ^ 52 + 4 / 2 ^ 104) * (x / D) := by
  have hd1 := (abs_le.1 hd).1
  have hd0 : 0 < d := by linarith only [hd1, hD]
  refine ⟨hd0, ?_⟩
  have hD0 : 0 < D := by linarith only [hD]
  rw [show x / d - x / D = x / D * ((D - d) / d) by field_simp, abs_mul,
    abs_of_nonneg (div_nonneg hx hD0.le), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hx hD0.le)
  rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0, abs_sub_comm]
  linarith only [hd, hd1, hD]

/-- **sinh**: `s = em + em/(em + 1)`, against `g(E)`. -/
theorem hcpSinhS_err (m : Mode) {em : Binary64} (hem : Fin64 em) {E ρ : ℝ} (hE0 : 1 / 2 ^ 13 ≤ E)
    (hE1 : E ≤ 2 ^ 130) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2 ^ 45) (h : |val em - E| ≤ ρ * E) :
    Fin64 (add64M m em (div64M m em (add64M m em (f64w wH1)))) ∧
      |val (add64M m em (div64M m em (add64M m em (f64w wH1)))) - (E + E / (E + 1))| ≤
        (ρ + 21 / 10 / 2 ^ 52) * (E + E / (E + 1)) := by
  obtain ⟨f1, v1⟩ := hcpW1
  set X := val em with hXdef
  have hX := abs_le.1 h
  have hρE : ρ * E ≤ E / 2 ^ 45 := by
    have := mul_le_mul_of_nonneg_right hρ (by linarith only [hE0] : (0 : ℝ) ≤ E); linarith only [this]
  have hX0 : 0 ≤ X := by linarith only [hX.1, hρE, hE0]
  have hX1 : X ≤ 2 ^ 131 := by linarith only [hX.2, hρE, hE1]
  -- d = em + 1
  have hr1 : |X + val (f64w wH1)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, abs_of_nonneg (by linarith only [hX0])]; exact le_trans (by linarith only [hX1]) h1023
  obtain ⟨fd, ed⟩ := addM_err m hem f1 hr1
  rw [two_eta, two_u, v1, ← hXdef, abs_of_nonneg (show (0 : ℝ) ≤ X + 1 by linarith only [hX0])]
    at ed
  set d := add64M m em (f64w wH1)
  obtain ⟨hd0, hdd⟩ := div_dev hX0 (by linarith only [hX0] : (1 : ℝ) ≤ X + 1) ed
  -- v = em/d
  have hXd : X / val d ≤ X / (X + 1) * 2 := by
    have := abs_le.1 hdd
    have h2 : (1 / 2 ^ 52 + 4 / 2 ^ 104) * (X / (X + 1)) ≤ X / (X + 1) :=
      mul_le_of_le_one_left (div_nonneg hX0 (by linarith only [hX0])) (by norm_num)
    linarith only [this.2, h2]
  have hXX : X / (X + 1) ≤ 1 := (div_le_one (by linarith only [hX0])).2 (by linarith only)
  have hr2 : |X / val d| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_nonneg (div_nonneg hX0 hd0.le)]; exact le_trans (by linarith only [hXd, hXX]) h1023
  obtain ⟨fv, ev⟩ := divM_err m hem fd hd0.ne' hr2
  rw [two_eta, two_u, ← hXdef, abs_of_nonneg (show (0 : ℝ) ≤ X / val d from div_nonneg hX0 hd0.le)]
    at ev
  set v := div64M m em d
  -- `|v - X/(X+1)|`
  set V := X / (X + 1)
  have hV0 : 0 ≤ V := div_nonneg hX0 (by linarith only [hX0])
  have hvV : |val v - V| ≤ (2 / 2 ^ 52 + 6 / 2 ^ 104) * V + 1 / 2 ^ 1074 := by
    have h3 : |val v - V| ≤ |val v - X / val d| + |X / val d - V| := abs_sub_le _ _ _
    have h4 : 1 / 2 ^ 52 * (X / val d) ≤ 1 / 2 ^ 52 * (V + (1 / 2 ^ 52 + 4 / 2 ^ 104) * V) := by
      have := abs_le.1 hdd
      exact mul_le_mul_of_nonneg_left (by linarith only [this.2]) (by norm_num)
    have h5 : 1 / 2 ^ 52 * (V + (1 / 2 ^ 52 + 4 / 2 ^ 104) * V) ≤
        (1 / 2 ^ 52 + 2 / 2 ^ 104) * V := by
      have : 1 / 2 ^ 52 * (V + (1 / 2 ^ 52 + 4 / 2 ^ 104) * V) =
        (1 / 2 ^ 52 + 1 / 2 ^ 104 + 4 / 2 ^ 156) * V := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by norm_num) hV0
    linarith only [h3, ev, hdd, h4, h5]
  -- s = em + v
  have hvX : |val v| ≤ 2 := by
    have := abs_le.1 hvV; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hV0, hXX]
  have hr3 : |X + val v| ≤ 2 ^ (1023 : ℤ) := by
    refine (abs_add_le _ _).trans (le_trans ?_ h1023)
    rw [abs_of_nonneg hX0]; linarith only [hX1, hvX]
  obtain ⟨fs, es⟩ := addM_err m hem fv hr3
  rw [two_eta, two_u, ← hXdef] at es
  refine ⟨fs, ?_⟩
  -- g(X) against g(E)
  have hE0' : 0 < E := by linarith only [hE0]
  have hgX : |(X + V) - (E + E / (E + 1))| ≤ ρ * (E + E / (E + 1)) := by
    have e1 : (X + V) - (E + E / (E + 1)) = (X - E) * (1 + 1 / ((X + 1) * (E + 1))) := by
      simp only [V]; field_simp; ring
    have e2 : E + E / (E + 1) = E * (1 + 1 / (E + 1)) := by field_simp
    rw [e1, e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((X + 1) * (E + 1)))]
    have h6 : 1 / ((X + 1) * (E + 1)) ≤ 1 / (E + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [hX0, hE0']
    calc |X - E| * (1 + 1 / ((X + 1) * (E + 1))) ≤ (ρ * E) * (1 + 1 / (E + 1)) :=
          mul_le_mul h (by linarith only [h6]) (by positivity) (by positivity)
      _ = ρ * (E * (1 + 1 / (E + 1))) := by ring
  -- the bound
  set G := E + E / (E + 1)
  have hG : E ≤ G := by have : 0 ≤ E / (E + 1) := by positivity
                        linarith only [this]
  have hVG : V ≤ (X + V) / 2 := by
    have : V ≤ X := by
      simp only [V]; rw [div_le_iff₀ (by linarith only [hX0])]; nlinarith only [hX0]
    linarith only [this]
  have hXV : X + V ≤ G + ρ * G := by have := abs_le.1 hgX; linarith only [this.2]
  have hs1 : |X + val v| ≤ (X + V) + |val v - V| := by
    have := abs_add_le (X + V) (val v - V)
    rw [show X + V + (val v - V) = X + val v by ring,
      abs_of_nonneg (show (0 : ℝ) ≤ X + V by linarith only [hX0, hV0])] at this
    exact this
  have h7 : |val (add64M m em v) - G| ≤ |val (add64M m em v) - (X + val v)| + |val v - V| +
      |(X + V) - G| := by
    have := abs_sub_le (val (add64M m em v)) (X + val v) G
    have h8 : |X + val v - G| ≤ |val v - V| + |(X + V) - G| := by
      rw [show X + val v - G = (val v - V) + ((X + V) - G) by ring]; exact abs_add_le _ _
    linarith only [this, h8]
  have h9 : 1 / 2 ^ 52 * |X + val v| ≤ 1 / 2 ^ 52 * ((X + V) + |val v - V|) :=
    mul_le_mul_of_nonneg_left hs1 (by norm_num)
  have h10 : (2 / 2 ^ 52 + 6 / 2 ^ 104) * V ≤ (2 / 2 ^ 52 + 6 / 2 ^ 104) * ((X + V) / 2) :=
    mul_le_mul_of_nonneg_left hVG (by norm_num)
  have hGE : 1 / 2 ^ 13 ≤ G := le_trans hE0 hG
  have hρG : ρ * G ≤ G / 2 ^ 45 := by
    have := mul_le_mul_of_nonneg_right hρ (by linarith only [hGE] : (0 : ℝ) ≤ G)
    linarith only [this]
  have h11 : 1 / 2 ^ 52 * (ρ * G) ≤ 1 / 2 ^ 52 * (G / 2 ^ 45) :=
    mul_le_mul_of_nonneg_left hρG (by norm_num)
  linarith only [h7, es, h9, hvV, hgX, h10, hXV, hGE, h11, hρG]

/-- Halving, of either sign, is exact from `2^-100` up. -/
theorem hcpHalf_exact (m : Mode) {h s : Binary64} (hh : Fin64 h) (hs : Fin64 s)
    (hv : val h = 1 / 2 ∨ val h = -(1 / 2)) (hs1 : (2 : ℝ) ^ (-100 : ℤ) ≤ |val s|)
    (hs2 : |val s| ≤ 2 ^ 140) :
    Fin64 (mul64M m h s) ∧ val (mul64M m h s) = val h * val s := by
  have hh1 : |val h| ≤ 1 := by rcases hv with hv | hv <;> · rw [hv]; norm_num
  have hhs : |val h * val s| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    calc |val h| * |val s| ≤ 1 * 2 ^ 140 := mul_le_mul hh1 hs2 (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by rw [one_mul]; exact h1023
  refine mulM_exact m hh hs hhs ?_
  have hg := hcp_onGrid_half (onGrid_val hs) hs1
  rcases hv with hv | hv
  · rw [hv, mul_comm]; exact hg
  · rw [hv, show -(1 / 2 : ℝ) * val s = -(val s * (1 / 2)) by ring]; exact onGrid_neg hg

/-- **tanh**: `(±em)/(em + 2)` against `±E/(E + 2)`. -/
theorem hcpTanhY_err (m : Mode) {em n : Binary64} (hem : Fin64 em) (hn : Fin64 n) {E ρ σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hnv : val n = σ * val em) (hE0 : 1 / 2 ^ 13 ≤ E)
    (hE1 : E ≤ 2 ^ 130) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2 ^ 45) (h : |val em - E| ≤ ρ * E) :
    Fin64 (div64M m n (add64M m em (f64w wH2))) ∧
      |val (div64M m n (add64M m em (f64w wH2))) - σ * (E / (E + 2))| ≤
        (ρ + 21 / 10 / 2 ^ 52) * (E / (E + 2)) := by
  obtain ⟨f2, v2⟩ := hcpW2
  set X := val em with hXdef
  have hX := abs_le.1 h
  have hρE : ρ * E ≤ E / 2 ^ 45 := by
    have := mul_le_mul_of_nonneg_right hρ (by linarith only [hE0] : (0 : ℝ) ≤ E); linarith only [this]
  have hX0 : 0 ≤ X := by linarith only [hX.1, hρE, hE0]
  have hX1 : X ≤ 2 ^ 131 := by linarith only [hX.2, hρE, hE1]
  have hr1 : |X + val (f64w wH2)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v2, abs_of_nonneg (by linarith only [hX0])]; exact le_trans (by linarith only [hX1]) h1023
  obtain ⟨fd, ed⟩ := addM_err m hem f2 hr1
  rw [two_eta, two_u, v2, ← hXdef, abs_of_nonneg (show (0 : ℝ) ≤ X + 2 by linarith only [hX0])]
    at ed
  set d := add64M m em (f64w wH2)
  obtain ⟨hd0, hdd⟩ := div_dev hX0 (by linarith only [hX0] : (1 : ℝ) ≤ X + 2) ed
  set V := X / (X + 2)
  have hV0 : 0 ≤ V := div_nonneg hX0 (by linarith only [hX0])
  have hXX : V ≤ 1 := (div_le_one (by linarith only [hX0])).2 (by linarith only)
  have hσ1 : |σ| = 1 := by rcases hσ with hσ | hσ <;> · rw [hσ]; norm_num
  have hnd : |val n / val d| = X / val d := by
    rw [hnv, abs_div, abs_mul, abs_of_nonneg hX0, abs_of_pos hd0, hσ1, one_mul]
  have hXd : X / val d ≤ 2 := by
    have := abs_le.1 hdd
    have h2 : (1 / 2 ^ 52 + 4 / 2 ^ 104) * V ≤ V := mul_le_of_le_one_left hV0 (by norm_num)
    linarith only [this.2, h2, hXX]
  have hr2 : |val n / val d| ≤ 2 ^ (1023 : ℤ) := by
    rw [hnd]; exact le_trans (by linarith only [hXd]) h1023
  obtain ⟨fy, ey⟩ := divM_err m hn fd hd0.ne' hr2
  rw [two_eta, two_u, hnd] at ey
  refine ⟨fy, ?_⟩
  -- φ(X) against φ(E)
  have hE0' : 0 < E := by linarith only [hE0]
  have hφ : |V - E / (E + 2)| ≤ ρ * (E / (E + 2)) := by
    have e1 : V - E / (E + 2) = (X - E) * (2 / ((X + 2) * (E + 2))) := by
      simp only [V]; field_simp; ring
    rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ((X + 2) * (E + 2)))]
    have h6 : 2 / ((X + 2) * (E + 2)) ≤ 1 / (E + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hX0, hE0']
    calc |X - E| * (2 / ((X + 2) * (E + 2))) ≤ (ρ * E) * (1 / (E + 2)) :=
          mul_le_mul h h6 (by positivity) (by positivity)
      _ = ρ * (E / (E + 2)) := by ring
  have hyq : val n / val d = σ * (X / val d) := by rw [hnv]; ring
  have e3 : val (div64M m n d) - σ * (E / (E + 2)) =
      (val (div64M m n d) - val n / val d) + σ * ((X / val d - V) + (V - E / (E + 2))) := by
    rw [hyq]; ring
  have h7 : |val (div64M m n d) - σ * (E / (E + 2))| ≤
      |val (div64M m n d) - val n / val d| + (|X / val d - V| + |V - E / (E + 2)|) := by
    rw [e3]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, hσ1, one_mul]; exact abs_add_le _ _
  have h8 : 1 / 2 ^ 52 * (X / val d) ≤ 1 / 2 ^ 52 * (V + (1 / 2 ^ 52 + 4 / 2 ^ 104) * V) := by
    have := abs_le.1 hdd
    exact mul_le_mul_of_nonneg_left (by linarith only [this.2]) (by norm_num)
  have h9 : 1 / 2 ^ 52 * (V + (1 / 2 ^ 52 + 4 / 2 ^ 104) * V) ≤ (1 / 2 ^ 52 + 2 / 2 ^ 104) * V := by
    have : 1 / 2 ^ 52 * (V + (1 / 2 ^ 52 + 4 / 2 ^ 104) * V) =
      (1 / 2 ^ 52 + 1 / 2 ^ 104 + 4 / 2 ^ 156) * V := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by norm_num) hV0
  have hVE : V ≤ E / (E + 2) + ρ * (E / (E + 2)) := by have := abs_le.1 hφ; linarith only [this.2]
  have hφ0 : 1 / 2 ^ 16 ≤ E / (E + 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hE0, hE1]
  have hρφ : ρ * (E / (E + 2)) ≤ E / (E + 2) / 2 ^ 45 := by
    have := mul_le_mul_of_nonneg_right hρ (by linarith only [hφ0] : (0 : ℝ) ≤ E / (E + 2))
    linarith only [this]
  have h10 : (2 / 2 ^ 52 + 6 / 2 ^ 104) * (ρ * (E / (E + 2))) ≤
      (2 / 2 ^ 52 + 6 / 2 ^ 104) * (E / (E + 2) / 2 ^ 45) :=
    mul_le_mul_of_nonneg_left hρφ (by norm_num)
  linarith only [h7, ey, hdd, hφ, h8, h9, hVE, hφ0, h10]

/-- **cosh**: `e + 1/e` against `E + 1/E`, for `E ≥ 1`. -/
theorem hcpCoshS_err (m : Mode) {e : Binary64} (he : Fin64 e) {E ρ : ℝ} (hE0 : 1 + 1 / 2 ^ 13 ≤ E)
    (hE1 : E ≤ 2 ^ 130) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2 ^ 45) (h : |val e - E| ≤ ρ * E) :
    Fin64 (add64M m e (div64M m (f64w wH1) e)) ∧
      |val (add64M m e (div64M m (f64w wH1) e)) - (E + 1 / E)| ≤
        (ρ + 16 / 10 / 2 ^ 52) * (E + 1 / E) := by
  obtain ⟨f1, v1⟩ := hcpW1
  set X := val e with hXdef
  have hX := abs_le.1 h
  have hρE : ρ * E ≤ E / 2 ^ 45 := by
    have := mul_le_mul_of_nonneg_right hρ (by linarith only [hE0] : (0 : ℝ) ≤ E); linarith only [this]
  have hX0 : 1 ≤ X := by linarith only [hX.1, hρE, hE0, hE1]
  have hX1 : X ≤ 2 ^ 131 := by linarith only [hX.2, hρE, hE1]
  have hXp : 0 < X := by linarith only [hX0]
  have hr1 : |val (f64w wH1) / X| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, abs_of_pos (by positivity)]
    have : 1 / X ≤ 2 := (div_le_iff₀ hXp).2 (by linarith only [hX0])
    exact le_trans this (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 140) h1023)
  obtain ⟨fi, ei⟩ := divM_err m f1 he hXp.ne' hr1
  rw [two_eta, two_u, v1, ← hXdef, abs_of_pos (show (0 : ℝ) < 1 / X by positivity)] at ei
  set i := div64M m (f64w wH1) e
  have hiX : 1 / X ≤ 2 := by rw [div_le_iff₀ hXp]; linarith only [hX0]
  have hi2 : |val i| ≤ 3 := by
    have := abs_le.1 ei; rw [abs_le]; constructor <;>
      linarith only [this.1, this.2, hiX, (by positivity : (0 : ℝ) < 1 / X)]
  have hr2 : |X + val i| ≤ 2 ^ (1023 : ℤ) := by
    refine (abs_add_le _ _).trans (le_trans ?_ h1023)
    rw [abs_of_pos hXp]; linarith only [hX1, hi2]
  obtain ⟨fs, es⟩ := addM_err m he fi hr2
  rw [two_eta, two_u, ← hXdef] at es
  refine ⟨fs, ?_⟩
  have hE0' : 0 < E := by linarith only [hE0]
  have hh : |(X + 1 / X) - (E + 1 / E)| ≤ ρ * (E + 1 / E) := by
    have e1 : (X + 1 / X) - (E + 1 / E) = (X - E) * (1 - 1 / (X * E)) := by
      field_simp; ring
    rw [e1, abs_mul]
    have h6 : |1 - 1 / (X * E)| ≤ 1 := by
      rw [abs_le]; constructor
      · have : 0 ≤ 1 / (X * E) := by positivity
        have h7 : 1 / (X * E) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [hX0, hE0]
        linarith only [h7]
      · have : 0 ≤ 1 / (X * E) := by positivity
        linarith only [this]
    have h8 : ρ * E ≤ ρ * (E + 1 / E) := mul_le_mul_of_nonneg_left (by
      have : 0 ≤ 1 / E := by positivity
      linarith only [this]) hρ0
    calc |X - E| * |1 - 1 / (X * E)| ≤ (ρ * E) * 1 :=
          mul_le_mul h h6 (abs_nonneg _) (by positivity)
      _ ≤ ρ * (E + 1 / E) := by linarith only [h8]
  set H := E + 1 / E
  have hH : 1 ≤ H := by have : 0 ≤ 1 / E := by positivity
                        linarith only [this, hE0]
  have hiH : 1 / X ≤ (X + 1 / X) / 2 := by
    have : 1 / X ≤ X := by rw [div_le_iff₀ hXp]; nlinarith only [hX0]
    linarith only [this]
  have h1 : |val (add64M m e i) - H| ≤ |val (add64M m e i) - (X + val i)| + |val i - 1 / X| +
      |(X + 1 / X) - H| := by
    have := abs_sub_le (val (add64M m e i)) (X + val i) H
    have h8 : |X + val i - H| ≤ |val i - 1 / X| + |(X + 1 / X) - H| := by
      rw [show X + val i - H = (val i - 1 / X) + ((X + 1 / X) - H) by ring]; exact abs_add_le _ _
    linarith only [this, h8]
  have hs1 : |X + val i| ≤ (X + 1 / X) + |val i - 1 / X| := by
    have := abs_add_le (X + 1 / X) (val i - 1 / X)
    rw [show X + 1 / X + (val i - 1 / X) = X + val i by ring,
      abs_of_pos (show (0 : ℝ) < X + 1 / X by positivity)] at this
    exact this
  have h2 : 1 / 2 ^ 52 * |X + val i| ≤ 1 / 2 ^ 52 * ((X + 1 / X) + |val i - 1 / X|) :=
    mul_le_mul_of_nonneg_left hs1 (by norm_num)
  have hXH : X + 1 / X ≤ H + ρ * H := by have := abs_le.1 hh; linarith only [this.2]
  have hρH : ρ * H ≤ H / 2 ^ 45 := by
    have := mul_le_mul_of_nonneg_right hρ (by linarith only [hH] : (0 : ℝ) ≤ H)
    linarith only [this]
  have h3 : 1 / 2 ^ 52 * (ρ * H) ≤ 1 / 2 ^ 52 * (H / 2 ^ 45) :=
    mul_le_mul_of_nonneg_left hρH (by norm_num)
  have h4 : 1 / 2 ^ 52 * (1 / X) ≤ 1 / 2 ^ 52 * ((X + 1 / X) / 2) :=
    mul_le_mul_of_nonneg_left hiH (by norm_num)
  have hiX0 : 0 ≤ 1 / X := by positivity
  linarith only [h1, es, ei, hh, h2, hXH, hρH, h3, h4, hH, hiX0]

end Mathri.Sinh
