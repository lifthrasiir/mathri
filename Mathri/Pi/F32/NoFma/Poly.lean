/-
Horner's rule in binary32 without FMA, for the FMA-free kernels of `sinpi` and `cospi`
(`Mathri.Pi.F32.NoFma.Kernel`): each step `fl(fl(s·q) + c)` (`hornerMA`), and its rounding error as
an explicit real function of `S` (`hornerME`), for `0 ≤ S ≤ 1/4` and coefficients of magnitude
at most 8. The odd kernel of `Mathri.Pi.F32.Mod1` uses it too.
-/
module

public import Mathri.IR
public import Mathri.Pi.F32.PolySpec
import Mathri.Sin.OddPolyApprox

@[expose] public section

namespace Mathri.Pi

open Mathri.F32 Mathri.Kernel Mathri.IR FloatLib.Floats

/-! ## Horner's rule with a product and a sum per step -/

/-- `c + s·(d + s·(…))`, coefficients from the lowest degree, each step a product and a sum. -/
def hornerMA (s : Binary32) : Binary32 → List Binary32 → Binary32
  | c, [] => c
  | c, d :: ds => s * hornerMA s d ds + c

/-- A bound on the error of `hornerMA` when `|s - S| ≤ es`: with `D = (|S| + es)·E + es·|Q|` the
error of the exact product, its rounding gives `(1 + u)·D + u·|S·Q| + η`, and the sum's rounding
`(1 + u)` of that plus `u·|S·Q + c| + η`. -/
noncomputable def hornerME (S es : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | c, d :: ds =>
    (1 + u) * ((1 + u) * ((|S| + es) * hornerME S es d ds + es * |hornerR S d ds|) +
      u * |S * hornerR S d ds| + η) + u * |S * hornerR S d ds + c| + η

private theorem u_small : 0 ≤ u ∧ u ≤ 1 / 1000 := ⟨by positivity, by rw [u_eq]; norm_num⟩
private theorem η_small : 0 ≤ η ∧ η ≤ 1 / 1000 := ⟨by positivity, by rw [η_eq]; norm_num⟩
private theorem le_two_127 : (13 : ℝ) ≤ 2 ^ (127 : ℤ) := by rw [two_127]; norm_num

/-- The error of one step `fl(fl(s·q) + c)`, on real numbers. -/
private theorem step_real {s S es q Q E c m y U H : ℝ} (hU : 0 ≤ U ∧ U ≤ 1 / 1000)
    (hH : 0 ≤ H ∧ H ≤ 1 / 1000) (hS0 : 0 ≤ S) (hS1 : S ≤ 1 / 4) (hes0 : 0 ≤ es)
    (hes1 : es ≤ 1 / 1000) (hes : |s - S| ≤ es) (he : |q - Q| ≤ E) (hR : |Q| ≤ 16) (hE0 : 0 ≤ E)
    (hE1 : E ≤ 1) (hc : |c| ≤ 8) (hm : |m - s * q| ≤ U * |s * q| + H)
    (hy : |y - (m + c)| ≤ U * |m + c| + H) :
    |y - (S * Q + c)| ≤
        (1 + U) * ((1 + U) * ((|S| + es) * E + es * |Q|) + U * |S * Q| + H) + U * |S * Q + c| + H ∧
      |S * Q + c| ≤ 16 ∧
      0 ≤ (1 + U) * ((1 + U) * ((|S| + es) * E + es * |Q|) + U * |S * Q| + H) + U * |S * Q + c| + H ∧
      (1 + U) * ((1 + U) * ((|S| + es) * E + es * |Q|) + U * |S * Q| + H) + U * |S * Q + c| + H ≤ 1 ∧
      |s * q| ≤ 5 ∧ |m + c| ≤ 13 := by
  obtain ⟨hU0, hU1⟩ := hU
  obtain ⟨hH0, hH1⟩ := hH
  rw [abs_of_nonneg hS0]
  have hsS : |s| ≤ S + es := by
    have := abs_sub_abs_le_abs_sub s S; rw [abs_of_nonneg hS0] at this; linarith only [this, hes]
  have hQ0 := abs_nonneg Q
  have hD : |s * q - S * Q| ≤ (S + es) * E + es * |Q| := by
    rw [show s * q - S * Q = s * (q - Q) + (s - S) * Q by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hsS he (abs_nonneg _) (by linarith only [hS0, hes0]))
      (mul_le_mul_of_nonneg_right hes hQ0)
  have hD1 : (S + es) * E + es * |Q| ≤ 3 / 10 := by
    have h1 : (S + es) * E ≤ (1 / 4 + 1 / 1000) * 1 :=
      mul_le_mul (by linarith only [hS1, hes1]) hE1 hE0 (by norm_num)
    have h2 : es * |Q| ≤ 1 / 1000 * 16 := mul_le_mul hes1 hR hQ0 (by norm_num)
    linarith only [h1, h2]
  have hD0 : 0 ≤ (S + es) * E + es * |Q| := by positivity
  have hSQ : |S * Q| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg hS0]
    have := mul_le_mul hS1 hR hQ0 (by norm_num); linarith only [this]
  have hsq : |s * q| ≤ |S * Q| + ((S + es) * E + es * |Q|) := by
    have := abs_sub_abs_le_abs_sub (s * q) (S * Q); linarith only [this, hD]
  have hm' : |m - S * Q| ≤ (1 + U) * ((S + es) * E + es * |Q|) + U * |S * Q| + H := by
    have h1 := abs_sub_le m (s * q) (S * Q)
    have h2 := mul_le_mul_of_nonneg_left hsq hU0
    linarith only [h1, h2, hm, hD]
  have hD2 : (1 + U) * ((S + es) * E + es * |Q|) + U * |S * Q| + H ≤ 1 / 3 := by
    have h1 : (1 + U) * ((S + es) * E + es * |Q|) ≤ (1 + 1 / 1000) * (3 / 10) :=
      mul_le_mul (by linarith only [hU1]) hD1 hD0 (by linarith only [hU0])
    have h2 : U * |S * Q| ≤ 1 / 1000 * 4 := mul_le_mul hU1 hSQ (abs_nonneg _) (by norm_num)
    linarith only [h1, h2, hH1]
  have hD20 : 0 ≤ (1 + U) * ((S + es) * E + es * |Q|) + U * |S * Q| + H := by positivity
  have hSQc : |S * Q + c| ≤ 12 := (abs_add_le _ _).trans (by linarith only [hSQ, hc])
  have hmc : |m + c| ≤ |S * Q + c| + ((1 + U) * ((S + es) * E + es * |Q|) + U * |S * Q| + H) := by
    have := abs_sub_abs_le_abs_sub (m + c) (S * Q + c)
    rw [show m + c - (S * Q + c) = m - S * Q by ring] at this
    linarith only [this, hm']
  have hy' := mul_le_mul_of_nonneg_left hmc hU0
  have hfin : (1 + U) * ((1 + U) * ((S + es) * E + es * |Q|) + U * |S * Q| + H) +
      U * |S * Q + c| + H ≤ 1 := by
    have h1 : (1 + U) * ((1 + U) * ((S + es) * E + es * |Q|) + U * |S * Q| + H) ≤
        (1 + 1 / 1000) * (1 / 3) := mul_le_mul (by linarith only [hU1]) hD2 hD20 (by linarith only [hU0])
    have h2 : U * |S * Q + c| ≤ 1 / 1000 * 12 := mul_le_mul hU1 hSQc (abs_nonneg _) (by norm_num)
    linarith only [h1, h2, hH1]
  refine ⟨?_, by linarith only [hSQc], by positivity, hfin, by linarith only [hsq, hSQ, hD1], by
    linarith only [hmc, hSQc, hD2]⟩
  have h1 := abs_sub_le y (m + c) (S * Q + c)
  rw [show m + c - (S * Q + c) = m - S * Q by ring] at h1
  linarith only [h1, hy, hy', hm']

/-- **Horner's rule with a product and a sum per step**, on `0 ≤ S ≤ 1/4` with coefficients of
magnitude at most 8: finite, within `hornerME` of its exact value, which stays below 16, with an
error bound in `[0, 1]`. -/
theorem hornerMA_spec (s : Binary32) {S es : ℝ} (hs : Fin32 s) (hes : |val s - S| ≤ es)
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1 / 4) (hes0 : 0 ≤ es) (hes1 : es ≤ 1 / 1000) :
    ∀ (c : Binary32) (cs : List Binary32), Fin32 c → (∀ d ∈ cs, Fin32 d) → |val c| ≤ 8 →
      (∀ d ∈ cs, |val d| ≤ 8) →
      Fin32 (hornerMA s c cs) ∧
        |val (hornerMA s c cs) - hornerR S (val c) (cs.map val)| ≤
          hornerME S es (val c) (cs.map val) ∧
        |hornerR S (val c) (cs.map val)| ≤ 16 ∧ 0 ≤ hornerME S es (val c) (cs.map val) ∧
        hornerME S es (val c) (cs.map val) ≤ 1
  | c, [], hc, _, hc8, _ => by
    simp only [hornerMA, hornerR, hornerME, List.map_nil, sub_self, abs_zero]
    exact ⟨hc, le_rfl, by linarith only [hc8], le_rfl, by norm_num⟩
  | c, d :: ds, hc, hcs, hc8, hcs8 => by
    obtain ⟨hq, he, hR, hE0, hE1⟩ := hornerMA_spec s hs hes hS0 hS1 hes0 hes1 d ds
      (hcs d (by simp)) (fun e he => hcs e (by simp [he])) (hcs8 d (by simp))
      (fun e he => hcs8 e (by simp [he]))
    simp only [List.map_cons, hornerMA, hornerR, hornerME]
    generalize hornerMA s d ds = q at hq he
    generalize hornerR S (val d) (ds.map val) = Q at he hR ⊢
    generalize hornerME S es (val d) (ds.map val) = E at he hE0 hE1 ⊢
    -- the bounds hold for any roundings of the right size: first get the finiteness
    have hpre := step_real (m := val s * val q) (y := val s * val q + val c) u_small η_small hS0
      hS1 hes0 hes1 hes he hR hE0 hE1 hc8 (by rw [sub_self, abs_zero]; positivity)
      (by rw [sub_self, abs_zero]; positivity)
    have hmf : Fin32 (s * q) := mul_fin hs hq (hpre.2.2.2.2.1.trans (by linarith only [le_two_127]))
    have hm := mul_err hmf
    have hpre2 := step_real (m := val (s * q)) (y := val (s * q) + val c) u_small η_small hS0
      hS1 hes0 hes1 hes he hR hE0 hE1 hc8 hm (by rw [sub_self, abs_zero]; positivity)
    have hyf : Fin32 (s * q + c) := add_fin hmf hc (hpre2.2.2.2.2.2.trans le_two_127)
    have hy : |val (s * q + c) - (val (s * q) + val c)| ≤ u * |val (s * q) + val c| + η := by
      rw [add_val hyf]; exact round_err _
    obtain ⟨h1, h2, h3, h4, -, -⟩ := step_real u_small η_small hS0 hS1 hes0 hes1 hes he hR hE0
      hE1 hc8 hm hy
    exact ⟨hyf, h1, h2, h3, h4⟩

/-- Horner at `s = 0` gives its constant term. -/
theorem hornerMA_zero {s : Binary32} (hs : Fin32 s) (h0 : val s = 0) :
    ∀ (c : Binary32) (cs : List Binary32), Fin32 c → (∀ d ∈ cs, Fin32 d) → |val c| ≤ 8 →
      (∀ d ∈ cs, |val d| ≤ 8) → Fin32 (hornerMA s c cs) ∧ val (hornerMA s c cs) = val c
  | c, [], hc, _, _, _ => ⟨hc, rfl⟩
  | c, d :: ds, hc, hcs, hc8, hcs8 => by
    obtain ⟨hq, -⟩ := hornerMA_zero hs h0 d ds (hcs d (by simp)) (fun e he => hcs e (by simp [he]))
      (hcs8 d (by simp)) (fun e he => hcs8 e (by simp [he]))
    obtain ⟨hm, hmv⟩ := mul_zero_val32 hs hq h0
    have hf : Fin32 (s * hornerMA s d ds + c) := add_fin hm hc (by
      rw [hmv, zero_add]; exact hc8.trans (by linarith only [le_two_127]))
    refine ⟨hf, ?_⟩
    show val (s * hornerMA s d ds + c) = val c
    rw [add_val hf, hmv, zero_add, roundAt_of_onGrid (onGrid_val hc)]

/-- `hornerMA` in `s` (variable 0), from the coefficient words, lowest degree first. -/
def hornerMAIR {Γ : List Ty} : Nat → List Nat → Exp (.f32 :: Γ) .f32
  | c, [] => .f32 c
  | c, d :: ds => .add (.mul (v# 0) (hornerMAIR d ds)) (.f32 c)

theorem hornerMAIR_eval {Γ : List Ty} (pool : Nat → Binary32) (s : Binary32) (ρ : Env Γ) :
    ∀ (c : Nat) (cs : List Nat),
      (hornerMAIR c cs).evalP pool (.cons s ρ) = hornerMA s (pool c) (cs.map pool)
  | _, [] => rfl
  | c, d :: ds => by
    simp only [hornerMAIR, Exp.evalP, Env.get, hornerMA, List.map_cons]
    rw [hornerMAIR_eval pool s ρ d ds]

end Mathri.Pi
