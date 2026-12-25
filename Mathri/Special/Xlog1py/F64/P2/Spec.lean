/-
**The binary64 `xlog1py` is within 4 ulp** (`xlog1py_spec`): `x·L` with `L = log1p(y)` within one ulp, and
`L = y` for `|y| < 2^-54` (`lnIR`): one ulp of a subnormal `log1p(y)` times a large `x` would be too much.
-/
module

public import Mathri.Special.Xlog1py.Spec
public import Mathri.Special.F64.XLogSpec
public import Mathri.Log1p.Spec
import Mathri.Special.F64.UlpRel

@[expose] public section

namespace Mathri.Special.Xlog1py.F64

open Mathri.IR Mathri.F64 Mathri.F64.XLog FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^-1000 ≤ |v|` from `2^-60 ≤ |v|`. -/
private theorem norm_of {v : ℝ} (h : 1 / 2 ^ 60 ≤ |v|) : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v| := by
  refine le_trans ?_ h
  rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The words of `2^-54` and `-2^-54`. -/
def wP54 : Nat := 0x3c90000000000000
def wM54 : Nat := 0xbc90000000000000

/-- `log1p(y)` on `[y]`, `y` itself near 0, around the body `l` of a binary64 `log1p`; `nm` is its C
name. -/
def lnIR (nm : String) (l : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.lt64 (v# 0) (.f64 wP54))
    (.ite (.lt64 (.f64 wM54) (v# 0)) (v# 0) (.call (ps := [.f64]) nm .hot l (.tcons (v# 0) .tnil)))
    (.call (ps := [.f64]) nm .hot l (.tcons (v# 0) .tnil))

private theorem lnIR_eval (nm : String) (l : Fn1D) (y : Binary64) :
    (lnIR nm l.body).eval (.cons y .nil) =
      if decide (y < d64 wP54) then (if decide (d64 wM54 < y) then y else l.run y) else l.run y := rfl

/-- `log(1 + t)` between `t - 2t²` and `t`, for `|t| ≤ 1/2`. -/
private theorem log1p_near {t : ℝ} (h : |t| ≤ 1 / 2) :
    t - 2 * t ^ 2 ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have p : 0 < 1 + t := by linarith only [h1]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos p
    refine le_trans ?_ this
    have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
    rw [e, le_div_iff₀ p]
    have := mul_nonneg (sq_nonneg t) (by linarith only [h1] : 0 ≤ 1 + 2 * t)
    linarith only [this]
  · have := Real.log_le_sub_one_of_pos p; linarith only [this]

private theorem log1p_ge {t : ℝ} (h0 : -1 < t) (h : 1 / 2 ^ 54 ≤ |t|) :
    1 / 2 ^ 60 ≤ |Real.log (1 + t)| := by
  have p : 0 < 1 + t := by linarith only [h0]
  rcases le_total 0 t with k | k
  · rw [abs_of_nonneg k] at h
    have m : (1 : ℝ) / 2 ^ 54 - 2 * (1 / 2 ^ 54) ^ 2 ≤ Real.log (1 + 1 / 2 ^ 54) :=
      (log1p_near (by rw [abs_of_pos (by positivity)]; norm_num)).1
    have m2 := Real.log_le_log (by positivity) (by linarith only [h] : (1 : ℝ) + 1 / 2 ^ 54 ≤ 1 + t)
    refine le_trans ?_ ((m.trans m2).trans (le_abs_self _))
    norm_num
  · rw [abs_of_nonpos k] at h
    have := Real.log_le_sub_one_of_pos p
    refine le_trans ?_ (neg_abs_le _ |> neg_le.1 |> le_trans (le_refl _))
    linarith only [this, h]

private theorem isLog (nm : String) {l : Fn1D} (h : Log1p.Log1pSpec64 l.run 0) :
    IsLog (fun y => (lnIR nm l.body).eval (.cons y .nil)) lg (-1) := by
  intro y fy hy
  dsimp only
  rw [lnIR_eval]
  obtain ⟨f1, v1⟩ := of_decodes (w := wP54) (q := 1 / 2 ^ 54) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wM54) (q := -(1 / 2 ^ 54)) (by decide +kernel)
  push_cast at v1 v2
  have v1' : val (d64 wP54) = 1 / 2 ^ 54 := v1
  have v2' : val (d64 wM54) = -(1 / 2 ^ 54) := v2
  have main : 1 / 2 ^ 54 ≤ |val y| → Fin64 (l.run y) ∧
      |val (l.run y) - lg (val y)| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 52 * |lg (val y)| := fun k => by
    obtain ⟨f, e⟩ := h.1 y fy hy
    refine ⟨f, ?_⟩
    rw [zpow_zero, one_mul] at e
    have := ulp_le_rel_mul (norm_of (log1p_ge hy k))
    unfold lg
    linarith only [e, this, abs_nonneg (Real.log (1 + val y))]
  by_cases h1 : y < d64 wP54
  · have h1' := (lt_iff fy f1).1 h1
    rw [v1'] at h1'
    rw [ite_eq_left (decide_eq_true h1)]
    by_cases h2 : d64 wM54 < y
    · have h2' := (lt_iff f2 fy).1 h2
      rw [v2'] at h2'
      rw [ite_eq_left (decide_eq_true h2)]
      refine ⟨fy, ?_⟩
      have ha : |val y| ≤ 1 / 2 ^ 54 := abs_le.2 ⟨h2'.le, h1'.le⟩
      obtain ⟨m1, m2⟩ := log1p_near (ha.trans (by norm_num))
      have s1 : val y ^ 2 ≤ 1 / 2 ^ 54 * |val y| := by
        rw [← sq_abs, pow_two]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      unfold lg
      have e1 : |val y - Real.log (1 + val y)| ≤ 1 / 2 ^ 53 * |val y| := by
        rw [abs_of_nonneg (by linarith only [m2])]; linarith only [m1, s1]
      have := abs_sub_abs_le_abs_sub (val y) (Real.log (1 + val y))
      linarith only [e1, this, abs_nonneg (val y)]
    · have h2' := not_lt.1 (fun j => h2 ((lt_iff f2 fy).2 j))
      rw [v2'] at h2'
      rw [ite_eq_right (fun j => h2 (of_decide_eq_true j))]
      exact main (le_trans (by linarith only [h2']) (neg_abs_le _ |> neg_le.1))
  · have h1' := not_lt.1 (fun j => h1 ((lt_iff fy f1).2 j))
    rw [v1'] at h1'
    rw [ite_eq_right (fun j => h1 (of_decide_eq_true j))]
    exact main (h1'.trans (le_abs_self _))

/-- **The binary64 `xlog1py`**, around a binary64 `log1p` within one ulp. -/
theorem xlog1py_spec (nm sfx : String) {l : Fn1D} (h : Log1p.Log1pSpec64 l.run 0) (name : String) :
    Xlog1pySpec64 (xlFn "xlog1py" sfx 0xbff0000000000000 0 (lnIR nm l.body) name).run 2 :=
  xlFn_spec _ _
    (by have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel); exact_mod_cast this)
    (by have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this)
    (by norm_num) (isLog nm h) _

end Mathri.Special.Xlog1py.F64
