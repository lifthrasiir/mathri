/-
The certified polynomials for the rows in `u` of the kernels of `erf⁻¹` (`Mathri.Special.Erfinv.F32.Row.Fn`,
`Mathri.Special.Erfinv.F64.Row.Fn`), as checks on rationals that a generated certificate decides
(`Mathri.Special.Erfinv.Cert`): `UCell`, a polynomial `Q` for `erfc⁻¹ (c - v)` on `|v| ≤ r`, by `lin_ode`,
anchored at `v = r` like `Mathri.Special.Erfinv.TCell`. The rows themselves are compared with it in the
kernels' `Table`.
-/
module

public import Mathri.Special.Erfinv.Check

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.Real FloatLib.Numerics

/-- An inequality of rationals, among the reals. -/
local macro "qreal " h:term : tactic =>
  `(tactic| (have h' := (Rat.cast_le (K := ℝ)).2 $h; push_cast at h' ⊢; linarith only [h']))

/-- A cell of the tail in `u = c - v`. The other fields are those of `TCell`. -/
structure UCell where
  c : ℚ
  r : ℚ
  Q : List ℚ
  c0 : ℚ
  ρ : ℚ
  X : List ℚ
  n : ℕ
  N : ℕ
  k : ℕ
  ε : ℚ
  a : ℚ
  b : ℚ
  L : ℚ

namespace UCell

/-- `Q(r)`. -/
def y (e : UCell) : ℚ := pe e.Q e.r
/-- `e^(-Q(r)²)`: a center and a radius. -/
def ez (e : UCell) : ℚ × ℚ := enclMidK e.k (Enclosure.expGrid (-e.y ^ 2) e.n)
/-- `2/√π`. -/
def K (e : UCell) : ℚ × ℚ := enclMidK e.k (erfK0Encl e.n)

/-- The checks. -/
def ok (e : UCell) : Bool :=
  let E := e.ez
  let K := e.K
  let x := pe e.X (e.y - e.c0)
  let d := pe (pder e.Q) e.r
  let m := plow (pder e.Q) e.r
  let s := e.c - e.r
  decide (0 < e.r) && decide (0 < s) && decide (2 * e.r ≤ s) && decide (e.c + e.r ≤ 7 / 10) &&
  decide (0 < m) && decide (2 * e.r * pabs (odeD e.Q 0) e.r ≤ e.L * m) &&
  decide (e.b ≤ 1 / 2) && decide (e.L ≤ 1 / 4) && decide (e.a + (e.b + 5 * e.L) ≤ 1 / 4) &&
  decide (0 < e.N) && decide (0 < e.c0 - e.ρ) && decide (|e.y - e.c0| ≤ e.ρ) &&
  decide (erfcxChk e.c0 e.ρ e.X e.n e.N e.k 1 ≤ e.ε) &&
  decide (|x * E.1 - s| + e.ε * (|E.1| + E.2) + |x| * E.2 ≤ e.a * s) &&
  decide (|K.1 * d * E.1 - 1| + K.2 * |d| * (|E.1| + E.2) + |K.1 * d| * E.2 ≤ e.b)

end UCell

private theorem prod_near {x X e E ex ee t : ℝ} (hx : |x - X| ≤ ex) (he : |e - E| ≤ ee) :
    |x * e - t| ≤ |X * E - t| + ex * (|E| + ee) + |X| * ee := by
  have e0 : x * e - t = (X * E - t) + (x - X) * e + X * (e - E) := by ring
  have h1 : |e| ≤ |E| + ee := by have := abs_sub_abs_le_abs_sub e E; linarith only [this, he]
  have h2 : |(x - X) * e| ≤ ex * (|E| + ee) := by
    rw [abs_mul]; exact mul_le_mul hx h1 (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h3 : |X * (e - E)| ≤ |X| * ee := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  rw [e0]
  have h4 := abs_add_le ((X * E - t) + (x - X) * e) (X * (e - E))
  have h5 := abs_add_le (X * E - t) ((x - X) * e)
  linarith only [h2, h3, h4, h5]

/-- **A checked cell of the tail in `u`.** -/
theorem UCell.spec {e : UCell} (h : e.ok = true) {v : ℝ} (hv : |v| ≤ e.r) :
    |pv e.Q v - erfcInv (e.c - v)| ≤ 4 * (e.a + (e.b + 5 * e.L) : ℚ) := by
  simp only [UCell.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hs⟩, hrs⟩, h7⟩, hm⟩, hL⟩, hb⟩, hL1⟩, haw⟩, hN⟩, hcρ⟩, hyc⟩, hchk⟩, ha⟩,
    hbb⟩ := h
  have hr' : (0 : ℝ) < e.r := by exact_mod_cast hr
  have hE : |Real.exp (-(e.y : ℝ) ^ 2) - e.ez.1| ≤ e.ez.2 := by
    have := abs_sub_enclMidK e.k ((Enclosure.converges_expGrid (-e.y ^ 2)).contains e.n)
    push_cast at this; exact this
  have hK : |2 / √Real.pi - e.K.1| ≤ e.K.2 := abs_sub_enclMidK e.k (erfK0Encl_contains e.n)
  have hy : pv e.Q e.r = (e.y : ℝ) := pv_pe _ _
  have hX : |erfcx e.y - (pe e.X (e.y - e.c0) : ℝ)| ≤ e.ε := by
    have h := abs_sub_erfcx_le_chk hcρ (P := e.X) (n := e.n) (k := e.k) hN Nat.one_pos
      (h := ((e.y - e.c0 : ℚ) : ℝ)) (by exact_mod_cast hyc)
    rw [pv_pe, show (e.c0 : ℝ) + ((e.y - e.c0 : ℚ) : ℝ) = e.y by push_cast; ring] at h
    rw [abs_sub_comm]
    exact h.trans (by exact_mod_cast hchk)
  have hanchor : |erfc (pv e.Q e.r) - (e.c - e.r)| ≤ e.a * (e.c - e.r) := by
    have e1 : erfc (pv e.Q e.r) = erfcx e.y * Real.exp (-(e.y : ℝ) ^ 2) := by
      rw [hy, erfcx, mul_comm (Real.exp _) (erfc _), mul_assoc, ← Real.exp_add,
        show (e.y : ℝ) ^ 2 + -(e.y : ℝ) ^ 2 = 0 by ring, Real.exp_zero, mul_one]
    rw [e1]
    refine (prod_near hX hE).trans ?_
    have := (Rat.cast_le (K := ℝ)).2 ha
    push_cast at this; exact this
  have hweight : |weight e.Q 0 (2 / √Real.pi) 0 e.r - 1| ≤ e.b := by
    have hd : pv (pder e.Q) e.r = (pe (pder e.Q) e.r : ℝ) := pv_pe _ _
    have e1 : weight e.Q 0 (2 / √Real.pi) 0 e.r =
        (2 / √Real.pi * ((pe (pder e.Q) e.r : ℚ) : ℝ)) * Real.exp (-(e.y : ℝ) ^ 2) := by
      unfold weight
      rw [hd, hy, show ((0 : ℚ) : ℝ) * e.r + 0 - (e.y : ℝ) ^ 2 = -(e.y : ℝ) ^ 2 by push_cast; ring]
    rw [e1]
    set d : ℚ := pe (pder e.Q) e.r
    have hKd : |2 / √Real.pi * (d : ℝ) - e.K.1 * d| ≤ e.K.2 * |(d : ℝ)| := by
      rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)
    refine (prod_near hKd hE).trans ?_
    have := (Rat.cast_le (K := ℝ)).2 hbb
    push_cast at this; exact this
  have hm' : (0 : ℝ) < plow (pder e.Q) e.r := by exact_mod_cast hm
  have hδ : (0 : ℝ) ≤ pabs (odeD e.Q 0) e.r := by exact_mod_cast pabs_nonneg hr.le _
  have hL' : 2 * (e.r : ℝ) * ((pabs (odeD e.Q 0) e.r : ℝ) / plow (pder e.Q) e.r) ≤ e.L := by
    rw [← mul_div_assoc, div_le_iff₀ hm']; exact_mod_cast hL
  have hW : ∀ v : ℝ, |v| ≤ e.r → |weight e.Q 0 (2 / √Real.pi) 0 v - 1| ≤ e.b + 5 * e.L := fun v hv =>
    weight_near (by positivity) hm' hδ (fun v hv => abs_pv_le hv _) (fun v hv => plow_le hv _)
      (y := e.r) (by rw [abs_of_pos hr']) hweight (by qreal hb) hL' (by qreal hL1) hv
  have h := lin_ode (c := e.c) (r := e.r) (a := e.a) (w := e.b + 5 * e.L)
    (by exact_mod_cast hs) (by qreal hrs) (by qreal h7) hW hanchor (by qreal haw) hv
  refine h.trans (le_of_eq ?_)
  push_cast; ring

end Mathri.Special.Erfinv
