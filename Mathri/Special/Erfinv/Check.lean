/-
The polynomials of the inverse of `erf` as checks on rationals, which a generated certificate
decides (`Mathri.Special.Erfinv.Cert`), on the differential equation of `Mathri.Special.Erfinv.Ode`:

* `TCell`: a polynomial `P` for `erfc⁻¹ (e^(-κ·(C + v)))` on `|v| ≤ r`, anchored at `v = r` by an
  enclosure of `erfcx` (`Mathri.Real.erfcxChk`, around a short center `c`) and one of `exp`;
* `CCell`: an odd polynomial `t·R(t²)` for `erf⁻¹ t` on `|t| ≤ r`, anchored at `0`.
-/
module

public import Mathri.Special.Erfinv.Ode
public import Mathri.Real.ErfcxChk

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.Real FloatLib.Numerics

/-- An inequality of rationals, among the reals. -/
local macro "qreal " h:term : tactic =>
  `(tactic| (have h' := (Rat.cast_le (K := ℝ)).2 $h; push_cast at h' ⊢; linarith only [h']))

/-- The value of a polynomial at a rational. -/
def pe : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, x => c + x * pe cs x

theorem pv_pe (x : ℚ) : ∀ p : List ℚ, pv p x = pe p x
  | [] => by simp [pe]
  | c :: cs => by simp only [pv_cons, pe, pv_pe x cs]; push_cast; ring

/-- A lower bound of a polynomial on `|v| ≤ r`: its constant term minus the others. -/
def plow (p : List ℚ) (r : ℚ) : ℚ := p.headD 0 - r * pabs p.tail r

theorem plow_le {r : ℚ} {v : ℝ} (hv : |v| ≤ r) : ∀ p : List ℚ, (plow p r : ℝ) ≤ pv p v
  | [] => by simp [plow, pabs]
  | c :: cs => by
    have h := abs_pv_le hv cs
    have hr : (0 : ℝ) ≤ r := (abs_nonneg v).trans hv
    have h1 : |v * pv cs v| ≤ r * pabs cs r := by
      rw [abs_mul]; exact mul_le_mul hv h (abs_nonneg _) hr
    simp only [plow, pv_cons, List.headD_cons, List.tail_cons]; push_cast
    linarith only [(abs_le.1 h1).1]

/-! ## The tail -/

/-- A cell of the tail: `κ`, `C`, `r`, the polynomial, and the parameters of the enclosures: the
center `c` and the polynomial `X` of `erfcx` near `P(r)`, their radius `ρ`, the precisions, and the
bounds `a` (of the anchor), `b` (of the weight there), `L` (of its variation). -/
structure TCell where
  κ : ℚ
  C : ℚ
  r : ℚ
  P : List ℚ
  c : ℚ
  ρ : ℚ
  X : List ℚ
  n : ℕ
  N : ℕ
  k : ℕ
  ε : ℚ
  a : ℚ
  b : ℚ
  L : ℚ

namespace TCell

/-- `P(r)`. -/
def y (e : TCell) : ℚ := pe e.P e.r
/-- `κ·(C + r) - P(r)²`. -/
def z (e : TCell) : ℚ := e.κ * (e.C + e.r) - e.y ^ 2
/-- `e^z`: a centre and a radius. -/
def ez (e : TCell) : ℚ × ℚ := enclMidK e.k (Enclosure.expGrid e.z e.n)
/-- `2/√π`. -/
def K (e : TCell) : ℚ × ℚ := enclMidK e.k (erfK0Encl e.n)

/-- The checks but that of the anchor. -/
def okD (e : TCell) : Bool :=
  decide (0 < e.κ) && decide (0 < e.r) && decide (1 / 2 ≤ e.κ * (e.C - e.r)) &&
  decide (0 < plow (pder e.P) e.r) &&
  decide (2 * e.r * pabs (odeD e.P e.κ) e.r ≤ e.L * plow (pder e.P) e.r) &&
  decide (e.b ≤ 1 / 2) && decide (e.L ≤ 1 / 4) && decide (e.a + (e.b + 5 * e.L) ≤ 1 / 4)

/-- The checks of the anchor. -/
def okA (e : TCell) : Bool :=
  let E := e.ez
  let K := e.K
  let x := pe e.X (e.y - e.c)
  let d := pe (pder e.P) e.r / e.κ
  decide (0 < e.N) && decide (0 < e.c - e.ρ) && decide (|e.y - e.c| ≤ e.ρ) &&
  decide (erfcxChk e.c e.ρ e.X e.n e.N e.k 1 ≤ e.ε) &&
  decide (|x * E.1 - 1| + e.ε * (|E.1| + E.2) + |x| * E.2 ≤ e.a) &&
  decide (|K.1 * d * E.1 - 1| + K.2 * |d| * (|E.1| + E.2) + |K.1 * d| * E.2 ≤ e.b)

end TCell

private theorem prod_near {x X e E ex ee : ℝ} (hx : |x - X| ≤ ex) (he : |e - E| ≤ ee) :
    |x * e - 1| ≤ |X * E - 1| + ex * (|E| + ee) + |X| * ee := by
  have e0 : x * e - 1 = (X * E - 1) + (x - X) * e + X * (e - E) := by ring
  have h1 : |e| ≤ |E| + ee := by have := abs_sub_abs_le_abs_sub e E; linarith only [this, he]
  have h2 : |(x - X) * e| ≤ ex * (|E| + ee) := by
    rw [abs_mul]; exact mul_le_mul hx h1 (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h3 : |X * (e - E)| ≤ |X| * ee := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  rw [e0]
  have := abs_add_le ((X * E - 1) + (x - X) * e) (X * (e - E))
  have := abs_add_le (X * E - 1) ((x - X) * e)
  linarith

/-- **A checked cell of the tail.** -/
theorem TCell.spec {e : TCell} (hD : e.okD = true) (hA : e.okA = true) {v : ℝ} (hv : |v| ≤ e.r) :
    |pv e.P v - erfcInv (Real.exp (-(e.κ * (e.C + v))))| ≤ 4 * (e.a + (e.b + 5 * e.L) : ℚ) := by
  simp only [TCell.okD, Bool.and_eq_true, decide_eq_true_eq] at hD
  obtain ⟨⟨⟨⟨⟨⟨⟨hκ, hr⟩, hC⟩, hm⟩, hL⟩, hb⟩, hL1⟩, haw⟩ := hD
  simp only [TCell.okA, Bool.and_eq_true, decide_eq_true_eq] at hA
  obtain ⟨⟨⟨⟨⟨hN, hcρ⟩, hyc⟩, hchk⟩, ha⟩, hbb⟩ := hA
  have hκ' : (0 : ℝ) < e.κ := by exact_mod_cast hκ
  have hr' : (0 : ℝ) < e.r := by exact_mod_cast hr
  have hE : |Real.exp (e.z : ℝ) - e.ez.1| ≤ e.ez.2 :=
    abs_sub_enclMidK e.k ((Enclosure.converges_expGrid e.z).contains e.n)
  have hK : |2 / √Real.pi - e.K.1| ≤ e.K.2 := abs_sub_enclMidK e.k (erfK0Encl_contains e.n)
  have hy : pv e.P e.r = (e.y : ℝ) := pv_pe _ _
  have hz : (e.z : ℝ) = e.κ * (e.C + e.r) - (e.y : ℝ) ^ 2 := by unfold TCell.z; push_cast; ring
  -- `erfcx` at `P(r)`
  have hX : |erfcx e.y - (pe e.X (e.y - e.c) : ℝ)| ≤ e.ε := by
    have h := abs_sub_erfcx_le_chk hcρ (P := e.X) (n := e.n) (k := e.k) hN Nat.one_pos
      (h := ((e.y - e.c : ℚ) : ℝ)) (by exact_mod_cast hyc)
    rw [pv_pe, show (e.c : ℝ) + ((e.y - e.c : ℚ) : ℝ) = e.y by push_cast; ring] at h
    rw [abs_sub_comm]
    exact h.trans (by exact_mod_cast hchk)
  have hanchor : |erfc (pv e.P e.r) * Real.exp (e.κ * (e.C + e.r)) - 1| ≤ e.a := by
    have e1 : erfc (pv e.P e.r) * Real.exp (e.κ * (e.C + e.r)) = erfcx e.y * Real.exp (e.z : ℝ) := by
      rw [hy, hz, erfcx, mul_comm (Real.exp _) (erfc _), mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [e1]
    refine (prod_near hX hE).trans ?_
    have := (Rat.cast_le (K := ℝ)).2 ha
    push_cast at this; exact this
  have hweight : |weight e.P e.κ (2 / √Real.pi / e.κ) (e.κ * e.C) e.r - 1| ≤ e.b := by
    have hd : pv (pder e.P) e.r = (pe (pder e.P) e.r : ℝ) := pv_pe _ _
    have e1 : weight e.P e.κ (2 / √Real.pi / e.κ) (e.κ * e.C) e.r =
        (2 / √Real.pi * ((pe (pder e.P) e.r / e.κ : ℚ) : ℝ)) * Real.exp (e.z : ℝ) := by
      unfold weight
      rw [hd, hy, hz, show (e.κ : ℝ) * (e.C + e.r) - (e.y : ℝ) ^ 2 = e.κ * e.r + e.κ * e.C - (e.y : ℝ) ^ 2 by ring]
      push_cast; ring
    rw [e1]
    set d : ℚ := pe (pder e.P) e.r / e.κ
    have hKd : |2 / √Real.pi * (d : ℝ) - e.K.1 * d| ≤ e.K.2 * |(d : ℝ)| := by
      rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)
    refine (prod_near hKd hE).trans ?_
    have := (Rat.cast_le (K := ℝ)).2 hbb
    push_cast at this; exact this
  have hm' : (0 : ℝ) < plow (pder e.P) e.r := by exact_mod_cast hm
  have hδ : (0 : ℝ) ≤ pabs (odeD e.P e.κ) e.r := by exact_mod_cast pabs_nonneg hr.le _
  have hL' : 2 * (e.r : ℝ) * ((pabs (odeD e.P e.κ) e.r : ℝ) / plow (pder e.P) e.r) ≤ e.L := by
    rw [← mul_div_assoc, div_le_iff₀ hm']; exact_mod_cast hL
  have hW : ∀ v : ℝ, |v| ≤ e.r →
      |weight e.P e.κ (2 / √Real.pi / e.κ) (e.κ * e.C) v - 1| ≤ e.b + 5 * e.L := fun v hv =>
    weight_near (by positivity) hm' hδ (fun v hv => abs_pv_le hv _) (fun v hv => plow_le hv _)
      (y := e.r) (by rw [abs_of_pos hr']) hweight (by qreal hb) hL' (by qreal hL1) hv
  have h := tail_ode hκ (C := e.C) (r := e.r) (a := e.a) (w := e.b + 5 * e.L)
    (by qreal hC) hW hanchor (by qreal haw) hv
  refine h.trans (le_of_eq ?_)
  push_cast; ring

/-! ## The center -/

/-- `t·R(t²)` as a polynomial of `t`. -/
def oddL : List ℚ → List ℚ
  | [] => []
  | c :: cs => 0 :: c :: oddL cs

theorem pv_oddL (t : ℝ) : ∀ R : List ℚ, pv (oddL R) t = t * pv R (t ^ 2)
  | [] => by simp [oddL]
  | c :: cs => by simp only [oddL, pv_cons, pv_oddL t cs]; push_cast; ring

/-- The center: `R`, the radius, the precisions and the bounds `b`, `L` as in `TCell`. -/
structure CCell where
  R : List ℚ
  r : ℚ
  n : ℕ
  k : ℕ
  b : ℚ
  L : ℚ

/-- The checks of the center. -/
def CCell.ok (e : CCell) : Bool :=
  let P := oddL e.R
  let K := enclMidK e.k (erfK0Encl e.n)
  let d := pe (pder P) 0
  decide (0 ≤ e.r) && decide (e.r ≤ 1 / 2) && decide (0 < plow (pder P) e.r) &&
  decide (2 * e.r * pabs (odeD P 0) e.r ≤ e.L * plow (pder P) e.r) &&
  decide (e.L ≤ 1 / 4) && decide (e.b + 5 * e.L ≤ 1 / 50) && decide (0 ≤ e.L) &&
  decide (|K.1 * d - 1| + K.2 * |d| ≤ e.b)

/-- **The checked center.** -/
theorem CCell.spec {e : CCell} (h : e.ok = true) {t : ℝ} (ht : |t| ≤ e.r) :
    |t * pv e.R (t ^ 2) - erfInv t| ≤ 7 * (e.b + 5 * e.L : ℚ) * |t| := by
  simp only [CCell.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hr, hr2⟩, hm⟩, hL⟩, hL1⟩, hbL⟩, hL0⟩, hb⟩ := h
  have hK := abs_sub_enclMidK e.k (erfK0Encl_contains e.n)
  set K := enclMidK e.k (erfK0Encl e.n)
  have hp0 : pv (oddL e.R) 0 = 0 := by rw [pv_oddL, zero_mul]
  have hd : pv (pder (oddL e.R)) 0 = (pe (pder (oddL e.R)) 0 : ℝ) := by
    have := pv_pe 0 (pder (oddL e.R)); push_cast at this; exact this
  have hweight : |weight (oddL e.R) 0 (2 / √Real.pi) 0 0 - 1| ≤ e.b := by
    have e1 : weight (oddL e.R) 0 (2 / √Real.pi) 0 0 = 2 / √Real.pi * (pe (pder (oddL e.R)) 0 : ℝ) := by
      unfold weight; rw [hp0, hd]; norm_num
    rw [e1]
    set d := pe (pder (oddL e.R)) 0
    have e2 : 2 / √Real.pi * (d : ℝ) - 1 = (K.1 * d - 1) + (2 / √Real.pi - K.1) * d := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hK (abs_nonneg (d : ℝ))
    have h2 := (Rat.cast_le (K := ℝ)).2 hb
    push_cast at h2
    linarith only [h1, h2]
  have hr' : (0 : ℝ) ≤ e.r := by exact_mod_cast hr
  have hm' : (0 : ℝ) < plow (pder (oddL e.R)) e.r := by exact_mod_cast hm
  have hδ : (0 : ℝ) ≤ pabs (odeD (oddL e.R) 0) e.r := by exact_mod_cast pabs_nonneg hr _
  have hL' : 2 * (e.r : ℝ) * ((pabs (odeD (oddL e.R) 0) e.r : ℝ) / plow (pder (oddL e.R)) e.r) ≤ e.L := by
    rw [← mul_div_assoc, div_le_iff₀ hm']; exact_mod_cast hL
  have hW : ∀ v : ℝ, |v| ≤ e.r → |weight (oddL e.R) 0 (2 / √Real.pi) 0 v - 1| ≤ e.b + 5 * e.L :=
    fun v hv => weight_near (by positivity) hm' hδ (fun v hv => abs_pv_le hv _)
      (fun v hv => plow_le hv _) (y := 0) (by rw [abs_zero]; exact hr') hweight
      (by have : e.b ≤ 1 / 2 := by linarith only [hbL, hL0]
          qreal this) hL' (by qreal hL1) hv
  have h := center_ode hp0 (r := e.r) (w := e.b + 5 * e.L) (by qreal hr2)
    (by qreal hbL) hW ht
  rw [pv_oddL] at h
  refine h.trans (le_of_eq ?_)
  push_cast; ring

end Mathri.Special.Erfinv
