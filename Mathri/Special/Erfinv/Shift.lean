/-
The certified polynomials of `erf⁻¹` (`UCell`, `TCell`, `CCell`) in the offset `X` from the middle of a cell of
`Mathri.Special.Erfinv.Cell`, as the rows of the kernels (`Mathri.Special.Erfinv.F32.Row.Table`,
`Mathri.Special.Erfinv.F64.Row.Table`) are compared with them.
-/
module

public import Mathri.Special.Erfinv.UCell
public import Mathri.Special.Erfinv.Cell
public import Mathri.Special.Erfinv.F64.Kernel

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.Real FloatLib.Numerics

/-- The coefficients of `p (a·x)`. -/
def pscal (a : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => c :: psmul a (pscal a cs)

theorem pv_pscal (a : ℚ) (x : ℝ) : ∀ p : List ℚ, pv (pscal a p) x = pv p (a * x)
  | [] => rfl
  | c :: cs => by simp only [pscal, pv_cons, pv_psmul, pv_pscal a x cs]; ring

/-! ## A tail from `u` -/

/-- The certificate `e` covers the cell `i`. -/
def UCell.at (e : UCell) (i : ℕ) : Bool := decide (e.c = cq i) && decide (rr i ≤ e.r)
/-- Its polynomial, and how far that is from the function. -/
def UCell.P (e : UCell) : List ℚ := pscal (-1) e.Q
def UCell.err (e : UCell) : ℚ := 4 * (e.a + (e.b + 5 * e.L))

theorem UCell.near {e : UCell} (h1 : e.ok = true) {i : ℕ} (h : e.at i = true) {X : ℝ} (hX : |X| ≤ rr i) :
    |pv e.P X - erfcInv (cq i + X)| ≤ e.err := by
  simp only [UCell.at, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h3⟩ := h
  have := UCell.spec h1 (v := -X) (by rw [abs_neg]; exact hX.trans (by exact_mod_cast h3))
  unfold UCell.P UCell.err
  rw [pv_pscal, ← h2]
  rw [sub_neg_eq_add] at this
  push_cast at this ⊢
  rw [neg_one_mul]; exact this

/-! ## A tail from `s = -ln u` -/

def TCell.at (e : TCell) (i : ℕ) : Bool :=
  decide (0 < e.κ) && decide (rr i / e.κ + |cq i / e.κ - e.C| ≤ e.r)
def TCell.PX (e : TCell) (i : ℕ) : List ℚ := pscal (1 / e.κ) (pshift e.P (cq i / e.κ - e.C))
def TCell.err (e : TCell) : ℚ := 4 * (e.a + (e.b + 5 * e.L))

theorem TCell.near {e : TCell} (hD : e.okD = true) (hA : e.okA = true) {i : ℕ} (h : e.at i = true) {X : ℝ}
    (hX : |X| ≤ rr i) : |pv (e.PX i) X - erfcInv (Real.exp (-(cq i + X)))| ≤ e.err := by
  simp only [TCell.at, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hκ : (0 : ℝ) < e.κ := by exact_mod_cast h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h2'
  have hv : |(cq i : ℝ) / e.κ - e.C + 1 / e.κ * X| ≤ e.r := by
    refine (abs_add_le _ _).trans ?_
    have : |1 / (e.κ : ℝ) * X| ≤ rr i / e.κ := by
      rw [abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hX hκ.le
    linarith only [this, h2']
  have h := TCell.spec hD hA hv
  rw [show (e.κ : ℝ) * (e.C + (cq i / e.κ - e.C + 1 / e.κ * X)) = cq i + X by field_simp; ring] at h
  unfold TCell.PX TCell.err
  rw [pv_pscal, pv_pshift]
  push_cast at h ⊢
  exact h

/-! ## The center, near `z² = j/128` -/

def CCell.PX (e : CCell) (j : ℕ) : List ℚ := pshift e.R (j / 128)
def CCell.err (e : CCell) : ℚ := 7 * (e.b + 5 * e.L)

theorem CCell.near {e : CCell} (he : e.ok = true) (hr : e.r = 1 / 2) (j : ℕ) {z : ℝ} (hz0 : z ≠ 0)
    (hz : |z| ≤ 1 / 2) : |pv (e.PX j) (z ^ 2 - (j : ℝ) / 128) - erfInv z / z| ≤ e.err := by
  have h1 := CCell.spec he (t := z) (by rw [hr]; push_cast; exact hz)
  unfold CCell.PX CCell.err
  rw [pv_pshift]
  push_cast at h1 ⊢
  rw [show (j : ℝ) / 128 + (z ^ 2 - j / 128) = z ^ 2 by ring]
  have hp := abs_pos.2 hz0
  have e1 : z * (pv e.R (z ^ 2) - erfInv z / z) = z * pv e.R (z ^ 2) - erfInv z := by
    rw [mul_sub, mul_div_cancel₀ _ hz0]
  rw [← e1, abs_mul, mul_comm] at h1
  exact le_of_mul_le_mul_right h1 hp

theorem okD_of_row {T : List (BitVec 64)} {i : ℕ} {e : TCell} (h : rowOK T i e = true) : e.okD = true := by
  simp only [rowOK, Bool.and_eq_true] at h; tauto

theorem okC_of_cen {Z : List ℕ} {e : CCell} (h : cenOK Z e = true) : e.ok = true := by
  simp only [cenOK, Bool.and_eq_true] at h; tauto

end Mathri.Special.Erfinv
