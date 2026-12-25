/-
The polynomials of the binary32 `gelu` kernel against `erfcx`: the cells of `erfcf`
(`Mathri.Erfc.XCell`) checked on the radius `1/32 + 2^-20` (`cellOK`) instead of `1/32`, since the
cell's index comes from a rounded sum and the argument may lie just outside. `cellOK_spec`: on
`|h| ≤ 1/32 + 2^-20`, in any mode, Horner's scheme is within `2^-50·erfcx(c + h)` of `erfcx(c + h)`,
which is at least `1/64`, from `Mathri.Real.abs_sub_erfcx_le_cellErr` and
`Mathri.Exp10m1.hornerM_err`.
-/
module

public import Mathri.Erfc.F32.Poly

@[expose] public section

namespace Mathri.Special.Gelu

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv)
open Mathri.Erfc (XCell erfcxB erfcxB_pos)
open Mathri.Exp10m1 (hornerM hornerR hornerE hornerM_err)

/-- The radius of the check. -/
def gR : ℚ := 1 / 32 + 1 / 2 ^ 20

/-- The bound of `|P(h) - erfcx (c + h)|` on the cell. -/
def cellErr (e : XCell) : ℚ := erfcxCellErr (dq e.c) gR (e.ws.map dq) e.M e.n e.m e.K

/-- A lower bound of `erfcx` on the cell. -/
def cellLo (e : XCell) : ℚ :=
  (e.ws.map dq).headD 0 - gR * pabs (e.ws.map dq).tail gR - cellErr e

/-- The checks of a cell. -/
def cellOK (e : XCell) : Bool :=
  isFinW e.c && e.ws.all isFinW && decide (e.ws ≠ []) &&
    (e.ws.map dq).all (fun q => decide (|q| ≤ 8)) && decide (0 < e.M) && decide (0 < e.m) &&
    decide (pabs (erfU (dq e.c)) gR ≤ 1) && decide (pabs (erfcxV (dq e.c)) gR ≤ 1) &&
    decide (hornerE gR (e.ws.map dq) + cellErr e ≤ erfcxB * cellLo e) && decide (1 / 64 ≤ cellLo e)

/-- The center of a checked cell is a finite word. -/
theorem cellOK_center {e : XCell} (hok : cellOK e = true) : isFinW e.c = true := by
  simp only [cellOK, Bool.and_eq_true] at hok
  exact hok.1.1.1.1.1.1.1.1.1

/-- **A cell.** -/
theorem cellOK_spec {e : XCell} (hok : cellOK e = true) (m : IR.Mode) {h : Binary64}
    (hh : Fin64 h) (hr' : |val h| ≤ (gR : ℝ)) :
    Fin64 (hornerM m h e.ws) ∧
      |val (hornerM m h e.ws) - erfcx (dq e.c + val h)| ≤ 1 / 2 ^ 50 * erfcx (dq e.c + val h) ∧
      1 / 64 ≤ erfcx (dq e.c + val h) := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hfin⟩, hne⟩, h8⟩, hM⟩, hm⟩, hU⟩, hV⟩, hb⟩, h64⟩ := hok
  have hg0 : (0 : ℚ) ≤ gR := by unfold gR; norm_num
  have hg0' : (0 : ℝ) ≤ gR := by exact_mod_cast hg0
  have h8' : ∀ c ∈ e.ws.map dq, |c| ≤ 8 := by
    intro c hc; exact of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hne' : e.ws.map dq ≠ [] := by simpa using hne
  obtain ⟨hf, he⟩ := hornerM_err m (R := gR) hg0 (by unfold gR; norm_num) hh
    hr' (forall₂_dq hfin) h8' hne'
  have hc := abs_sub_erfcx_le_cellErr (c := dq e.c) (r := gR) (P := e.ws.map dq) (n := e.n)
    (K := e.K) hM hm hU hV (h := val h) hr'
  have herr : erfcxCellErr (dq e.c) gR (e.ws.map dq) e.M e.n e.m e.K = cellErr e := rfl
  rw [herr] at hc
  -- the lower bound
  have hlo : (cellLo e : ℝ) ≤ erfcx (dq e.c + val h) := by
    obtain ⟨p0, tl, hpt⟩ : ∃ p0 tl, e.ws.map dq = p0 :: tl := by
      cases hw : e.ws.map dq with
      | nil => exact absurd hw hne'
      | cons a l => exact ⟨a, l, rfl⟩
    have hlo' : cellLo e = p0 - gR * pabs tl gR - cellErr e := by
      unfold cellLo; rw [hpt]; rfl
    have ht := abs_pv_le hr' tl
    have hpv : pv (e.ws.map dq) (val h) = p0 + val h * pv tl (val h) := by rw [hpt]; rfl
    have hprod : |val h * pv tl (val h)| ≤ gR * pabs tl gR := by
      rw [abs_mul]
      exact mul_le_mul hr' ht (abs_nonneg _) hg0'
    rw [hlo']; push_cast
    rw [hpv] at hc
    have h1 := neg_abs_le (val h * pv tl (val h))
    have h2 := le_abs_self ((p0 : ℝ) + val h * pv tl (val h) - erfcx (dq e.c + val h))
    linarith only [h1, h2, hprod, hc]
  have h64' : (1 / 64 : ℝ) ≤ cellLo e := by
    have := (Rat.cast_le (K := ℝ)).2 h64; push_cast at this; exact this
  have hb' : ((hornerE gR (e.ws.map dq) + cellErr e : ℚ) : ℝ) ≤ erfcxB * cellLo e := by
    exact_mod_cast hb
  have hB := erfcxB_pos
  push_cast at hb'
  rw [← hornerR_eq_pv] at hc
  have hB' : (erfcxB : ℝ) = 1 / 2 ^ 50 := by unfold erfcxB; push_cast; ring
  refine ⟨hf, ?_, h64'.trans hlo⟩
  rw [← hB']
  have h1 := abs_sub_le (val (hornerM m h e.ws)) (hornerR (val h) (e.ws.map dq))
    (erfcx (dq e.c + val h))
  have h2 := mul_le_mul_of_nonneg_left hlo hB.le
  linarith only [he, hc, hb', h1, h2]

end Mathri.Special.Gelu
