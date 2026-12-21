/-
The polynomials of the binary32 `erfc` kernel against `erfcx`, as checks on rationals that a
generated certificate decides (`Mathri.Erfc.F32.Cert`): `XCell.ok`, a cell of center `c` and
coefficient words `ws`, evaluated by Horner's scheme in any mode at `|h| ≤ 1/32`, is within
`2^-50·erfcx(c + h)` of `erfcx(c + h)`, and `erfcx(c + h) ≥ 1/64` (`XCell.ok_spec`), from
`Mathri.Real.abs_sub_erfcx_le_cellErr` and `Mathri.Exp10m1.hornerM_err`.
-/
module

public import Mathri.Real.Erfcx
public import Mathri.Erf.F32.Poly

@[expose] public section

namespace Mathri.Erfc

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv)
open Mathri.Exp10m1 (hornerM hornerR hornerE hornerM_err)

/-- The relative bound of the cells, `2^-50`. -/
def erfcxB : ℚ := 1 / 2 ^ 50

/-- A cell: the word of its center, its coefficient words, and the parameters of its check
(`erfcxCellErr`). -/
structure XCell where
  c : ℕ
  ws : List ℕ
  M : ℕ
  n : ℕ
  m : ℕ
  K : ℕ

/-- The bound of `|P(h) - erfcx (c + h)|` on the cell of radius `1/32`. -/
def XCell.err (e : XCell) : ℚ :=
  erfcxCellErr (dq e.c) (1 / 32) (e.ws.map dq) e.M e.n e.m e.K

/-- A lower bound of `erfcx` on the cell. -/
def XCell.lo (e : XCell) : ℚ :=
  (e.ws.map dq).headD 0 - 1 / 32 * pabs (e.ws.map dq).tail (1 / 32) - e.err

/-- The checks of a cell of radius `1/32`. -/
def XCell.ok (e : XCell) : Bool :=
  isFinW e.c && e.ws.all isFinW && decide (e.ws ≠ []) &&
    (e.ws.map dq).all (fun q => decide (|q| ≤ 8)) && decide (0 < e.M) && decide (0 < e.m) &&
    decide (pabs (erfU (dq e.c)) (1 / 32) ≤ 1) && decide (pabs (erfcxV (dq e.c)) (1 / 32) ≤ 1) &&
    decide (hornerE (1 / 32) (e.ws.map dq) + e.err ≤ erfcxB * e.lo) && decide (1 / 64 ≤ e.lo)

theorem erfcxB_pos : (0 : ℝ) < erfcxB := by unfold erfcxB; norm_num

/-- **A cell**, for any Horner scheme `HM` with the promise `Mathri.Erf.HornerErr`. -/
theorem XCell.ok_specG {HM : IR.Mode → Binary64 → List Nat →
    Binary64} (hHM : Erf.HornerErr HM)
    {e : XCell} (hok : e.ok = true) (m : IR.Mode) {h : Binary64} (hh : Fin64 h)
    (hr : |val h| ≤ 1 / 32) :
    Fin64 (HM m h e.ws) ∧
      |val (HM m h e.ws) - erfcx (dq e.c + val h)| ≤ erfcxB * erfcx (dq e.c + val h) ∧
      1 / 64 ≤ erfcx (dq e.c + val h) := by
  simp only [XCell.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hfin⟩, hne⟩, h8⟩, hM⟩, hm⟩, hU⟩, hV⟩, hb⟩, h64⟩ := hok
  have h8' : ∀ c ∈ e.ws.map dq, |c| ≤ 8 := by
    intro c hc; exact of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hne' : e.ws.map dq ≠ [] := by simpa using hne
  have hr' : |val h| ≤ ((1 / 32 : ℚ) : ℝ) := by push_cast; exact hr
  obtain ⟨hf, he⟩ := hHM m (R := 1 / 32) (by norm_num) (by norm_num) hh
    hr' (forall₂_dq hfin) h8' hne'
  have hc := abs_sub_erfcx_le_cellErr (c := dq e.c) (r := 1 / 32) (P := e.ws.map dq) (n := e.n)
    (K := e.K) hM hm hU hV (h := val h) hr'
  have herr : erfcxCellErr (dq e.c) (1 / 32) (e.ws.map dq) e.M e.n e.m e.K = e.err := rfl
  rw [herr] at hc
  -- the lower bound
  have hlo : (e.lo : ℝ) ≤ erfcx (dq e.c + val h) := by
    obtain ⟨p0, tl, hpt⟩ : ∃ p0 tl, e.ws.map dq = p0 :: tl := by
      cases hw : e.ws.map dq with
      | nil => exact absurd hw hne'
      | cons a l => exact ⟨a, l, rfl⟩
    have hlo' : e.lo = p0 - 1 / 32 * pabs tl (1 / 32) - e.err := by
      unfold XCell.lo; rw [hpt]; rfl
    have ht := abs_pv_le hr' tl
    have hpv : pv (e.ws.map dq) (val h) = p0 + val h * pv tl (val h) := by rw [hpt]; rfl
    have hprod : |val h * pv tl (val h)| ≤ 1 / 32 * pabs tl (1 / 32) := by
      rw [abs_mul]
      exact mul_le_mul hr ht (abs_nonneg _) (by norm_num)
    rw [hlo']; push_cast
    rw [hpv] at hc
    have := neg_abs_le (val h * pv tl (val h))
    have := le_abs_self ((p0 : ℝ) + val h * pv tl (val h) - erfcx (dq e.c + val h))
    linarith
  have h64' : (1 / 64 : ℝ) ≤ e.lo := by
    have := (Rat.cast_le (K := ℝ)).2 h64; push_cast at this; exact this
  have hb' : ((hornerE (1 / 32) (e.ws.map dq) + e.err : ℚ) : ℝ) ≤ erfcxB * e.lo := by
    exact_mod_cast hb
  have hB := erfcxB_pos
  push_cast at hb'
  rw [← hornerR_eq_pv] at hc
  refine ⟨hf, ?_, h64'.trans hlo⟩
  calc |val (HM m h e.ws) - erfcx (dq e.c + val h)|
      ≤ |val (HM m h e.ws) - hornerR (val h) (e.ws.map dq)| +
        |hornerR (val h) (e.ws.map dq) - erfcx (dq e.c + val h)| := abs_sub_le _ _ _
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hlo hB.le
        linarith only [he, hc, hb', this]

/-- **A cell.** -/
theorem XCell.ok_spec {e : XCell} (hok : e.ok = true) (m : IR.Mode) {h : Binary64} (hh : Fin64 h)
    (hr : |val h| ≤ 1 / 32) :
    Fin64 (hornerM m h e.ws) ∧
      |val (hornerM m h e.ws) - erfcx (dq e.c + val h)| ≤ erfcxB * erfcx (dq e.c + val h) ∧
      1 / 64 ≤ erfcx (dq e.c + val h) :=
  XCell.ok_specG Erf.hornerM_HornerErr hok m hh hr

end Mathri.Erfc
