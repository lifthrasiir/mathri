/-
The checks of the cells of the quick kernels (`Mathri.Lgamma.qCell`), on rationals:

* `qTgOK`: `|P(z) - Γ(c + z)| ≤ tol` on `|z| ≤ 1/64`, against the Taylor model of `Γ(c + h)`
  (`Mathri.Lgamma.tgE`), on `m` pieces;
* `qLgOK`: the same for `log Γ(c + z)` (`fcLgT`);
* `qRowOK`: the words are finite, their sizes those `qCell_spec` asks for; `qRow_spec` is that
  theorem on a checked row, with the bounds `qErr`, `qLow` computed from the words.
-/
module

public import Mathri.Lgamma.F64.CR.FastPCheck
public import Mathri.Lgamma.F64.QuickCell

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real Mathri.F64 FloatLib.Numerics FloatLib.Floats
open Mathri.Erf (dq isFinW decodes_dq)

set_option exponentiation.threshold 2000

/-- The polynomial of a row on rationals. -/
def qQ (ws : List Nat) : List ℚ :=
  (dq (ws.getD 0 0) + dq (ws.getD 1 0)) :: (dq (ws.getD 2 0) + dq (ws.getD 3 0)) ::
    (ws.drop 4).map dq

private theorem rv_dq (z : ℝ) : ∀ ws : List Nat, ws.all isFinW = true →
    rv z (ws.map fun w => val (fw w)) = pv (ws.map dq) z
  | [], _ => by simp [rv]
  | w :: ws, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, rv, pv_cons, rv_dq z ws h.2]
    rw [show val (fw w) = (dq w : ℝ) from (of_decodes (decodes_dq h.1)).2]

theorem qPv_eq {ws : List Nat} (h : ws.all isFinW = true) (z : ℝ) : qPv ws z = pv (qQ ws) z := by
  have hd : (ws.drop 4).all isFinW = true :=
    List.all_eq_true.2 fun w hm => List.all_eq_true.1 h w (List.mem_of_mem_drop hm)
  unfold qPv qQ
  rw [rv_dq z _ hd, (val_word_dq h 0).2, (val_word_dq h 1).2, (val_word_dq h 2).2,
    (val_word_dq h 3).2]
  simp only [pv_cons]
  push_cast
  ring

/-! ## The fits -/

/-- The centre of the cell `k`. -/
def qC (k : ℕ) : ℚ := (13 + k) / 32

theorem qC_gt (k : ℕ) : (1 : ℚ) / 64 < qC k := by
  have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  unfold qC; linarith only [this]

private theorem pieces_cover {m : ℕ} (hm : 0 < m) :
    ((-(1 / 64) : ℚ) : ℝ) + m * ((2 * (1 / 64) / m : ℚ) : ℝ) = 1 / 64 := by
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast; field_simp; ring

/-- `|pv p z| ≤ pbnd …` on `|z| ≤ 1/64`. -/
private theorem bnd64 (p : List ℚ) {m : ℕ} (hm : 0 < m) {z : ℝ} (hz : |z| ≤ 1 / 64) :
    |pv p z| ≤ pbnd p (-(1 / 64)) (2 * (1 / 64) / m) m := by
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  exact abs_pv_le_pbnd p (by positivity) m (-(1 / 64)) (by push_cast; linarith only [z1])
    (by rw [pieces_cover hm]; exact z2)

/-- The fit of a cell of `Γ`. -/
def qTgOK (ws : List ℕ) (c tol : ℚ) (a : CellP) : Bool :=
  let i := lg0 c a
  let T := fcLgT c a
  let E := tgE i T a
  expOK i T a && decide (0 < a.m) &&
    decide (pbnd (padd (qQ ws) (psmul (-1) E.p)) (-(1 / 64)) (2 * (1 / 64) / a.m) a.m + E.e ≤ tol)

theorem qTgOK_spec {ws : List ℕ} {c tol : ℚ} {a : CellP} (hc : (1 : ℚ) / 64 < c)
    (h : qTgOK ws c tol a = true) (hf : ws.all isFinW = true) {z : ℝ} (hz : |z| ≤ 1 / 64) :
    |qPv ws z - Real.Gamma (c + z)| ≤ tol := by
  simp only [qTgOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hexp, hm⟩, hb⟩ := h
  have hE := tgE_spec hc a hexp
  generalize tgE (lg0 c a) (fcLgT c a) a = E at hE hb
  have h2 := hE z (by push_cast; exact hz)
  simp only at h2
  have h1 := bnd64 (padd (qQ ws) (psmul (-1) E.p)) hm hz
  have hD : pv (padd (qQ ws) (psmul (-1) E.p)) z = pv (qQ ws) z - pv E.p z := by
    rw [pv_padd, pv_psmul]; push_cast; ring
  rw [hD] at h1
  have hbR := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at hbR h1
  rw [qPv_eq hf]
  have h4 := abs_sub_le (pv (qQ ws) z) (pv E.p z) (Real.Gamma (c + z))
  rw [abs_sub_comm (pv E.p z)] at h4
  linarith only [h1, h2, h4, hbR]

/-- The fit of a cell of `log Γ`. -/
def qLgOK (ws : List ℕ) (c tol : ℚ) (a : CellP) : Bool :=
  let i := lg0 c a
  let T := fcLgT c a
  decide (0 < a.m) && decide (pbnd (padd (qQ ws) (psmul (-1) (padd [i.1] T.p))) (-(1 / 64))
    (2 * (1 / 64) / a.m) a.m + (i.2 + T.e) ≤ tol)

theorem qLgOK_spec {ws : List ℕ} {c tol : ℚ} {a : CellP} (hc : (1 : ℚ) / 64 < c)
    (h : qLgOK ws c tol a = true) (hf : ws.all isFinW = true) {z : ℝ} (hz : |z| ≤ 1 / 64) :
    |qPv ws z - Real.log (Real.Gamma (c + z))| ≤ tol := by
  have h0 : 0 < c := lt_trans (by norm_num) hc
  simp only [qLgOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm, hb⟩ := h
  have hi := lg0_spec h0 a
  have hT := lgT_spec hc a
  generalize lg0 c a = i at hi hb
  generalize fcLgT c a = T at hT hb
  have h2 := hT z (by push_cast; exact hz)
  simp only at h2
  have h1 := bnd64 (padd (qQ ws) (psmul (-1) (padd [i.1] T.p))) hm hz
  have hD : pv (padd (qQ ws) (psmul (-1) (padd [i.1] T.p))) z =
      pv (qQ ws) z - (i.1 + pv T.p z) := by
    rw [pv_padd, pv_psmul, pv_padd]
    simp only [pv_cons, pv_nil]; push_cast; ring
  rw [hD] at h1
  have hbR := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at hbR h1
  rw [qPv_eq hf]
  have e : pv (qQ ws) z - Real.log (Real.Gamma (c + z)) =
      (pv (qQ ws) z - (i.1 + pv T.p z)) - ((Real.log (Real.Gamma (c + z)) -
        Real.log (Real.Gamma c) - pv T.p z) + (Real.log (Real.Gamma c) - i.1)) := by ring
  rw [e]
  have a1 := abs_sub (pv (qQ ws) z - (i.1 + pv T.p z)) ((Real.log (Real.Gamma (c + z)) -
    Real.log (Real.Gamma c) - pv T.p z) + (Real.log (Real.Gamma c) - i.1))
  have a2 := abs_add_le (Real.log (Real.Gamma (c + z)) - Real.log (Real.Gamma c) - pv T.p z)
    (Real.log (Real.Gamma c) - i.1)
  linarith only [a1, a2, h1, h2, hi, hbR]

/-! ## The evaluation -/

/-- `|c_j|` of the upper coefficients. -/
def qU (ws : List Nat) : List ℚ := (ws.drop 4).map fun w => |dq w|

/-- `A₀ + A₁`. -/
def qA (ws : List Nat) : ℚ := |dq (ws.getD 0 0)| + |dq (ws.getD 2 0)|

/-- The error of the evaluation of a row. -/
def qErr (ws : List Nat) : ℚ :=
  1 / 2 ^ 12 * (4 * qW (1 / 64) (qU ws) + 5 * qS (1 / 64) (qU ws)) / 2 ^ 53 + qA ws / 2 ^ 90 +
    1 / 2 ^ 280

/-- The size of the low part. -/
def qLow (ws : List Nat) : ℚ :=
  (1 + 1 / 2 ^ 20) / 2 ^ 12 * qS (1 / 64) (qU ws) + qA ws / 2 ^ 38 + 1 / 2 ^ 270

/-- How far the high part is from `c₀`. -/
def qVar (ws : List Nat) : ℚ :=
  |dq (ws.getD 2 0)| / 63 + |dq (ws.getD 0 0)| / 2 ^ 50 + 1 / 2 ^ 270

/-- The sizes. -/
def qRowOK (ws : List Nat) : Bool :=
  let c (j : ℕ) := dq (ws.getD j 0)
  ws.all isFinW && decide (ws.length ≤ 1000) && decide (|c 1| ≤ qA ws / 2 ^ 40) &&
    decide (|c 3| ≤ |c 2| / 2 ^ 52) && decide (|c 0| ≤ 2 ^ 40) && decide (|c 2| ≤ 2 ^ 40) &&
    decide ((qU ws).sum ≤ 2 ^ 40) &&
    decide (c 0 = 0 ∨ (|c 2| / 63 ≤ |c 0| ∧ 1 / 2 ^ 900 ≤ |c 0|))

/-- **A checked row at `z`.** -/
theorem qRow_spec (nf : Bool) {ws : List Nat} (h : qRowOK ws = true) {z : Binary64}
    (fz : Fin64 z) (hz : |val z| ≤ 1 / 64) :
    Fin64 (qCell nf ws z).1 ∧ Fin64 (qCell nf ws z).2 ∧
      |val (qCell nf ws z).1 + val (qCell nf ws z).2 - qPv ws (val z)| ≤ (qErr ws : ℝ) ∧
      |val (qCell nf ws z).2| ≤ (qLow ws : ℝ) ∧
      |val (qCell nf ws z).1 - val (fw (ws.getD 0 0))| ≤ (qVar ws : ℝ) := by
  simp only [qRowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hfin, hlen⟩, h1⟩, h3⟩, b0⟩, b1⟩, bB⟩, hs⟩ := h
  have w0 := val_word_dq hfin 0
  have w1 := val_word_dq hfin 1
  have w2 := val_word_dq hfin 2
  have w3 := val_word_dq hfin 3
  have hd : (ws.drop 4).all isFinW = true :=
    List.all_eq_true.2 fun w hm => List.all_eq_true.1 hfin w (List.mem_of_mem_drop hm)
  have hB : WordsLe (ws.drop 4) ((qU ws).map fun a : ℚ => (a : ℝ)) := words_le _ hd
  have cst : ∀ {p q : ℚ}, p ≤ q → (p : ℝ) ≤ q := fun h => (Rat.cast_le (K := ℝ)).2 h
  have s := qCell_spec nf fz hz (A0 := ((|dq (ws.getD 0 0)| : ℚ) : ℝ))
    (A1 := ((|dq (ws.getD 2 0)| : ℚ) : ℝ)) (Bs := (qU ws).map fun a : ℚ => (a : ℝ))
    w0.1 w1.1 w2.1 w3.1 (by rw [w0.2]; push_cast; exact le_rfl)
    (by rw [w1.2]; have := cst h1; unfold qA at this; push_cast at this ⊢; exact this)
    (by rw [w2.2]; push_cast; exact le_rfl)
    (by rw [w3.2]; have := cst h3; push_cast at this ⊢; exact this)
    hB (by have := cst b0; push_cast at this ⊢; exact this)
    (by have := cst b1; push_cast at this ⊢; exact this)
    (by
      have := cst bB
      rw [Rat.cast_list_sum] at this; push_cast at this; exact this) hlen
    (by
      rw [w0.2]
      rcases hs with h | ⟨h, h'⟩
      · left; rw [h]; norm_num
      · right
        have a := cst h
        have b := cst h'
        push_cast at a b ⊢
        exact ⟨a, b⟩)
  have c64 : ((1 / 64 : ℚ) : ℝ) = 1 / 64 := by push_cast; ring
  have eS := cast_qS (1 / 64) (qU ws)
  have eW := cast_qW (1 / 64) (qU ws)
  rw [c64] at eS eW
  obtain ⟨g1, g2, g3, g4, g5⟩ := s
  refine ⟨g1, g2, g3.trans (le_of_eq ?_), g4.trans (le_of_eq ?_), g5.trans (le_of_eq ?_)⟩
  · unfold qErr qA; push_cast; rw [eW, eS]
  · unfold qLow qA; push_cast; rw [eS]
  · unfold qVar; push_cast; ring

end Mathri.Lgamma
