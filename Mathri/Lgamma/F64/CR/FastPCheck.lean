/-
The checks of the lgamma fast path's cells beyond those of the certificates (`FastCell`): the
rounding bound of `cell4` (`Mathri.Lgamma.cell4_spec`) evaluated on the words of each cell, and for
the zero cells a lower bound of `|H|` and the size of `a0` (`Mathri.Lgamma.cell4_q`,
`lgOKp`, `zfOKp`).
-/
module

public import Mathri.Lgamma.F64.CR.FastCellPv
public import Mathri.Lgamma.F64.CR.FastPDef
public import Mathri.Erf.F32.Poly

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

/-- `b₀ + Z·(b₁ + …)`. -/
def qS (Z : ℚ) : List ℚ → ℚ
  | [] => 0
  | b :: bs => b + Z * qS Z bs

/-- `hornW`. -/
def qW (Z : ℚ) : List ℚ → ℚ
  | [] => 0
  | b :: bs => qS Z (b :: bs) + Z * qW Z bs

/-- The magnitude of the high word of coefficient `j < 4`. -/
def qH (ws : List Nat) (j : Nat) : ℚ := |dq (ws.getD (2 * j) 0)|

/-- The magnitudes of `c4 …`. -/
def qB (ws : List Nat) : List ℚ := (ws.drop 8).map fun w => |dq w|

/-- The bound `M` of `cell4_spec`. -/
def qM (ws : List Nat) (Z : ℚ) : ℚ :=
  qH ws 0 + Z * (qH ws 1 + Z * (qH ws 2 + Z * (qH ws 3 + Z * qS Z (qB ws))))

/-- The error bound of `cell4_spec`. -/
def qE (ws : List Nat) (Z : ℚ) : ℚ :=
  1 / 2 ^ 50 * (Z ^ 4 * qW Z (qB ws)) + 1 / 2 ^ 95 * qM ws Z + 1 / 2 ^ 270

/-- The words of a cell are finite, the low words small and the magnitudes moderate. -/
def coefOK (ws : List Nat) : Bool :=
  decide (ws.length ≤ 1000) && ws.all isFinW &&
    (List.range 4).all (fun j =>
      decide (|dq (ws.getD (2 * j + 1) 0)| ≤ qH ws j / 2 ^ 52) && decide (qH ws j ≤ 2 ^ 60)) &&
    decide ((qB ws).sum ≤ 2 ^ 60)

theorem val_word_dq {ws : List Nat} (h : ws.all isFinW = true) (i : Nat) :
    Fin64 (fw (ws.getD i 0)) ∧ val (fw (ws.getD i 0)) = (dq (ws.getD i 0) : ℝ) := by
  have h0 : isFinW (ws.getD i 0) = true := by
    rw [List.getD_eq_getElem?_getD]
    by_cases hi : i < ws.length
    · rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.all_eq_true.1 h _ (List.getElem_mem hi)
    · rw [List.getElem?_eq_none (by omega), Option.getD_none]
      decide +kernel
  exact of_decodes (decodes_dq h0)

theorem cast_qS (Z : ℚ) : ∀ l : List ℚ,
    hornSum (Z : ℝ) (l.map fun a : ℚ => (a : ℝ)) = (qS Z l : ℝ)
  | [] => by simp [hornSum, qS]
  | b :: bs => by simp only [List.map_cons, hornSum, qS, cast_qS Z bs]; push_cast; ring

private theorem cast_qW (Z : ℚ) : ∀ l : List ℚ,
    hornW (Z : ℝ) (l.map fun a : ℚ => (a : ℝ)) = (qW Z l : ℝ)
  | [] => by simp [hornW, qW]
  | b :: bs => by
    have h := cast_qS Z (b :: bs)
    simp only [List.map_cons] at h
    simp only [List.map_cons, hornW, qW, h, cast_qW Z bs]; push_cast; ring

theorem words_le : ∀ (l : List Nat), l.all isFinW = true →
    WordsLe l ((l.map fun w => |dq w|).map fun a : ℚ => (a : ℝ))
  | [], _ => List.Forall₂.nil
  | w :: ws, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have v := of_decodes (decodes_dq h.1)
    refine List.Forall₂.cons ⟨v.1, ?_⟩ (words_le ws h.2)
    change |val (ExecFloat.Binary.ofNatBits w : Binary64)| ≤ _
    rw [v.2]; exact le_of_eq (Rat.cast_abs (K := ℝ) (dq w)).symm

/-- **`cell4` on a checked cell.** -/
theorem cell4_q (nf : Bool) {ws : List Nat} (h : coefOK ws = true) {z : Binary64} (fz : Fin64 z)
    {Z : ℚ} (hz : |val z| ≤ (Z : ℝ)) (hZ : Z ≤ 1 / 2) :
    Fin64 (cell4 nf ws z).1 ∧ Fin64 (cell4 nf ws z).2 ∧
      |val (cell4 nf ws z).1 + val (cell4 nf ws z).2 - cellPv ws (val z)| ≤ (qE ws Z : ℝ) ∧
      |val (cell4 nf ws z).2| ≤ 1 / 2 ^ 49 * (qM ws Z : ℝ) + 1 / 2 ^ 270 := by
  simp only [coefOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4),
    List.mem_range] at h
  obtain ⟨⟨⟨hlen, hfin⟩, hco⟩, hsum⟩ := h
  have hcoef : ∀ j, j < 4 → CoefLe ws j (qH ws j : ℝ) ∧ (qH ws j : ℝ) ≤ 2 ^ 60 := by
    intro j hj
    obtain ⟨h1, h2⟩ := hco j hj
    have a := val_word_dq hfin (2 * j)
    have b := val_word_dq hfin (2 * j + 1)
    refine ⟨⟨a.1, ?_, b.1, ?_⟩, ?_⟩
    · rw [a.2, qH, Rat.cast_abs]
    · rw [b.2]; have := (Rat.cast_le (K := ℝ)).2 h1
      push_cast at this; exact this
    · have := (Rat.cast_le (K := ℝ)).2 h2
      push_cast at this; exact this
  have hdrop : (ws.drop 8).all isFinW = true :=
    List.all_eq_true.2 fun w hm => List.all_eq_true.1 hfin w (List.mem_of_mem_drop hm)
  have hB : WordsLe (ws.drop 8) ((qB ws).map fun a : ℚ => (a : ℝ)) := words_le _ hdrop
  have hBs : ((qB ws).map fun a : ℚ => (a : ℝ)).sum ≤ 2 ^ 60 := by
    have e : ((qB ws).map fun a : ℚ => (a : ℝ)).sum = ((qB ws).sum : ℝ) :=
      (Rat.cast_list_sum _).symm
    rw [e]
    exact ((Rat.cast_le (K := ℝ)).2 hsum).trans (by norm_num)
  have hZ' : (Z : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hZ
    push_cast at this; exact this
  have s := cell4_spec nf fz hz hZ' (hcoef 0 (by norm_num)).1 (hcoef 1 (by norm_num)).1
    (hcoef 2 (by norm_num)).1 (hcoef 3 (by norm_num)).1 hB (hcoef 0 (by norm_num)).2
    (hcoef 1 (by norm_num)).2 (hcoef 2 (by norm_num)).2 (hcoef 3 (by norm_num)).2 hBs hlen
  have eM : ((qM ws Z : ℚ) : ℝ) = qH ws 0 + Z * (qH ws 1 + Z * (qH ws 2 + Z * (qH ws 3 +
      Z * hornSum (Z : ℝ) ((qB ws).map fun a : ℚ => (a : ℝ))))) := by
    rw [cast_qS]; unfold qM; push_cast; ring
  have eE : ((qE ws Z : ℚ) : ℝ) = 1 / 2 ^ 50 * ((Z : ℝ) ^ 4 *
      hornW (Z : ℝ) ((qB ws).map fun a : ℚ => (a : ℝ))) + 1 / 2 ^ 95 * (qM ws Z : ℝ) +
      1 / 2 ^ 270 := by
    rw [cast_qW]; unfold qE; push_cast; ring
  simp only [← eM] at s
  rw [← cellPv_eq_cellEx, ← eE] at s
  exact s

/-- The variation of a cell's polynomial: `|P(z) - c₀| ≤ qV` for `|z| ≤ Z`. -/
def qV (ws : List Nat) (Z : ℚ) : ℚ :=
  Z * (2 * qH ws 1 + Z * (2 * qH ws 2 + Z * (2 * qH ws 3 + Z * qS Z (qB ws))))

/-! ## The cells of `log Γ(1 + t)` -/

/-- The bound of cell `i`'s total error, in units of `2^-72`. -/
def lgBud (i : Nat) : ℚ := if i = 0 then 5 / 4 else 1

/-- Cell `i` of `lgC` leaves room for the certificate's `2^-75` and the logarithm. -/
def lgOKp (i : Nat) : Bool :=
  coefOK (lgC.getD i []) && decide (qM (lgC.getD i []) (1 / 2) ≤ 3 / 4) &&
    decide (qH (lgC.getD i []) 0 * (1 + 1 / 2 ^ 52) + qV (lgC.getD i []) (1 / 2) ≤ 7 / 8) &&
    decide (qE (lgC.getD i []) (1 / 2) + 1 / 2 ^ 75 + 1 / 2 ^ 77 ≤ lgBud i / 2 ^ 72)

theorem lg_okp : (List.range 33).all lgOKp = true := by decide +kernel

/-- The cell at `0` starts `-γ/32·z`: `c₀ = 0` and `32·c₁ + γ` is below `2^-50`. -/
theorem lg16_ok : coefOK (lgC.getD 16 []) = true ∧ dq ((lgC.getD 16 []).getD 0 0) = 0 ∧
    dq ((lgC.getD 16 []).getD 1 0) = 0 ∧
    |32 * (dq ((lgC.getD 16 []).getD 2 0) + dq ((lgC.getD 16 []).getD 3 0)) + dq (fc.getD 9 0)| ≤
      1 / 2 ^ 50 ∧
    qH (lgC.getD 16 []) 2 * 2 + qH (lgC.getD 16 []) 3 * 2 + qS (1 / 2) (qB (lgC.getD 16 [])) ≤ 1 ∧
    isFinW (fc.getD 9 0) = true ∧ |dq (fc.getD 9 0)| ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The zero cells -/

/-- `k + 1`, where `|x| ≥ 2^k` in the zero cell `j`. -/
def zfK (j : Nat) : Nat := if j = 0 then 0 else if j = 1 then 1 else if j < 6 then 2
  else if j < 14 then 3 else 4

/-- A lower bound of `|H|` in a zero cell of radius `R`. -/
def zfLow (ws : List Nat) (R : ℚ) : ℚ := qH ws 0 * (1 - 1 / 2 ^ 52) - qV ws R

/-- The scaled polynomial of a zero cell is that of `H`. -/
def zfScaleOK (e : Nat) (H : List Nat) : Bool :=
  decide (cellQ (zfScale e H) = (cellQ H).zipIdx.map fun p => p.1 / 2 ^ (p.2 * e))

/-- The zero cell `j`: `|c| ≥ R + 2^k`, `|H| ≥ m`, the rounding and the magnitude of `H` relative
to `m`, and `|a0| ≤ (3/4)·2^(k-52)·m`. -/
def zfOKp (j : Nat) : Bool :=
  let z := zf.getD j []
  let H := z.drop 4
  let e := zfExp (z.getD 3 0)
  let Hs := zfPad (zfScale e H)
  let c := dq (z.getD 0 0)
  let a := dq (z.getD 1 0)
  let R := dq (z.getD 3 0)
  let Z := R * 2 ^ e
  let m := zfLow Hs Z
  z.all isFinW && coefOK Hs && zfScaleOK e H && H.all isFinW && decide (e ≤ 60) &&
    decide ((dq ((1023 + e) * 2 ^ 52) = 2 ^ e) ∧ isFinW ((1023 + e) * 2 ^ 52) = true) &&
    decide (0 ≤ R) && decide (Z ≤ 1 / 2) && decide (R ≤ 1 / 16) && decide (|c| ≤ 32) &&
    decide (R + 2 ^ zfK j / 2 ≤ |c|) && decide (1 / 4 ≤ m) && decide (qE Hs Z ≤ m / 2 ^ 69) &&
    decide (qM Hs Z ≤ 2 * m) && decide (qM Hs Z ≤ 2 ^ 50) &&
    decide (|a| ≤ 3 / 4 * (2 ^ zfK j / 2 ^ 53) * m) && decide (a = 0 ∨ 1 / 2 ^ 200 ≤ |a|) &&
    decide (|dq (z.getD 2 0)| ≤ |a| / 2 ^ 52)

theorem zf_okp : (List.range 30).all zfOKp = true := by decide +kernel

end Mathri.Lgamma
