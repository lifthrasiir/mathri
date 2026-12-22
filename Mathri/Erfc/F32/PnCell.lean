/-
The cells of the binary32 `erfc` tiers (`mathri_erfcf_pN`): `erfc (c + h) ≈ G(h)`, `c` the center
of the cell (`j/16` or `-j/16`), `h = x - c` exact, `|h| ≤ 1/32`, `G` a polynomial in `h` evaluated
by Horner's scheme in binary32 (`Mathri.Erf.hornerW`), one polynomial per cell.

A cell is checked by rational arithmetic that `decide +kernel` settles (`PCell.ok`): `1 - G`
against `erf` on `2^s` pieces of `[-1/32, 1/32]`, each by `Mathri.Real.abs_sub_erf_le_cellErrK`
about the piece's center, relative to `erfc` at the piece's right end (`pieceOK`). With the error of
Horner's scheme this gives `|fl(G(h)) - erfc x| ≤ ρ·erfc x + t·η` (`PCell.spec`): the rounding
errors that are absolute, `2^-150` per step in the subnormal range, are the `t·η`.
-/
module

public import Mathri.Erf.F32.PnCell
public import Mathri.Real.ErfK

@[expose] public section

namespace Mathri.Erfc

open Mathri.Real Mathri.F32 FloatLib.Floats FloatLib.Numerics
open Mathri.Erf (hornerW hornerE32 fq isFin32W forall₂_fq fH fH_eq hornerW_err hornerR_eq_pv
  pieceR pieceD exists_piece)

/-- The radius of a piece of `[-1/32, 1/32]` cut into `2^s`. -/
def pieceR (s : ℕ) : ℚ := Mathri.Erf.pieceR s / 2

/-- The center of piece `i`. -/
def pieceD (s i : ℕ) : ℚ := Mathri.Erf.pieceD s i / 2

/-- Some piece covers `h`. -/
theorem exists_piece (s : ℕ) {h : ℝ} (hh : |h| ≤ 1 / 32) :
    ∃ i < 2 ^ s, |h - pieceD s i| ≤ pieceR s := by
  obtain ⟨i, hi, hd⟩ := Mathri.Erf.exists_piece s (h := 2 * h) (by
    rw [abs_mul, abs_two]; linarith only [hh])
  refine ⟨i, hi, ?_⟩
  unfold pieceD pieceR
  push_cast
  have : h - (Mathri.Erf.pieceD s i : ℝ) / 2 = (2 * h - Mathri.Erf.pieceD s i) / 2 := by ring
  rw [this, abs_div, abs_two, div_le_div_iff_of_pos_right (by norm_num)]
  exact hd

/-- The check of piece `i` of the cell about `c`: `1 - G` shifted to the piece's center against
`erf` (`erfCellErrK`), and the bound of the whole step in `ρ`: the error of the polynomial and the
error of Horner's scheme, together within `ρ` times `erfc` at the right end and `t·η`. -/
def pieceOK (fm : Bool) (c : ℚ) (qs : List ℚ) (M n m s t : ℕ) (ρ : ℚ) (i : ℕ) : Bool :=
  let rs := pieceR s
  let d := pieceD s i
  let cp := c + d
  let Elo := 1 - (Enclosure.erf (cp + rs) n).hi
  let err := erfCellErrK 240 cp rs (pshift (padd [1] (psmul (-1) qs)) d) M n m
  decide (0 < M) && decide (0 < m) && decide (0 < Elo) && decide (pabs (erfU cp) rs ≤ 1) &&
    decide (err + hornerE32 fm (1 / 32) qs ≤ ρ * Elo + t * Mathri.Erf.fH)

/-- **A piece of a cell** about `c`: on it `G` and Horner's scheme are within `ρ·erfc + t·η` of
`erfc`, for `0 ≤ ρ`. -/
theorem piece_spec {fm : Bool} {c : ℚ} {qs : List ℚ} {M n m s t : ℕ} {ρ : ℚ} {i : ℕ}
    (hρ : 0 ≤ ρ) (hok : pieceOK fm c qs M n m s t ρ i = true) {h : ℝ}
    (hh : |h - pieceD s i| ≤ pieceR s) :
    |pv qs h - erfc (c + h)| + (hornerE32 fm (1 / 32) qs : ℝ) ≤ ρ * erfc (c + h) + t * η := by
  unfold pieceOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hM, hm⟩, hE⟩, hU⟩, hfin⟩ := hok
  set rs := pieceR s with hrs
  set d := pieceD s i with hd
  set cp := c + d with hcp
  set Elo := 1 - (Enclosure.erf (cp + rs) n).hi with hElo
  set P := pshift (padd [1] (psmul (-1) qs)) d with hP
  set err := erfCellErrK 240 cp rs P M n m with herr
  have hcell := abs_sub_erf_le_cellErrK 240 (c := cp) (r := rs) (P := P) (n := n) hM hm hU hh
  have hpv : pv P (h - d) = 1 - pv qs h := by
    rw [hP, pv_pshift, pv_padd, pv_psmul]; simp only [pv_cons, pv_nil]; push_cast; ring_nf
  have hcpr : ((cp : ℚ) : ℝ) + (h - d) = c + h := by rw [hcp]; push_cast; ring
  rw [hpv, hcpr] at hcell
  have hhi := ((Enclosure.converges_erf (cp + rs)).contains n).2
  have hhigh : (c : ℝ) + h ≤ ((cp + rs : ℚ) : ℝ) := by
    have := (abs_le.1 hh).2
    rw [hcp]; push_cast; linarith only [this]
  have hmono : erf (c + h) ≤ erf ((cp + rs : ℚ) : ℝ) := strictMono_erf.monotone hhigh
  have hErfc : (Elo : ℝ) ≤ erfc (c + h) := by
    have : ((Elo : ℚ) : ℝ) = 1 - ((Enclosure.erf (cp + rs) n).hi : ℝ) := by
      rw [hElo]; push_cast; ring
    unfold erfc
    linarith only [this, hhi, hmono]
  have hf : ((err + hornerE32 fm (1 / 32) qs : ℚ) : ℝ) ≤ ρ * Elo + t * η := by
    have : ((err + hornerE32 fm (1 / 32) qs : ℚ) : ℝ) ≤ ((ρ * Elo + t * Mathri.Erf.fH : ℚ) : ℝ) := by
      exact_mod_cast hfin
    rw [← Mathri.Erf.fH_eq]; push_cast at this ⊢; exact this
  have hcmp : (ρ : ℝ) * Elo ≤ ρ * erfc (c + h) :=
    mul_le_mul_of_nonneg_left hErfc (by exact_mod_cast hρ)
  have habs : |pv qs h - erfc (c + h)| = |1 - pv qs h - erf (c + h)| := by
    unfold erfc; rw [← abs_neg]; congr 1; ring
  rw [habs]
  push_cast at hf
  linarith only [hcell, hf, hcmp]

/-! ## A cell -/

/-- A cell: its coefficient words (lowest degree first), the number `2^s` of pieces, and the
parameters of its check (`M` the degree of Taylor's polynomial, `n` the precision of the
enclosures, `m` the pieces of the polynomial's bound). -/
structure PCell where
  ws : List ℕ
  s : ℕ
  M : ℕ
  n : ℕ
  m : ℕ

/-- The checks of the cell about `c`, for the Horner scheme `fm` and the bound `ρ`, `t·η` of
`|fl(G(h)) - erfc x|`. -/
def PCell.ok (fm : Bool) (ρ : ℚ) (t : ℕ) (c : ℚ) (e : PCell) : Bool :=
  e.ws.all isFin32W && decide (e.ws ≠ []) && (e.ws.map fq).all (fun q => decide (|q| ≤ 8)) &&
    (List.range (2 ^ e.s)).all (pieceOK fm c (e.ws.map fq) e.M e.n e.m e.s t ρ)

/-- **A cell**: `x = c + h` with `h` exact, `|h| ≤ 1/32`: Horner's scheme at `h` is finite and within
`ρ·erfc x + t·η` of `erfc x`. -/
theorem PCell.spec {fm : Bool} {ρ : ℚ} {t : ℕ} {c : ℚ} {e : PCell} (hρ : 0 ≤ ρ)
    (hok : e.ok fm ρ t c = true) {h : Binary32} (hh : Fin32 h) (hr : |val h| ≤ 1 / 32) :
    Fin32 (hornerW fm h e.ws) ∧
      |val (hornerW fm h e.ws) - erfc (c + val h)| ≤ ρ * erfc (c + val h) + t * η := by
  unfold PCell.ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hfin, hne⟩, h8⟩, hcell⟩ := hok
  have h8' : ∀ q ∈ e.ws.map fq, |q| ≤ 8 := fun q hq => by
    simpa using List.all_eq_true.1 h8 q hq
  have hne' : e.ws.map fq ≠ [] := by simpa using hne
  have hr' : |val h| ≤ ((1 / 32 : ℚ) : ℝ) := by push_cast; exact hr
  obtain ⟨hf, he⟩ := hornerW_err fm (R := 1 / 32) (by norm_num) (by norm_num) hh hr'
    (forall₂_fq hfin) h8' hne'
  rw [hornerR_eq_pv] at he
  obtain ⟨i, hi, hid⟩ := exists_piece e.s hr
  have hp := piece_spec hρ (List.all_eq_true.1 hcell i (List.mem_range.2 hi)) hid
  refine ⟨hf, ?_⟩
  have h1 := abs_sub_le (val (hornerW fm h e.ws)) (pv (e.ws.map fq) (val h)) (erfc (c + val h))
  have h2 := add_le_add_left he |pv (e.ws.map fq) (val h) - erfc (c + val h)|
  calc |val (hornerW fm h e.ws) - erfc (c + val h)|
      ≤ |val (hornerW fm h e.ws) - pv (e.ws.map fq) (val h)| +
        |pv (e.ws.map fq) (val h) - erfc (c + val h)| := h1
    _ ≤ (hornerE32 fm (1 / 32) (e.ws.map fq) : ℝ) +
        |pv (e.ws.map fq) (val h) - erfc (c + val h)| := h2
    _ = |pv (e.ws.map fq) (val h) - erfc (c + val h)| +
        (hornerE32 fm (1 / 32) (e.ws.map fq) : ℝ) := add_comm _ _
    _ ≤ _ := hp

end Mathri.Erfc
