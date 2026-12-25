/-
What the checks of the binary32 cells of `erfc` (`Mathri.Erfc.PCell`) take from here: the rational values of
binary32 words, and the pieces of a cell.
-/
module

public import Mathri.Erf.F32.PnHorner
public import Mathri.Erf.F32.Poly

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F32 FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerR hornerB)

/-! ## The words -/

/-- The rational value of a binary32 word, `0` when it has none. -/
def fq (w : ℕ) : ℚ := (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32)).getD 0

/-- Whether a binary32 word is finite. -/
def isFin32W (w : ℕ) : Bool :=
  (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32)).isSome

theorem decodes_fq {w : ℕ} (h : isFin32W w = true) : decodes w (fq w) = true := by
  unfold isFin32W at h; unfold decodes fq
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  rw [hq]; simp

theorem forall₂_fq : ∀ {ws : List ℕ}, ws.all isFin32W = true →
    List.Forall₂ (fun w c => decodes w c = true) ws (ws.map fq)
  | [], _ => .nil
  | w :: ws, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact .cons (decodes_fq h.1) (forall₂_fq h.2)

/-! ## The pieces of a cell -/

/-- The radius of a piece of `[-1/16, 1/16]` cut into `2^s`. -/
def pieceR (s : ℕ) : ℚ := 1 / 16 / 2 ^ s

/-- The center of piece `i`. -/
def pieceD (s i : ℕ) : ℚ := -1 / 16 + (2 * i + 1) * pieceR s

/-- Some piece covers `h`. -/
theorem exists_piece (s : ℕ) {h : ℝ} (hh : |h| ≤ 1 / 16) :
    ∃ i < 2 ^ s, |h - pieceD s i| ≤ pieceR s := by
  have hrR : (pieceR s : ℝ) = 1 / 16 / 2 ^ s := by unfold pieceR; push_cast; ring
  have hr : (0 : ℝ) < pieceR s := by rw [hrR]; positivity
  set t : ℝ := (h + 1 / 16) / (2 * pieceR s) with ht
  have ht0 : 0 ≤ t :=
    div_nonneg (by linarith only [(abs_le.1 hh).1]) (by linarith only [hr])
  have h2s : (2 ^ s : ℝ) * (2 * pieceR s) = 1 / 8 := by
    rw [hrR]; field_simp; ring
  have htN : t ≤ 2 ^ s := by
    have := (abs_le.1 hh).2
    rw [ht, div_le_iff₀ (by positivity)]; nlinarith only [this, h2s]
  have hN : 0 < 2 ^ s := by positivity
  refine ⟨min ⌊t⌋₊ (2 ^ s - 1), ?_, ?_⟩
  · have : 2 ^ s - 1 < 2 ^ s := Nat.sub_lt hN one_pos
    omega
  · set i := min ⌊t⌋₊ (2 ^ s - 1) with hi
    have hi1 : (i : ℝ) ≤ t := by
      refine le_trans ?_ (Nat.floor_le ht0)
      exact_mod_cast Nat.min_le_left _ _
    have hi2 : t ≤ i + 1 := by
      rcases le_total ⌊t⌋₊ (2 ^ s - 1) with hle | hle
      · rw [hi, min_eq_left hle]; exact (Nat.lt_floor_add_one t).le
      · rw [hi, min_eq_right hle]
        have : ((2 ^ s - 1 : ℕ) : ℝ) = 2 ^ s - 1 := by
          rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
        rw [this]; linarith only [htN]
    have hpd : (pieceD s i : ℝ) = -1 / 16 + (2 * i + 1) * pieceR s := by
      unfold pieceD; push_cast; ring
    have hp2 : (2 : ℝ) * pieceR s * t = h + 1 / 16 := by
      rw [ht]; field_simp
    rw [hpd, abs_le]
    constructor <;> nlinarith only [hi1, hi2, hp2, hr]

end Mathri.Erf
