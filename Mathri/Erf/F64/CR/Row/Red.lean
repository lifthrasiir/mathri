/-
The reduction of the first stage of `erf_cr` and `erfc_cr` with FMA (docs/erf.md): the cell
`j/16` nearest to `0 ≤ a ≤ 6`, by one addition to nearest:

    s = a + 1.5·2^48,   j = the low half of the word of s,   z = a - (s - 1.5·2^48) = a - j/16, exact
-/
module

public import Mathri.F64.Ops
public import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Split
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `1.5·2^48`. -/
def rwM : ℕ := 0x42f8000000000000

/-- `s`. -/
def rwS (a : Binary64) : Binary64 := a + f64w rwM

/-- `j`. -/
def rwJ (a : Binary64) : BitVec 32 := (bits64 (rwS a)).setWidth 32

/-- `z`. -/
def rwZ (a : Binary64) : Binary64 := a - (rwS a - f64w rwM)

private theorem rwM_spec : Fin64 (f64w rwM) ∧ val (f64w rwM) = 422212465065984 := by
  have := of_decodes (w := rwM) (q := 422212465065984) (by decide +kernel)
  exact ⟨this.1, by unfold f64w; rw [this.2]; push_cast; ring⟩

private theorem grid16 (n : ℤ) (hn : |n| < 2 ^ 53) : OnGrid ((n : ℝ) / 16) := by
  have := onGrid_of_int n (-4) hn (by norm_num)
  rwa [show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num, ← div_eq_mul_one_div] at this

/-- `RN(a + 1.5·2^48) = 1.5·2^48 + j/16`. -/
private theorem rw_round {W : ℝ} (h0 : 0 ≤ W) (h1 : W ≤ 6) :
    ∃ j : ℕ, j ≤ 96 ∧ Model.roundAt fmt (W + 422212465065984) = 422212465065984 + j / 16 ∧
      |W - j / 16| ≤ 1 / 32 := by
  set z := W + 422212465065984 with hz
  have g0 : OnGrid 422212465065984 := by exact_mod_cast onGrid_int 422212465065984 (by norm_num)
  have g1 : OnGrid (422212465065984 + 6) := by
    exact_mod_cast onGrid_int (422212465065984 + 6) (by norm_num)
  have r0 : 422212465065984 ≤ Model.roundAt fmt z := rn_ge g0 (by linarith only [hz, h0])
  have r1 : Model.roundAt fmt z ≤ 422212465065984 + 6 := rn_le g1 (by linarith only [hz, h1])
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_roundAt z) 48 (by
    rw [abs_of_nonneg (by linarith only [r0])]
    exact le_trans (by norm_num) r0)
  rw [show (2 : ℝ) ^ (48 - 52 : ℤ) = 1 / 16 by norm_num] at hn
  have n0 : 6755399441055744 ≤ n := by
    have : (6755399441055744 : ℝ) ≤ n := by linarith only [hn, r0]
    exact_mod_cast this
  have n1 : n ≤ 6755399441055840 := by
    have : (n : ℝ) ≤ 6755399441055840 := by linarith only [hn, r1]
    exact_mod_cast this
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n = 6755399441055744 + j := ⟨(n - 6755399441055744).toNat, by omega⟩
  have hnj : (n : ℝ) = 6755399441055744 + j := by rw [hj]; push_cast; ring
  have e : Model.roundAt fmt z = 422212465065984 + j / 16 := by rw [hn, hnj]; ring
  refine ⟨j, by omega, e, ?_⟩
  have hr := abs_sub_round (16 * W)
  have hr' := abs_le.1 hr
  have m0 : -1 < round (16 * W) := by
    have : (-1 : ℝ) < round (16 * W) := by linarith only [hr'.2, h0]
    exact_mod_cast this
  have m1 : round (16 * W) < 97 := by
    have : (round (16 * W) : ℝ) < 97 := by linarith only [hr'.1, h1]
    exact_mod_cast this
  have hnear := round_nearest (grid16 (6755399441055744 + round (16 * W))
    (by rw [abs_lt]; constructor <;> omega)) z
  push_cast at hnear
  rw [e, hz] at hnear
  rw [show (6755399441055744 + (round (16 * W) : ℝ)) / 16 - (W + 422212465065984) =
    -((16 * W - round (16 * W)) / 16) by ring, abs_neg, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 16)] at hnear
  rw [show (422212465065984 : ℝ) + j / 16 - (W + 422212465065984) = -(W - j / 16) by ring,
    abs_neg] at hnear
  linarith only [hnear, hr]

/-- **The reduction.** -/
theorem row_red {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 6) :
    ∃ j : ℕ, j ≤ 96 ∧ rwJ a = BitVec.ofNat 32 j ∧ |val a - j / 16| ≤ 1 / 32 ∧
      Fin64 (rwZ a) ∧ val (rwZ a) = val a - j / 16 := by
  obtain ⟨fM, vM⟩ := rwM_spec
  obtain ⟨j, hj, hr, hd⟩ := rw_round h0 h1
  obtain ⟨fs, vs⟩ := add_ok fa fM (by
    rw [vM, abs_of_nonneg (by linarith only [h0])]
    exact le_trans (by linarith only [h1]) (show (2 : ℝ) ^ 60 ≤ _ by norm_num))
  rw [vM, hr] at vs
  unfold rwJ rwZ
  change Fin64 (rwS a) at fs
  change val (rwS a) = _ at vs
  generalize rwS a = s at *
  have hjr : (j : ℝ) ≤ 96 := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- the word
  have hw : ExecFloat.Binary.toNatBits s = rwM + j := by
    have hp := pos_word fs (by
      rw [vs]
      refine le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ 0 by norm_num)) ?_
      rw [zpow_zero]; linarith only [hj0])
    have hv := val_word fs (by omega)
    rw [ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at hv
    have hc : wordAbs (rwM + j) = 422212465065984 + j / 16 := by
      unfold wordAbs rwM
      rw [show (0x42f8000000000000 + j) / 2 ^ 52 = 1071 by omega,
        show (0x42f8000000000000 + j) % 2 ^ 52 = 2251799813685248 + j by omega]
      push_cast
      rw [show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num]
      ring
    rw [vs, ← hc] at hv
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits s) (rwM + j) with h | h | h
    · exact absurd hv (ne_of_gt (wordAbs_lt (by omega) h))
    · exact h
    · exact absurd hv (ne_of_lt (wordAbs_lt (by unfold rwM; omega) h))
  have gj : OnGrid ((j : ℝ) / 16) := by
    have := grid16 j (by rw [Nat.abs_cast]; omega); push_cast at this; exact this
  obtain ⟨fd, vd⟩ := sub_ex fs fM (by
    rw [vM, vs, show (422212465065984 : ℝ) + j / 16 - 422212465065984 = j / 16 by ring]; exact gj)
    (by rw [vM, vs, show (422212465065984 : ℝ) + j / 16 - 422212465065984 = j / 16 by ring,
          abs_of_nonneg (by positivity)]; linarith only [hjr])
  have ed : val (s - f64w rwM) = j / 16 := by rw [vd, vM, vs]; ring
  have gz : OnGrid (val a - j / 16) := by
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · simpa using onGrid_val fa
    · have h1j : (1 : ℝ) ≤ j := by exact_mod_cast hjp
      obtain ⟨d1, d2⟩ := abs_le.1 hd
      rw [← sterbenz (onGrid_val fa) gj (by linarith only [d2, h1j]) (by linarith only [d1, h1j])]
      exact onGrid_roundAt _
  obtain ⟨fz, vz⟩ := sub_ex fa fd (by rw [ed]; exact gz)
    (by rw [ed]; exact hd.trans (by norm_num))
  refine ⟨j, hj, ?_, hd, fz, by rw [vz, ed]⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, sp64_bits, hw, BitVec.toNat_ofNat]
  unfold rwM; omega

end Mathri.Erf
