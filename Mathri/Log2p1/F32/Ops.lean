/-
The operations of the binary32 `log2p1` programs that are not binary64 arithmetic: the conversion
`rnd` (binary64 to binary32) in any mode, relative within `2^-23` in the normal range
(`rnd32M_rel`) and exact on a binary32 value (`rnd32M_ext`); and the exactness of `1 + x` in
binary64 for a binary32 `-1 < x < 2^24` with `|x| ≥ 2^-13` (`onGrid_one_add`).

`rnd32M_spec` restates `Mathri.F64.rndM_spec`, which is private there (a move candidate).
-/
module

public import Mathri.F64.Mode
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `rnd` in any mode is the binary32 rounding in that mode, up to the largest finite binary32. -/
theorem rnd32M_spec (m : Mode) {a : Binary64} (ha : Fin64 a)
    (hr : |val a| ≤ (Model.posMaxFinite F32.fmt).toReal) :
    F32.Fin32 (rndM m a) ∧ F32.val (rndM m a) = Model.roundAt F32.fmt (val a) m := by
  obtain ⟨h1, h2⟩ := Model.cast_finite_roundAt F32.fmt_ieee m ha hr
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold rndM F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

/-- In the normal range, binary32 rounding in any mode is within `2^-23·|z|` of `z`. -/
theorem roundAt32M_rel (m : Mode) {z : ℝ} (hz : (2 : ℝ) ^ (-126 : ℤ) ≤ |z|) :
    |Model.roundAt F32.fmt z m - z| ≤ |z| / 2 ^ 23 := by
  rw [Model.roundAt_eq_round]
  refine (round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) _ z).trans ?_
  have hmin : Model.minNormalAt F32.fmt = (2 : ℝ) ^ (-126 : ℤ) := by
    rw [Model.minNormalAt, bpow_binaryRadix]; rfl
  have h := Model.ulpAt_le_of_minNormalAt_le F32.fmt (x := z) (hmin ▸ hz)
  rw [bpow_binaryRadix, F32.fmt_frac] at h
  refine h.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, mul_comm]; norm_num

/-- **`rnd` in any mode** on a binary64 in the normal binary32 range: within `2^-23` relatively. -/
theorem rnd32M_rel (m : Mode) {a : Binary64} (ha : Fin64 a) (hlo : (2 : ℝ) ^ (-126 : ℤ) ≤ |val a|)
    (hhi : |val a| ≤ 2 ^ 127) :
    F32.Fin32 (rndM m a) ∧ |F32.val (rndM m a) - val a| ≤ |val a| / 2 ^ 23 := by
  have hmax : |val a| ≤ (Model.posMaxFinite F32.fmt).toReal :=
    hhi.trans (le_of_eq_of_le (by norm_num) F32.big_le_posMax)
  obtain ⟨f, v⟩ := rnd32M_spec m ha hmax
  exact ⟨f, by rw [v]; exact roundAt32M_rel m hlo⟩

/-- **`rnd` of a binary32's extension** is that binary32's value, in any mode. -/
theorem rnd32M_ext (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    F32.Fin32 (rndM m (extM m x)) ∧ F32.val (rndM m (extM m x)) = F32.val x := by
  obtain ⟨fe, ve⟩ := extM_spec m hx
  have hmax : |val (extM m x)| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [ve]; exact Model.abs_toReal_le_posMaxFinite_of_isFinite _ hx
  obtain ⟨f, v⟩ := rnd32M_spec m fe hmax
  refine ⟨f, ?_⟩
  rw [v, ve]
  exact Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 (F32.onGrid_val hx)) m

/-- **`1 + x` is a binary64** for a binary32 `-1 < x < 2^24` with `|x| ≥ 2^-13`. -/
theorem onGrid_one_add {x : Binary32} (hx : F32.Fin32 x) (hs : 1 / 2 ^ 13 ≤ |F32.val x|)
    (hl : -1 < F32.val x) (hb : F32.val x < 2 ^ 24) : OnGrid (1 + F32.val x) := by
  obtain ⟨M, e, hX, hM, -⟩ := F32.onGrid_val hx
  have hM' : |(M : ℝ)| < 2 ^ 24 := by exact_mod_cast hM
  have he : -36 ≤ e := by
    by_contra h
    push Not at h
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-37 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |F32.val x| < 2 ^ 24 * 2 ^ (-37 : ℤ) := by
      rw [hX, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      calc |(M : ℝ)| * 2 ^ e ≤ |(M : ℝ)| * 2 ^ (-37 : ℤ) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ < 2 ^ 24 * 2 ^ (-37 : ℤ) := mul_lt_mul_of_pos_right hM' (by positivity)
    have : (2 : ℝ) ^ 24 * 2 ^ (-37 : ℤ) = 1 / 2 ^ 13 := by norm_num
    rw [this] at h2
    exact absurd hs (not_le.2 h2)
  rcases le_or_gt 0 e with h0 | h0
  · -- an integer
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = k := ⟨e.toNat, by omega⟩
    have hint : 1 + F32.val x = ((1 + M * 2 ^ k : ℤ) : ℝ) := by
      rw [hX]; push_cast; rw [zpow_natCast]
    rw [hint]
    refine onGrid_int _ ?_
    have hv : |((1 + M * 2 ^ k : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [← hint, abs_lt]; constructor <;> linarith
    exact_mod_cast hv
  · -- a multiple of `2^e`, `-36 ≤ e < 0`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, -e = k := ⟨(-e).toNat, by omega⟩
    have hk36 : k ≤ 36 := by omega
    have hsum : 1 + F32.val x = ((2 ^ k + M : ℤ) : ℝ) * 2 ^ e := by
      rw [hX]; push_cast
      rw [add_mul, ← zpow_natCast, ← hk, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
    rw [hsum]
    refine onGrid_of_int _ e ?_ (by omega)
    have h2k : (2 : ℤ) ^ k ≤ 2 ^ 36 := pow_le_pow_right₀ (by norm_num) hk36
    have : |(2 : ℤ) ^ k + M| ≤ 2 ^ k + |M| := by
      have := abs_add_le ((2 : ℤ) ^ k) M
      rwa [abs_of_pos (by positivity : (0 : ℤ) < 2 ^ k)] at this
    omega

end Mathri.Log2p1
