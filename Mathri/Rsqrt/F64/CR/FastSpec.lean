/-
**`mathri_rsqrt_cr` with FMA rounds `1/√x` correctly in every mode** (`fastFn_spec`), with no axiom:
in round-to-nearest the fast path where its test passes (`fast_rn`), and the integer program, itself
proved in every mode (`rsF_isRound`), everywhere else.
-/
module

public import Mathri.Rsqrt.F64.CR.Fast
public import Mathri.Rsqrt.F64.CR.Spec
import Mathri.Rsqrt.F64.CR.FastErr
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Ovf
import Mathri.F64.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The range test holds on finite `x` with `2^-900 ≤ x ≤ 2^1000` only. -/
theorem fRange_spec {x : Binary64} (h : fRange x) :
    Fin64 x ∧ (2 : ℝ) ^ (-900 : ℤ) ≤ val x ∧ val x ≤ 2 ^ (1000 : ℤ) := by
  have hw := toNatBits_lt64 x
  unfold fRange at h
  rw [BitVec.toNat_sub, word_toNat, show (0x07b0000000000000#64).toNat = 0x07b0000000000000 from rfl,
    show (0x76c0000000000000#64).toNat = 0x76c0000000000000 from rfl] at h
  have h1 : 123 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x ∧
      ExecFloat.Binary.toNatBits x < 2023 * 2 ^ 52 := by omega
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have h63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
  have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hv := val_word fx h52
  rw [ite_eq_left h63, one_mul, Nat.mod_eq_of_lt h63] at hv
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits x)
  rw [← hv] at b1 b2
  exact ⟨fx, (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans b1,
    b2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩

/-- Off the range the program is the integer program. -/
theorem rsFastF_eq (m : Mode) {x : Binary64} (h : ¬ fRange x) : rsFastF m x = rsF m x := by
  unfold rsFastF; rw [ite_eq_right h]

/-- A finite correct rounding to nearest of `v > 2^-1074` is `IsRound .nearest`. -/
private theorem isRound_of_rn {v : ℝ} {y : Binary64} (hy : Fin64 y)
    (he : val y = Model.roundAt fmt v) (hv : (2 : ℝ) ^ (-1000 : ℤ) ≤ v) : IsRound .nearest v y := by
  have hle : |Model.roundAt fmt v| ≤ maxR := he ▸ abs_val_le_max hy
  have h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ Model.roundAt fmt v :=
    rn_ge ⟨1, -1000, by norm_num, by norm_num, by norm_num⟩ hv
  unfold IsRound
  rw [ite_eq_left hle]
  exact ⟨hy, he, fun h0 => absurd (h0 ▸ h1) (not_le.2 (two_zpow_pos _))⟩

/-- **The program on finite positive inputs**, finite. -/
theorem rsFastF_isRound (m : Mode) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (rsFastF m x) ∧ IsRound m (rsqrtR (val x)) (rsFastF m x) := by
  unfold rsFastF
  split_ifs with hr hm hc
  · exact rsF_isRound m hx hpos
  · obtain ⟨-, h1, h2⟩ := fRange_spec hr
    obtain ⟨f, v⟩ := fast_rn hx h1 h2 hc
    subst hm
    refine ⟨f, isRound_of_rn f v ?_⟩
    have ha : Real.sqrt (val x) ≤ 2 ^ (1000 : ℤ) := by
      rw [Real.sqrt_le_left (two_zpow_pos _).le, sq, ← zpow_add₀ (by norm_num)]
      exact h2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [rsqrtR, zpow_neg]
    exact inv_anti₀ (Real.sqrt_pos.2 hpos) ha
  · exact rsF_isRound m hx hpos
  · exact rsF_isRound m hx hpos

/-- The ends are those of the integer program. -/
theorem rsFastF_ends (m : Mode) : RsqrtEnds64 (rsFastF m) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := rsF_ends m
  have hp : ∀ {x : Binary64}, fRange x → Fin64 x ∧ 0 < val x := fun h =>
    ⟨(fRange_spec h).1, (two_zpow_pos _).trans_le (fRange_spec h).2.1⟩
  refine ⟨?_, ?_, ?_, fun x hx hneg => ?_, ?_, fun x hx => ?_⟩
  · rw [rsFastF_eq m (by unfold fRange zero64; decide)]; exact e1
  · rw [rsFastF_eq m (by unfold fRange Mathri.Rsqrt.nzero64; decide)]; exact e2
  · rw [rsFastF_eq m (by unfold fRange inf64; decide)]; exact e3
  · rw [rsFastF_eq m (fun h => absurd (hp h).2 (not_lt.2 hneg.le))]; exact e4 x hx hneg
  · rw [rsFastF_eq m (by unfold fRange ninf64; decide)]; exact e5
  · rw [rsFastF_eq m (fun h => sp64_nan_not_fin hx (hp h).1)]; exact e6 x hx

/-- **`mathri_rsqrt_cr` with FMA in every mode.** -/
theorem fastFn_spec (m : Mode) : RsqrtSpec64RM m (fastFn.runM m) := by
  rw [show fastFn.runM m = rsFastF m from funext (fastFn_runM m)]
  exact ⟨fun x hx hpos => (rsFastF_isRound m hx hpos).2, rsFastF_ends m⟩

/-- **`mathri_rsqrt_cr` with FMA in round-to-nearest**, as the family promises. -/
theorem fastFn_cr : RsqrtSpec64CR fastFn.run := by
  have e : fastFn.run = rsFastF .nearest :=
    funext fun x => (Fn1D.runM_nearest _ x).symm.trans (fastFn_runM .nearest x)
  rw [e]
  refine ⟨fun x hx hpos => ?_, rsFastF_ends .nearest⟩
  obtain ⟨f, h⟩ := rsFastF_isRound .nearest hx hpos
  exact ⟨f, rn_of_isRound f h⟩

end Mathri.Rsqrt.F64
