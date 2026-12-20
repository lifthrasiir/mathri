/-
The ends of the binary32 `tgamma` (`endsF`): the finite non-poles keep their result (`endsF_reg`),
NaN gives NaN, `±0` give `±∞`, `+∞` gives `+∞`, `-∞` and the negative integers NaN.
-/
module

public import Mathri.Tgamma.F32.Fn
public import Mathri.Tgamma.Spec
import Mathri.Tgamma.F32.Path
import Mathri.Pow.F32.Word
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Pow (yIntW)
open Mathri.F32 (inf32 ninf32 zero32)

/-- `endsF` passes the finite non-poles' result. -/
theorem endsF_reg {x : Binary32} (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (r : Binary32) : endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) r = r := by
  have hw := F32.bits32_lt x
  have h0 : F32.val x ≠ 0 := fun h => hreg 0 (by rw [h]; simp)
  obtain ⟨hs1, hs2, hs3, hs4⟩ := F32.val_word_sign x hx
  have ha := F32.word_abs_toNat _ hw
  unfold endsF
  rw [ite_eq_left (by rw [ha]; have := F32.fin_ax hx; rwa [F32.ax_toNat] at this)]
  rw [ite_eq_right (by
    intro h; have := congrArg BitVec.toNat h; rw [ha] at this
    exact h0 (hs4 this))]
  rw [ite_eq_right]
  intro hn
  unfold negInt at hn
  split_ifs at hn with h1
  · rw [F32.word32_toNat, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl] at h1
    have hxn : F32.val x < 0 := lt_of_le_of_ne (hs2 (by omega)) h0
    have h2 := hn
    obtain ⟨k, hk⟩ := (Mathri.Pow.isInt_val_iff hx h0 _ ha).1 h2
    have hk0 : k < 0 := by
      by_contra hk0; push Not at hk0
      have : (0 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith only [hk, hxn, this]
    exact hreg (-k).toNat (by
      rw [hk]
      have : (((-k).toNat : ℕ) : ℝ) = ((-k : ℤ) : ℝ) := by
        rw [show (((-k).toNat : ℕ) : ℝ) = (((-k).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
      rw [this]; push_cast; ring)

private theorem nan_word {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have hn := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
  omega

/-- NaN is off the kernel's path. -/
theorem onKer_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = false := by
  have hw := F32.bits32_lt x
  have hn := nan_word hx
  have ha := F32.word_abs_toNat _ hw
  have := (onKer_iff (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).not.2 (by
    unfold KerW; rw [ha, F32.word32_toNat]; unfold wXHI wNeg; omega)
  simpa using this

/-- NaN gives NaN. -/
theorem endsF_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) (r : Binary32) :
    ExecFloat.Binary.isNaN (endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) r) = true := by
  have hw := F32.bits32_lt x
  have hn := nan_word hx
  have ha := F32.word_abs_toNat _ hw
  unfold endsF
  rw [ha, ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
    ite_eq_right (by
      intro h; have := congrArg BitVec.toNat h
      rw [F32.word32_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this; omega)]
  decide

/-- `±0` give `±∞`, `+∞` gives `+∞`, `-∞` NaN. -/
theorem endsF_zero :
    (∀ r, endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits zero32)) r = inf32) ∧
    (∀ r, endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits nzero32)) r = ninf32) ∧
    (∀ r, endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits inf32)) r = inf32) ∧
    (∀ r, ExecFloat.Binary.isNaN (endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits ninf32)) r) =
      true) := by
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · unfold endsF zero32; simp +decide only [ite_true, ite_false]
  · unfold endsF nzero32; simp +decide only [ite_true, ite_false]
  · unfold endsF inf32; simp +decide only [ite_true, ite_false]
  · unfold endsF ninf32; simp +decide only [ite_true, ite_false]

/-- A negative integer's word: the sign bit and `yIntW`. -/
theorem pole_word {x : Binary32} (hx : F32.Fin32 x) {n : ℕ} (hn : 0 < n) (hv : F32.val x = -(n : ℝ)) :
    0x80000000 ≤ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat ∧
      yIntW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) = true := by
  have hw := F32.bits32_lt x
  have ha := F32.word_abs_toNat _ hw
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : F32.val x ≠ 0 := by rw [hv]; linarith only [hn']
  obtain ⟨hs1, -, -, -⟩ := F32.val_word_sign x hx
  refine ⟨?_, (Mathri.Pow.isInt_val_iff hx h0 _ ha).2 ⟨-(n : ℤ), by rw [hv]; push_cast; ring⟩⟩
  rw [F32.word32_toNat]; by_contra h; push Not at h
  have := hs1 h; rw [hv] at this; linarith only [this, hn']

/-- The negative integers give NaN. -/
theorem endsF_pole {x : Binary32} (hx : F32.Fin32 x) {n : ℕ} (hn : 0 < n)
    (hv : F32.val x = -(n : ℝ)) (r : Binary32) :
    ExecFloat.Binary.isNaN (endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) r) = true := by
  have hw := F32.bits32_lt x
  have ha := F32.word_abs_toNat _ hw
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : F32.val x ≠ 0 := by rw [hv]; linarith only [hn']
  obtain ⟨-, -, -, hs4⟩ := F32.val_word_sign x hx
  obtain ⟨hs, hi⟩ := pole_word hx hn hv
  unfold endsF
  rw [ite_eq_left (by rw [ha]; have := F32.fin_ax hx; rwa [F32.ax_toNat] at this),
    ite_eq_right (by
      intro h; have := congrArg BitVec.toNat h; rw [ha] at this
      exact h0 (hs4 this)),
    ite_eq_left (show negInt _ = true by
      unfold negInt
      rw [ite_eq_left (by rw [show (0x7fffffff#32).toNat = 0x7fffffff from rfl]; omega)]
      exact hi)]
  decide

end Mathri.Tgamma
