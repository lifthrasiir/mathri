/-
The binary32 ends of a value of magnitude below `2^-149`, the least positive binary32
(`enclX_min_pos`, `enclX_min_neg`: `[+0, 2^-149]` and `[-2^-149, -0]`), and `|x|` of a binary32
from the word of `|x|` near zero (`abs_val_sub`, `abs_ge_word`): the interval versions of `log1pf`,
`log2p1f` and `log10p1f`, whose value at `x = ±2^-149` (or `2^-148`) lies below `2^-149`.
-/
module

public import Mathri.F32.Directed
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Ends
import Mathri.F32.EndsX
import Mathri.F32.InShellSpec
import Mathri.F32.Interval
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `|x| = w·2^-149` for the word `w` of `|x|` below `2^23` (a subnormal or zero). -/
theorem abs_val_sub {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23) :
    |val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) * 2 ^ (-149 : ℤ) := by
  have he : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0 := by omega
  have hv := val_of_word_sub x he
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 23 = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    omega
  rw [hv, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (by positivity),
    abs_of_pos (zpow_pos (by norm_num) _), hm]

/-- `|x| ≥ k·2^-149` when the word of `|x|` is at least `k ≤ 2^23`. -/
theorem abs_ge_word {x : Binary32} (hx : Fin32 x) {k : ℕ} (hk : k ≤ 2 ^ 23)
    (h : k ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : (k : ℝ) * 2 ^ (-149 : ℤ) ≤ |val x| := by
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23
  · rw [abs_val_sub hs]
    have : (k : ℝ) ≤ ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this hp.le
  · have hc := word_cmp32 hx (c := 2 ^ 23) le_rfl
    have hw : wordAbs32 (2 ^ 23) = 2 ^ (-126 : ℤ) := by unfold wordAbs32; norm_num
    have h126 : 2 ^ (-126 : ℤ) ≤ |val x| := by
      rcases Nat.lt_or_ge (2 ^ 23) (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
      · rw [← hw]; exact (hc.2.2 h').le
      · rw [← hw]; exact (hc.2.1 (by omega)).ge
    have hk' : (k : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hk
    have : (k : ℝ) * 2 ^ (-149 : ℤ) ≤ 2 ^ 23 * 2 ^ (-149 : ℤ) := mul_le_mul_of_nonneg_right hk' hp.le
    have e : (2 : ℝ) ^ 23 * 2 ^ (-149 : ℤ) = 2 ^ (-126 : ℤ) := by norm_num
    linarith

/-- **`[+0, 2^-149]`** encloses strictly every value of `(0, 2^-149)`. -/
theorem enclX_min_pos {F : ℝ} (h0 : 0 < F) (h1 : F < 2 ^ (-149 : ℤ)) :
    EnclX (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 1) F := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 1) (q := 1 / 2 ^ 149) (by decide +kernel)
  obtain ⟨-, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  have hv1 : val (ExecFloat.Binary.ofNatBits 1 : Binary32) = 2 ^ (-149 : ℤ) := by
    rw [v1]; push_cast; norm_num
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 1 : Binary32) = 1 :=
    toNatBits_ofNatBits32 1 (by norm_num)
  have c0 : 0 < val (ExecFloat.Binary.ofNatBits 1 : Binary32) := by rw [hv1]; positivity
  have hE := encl_prev (f := F) f1 c0 (by rw [hv1]; exact h1.le)
    (by rw [hb, Nat.sub_self, v0]; push_cast; exact h0.le)
  rw [hb, Nat.sub_self] at hE
  obtain ⟨-, -, -, aP⟩ := prev_spec (.inl ⟨f1, c0⟩)
  rw [hb, Nat.sub_self, v0] at aP
  refine enclX_of hE (fun z hz e => ?_) (fun _ _ _ => ?_)
    (fun h => absurd h (not_lt.2 h0.le))
  · have := aP z hz (.inr (by rw [e, hv1]; exact h1)); push_cast at this; linarith only [this, e, h0]
  · rw [signBit_word _ (by norm_num)]; decide

/-- **`[-2^-149, -0]`** encloses strictly every value of `(-2^-149, 0)`. -/
theorem enclX_min_neg {F : ℝ} (h0 : F < 0) (h1 : -2 ^ (-149 : ℤ) < F) :
    EnclX (ExecFloat.Binary.ofNatBits 0x80000001) (ExecFloat.Binary.ofNatBits 0x80000000) F := by
  have hp := enclX_min_pos (F := -F) (by linarith only [h0]) (by linarith only [h1])
  obtain ⟨hE, hn, -, -⟩ := hp
  have e1 : -(ExecFloat.Binary.ofNatBits 1 : Binary32) = ExecFloat.Binary.ofNatBits 0x80000001 := by
    decide +kernel
  have e0 : -(ExecFloat.Binary.ofNatBits 0 : Binary32) = ExecFloat.Binary.ofNatBits 0x80000000 := by
    decide +kernel
  have hE' := encl_neg hE
  rw [neg_neg, e1, e0] at hE'
  refine enclX_of hE' (fun z hz e => hn (by decide +kernel) (-z) (neg_fin hz)
    (by rw [val_neg hz, e])) (fun h => absurd h (not_lt.2 h0.le)) (fun _ _ _ => ?_)
  rw [signBit_word _ (by norm_num)]; decide

end Mathri.F32
