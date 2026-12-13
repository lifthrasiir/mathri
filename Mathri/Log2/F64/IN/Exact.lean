/-
The exact results of the binary64 `log2_in`: the scaled input `x' = x·2^t` (`l64Pre`, `t = 0` or
`52`, `a = 1024 + t`) is normal, `x' = (2^52 + f)·2^(E - 1075)` from its word. With no fraction
bits (`f = 0`), `x` is the power of two `2^(E - 1023 - t)` and `c = (E + 1) - a` is `log2 x`, every
step exact (`l64Pow2_spec`). With fraction bits, `x` is no power of two (`l64_notPow2`), which the
fast and accurate paths need.
-/
module

public import Mathri.Log2.F64.IN.Fn
import Mathri.Log2.F64.Spec
import Mathri.Log2.Red
public import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem frac_word {w : ℕ} (hw : w < 2 ^ 64) : (BitVec.ofNat 64 w &&& wFrac64).toNat = w % 2 ^ 52 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show wFrac64.toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The scaled input and its word. -/
private theorem l64Pre_word {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    ∃ t : ℤ, (t = 0 ∨ t = 52) ∧ Fin64 (l64Pre x).1 ∧ Fin64 (l64Pre x).2.1 ∧
      val (l64Pre x).2.1 = 1024 + t ∧
      val x * 2 ^ t = ((2 ^ 52 + ExecFloat.Binary.toNatBits (l64Pre x).1 % 2 ^ 52 : ℕ) : ℝ) *
        2 ^ (((ExecFloat.Binary.toNatBits (l64Pre x).1 / 2 ^ 52 : ℕ) : ℤ) - 1075) ∧
      1 ≤ ExecFloat.Binary.toNatBits (l64Pre x).1 / 2 ^ 52 ∧
      ExecFloat.Binary.toNatBits (l64Pre x).1 / 2 ^ 52 < 2047 := by
  have hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    have := word_pos64 hx hpos; omega
  obtain ⟨fx', hlo, fa, hc⟩ := l64Pre_spec hx hpos hw63
  obtain ⟨w1, w2, wv⟩ := l64_word fx' hlo
  unfold wordAbs at wv
  have hE1 : 1 ≤ ExecFloat.Binary.toNatBits (l64Pre x).1 / 2 ^ 52 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]; omega
  have hE2 : ExecFloat.Binary.toNatBits (l64Pre x).1 / 2 ^ 52 < 2047 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  rcases hc with ⟨ha, hv, -⟩ | ⟨ha, hv, -⟩
  · exact ⟨0, .inl rfl, fx', fa, by rw [ha]; norm_num, by rw [wv, hv, zpow_zero, mul_one], hE1, hE2⟩
  · exact ⟨52, .inr rfl, fx', fa, by rw [ha]; norm_num, by rw [wv, hv]; norm_cast, hE1, hE2⟩

set_option maxRecDepth 8000 in
/-- **On a power of two the result is exact.** -/
theorem l64Pow2_spec {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) &&& wFrac64).toNat < (1#64).toNat) :
    Fin64 (l64Pow2 (l64Pre x).1 (l64Pre x).2.1) ∧
      val (l64Pow2 (l64Pre x).1 (l64Pre x).2.1) = Real.logb 2 (val x) := by
  unfold l64Pow2
  obtain ⟨t, ht, -, fa, va, hv, hE1, hE2⟩ := l64Pre_word hx hpos
  set w := ExecFloat.Binary.toNatBits (l64Pre x).1 with hwd
  have hw := toNatBits_lt64 (l64Pre x).1
  rw [frac_word hw, show (1#64).toNat = 1 from rfl] at h
  have hf : w % 2 ^ 52 = 0 := by omega
  set E := w / 2 ^ 52 with hEd
  -- `log2 x = E - 1023 - t`
  have hx2 : val x = 2 ^ ((E : ℤ) - 1023 - t) := by
    rw [hf, Nat.add_zero, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)] at hv
    have h2t : (0 : ℝ) < 2 ^ t := by positivity
    rw [show (E : ℤ) - 1023 - t = ((52 : ℕ) : ℤ) + ((E : ℤ) - 1075) - t by push_cast; ring,
      zpow_sub₀ (by norm_num), ← hv, mul_div_cancel_right₀ _ h2t.ne']
  have hlog : Real.logb 2 (val x) = (E : ℝ) - 1023 - t := by
    rw [hx2, ← mul_one ((2 : ℝ) ^ _), Mathri.Real.logb2_mul_zpow one_pos, Real.logb_one]
    push_cast; ring
  -- `c = (E + 1) - a`, exactly
  have hs : (BitVec.ofNat 64 w >>> 52).toNat = E := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow]
  obtain ⟨fc, vc⟩ := cvt_small (a := BitVec.ofNat 64 w >>> 52) (by rw [hs]; omega)
  rw [hs] at vc
  obtain ⟨f1, v1⟩ : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := Mathri.F64.wOne64_spec
  have hEr : (E : ℝ) < 2047 := by exact_mod_cast hE2
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hbig : (2048 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_of_eq_of_le (by norm_num : (2048 : ℝ) = 2 ^ (11 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have fs : Fin64 (cvt64F (BitVec.ofNat 64 w >>> 52) + d64 wOne64) :=
    add_fin fc f1 (by
      rw [vc, v1, abs_of_nonneg (by positivity)]
      exact le_trans (by linarith only [hEr]) hbig)
  have vs : val (cvt64F (BitVec.ofNat 64 w >>> 52) + d64 wOne64) = (E : ℝ) + 1 := by
    rw [add_exact fs (by
      rw [vc, v1]
      have := onGrid_int ((E : ℤ) + 1) (by rw [abs_lt]; constructor <;> omega)
      push_cast at this; exact this), vc, v1]
  have ht' : (t : ℝ) = 0 ∨ (t : ℝ) = 52 := by rcases ht with h | h <;> simp [h]
  have fr : Fin64 (cvt64F (BitVec.ofNat 64 w >>> 52) + d64 wOne64 - (l64Pre x).2.1) := by
    refine sub_fin fs fa (le_trans ?_ hbig)
    rw [vs, va, abs_le]
    constructor <;> rcases ht' with h | h <;> rw [h] <;> linarith only [hEr, hE0]
  refine ⟨fr, ?_⟩
  rw [sub_exact fr ?_, vs, va, hlog]
  · ring
  · rw [vs, va]
    have := onGrid_int ((E : ℤ) + 1 - (1024 + t)) (by
      rw [abs_lt]; constructor <;> rcases ht with h | h <;> rw [h] <;> omega)
    push_cast at this; exact this

/-- **Off the powers of two**: with fraction bits, `x` is no power of two. -/
theorem l64_notPow2 {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (h : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) &&& wFrac64).toNat <
      (1#64).toNat) :
    ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n := by
  obtain ⟨t, -, -, -, -, hv, -, -⟩ := l64Pre_word hx hpos
  set w := ExecFloat.Binary.toNatBits (l64Pre x).1 with hwd
  have hw := toNatBits_lt64 (l64Pre x).1
  rw [frac_word hw, show (1#64).toNat = 1 from rfl] at h
  have hf1 : 1 ≤ w % 2 ^ 52 := by omega
  have hf2 : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  intro n hn
  rw [hn, ← zpow_add₀ (by norm_num)] at hv
  set j := n + t - (((w / 2 ^ 52 : ℕ) : ℤ) - 1075) with hj
  have hm : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) = 2 ^ j := by
    rw [hj, zpow_sub₀ (by norm_num), hv, mul_div_cancel_right₀ _ (by positivity)]
  have h1 : (2 : ℝ) ^ (52 : ℤ) < 2 ^ j := by
    have : (1 : ℝ) ≤ (w % 2 ^ 52 : ℕ) := by exact_mod_cast hf1
    have e : ((2 ^ 52 : ℕ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) := by norm_num
    rw [← hm, Nat.cast_add]; linarith only [this, e]
  have h2 : (2 : ℝ) ^ j < 2 ^ (53 : ℤ) := by
    have : ((w % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 := by exact_mod_cast hf2
    have e : ((2 ^ 52 : ℕ) : ℝ) = 2 ^ 52 := by norm_num
    have e2 : (2 : ℝ) ^ (53 : ℤ) = 2 * 2 ^ 52 := by norm_num
    rw [← hm, Nat.cast_add, e2]; linarith only [this, e]
  rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at h1 h2
  omega

end Mathri.Log2
