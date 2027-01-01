/-
The constant ends of the binary64 `sinh_in`, `cosh_in` and `tanh_in`, with no axiom: past the
overflow word `sinh |x|` and `cosh x` exceed `2^1024`, so the largest finite binary64 truncates them
(`maxF_truncOK`, `sinh_ovf`, `cosh_ovf`); from `19` on, `1 - 2^-53 < tanh x < 1` (`e^38 > 2^54`), so `1 - 2^-53` truncates
`tanh x` (`pred1_truncOK`, `tanh_ge19`).
-/
module

public import Mathri.F64.EndsZ
public import Mathri.F64.EndsW
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Interval
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.Exp.F64.IN.Tiny

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The largest finite binary64 truncates every `v ≥ 2^1024`.** -/
theorem maxF_truncOK {v : ℝ} (hv : 2 ^ 1024 ≤ v) :
    TruncOK (ExecFloat.Binary.ofNatBits wMaxF : Binary64) v := by
  have o := of_decodes (w := wMaxF) (q := 9007199254740991 * 2 ^ 971) (by decide +kernel)
  have fc := o.1
  have vc : val (ExecFloat.Binary.ofNatBits wMaxF : Binary64) = 9007199254740991 * 2 ^ 971 := by
    rw [o.2]; norm_num
  have hlt : (9007199254740991 : ℝ) * 2 ^ 971 < 2 ^ 1024 := by norm_num
  have wc : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits wMaxF : Binary64) % 2 ^ 63 =
    wMaxF := by
    rw [toNatBits_ofNatBits_lt _ (by unfold wMaxF; norm_num)]; unfold wMaxF; norm_num
  -- every finite binary64 is at most `|c|` and below `2^1024`
  have hle : ∀ w : Binary64, Fin64 w →
      |val w| ≤ |val (ExecFloat.Binary.ofNatBits wMaxF : Binary64)| := by
    intro w hw
    have hfw := (fin_iff_word64 w).1 hw
    have hm : ExecFloat.Binary.toNatBits w % 2 ^ 63 ≤ wMaxF := by
      have := toNatBits_lt64 w; unfold wMaxF; omega
    rcases hm.lt_or_eq with h | h
    · exact (abs_lt_of_magW' hw fc (by rw [wc]; exact h)).le
    · rw [abs_val_word hw, abs_val_word fc, h, wc]
  refine ⟨fc, by rw [vc]; positivity, by rw [vc, abs_of_pos (by positivity),
      abs_of_pos (by linarith only [hv, hlt])]; linarith only [hv, hlt],
    fun w hw h => absurd h (not_lt.2 (hle w hw)), fun w hw h => ?_⟩
  have := hle w hw
  rw [h, vc, abs_of_pos (by positivity), abs_of_pos (by linarith only [hv, hlt])] at this
  linarith only [this, hv, hlt]
where
  abs_lt_of_magW' {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
      (h : ExecFloat.Binary.toNatBits a % 2 ^ 63 < ExecFloat.Binary.toNatBits b % 2 ^ 63) :
      |val a| < |val b| := by
    rw [abs_val_word ha, abs_val_word hb]
    exact wordVal_lt h

/-- `1 - 2^-53`, the binary64 below `1`. -/
def wPred1 : Nat := 0x3fefffffffffffff

/-- **`1 - 2^-53` truncates every `v ∈ (1 - 2^-53, 1)`.** -/
theorem pred1_truncOK {v : ℝ} (h1 : 1 - 1 / 2 ^ 53 < v) (h2 : v < 1) :
    TruncOK (ExecFloat.Binary.ofNatBits wPred1 : Binary64) v := by
  have o := of_decodes (w := wPred1) (q := 1 - 1 / 2 ^ 53) (by decide +kernel)
  have fc := o.1
  have vc : val (ExecFloat.Binary.ofNatBits wPred1 : Binary64) = 1 - 1 / 2 ^ 53 := by
    rw [o.2]; norm_num
  have hc0 : (0 : ℝ) < 1 - 1 / 2 ^ 53 := by norm_num
  refine ⟨fc, by rw [vc]; exact mul_pos hc0 (by linarith only [h1, hc0]),
    by rw [vc, abs_of_pos hc0, abs_of_pos (by linarith only [h1, hc0])]; exact h1,
    fun w hw h => ?_, fun w hw h => ?_⟩
  · rw [vc, abs_of_pos hc0] at h
    rw [abs_of_pos (by linarith only [h1, hc0])]
    by_contra hc
    have hw1 : |val w| < 1 := by linarith only [hc, h2]
    by_cases hs : 0 ≤ val w
    · rw [abs_of_nonneg hs] at h hw1
      have := Mathri.Exp.below_one hw (by linarith only [h, hc0]) hw1
      linarith only [this, h]
    · rw [abs_of_neg (not_le.1 hs)] at h hw1
      have := Mathri.Exp.below_one (neg_fin hw) (by rw [val_neg hw]; linarith only [h, hc0])
        (by rw [val_neg hw]; exact hw1)
      rw [val_neg hw] at this
      linarith only [this, h]
  · have := Mathri.Exp.below_one hw (by rw [h]; linarith only [h1]) (by rw [h]; exact h2)
    rw [h] at this
    linarith only [this, h1]

/-- **`tanh a > 1 - 2^-53` from `a = 19`**: `1 - tanh a = 2/(e^(2a) + 1) < 2·e^-38 < 2^-53`. -/
theorem tanh_ge19 {a : ℝ} (h : 19 ≤ a) : 1 - 1 / 2 ^ 53 < Real.tanh a ∧ Real.tanh a < 1 := by
  refine ⟨?_, Real.tanh_lt_one a⟩
  have he : (2 : ℝ) ^ 54 < Real.exp (2 * a) := by
    have h1 := Real.exp_one_gt_d9
    have h38 : Real.exp 38 ≤ Real.exp (2 * a) := Real.exp_le_exp.2 (by linarith only [h])
    have e38 : Real.exp 38 = Real.exp 1 ^ 38 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hp : (2.7182818283 : ℝ) ^ 38 < Real.exp 1 ^ 38 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hn : (2 : ℝ) ^ 54 < 2.7182818283 ^ 38 := by norm_num
    linarith only [h38, e38, hp, hn]
  have hE := Real.exp_pos (2 * a)
  have ht : Real.tanh a = 1 - 2 / (Real.exp (2 * a) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h0 : Real.exp a * Real.exp a = Real.exp (2 * a) := by rw [← Real.exp_add]; ring_nf
    have hx := Real.exp_pos a
    have hn : Real.exp (-a) = 1 / Real.exp a := by rw [Real.exp_neg, one_div]
    rw [hn, ← h0]
    field_simp
    ring
  rw [ht]
  have : 2 / (Real.exp (2 * a) + 1) < 1 / 2 ^ 53 := by
    rw [div_lt_div_iff₀ (by linarith only [hE]) (by norm_num)]
    linarith only [he]
  linarith only [this]

/-! ## The overflow -/

private theorem exp_ovf {a : ℝ} (h : 711 ≤ a) : 2 ^ 1025 + 1 ≤ Real.exp a := by
  have l2 := Real.log_two_lt_d9
  have e : Real.exp (1025 * Real.log 2) = 2 ^ 1025 := by
    rw [show (1025 : ℝ) = (1025 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
  have := Real.exp_le_exp.2 (show 1025 * Real.log 2 + 1 / 2 ≤ a by linarith only [h, l2])
  rw [Real.exp_add, e] at this
  have half : 3 / 2 ≤ Real.exp (1 / 2) := by
    have := Real.add_one_le_exp (1 / 2 : ℝ); linarith only [this]
  have b := (mul_le_mul_of_nonneg_left half (by positivity : (0 : ℝ) ≤ 2 ^ 1025)).trans this
  have one : (2 : ℝ) ≤ 2 ^ 1025 :=
    le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  generalize (2 : ℝ) ^ 1025 = P at b one ⊢
  linarith only [b, one]

theorem sinh_ovf {a : ℝ} (h : 711 ≤ |a|) : 2 ^ 1024 ≤ Real.sinh |a| := by
  have e := exp_ovf h
  have n : Real.exp (-|a|) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith only [h])
  rw [Real.sinh_eq]
  have two : (2 : ℝ) ^ 1025 = 2 * 2 ^ 1024 := by rw [pow_succ']
  rw [two] at e
  generalize (2 : ℝ) ^ 1024 = P at e ⊢
  linarith only [e, n]

theorem cosh_ovf {x : ℝ} (h : 711 ≤ |x|) : 2 ^ 1024 ≤ Real.cosh x := by
  rw [← Real.cosh_abs]
  exact (sinh_ovf h).trans (Real.sinh_lt_cosh _).le

end Mathri.Sinh
