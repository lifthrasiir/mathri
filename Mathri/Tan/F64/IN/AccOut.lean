/-
The output of the accurate path of the binary64 `tan_in`: the quotient of `mathri_tan_cr`'s
accurate path (`Mathri.Tan.tanCoreG`) truncated to 53 bits (`Mathri.Sin.c64BitsZ`) instead of
rounded to nearest.

The quotient is within `2^-122·|tan x|` of `tan x` (`tan_comb`), and the strict axiom puts every
binary64 farther than that from it: no binary64 lies between them, and the truncation of the one
is that of the other (`Mathri.Sin.c64z_truncOKSh`).
-/
module

public import Mathri.Tan.F64.CR.LinAcc
public import Mathri.Tan.F64.IN.TMD
public import Mathri.Sin.F64.IN.AccOut
import Mathri.Tan.F64.CR.Acc
import Mathri.F64.Abs
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.PHR

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 10000

/-- **The strict axiom for either sign**: for a finite `x` with `|x| ≥ 2^-27` whose magnitude is
no exception, every binary64 is farther than `2^-122·|tan x|` from `|tan x|`. -/
private theorem tan_in_far {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hne : ∀ h ∈ Mathri.TMD.tanInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    ∀ w : Binary64, Fin64 w → |Real.tan (val x)| / 2 ^ 122 < abs (val w - |Real.tan (val x)|) := by
  have fa := abs_fin hx
  have va := val_abs hx
  have ba : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [abs_eq_word]
    exact bits_lt64 _ (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))
  have hax := Mathri.TMD.tan_in_tmd.1 (ExecFloat.Binary.abs x) fa (by rw [va]; exact hlo)
    (fun h hh => by rw [ba]; exact hne h hh)
  have hta : |Real.tan (|val x|)| = |Real.tan (val x)| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    rw [Real.tan_neg, abs_neg]
  have key : ∀ y : Binary64, Fin64 y →
      |Real.tan (|val x|)| / 2 ^ 122 < |val y - Real.tan (|val x|)| := fun y hy => by
    have := hax y hy
    unfold Mathri.TMD.tanInB at this
    rw [va] at this
    exact this
  intro w hw
  rcases le_or_gt 0 (Real.tan (|val x|)) with hp | hn
  · have hT : |Real.tan (val x)| = Real.tan (|val x|) := by rw [← hta, abs_of_nonneg hp]
    have := key w hw
    rw [abs_of_nonneg hp] at this
    rw [hT]
    exact this
  · have hT : |Real.tan (val x)| = -Real.tan (|val x|) := by rw [← hta, abs_of_neg hn]
    have := key (-w) (neg_fin hw)
    rw [abs_of_neg hn, val_neg hw] at this
    rw [hT, show val w - -Real.tan (|val x|) = -(-val w - Real.tan (|val x|)) by ring, abs_neg]
    exact this

set_option maxHeartbeats 1000000 in
/-- **The truncated core is a strict truncation**: from kernel results `S`, `C` within `2^-126` of
`s`, `c` (relative), with magnitudes in `[2^162, 2^225)`, and every binary64 farther than
`2^-122·|s/c|` from `|s/c|`, `tanCoreG c64BitsZ S C sx` is a strict truncation of `±s/c`. -/
private theorem tanCoreZ_spec {S C : ℕ × Bool} {s c : ℝ} (hS1 : 2 ^ 162 ≤ S.1) (hS2 : S.1 < 2 ^ 225)
    (hC1 : 2 ^ 162 ≤ C.1) (hC2 : C.1 < 2 ^ 225) (hS : |c64Val S - s| ≤ |s| / 2 ^ 126)
    (hC : |c64Val C - c| ≤ |c| / 2 ^ 126) (hc0 : c ≠ 0) (hsc0 : s / c ≠ 0)
    (hfar : ∀ w : Binary64, Fin64 w → |s / c| / 2 ^ 122 < abs (val w - |s / c|)) (sx : Bool) :
    tanCoreG c64BitsZ S C sx < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (tanCoreG c64BitsZ S C sx) : Binary64)
        ((if sx then -1 else 1) * (s / c)) := by
  obtain ⟨hA1, hA2, hsS, -, -⟩ := tNm_spec hS1 hS2
  obtain ⟨hD1, hD2, hsC, -, -⟩ := tNm_spec hC1 hC2
  obtain ⟨-, -, hQ1, hQ2⟩ := tQuo_spec hA1 hA2 hD1 hD2
  have hq := tanQ_err hS1 hS2 hC1 hC2
  set Q := tQuo (tNm S.1) (tNm C.1) with hQd
  have hN1 : 2 ^ 162 ≤ Q * 2 ^ 64 := by
    calc 2 ^ 162 ≤ 2 ^ 134 * 2 ^ 64 := by norm_num
      _ ≤ Q * 2 ^ 64 := Nat.mul_le_mul_right _ hQ1
  have hN2 : Q * 2 ^ 64 < 2 ^ 225 := by
    calc Q * 2 ^ 64 < 2 ^ 136 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hQ2 (by positivity)
      _ ≤ 2 ^ 225 := by norm_num
  have hw : tanCoreG c64BitsZ S C sx = c64BitsZSh (Q * 2 ^ 64) (S.2 ^^ C.2 ^^ sx) (tSh S.1 + 25) (tSh C.1) :=
    rfl
  rw [hw]
  refine ⟨(c64BitsZSh_spec hN1 hN2 _ (by omega) (by omega)).1, ?_⟩
  -- the quotient's value
  obtain ⟨qv, hqv⟩ : ∃ qv : ℝ, qv = (Q : ℝ) / 2 ^ 135 * 2 ^ tSh S.1 / 2 ^ tSh C.1 := ⟨_, rfl⟩
  rw [← hqv] at hq
  have hNq : ((Q * 2 ^ 64 : ℕ) : ℝ) / 2 ^ 224 * (2 : ℝ) ^ (((tSh S.1 + 25 : ℕ) : ℤ) - (tSh C.1 : ℕ)) = qv := by
    rw [hqv, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    push_cast; field_simp; ring
  have hNc0 : (0 : ℝ) < C.1 := lt_of_lt_of_le (by positivity) (by exact_mod_cast hC1 : (2 : ℝ) ^ 162 ≤ C.1)
  have hNs0 : (0 : ℝ) ≤ S.1 := Nat.cast_nonneg _
  have hSC : c64Val S / c64Val C = (if (S.2 ^^ C.2) then -1 else 1) * ((S.1 : ℝ) / C.1) := by
    rw [c64Val_eq, c64Val_eq, sgn_xor]
    have : (C.1 : ℝ) ≠ 0 := hNc0.ne'
    cases S.2 <;> cases C.2 <;> simp <;> field_simp
  have hv1 : |(if (S.2 ^^ C.2) then -1 else 1) * qv - c64Val S / c64Val C| ≤
      |c64Val S / c64Val C| / 2 ^ 126 := by
    rw [hSC, ← mul_sub, abs_mul, abs_mul, sgn_abs, one_mul, one_mul,
      abs_of_nonneg (div_nonneg hNs0 hNc0.le)]
    exact hq
  have hnear := tan_comb hc0 hS hC hv1
  have hσ : |(if sx then (-1 : ℝ) else 1)| = 1 := sgn_abs sx
  have habs : |(if sx then (-1 : ℝ) else 1) * (s / c)| = |s / c| := by rw [abs_mul, hσ, one_mul]
  refine c64z_truncOKSh hN1 hN2 (by omega) (by omega) (B := |s / c| / 2 ^ 122) ?_ ?_ ?_
  · rw [hNq, sgn_xor, show ∀ a b : ℝ, a * b * qv - b * (s / c) = b * (a * qv - s / c) from
      fun a b => by ring, abs_mul, sgn_abs, one_mul]
    exact hnear
  · rw [habs]; exact div_lt_self (abs_pos.2 hsc0) (by norm_num)
  · rw [habs]; exact hfar

set_option maxRecDepth 10000 in
/-- **The accurate path of `tan_in`, from the word of `x`** (axiom `Mathri.TMD.tan_in_tmd`): on a
finite `x` with `|x| ≥ 2^-27` whose magnitude is no exception, the truncated core of the kernels at
`|x|`, with the sign of `x`, is a strict truncation of `tan x`. -/
theorem tanAccZ_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hne : ∀ h ∈ Mathri.TMD.tanInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    tanCoreG c64BitsZ (c64Acc (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048)
        (ExecFloat.Binary.toNatBits x % 2 ^ 52 + 2 ^ 52))
      (c64AccC (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048) (ExecFloat.Binary.toNatBits x % 2 ^ 52 + 2 ^ 52))
      (decide (ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1)) < 2 ^ 64 ∧
    TruncOK (ExecFloat.Binary.ofNatBits (tanCoreG c64BitsZ
        (c64Acc (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048) (ExecFloat.Binary.toNatBits x % 2 ^ 52 + 2 ^ 52))
        (c64AccC (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048) (ExecFloat.Binary.toNatBits x % 2 ^ 52 + 2 ^ 52))
        (decide (ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1))) : Binary64)
      (Real.tan (val x)) := by
  obtain ⟨hE1, hE2, hX, hsgn⟩ := acc_word_input hx hlo
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 52 + 2 ^ 52 < 2 ^ 53 := by
    have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 52 by positivity); omega
  have hsl : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
    have := sin_lower27 hx hlo
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact this
    · rw [Real.sin_neg, abs_neg]; exact this
  have hcl : 1 / 2 ^ 61 ≤ |Real.cos (|val x|)| := by
    rw [Real.cos_abs]; exact d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have hS := c64Acc_spec hm hX hsl
  have hC := c64AccC_spec hm hX hcl
  obtain ⟨hS1, hS2⟩ := acc_N_bounds hsl (Real.abs_sin_le_one _) hS
  obtain ⟨hC1, hC2⟩ := acc_N_bounds hcl (Real.abs_cos_le_one _) hC
  have hc0 : Real.cos (|val x|) ≠ 0 := fun h => by rw [h, abs_zero] at hcl; norm_num at hcl
  have hs0 : Real.sin (|val x|) ≠ 0 := fun h => by rw [h, abs_zero] at hsl; norm_num at hsl
  have hfar := tan_in_far hx hlo hne
  generalize hwd : ExecFloat.Binary.toNatBits x = w at *
  generalize c64Acc (w / 2 ^ 52 % 2048) (w % 2 ^ 52 + 2 ^ 52) = S at *
  generalize c64AccC (w / 2 ^ 52 % 2048) (w % 2 ^ 52 + 2 ^ 52) = C at *
  -- `tan x = ±tan |x|`
  have htx : Real.tan (val x) = (if decide (w / 2 ^ 63 = 1) then -1 else 1) * Real.tan (|val x|) := by
    conv_lhs => rw [hsgn]
    by_cases h : w / 2 ^ 63 = 1 <;>
      simp only [h, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true, neg_one_mul,
        one_mul, Real.tan_neg]
  have hta : |Real.tan (val x)| = |Real.tan (|val x|)| := by
    rw [htx, abs_mul, sgn_abs, one_mul]
  rw [hta, Real.tan_eq_sin_div_cos] at hfar
  rw [htx, Real.tan_eq_sin_div_cos]
  exact tanCoreZ_spec hS1 hS2 hC1 hC2 hS hC hc0 (div_ne_zero hs0 hc0) hfar _

end Mathri.Tan
