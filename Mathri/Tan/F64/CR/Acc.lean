/-
The accurate path of the correctly rounded binary64 `tan`, on natural numbers.

From the word of a finite `x` with `|x| ≥ 2^-27`: the integer reduction of `sin` (`c64Red`), the
integer kernels of `sin` at the table entry `j` and of `cos` at `j + 64` (`c64Acc`, `c64AccC`, each
within `2^-126` relative), their magnitudes `Ns`, `Nc` divided by `tQuo` after normalization, and
the quotient rounded (`tanBits`) with the sign `sin xor cos xor x`. The one input the axiom leaves
out, `±tanHardX`, gives `±tanHardY` instead (`tanAccBits`).

`tanAcc_word`: the word is `RN(tan x)`, under the axiom `Mathri.TMD.tan_tmd`.
-/
module

public import Mathri.Cos.F64.CR.Acc
public import Mathri.Tan.F64.CR.AccDiv
import Mathri.Tan.F64.Fn
public import Mathri.Tan.F64.CR.TMD
import Mathri.Cos.F64.Lower
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.F64 FloatLib.Floats Formats.BinaryInterchange Formats.Flocq

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Analysis -/

/-- **A quotient of near values is near the quotient**: from `S`, `C` within `2^-126` of `s`, `c`
(relative) and `v` within `2^-126` of `S/C` (relative), `v` is within `2^-122` of `s/c`. -/
private theorem tan_comb {s c S C v : ℝ} (hc0 : c ≠ 0) (hS : |S - s| ≤ |s| / 2 ^ 126)
    (hC : |C - c| ≤ |c| / 2 ^ 126) (hv : |v - S / C| ≤ |S / C| / 2 ^ 126) :
    |v - s / c| ≤ |s / c| / 2 ^ 122 := by
  have hc : 0 < |c| := abs_pos.2 hc0
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hCl : |c| * (1 - 1 / 2 ^ 126) ≤ |C| := by
    have := abs_sub_abs_le_abs_sub c C; rw [abs_sub_comm] at hC; linarith
  have hCp : 0 < |C| := lt_of_lt_of_le (by positivity) hCl
  have hC0 : C ≠ 0 := abs_pos.1 hCp
  -- `|S·c - s·C| ≤ |s|·|c|/2^125`
  have hN : |S * c - s * C| ≤ |s| * |c| / 2 ^ 125 := by
    rw [show S * c - s * C = (S - s) * c - s * (C - c) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hS hc.le
    have h2 := mul_le_mul_of_nonneg_left hC hs0
    have : |s| / 2 ^ 126 * |c| + |s| * (|c| / 2 ^ 126) = |s| * |c| / 2 ^ 125 := by ring
    linarith
  -- `|S/C - s/c| ≤ |s/c|/2^124`
  have hq : |S / C - s / c| ≤ |s / c| / 2 ^ 124 := by
    rw [div_sub_div _ _ hC0 hc0, abs_div, abs_mul, abs_div, div_le_iff₀ (by positivity)]
    have e : |s| / |c| / 2 ^ 124 * (|C| * |c|) = |s| * |C| / 2 ^ 124 := by field_simp
    rw [e]
    have : |s| * (|c| * (1 - 1 / 2 ^ 126)) ≤ |s| * |C| := mul_le_mul_of_nonneg_left hCl hs0
    have h3 : |s| * |c| / 2 ^ 125 ≤ |s| * (|c| * (1 - 1 / 2 ^ 126)) / 2 ^ 124 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_nonneg hs0 hc.le
      nlinarith
    have h4 : |s| * (|c| * (1 - 1 / 2 ^ 126)) / 2 ^ 124 ≤ |s| * |C| / 2 ^ 124 :=
      div_le_div_of_nonneg_right this (by positivity)
    rw [show S * c - C * s = S * c - s * C by ring]
    linarith
  have hSC : |S / C| ≤ |s / c| * (1 + 1 / 2 ^ 124) := by
    have := abs_sub_abs_le_abs_sub (S / C) (s / c); nlinarith [abs_nonneg (s / c)]
  have ht := abs_nonneg (s / c)
  calc |v - s / c| ≤ |v - S / C| + |S / C - s / c| := abs_sub_le _ _ _
    _ ≤ |s / c| * (1 + 1 / 2 ^ 124) / 2 ^ 126 + |s / c| / 2 ^ 124 := by
        have := div_le_div_of_nonneg_right hSC (by positivity : (0 : ℝ) ≤ 2 ^ 126)
        linarith
    _ ≤ |s / c| / 2 ^ 122 := by nlinarith

/-- `|sin x| ≥ 2^-61` from `|x| ≥ 2^-27`, on the binary64 grid. -/
theorem sin_lower27 {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    1 / 2 ^ 61 ≤ |Real.sin (val x)| := by
  by_cases h26 : 1 / 2 ^ 26 ≤ |val x|
  · exact d1_sin_lower (onGrid_val hx) h26 (abs_val_lt_1024 hx)
  push Not at h26
  have h1 : |val x| ≤ 1 := h26.le.trans (by norm_num)
  have hb := Real.sin_bound h1
  have ha := abs_nonneg (val x)
  have h3 : |val x - val x ^ 3 / 6| ≥ |val x| / 2 := by
    rw [show val x - val x ^ 3 / 6 = val x * (1 - val x ^ 2 / 6) by ring, abs_mul,
      abs_of_pos (by nlinarith [sq_abs (val x), sq_nonneg (val x)] : (0 : ℝ) < 1 - val x ^ 2 / 6)]
    nlinarith [sq_abs (val x), sq_nonneg (val x)]
  have h4 : |val x| ^ 5 / 100 ≤ |val x| / 4 := by
    have : |val x| ^ 5 ≤ |val x| := by
      calc |val x| ^ 5 = |val x| * |val x| ^ 4 := by ring
        _ ≤ |val x| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha h1) ha
        _ = |val x| := mul_one _
    linarith
  have := abs_sub_abs_le_abs_sub (val x - val x ^ 3 / 6) (Real.sin (val x))
  rw [abs_sub_comm] at hb
  have : 1 / 2 ^ 27 / 4 ≤ |Real.sin (val x)| := by linarith
  linarith [show (1 : ℝ) / 2 ^ 61 ≤ 1 / 2 ^ 27 / 4 by norm_num]

/-! ## Signs -/

/-- The sign of a kernel result, as a real factor. -/
private theorem c64Val_eq (R : ℕ × Bool) : c64Val R = (if R.2 then -1 else 1) * ((R.1 : ℝ) / 2 ^ 224) := by
  unfold c64Val; split_ifs <;> ring

private theorem sgn_abs (b : Bool) : |(if b then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp

private theorem sgn_xor (a b : Bool) :
    (if (a ^^ b) then (-1 : ℝ) else 1) = (if a then -1 else 1) * (if b then -1 else 1) := by
  cases a <;> cases b <;> simp

/-- Rounding to nearest is odd. -/
theorem round_sgn (b : Bool) (v : ℝ) : Model.roundAt fmt ((if b then -1 else 1) * v) =
    (if b then -1 else 1) * Model.roundAt fmt v := by
  cases b <;> simp

/-! ## Words -/

/-- **The word of `|x|`**: for a finite `x` whose exponent field lies in `[1, 2046]`, the word
`w mod 2^63` is finite and has the value `|x|`. -/
private theorem abs_word_val {x : Binary64} (hx : Fin64 x)
    (hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 0)
    (hE1 : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 2046) :
    Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) = |val x| := by
  have hv := val_of_word x hx hE0
  set w := ExecFloat.Binary.toNatBits x
  have hw : w % 2 ^ 63 = (if false then 2 ^ 63 else 0) + w / 2 ^ 52 % 2048 * 2 ^ 52 + w % 2 ^ 52 := by
    simp only [Bool.false_eq_true, ite_false, zero_add]
    rw [show (2 : ℕ) ^ 63 = 2 ^ 52 * 2048 by norm_num, Nat.mod_mul]
    ring
  obtain ⟨hf, hval⟩ := val_ofNatBits_normal false (w / 2 ^ 52 % 2048) (w % 2 ^ 52) (by omega) (by omega)
    (Nat.mod_lt _ (by positivity))
  rw [← hw] at hf hval
  refine ⟨hf, ?_⟩
  have hs : |(if w / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  rw [hval, hv, abs_mul, abs_mul, hs, abs_of_pos (by positivity : (0 : ℝ) < ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ)),
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (((w / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075))]
  simp

/-- The word of `±tanHardY`. -/
def tanHardBits (sx : Bool) : ℕ := (if sx then 2 ^ 63 else 0) + Mathri.TMD.tanHardY

/-- The rounded quotient of the kernel results `S`, `C`, with the sign of `x`. -/
def tanCore (S C : ℕ × Bool) (sx : Bool) : ℕ :=
  tanBits (tQuo (tNm S.1) (tNm C.1)) (S.2 ^^ C.2 ^^ sx) (tSh S.1) (tSh C.1)

/-- **The accurate path, as a function of the word `w` of `x`.** -/
def tanAccBits (w : ℕ) : ℕ :=
  if w % 2 ^ 63 = Mathri.TMD.tanHardX then tanHardBits (decide (w / 2 ^ 63 = 1))
  else tanCore (c64Acc (w / 2 ^ 52 % 2048) (w % 2 ^ 52 + 2 ^ 52))
    (c64AccC (w / 2 ^ 52 % 2048) (w % 2 ^ 52 + 2 ^ 52)) (decide (w / 2 ^ 63 = 1))

set_option maxHeartbeats 1000000 in
/-- **The core rounds right**: from kernel results `S`, `C` within `2^-126` of `s`, `c` (relative),
with magnitudes in `[2^162, 2^225)`, and the axiom's statement at `t = s/c`, `tanCore S C sx` is the
word of `±RN(t)`. -/
theorem tanCore_spec {S C : ℕ × Bool} {s c : ℝ} (hS1 : 2 ^ 162 ≤ S.1) (hS2 : S.1 < 2 ^ 225)
    (hC1 : 2 ^ 162 ≤ C.1) (hC2 : C.1 < 2 ^ 225) (hS : |c64Val S - s| ≤ |s| / 2 ^ 126)
    (hC : |c64Val C - c| ≤ |c| / 2 ^ 126) (hc0 : c ≠ 0)
    (htmd : Model.roundAt fmt (s / c - |s / c| / 2 ^ 122) =
      Model.roundAt fmt (s / c + |s / c| / 2 ^ 122)) (sx : Bool) :
    tanCore S C sx < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (tanCore S C sx) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (tanCore S C sx) : Binary64) =
        (if sx then -1 else 1) * Model.roundAt fmt (s / c) := by
  obtain ⟨hA1, hA2, hsS, -, -⟩ := tNm_spec hS1 hS2
  obtain ⟨hD1, hD2, hsC, -, -⟩ := tNm_spec hC1 hC2
  obtain ⟨-, -, hQ1, hQ2⟩ := tQuo_spec hA1 hA2 hD1 hD2
  have hq := tanQ_err hS1 hS2 hC1 hC2
  obtain ⟨hlt, hf, hv⟩ := tanBits_spec hQ1 hQ2 (S.2 ^^ C.2 ^^ sx) hsS hsC
  unfold tanCore
  refine ⟨hlt, hf, ?_⟩
  rw [hv]
  obtain ⟨qv, hqv⟩ : ∃ qv : ℝ, qv = (tQuo (tNm S.1) (tNm C.1) : ℝ) / 2 ^ 135 * 2 ^ tSh S.1 /
    2 ^ tSh C.1 := ⟨_, rfl⟩
  rw [← hqv] at hq ⊢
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
  have hr := round_eq_of_tmd64 (by positivity) htmd hnear
  rw [sgn_xor (S.2 ^^ C.2) sx, mul_comm (if (S.2 ^^ C.2) then (-1 : ℝ) else 1), mul_assoc, ← round_sgn,
    hr]

/-- **The accurate path rounds right** (axiom `Mathri.TMD.tan_tmd`): on a finite `x` with
`|x| ≥ 2^-27`, the word `tanAccBits w` is finite and is `RN(tan x)`. -/
theorem tanAcc_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    tanAccBits (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (tanAccBits (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (tanAccBits (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.tan (val x)) := by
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
  obtain ⟨fy, vy⟩ := abs_word_val hx (by omega) hE2
  unfold tanAccBits
  generalize hwd : ExecFloat.Binary.toNatBits x = w at *
  generalize c64Acc (w / 2 ^ 52 % 2048) (w % 2 ^ 52 + 2 ^ 52) = S at *
  generalize c64AccC (w / 2 ^ 52 % 2048) (w % 2 ^ 52 + 2 ^ 52) = C at *
  -- `x = ±|x|`
  have htx : Real.tan (val x) = (if decide (w / 2 ^ 63 = 1) then -1 else 1) * Real.tan (|val x|) := by
    conv_lhs => rw [hsgn]
    by_cases h : w / 2 ^ 63 = 1 <;>
      simp only [h, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true, neg_one_mul,
        one_mul, Real.tan_neg]
  have hwy : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (w % 2 ^ 63) : Binary64) =
      w % 2 ^ 63 :=
    toNatBits_ofNatBits64 _ (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num))
  have hylo : 1 / 2 ^ 27 ≤ val (ExecFloat.Binary.ofNatBits (w % 2 ^ 63) : Binary64) := by
    rw [vy]; exact hlo
  by_cases hh : w % 2 ^ 63 = Mathri.TMD.tanHardX
  · -- the exception
    rw [ite_eq_left hh, htx]
    have hY := Mathri.TMD.tan_tmd.2
    rw [← hh, vy] at hY
    unfold tanHardBits
    generalize decide (w / 2 ^ 63 = 1) = sx
    obtain ⟨hf, hv⟩ := val_ofNatBits_normal sx 1001 0xe000000000151 (by norm_num) (by norm_num)
      (by norm_num)
    obtain ⟨-, hv0⟩ := val_ofNatBits_normal false 1001 0xe000000000151 (by norm_num) (by norm_num)
      (by norm_num)
    have e1 : (if sx then 2 ^ 63 else 0) + Mathri.TMD.tanHardY =
        (if sx then 2 ^ 63 else 0) + 1001 * 2 ^ 52 + 0xe000000000151 := by
      unfold Mathri.TMD.tanHardY; split_ifs <;> norm_num
    have e0 : Mathri.TMD.tanHardY =
        (if false then 2 ^ 63 else 0) + 1001 * 2 ^ 52 + 0xe000000000151 := by
      unfold Mathri.TMD.tanHardY; norm_num
    rw [e1]
    refine ⟨by split_ifs <;> norm_num, hf, ?_⟩
    rw [hv, round_sgn, hY, e0, hv0]
    simp only [Bool.false_eq_true, ite_false, one_mul, mul_assoc]
  · -- the axiom, at `|x|`
    rw [ite_eq_right hh, htx]
    have htmd := Mathri.TMD.tan_tmd.1 _ fy hylo (by rw [hwy]; exact hh)
    rw [vy] at htmd
    unfold Mathri.TMD.tanB at htmd
    have hc0 : Real.cos (|val x|) ≠ 0 := fun h => by rw [h, abs_zero] at hcl; norm_num at hcl
    rw [Real.tan_eq_sin_div_cos] at htmd ⊢
    rw [round_sgn]
    exact tanCore_spec hS1 hS2 hC1 hC2 hS hC hc0 htmd _

end Mathri.Tan
