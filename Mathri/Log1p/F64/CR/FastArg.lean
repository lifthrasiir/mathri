/-
The arguments of Ziv's test in the fast path of the binary64 `log1p_cr` (`lpArg_spec`): on a
finite `x` with `-1 < x` and `|x| ≥ 2^-26`, `(X, T) = log1pT x` (`X + T = 1 + x` exactly,
`Mathri.Log1p.log1pT_spec`) and `c = RN(T/X)`. Then `ℓ = log(1 + x) = log X + log(1 + T/X)` has the
sign of `x`, `2^-27 ≤ |ℓ| ≤ 711`, `|c| ≤ 2^-51` and `|log X + c - ℓ| ≤ 2^-102`: within `2^-68·|ℓ|`
as `Mathri.Asinh.asZiv_spec` (and its negative twin `Mathri.Log1p.asZivNeg_spec`) need.

From `|x| ≥ 2^1022` on, `T/X = 1/x` is subnormal and its division would raise underflow: the program
takes `c = 0` there (`lpC`, `lpArgC_spec`), as `log(1 + x) - log x ≤ 1/x ≤ 2^-1022`.
-/
module

public import Mathri.Log1p.F64.P0.Fn
import Mathri.Log1p.F64.P0.Red
import Mathri.Log1p.Real
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem wa_inf : wordAbs 0x7ff0000000000000 = 2 ^ 1024 := by unfold wordAbs; norm_num

private theorem wa_one : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
private theorem wa_lt1 : wordAbs 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by unfold wordAbs; norm_num

/-- A finite `x > -1` is at least `-1 + 2^-53`. -/
theorem lp_ge_m1 {x : Binary64} (hx : Fin64 x) (h : -1 < val x) : -1 + 1 / 2 ^ 53 ≤ val x := by
  rcases le_or_gt 0 (val x) with h0 | h0
  · linarith only [h0]
  · have hlt : |val x| < 1 := by rw [abs_of_neg h0]; linarith only [h]
    by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · have := sp64_abs_le_of hx (c := 2 ^ 52) (by norm_num) hs
      have hm : max (wordAbs (2 ^ 52)) (1 / 2 ^ 55) ≤ 1 / 2 := by unfold wordAbs; norm_num
      linarith only [(abs_le.1 (this.trans hm)).1]
    · have k : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
        by_contra k
        have := word_ge hx (c := 0x3ff0000000000000) (by norm_num) k
        rw [wa_one] at this; linarith only [this, hlt]
      have hle := sp64_le (a := ExecFloat.Binary.toNatBits x % 2 ^ 63) (c := 0x3fefffffffffffff)
        (by omega) (by omega)
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx (by omega)
      rw [wa_lt1, ← hv] at hle
      linarith only [(abs_le.1 hle).1]

/-- `log(1 + x)` of a finite `x > -1` with `|x| ≥ 2^-26`: its sign and its size. -/
theorem lp_ell {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (h26 : 1 / 2 ^ 26 ≤ |val x|) :
    1 / 2 ^ 27 ≤ |Real.log (1 + val x)| ∧ |Real.log (1 + val x)| ≤ 711 ∧
      (0 < val x → 0 < Real.log (1 + val x)) ∧ (val x < 0 → Real.log (1 + val x) < 0) := by
  have hp : 0 < 1 + val x := by linarith only [h1]
  have hL := log1p_abs_ge (by linarith only [h1]) (by norm_num) h26 (by norm_num)
  have hfin : |val x| < 2 ^ 1024 := by
    have k := sp64_fin_lt hx
    by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · have := sp64_abs_le_of hx (c := 2 ^ 52) (by norm_num) h
      have hm : max (wordAbs (2 ^ 52)) (1 / 2 ^ 55) ≤ 1 := by unfold wordAbs; norm_num
      linarith only [this, hm]
    · have := (word_cmp hx (c := 0x7ff0000000000000) (by norm_num)).1 (by omega)
      rwa [wa_inf] at this
  have hLl := Mathri.Real.log2_lt
  have hLg := Mathri.Real.log2_gt
  refine ⟨by linarith only [hL], ?_, fun h => Real.log_pos (by linarith only [h]),
    fun h => Real.log_neg hp (by linarith only [h])⟩
  rcases le_or_gt 0 (val x) with h0 | h0
  · have hl0 : 0 ≤ Real.log (1 + val x) := Real.log_nonneg (by linarith only [h0])
    rw [abs_of_nonneg hl0]
    have hb : 1 + val x ≤ 2 ^ 1025 := by
      have := (abs_lt.1 hfin).2; linarith only [this]
    have k := Real.log_le_log hp hb
    rw [Real.log_pow] at k
    push_cast at k
    linarith only [k, hLl]
  · have hl0 : Real.log (1 + val x) < 0 := Real.log_neg hp (by linarith only [h0])
    rw [abs_of_neg hl0]
    have hb : (1 / 2 : ℝ) ^ 53 ≤ 1 + val x := by norm_num; linarith only [h1]
    have k := Real.log_le_log (by positivity) hb
    rw [Real.log_pow, one_div, Real.log_inv] at k
    push_cast at k
    linarith only [k, hLl]

set_option maxRecDepth 8000 in
/-- **The arguments of Ziv's test.** -/
theorem lpArg_spec {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (h26 : 1 / 2 ^ 26 ≤ |val x|) (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (log1pT x).1 ∧ 2 ^ (-1022 : ℤ) ≤ val (log1pT x).1 ∧
      Fin64 ((log1pT x).2 / (log1pT x).1) ∧
      |val ((log1pT x).2 / (log1pT x).1)| ≤ |Real.log (1 + val x)| / 2 ^ 20 ∧
      |Real.log (val (log1pT x).1) + val ((log1pT x).2 / (log1pT x).1) - Real.log (1 + val x)| ≤
        |Real.log (1 + val x)| / 2 ^ 68 := by
  obtain ⟨fX, fT, hsum, hX0, hT⟩ := log1pT_spec hx h1 hn
  obtain ⟨hL, -, -, -⟩ := lp_ell hx h1 h26
  set X := (log1pT x).1
  set T := (log1pT x).2
  have hXp : 0 < val X := lt_of_lt_of_le (by norm_num) hX0
  set ε := val T / val X with hεd
  have hε : |ε| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hT]
  obtain ⟨fc, vc⟩ := div_ok fT fX hXp.ne' (by rw [← hεd]; linarith only [hε])
  have ec := rn_err ε
  rw [← vc] at ec
  set c := val (T / X)
  have hc : |c| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub c ε; linarith only [this, ec, hε]
  have hε1 : 0 < 1 + ε := by have := abs_le.1 hε; linarith only [this.1]
  have hsplit : Real.log (1 + val x) = Real.log (val X) + Real.log (1 + ε) := by
    rw [← Real.log_mul hXp.ne' hε1.ne']
    congr 1
    rw [hεd, mul_add, mul_one, mul_div_cancel₀ _ hXp.ne', hsum]
  have hlin := log1p_lin (x := ε) (by linarith only [hε])
  have hε2 : 2 * ε ^ 2 ≤ 1 / 2 ^ 103 := by
    rw [← sq_abs]; nlinarith only [hε, abs_nonneg ε]
  refine ⟨fX, le_trans (le_trans m1022_le (by norm_num)) hX0, fc, ?_, ?_⟩
  · have : (1 : ℝ) / 2 ^ 51 ≤ 1 / 2 ^ 27 / 2 ^ 20 := by norm_num
    have k := div_le_div_of_nonneg_right hL (by norm_num : (0 : ℝ) ≤ 2 ^ 20)
    linarith only [hc, this, k]
  · have key : Real.log (val X) + c - Real.log (1 + val x) = (c - ε) - (Real.log (1 + ε) - ε) := by
      rw [hsplit]; ring
    rw [key]
    have t1 := abs_sub (c - ε) (Real.log (1 + ε) - ε)
    have : (1 : ℝ) / 2 ^ 101 ≤ 1 / 2 ^ 27 / 2 ^ 68 := by norm_num
    have k := div_le_div_of_nonneg_right hL (by norm_num : (0 : ℝ) ≤ 2 ^ 68)
    have e1 : |ε| / 2 ^ 53 ≤ 1 / 2 ^ 105 := by
      rw [div_le_iff₀ (by norm_num)]; linarith only [hε]
    linarith only [t1, ec, hlin, hε2, e1, this, k]

/-- `c` of Ziv's test: `RN(T/X)`, or `0` from `|x| ≥ 2^1022` on. -/
noncomputable def lpC (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x7fd0000000000000 then (log1pT x).2 / (log1pT x).1 else d64 wZero64

private theorem wa_huge : wordAbs 0x7fd0000000000000 = 2 ^ 1022 := by unfold wordAbs; norm_num

/-- **The arguments of Ziv's test, as the program computes them.** -/
theorem lpArgC_spec {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (h26 : 1 / 2 ^ 26 ≤ |val x|) (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (log1pT x).1 ∧ 2 ^ (-1022 : ℤ) ≤ val (log1pT x).1 ∧ Fin64 (lpC x) ∧
      |val (lpC x)| ≤ |Real.log (1 + val x)| / 2 ^ 20 ∧
      |Real.log (val (log1pT x).1) + val (lpC x) - Real.log (1 + val x)| ≤
        |Real.log (1 + val x)| / 2 ^ 68 := by
  unfold lpC
  rw [sp64_absW]
  split_ifs with hh
  · exact lpArg_spec hx h1 h26 hn
  · obtain ⟨fX, hX, -, -, -⟩ := lpArg_spec hx h1 h26 hn
    obtain ⟨hL, -, -, -⟩ := lp_ell hx h1 h26
    obtain ⟨f0, v0⟩ := sp64_zero64
    have hX1 : (log1pT x).1 = x := by
      unfold log1pT; rw [sp64_absW]
      simp only [show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000 by omega,
        ↓reduceIte]
    have hbig : 2 ^ 1022 ≤ |val x| := by
      obtain ⟨-, g2, g3⟩ := word_cmp hx (c := 0x7fd0000000000000) (by norm_num)
      rw [wa_huge] at g2 g3
      rcases Nat.lt_or_eq_of_le (show 0x7fd0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 by
        omega) with h | h
      · exact (g3 h).le
      · exact (g2 h.symm).ge
    have hxp : 0 < val x := by
      rcases le_or_gt 0 (val x) with h | h
      · rcases lt_or_eq_of_le h with h' | h'
        · exact h'
        · rw [← h', abs_zero] at hbig; norm_num at hbig
      · rw [abs_of_neg h] at hbig; linarith only [hbig, h1]
    rw [abs_of_pos hxp] at hbig
    refine ⟨fX, hX, f0, by rw [v0, abs_zero]; positivity, ?_⟩
    rw [hX1, v0, add_zero]
    have hd : Real.log (1 + val x) - Real.log (val x) = Real.log (1 + 1 / val x) := by
      rw [← Real.log_div (by linarith only [hxp]) hxp.ne']
      congr 1; field_simp; ring
    have hpos : 0 ≤ Real.log (1 + 1 / val x) :=
      Real.log_nonneg (by have : 0 ≤ 1 / val x := by positivity
                          linarith only [this])
    have hle : Real.log (1 + 1 / val x) ≤ 1 / val x := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / val x by positivity)
      linarith only [this]
    have hinv : 1 / val x ≤ 1 / 2 ^ 1022 := one_div_le_one_div_of_le (by positivity) hbig
    rw [abs_sub_comm, hd, abs_of_nonneg hpos]
    have k := div_le_div_of_nonneg_right hL (by norm_num : (0 : ℝ) ≤ 2 ^ 68)
    have : (1 : ℝ) / 2 ^ 1022 ≤ 1 / 2 ^ 27 / 2 ^ 68 := by norm_num
    linarith only [hle, hinv, this, k]

end Mathri.Log1p
