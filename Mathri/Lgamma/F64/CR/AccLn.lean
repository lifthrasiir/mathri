/-
`lnW`, the logarithm of the accurate path of `lgamma`: for the word of a positive finite binary64
it is `log v·2^192` within `4` units (`lnW_spec`), from `Mathri.Pow.paLog_err`.
-/
module

public import Mathri.Lgamma.F64.CR.Acc
public import Mathri.Pow.F64.CR.AccLog
public import Mathri.F64.Interval
import Mathri.Lgamma.F64.CR.AccConsts

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Log2 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The magnitude of the binary64 word `w`. -/
noncomputable def wval (w : ℕ) : ℝ := (wME w).2.1 * 2 ^ (wME w).2.2

/-- `wval` is the value of a nonnegative finite word. -/
theorem wval_eq_wordVal {w : ℕ} (hw : w < 0x7ff0000000000000) : wval w = wordVal w := by
  unfold wval wordVal wME
  dsimp only
  by_cases h : w < 2 ^ 52
  · rw [ite_eq_left h]
    have h0 : w / 2 ^ 52 = 0 := Nat.div_eq_of_lt h
    rw [h0, Nat.mod_eq_of_lt h]
    simp
  · rw [ite_eq_right h]
    have h1 : 1 ≤ w / 2 ^ 52 := (Nat.one_le_div_iff (by norm_num)).2 (by omega)
    have h2 : w / 2 ^ 52 < 2048 := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    have h3 : w / 2 ^ 52 % 2048 = w / 2 ^ 52 := Nat.mod_eq_of_lt h2
    rw [h3, ite_eq_right (by omega : ¬ w / 2 ^ 52 = 0), max_eq_left h1]
    unfold wordAbs
    rw [add_comm (w % 2 ^ 52)]

private theorem wordVal_bounds {w : ℕ} (h0 : 0 < w) (hw : w < 0x7ff0000000000000) :
    (2 : ℝ) ^ (-1074 : ℤ) ≤ wordVal w ∧ wordVal w ≤ 2 ^ (1024 : ℤ) := by
  constructor
  · have := wordVal_le (show 1 ≤ w by omega)
    refine le_trans (le_of_eq ?_) this
    rw [wordVal, ite_eq_left (by norm_num)]
    norm_num
  · have := wordVal_le hw.le
    refine this.trans (le_of_eq ?_)
    rw [wordVal, ite_eq_right (by norm_num), wordAbs,
      show 0x7ff0000000000000 % 2 ^ 52 = 0 by norm_num,
      show 0x7ff0000000000000 / 2 ^ 52 = 2047 by norm_num]
    norm_num

/-- **The logarithm of a binary64**: for the word `w` of a positive finite binary64, `lnW` of
`pow`'s word of it is `log w·2^192` within `4` units. -/
theorem lnW_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {w : ℕ} (h0 : 0 < w) (hw : w < 0x7ff0000000000000) :
    |(lnW D (l64AccW (ExecFloat.Binary.ofNatBits w : Binary64)) : ℝ) -
        2 ^ 192 * Real.log (wval w)| ≤ 4 := by
  set x : Binary64 := ExecFloat.Binary.ofNatBits w with hx
  have hfin : Fin64 x := fin_of_word hw
  have hbits : ExecFloat.Binary.toNatBits x = w := bits_lt64 w (by omega)
  have hval : val x = wval w := by
    rw [val_eq_wordVal hfin (by rw [hbits]; omega), hbits, wval_eq_wordVal hw]
  obtain ⟨b1, b2⟩ := wordVal_bounds h0 hw
  rw [← wval_eq_wordVal hw, ← hval] at b1 b2
  have hpos : 0 < val x := lt_of_lt_of_le (by positivity) b1
  have h := paLog_err hI hDL hD hRn hfin hpos
  rw [← hval]
  have hlb : |Real.logb 2 (val x)| ≤ 1075 := by
    have u := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos b2
    have l := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) b1
    have e : ∀ n : ℤ, Real.logb 2 ((2 : ℝ) ^ n) = n := fun n => by
      rw [Real.logb, Real.log_zpow]
      have : Real.log 2 ≠ 0 := by
        have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); exact this.ne'
      field_simp
    rw [e] at u l
    rw [abs_le]; push_cast at u l; constructor <;> linarith only [u, l]
  have hS : |((paLog D (l64AccW x)).1 : ℝ) - (paLog D (l64AccW x)).2 -
      Real.logb 2 (val x) * 2 ^ 320| ≤ 2 ^ 61 := by
    rcases h with h | ⟨-, h⟩
    · refine h.trans ?_
      have := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlb (by positivity : (0 : ℝ) ≤ 2 ^ 320))
        (by positivity : (0 : ℝ) ≤ 2 ^ 270)
      have e : (1075 : ℝ) * 2 ^ 320 / 2 ^ 270 + 1 ≤ 2 ^ 61 := by norm_num
      linarith only [this, e]
    · exact h.trans (by norm_num)
  set lb := Real.logb 2 (val x) with hlbd
  have hlog : Real.log (val x) = lb * Real.log 2 := by
    rw [hlbd, Real.logb]
    have : Real.log 2 ≠ 0 := by
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); exact this.ne'
    field_simp
  unfold lnW
  set S := paLog D (l64AccW x) with hSd
  dsimp only
  set d : ℤ := (S.1 : ℤ) - S.2 with hd
  have hdr : (d : ℝ) = (S.1 : ℝ) - S.2 := by rw [hd]; push_cast; ring
  rw [← hdr] at hS
  set A := d.tdiv (2 ^ 128) with hA
  set R := (A * ln2W).tdiv (2 ^ 256) with hR
  have htd : ∀ (a : ℤ) (n : ℕ), |((a.tdiv (2 ^ n) : ℤ) : ℝ) - a / 2 ^ n| ≤ 1 := by
    intro a n
    have h1 := Int.tmod_add_mul_tdiv a (2 ^ n)
    have h2 : |a.tmod (2 ^ n)| ≤ 2 ^ n := by
      have hlt : (a.tmod (2 ^ n)).natAbs < 2 ^ n := by
        rw [Int.natAbs_tmod, Int.natAbs_pow]
        exact Nat.mod_lt _ (by positivity)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hlt.le
    set m := a.tmod (2 ^ n)
    set q := a.tdiv (2 ^ n)
    have h3 : |(m : ℝ)| ≤ 2 ^ n := by exact_mod_cast h2
    have h4 : (m : ℝ) + 2 ^ n * (q : ℝ) = a := by exact_mod_cast h1
    have e : (q : ℝ) - a / 2 ^ n = -((m : ℝ) / 2 ^ n) := by
      rw [← h4]; field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n),
      div_le_one (by positivity)]
    exact h3
  have h1 := htd d 128
  have h2 := htd (A * ln2W) 256
  rw [← hA] at h1
  rw [← hR] at h2
  obtain ⟨n1, n2⟩ := ln2W_mem
  have hl2 : Real.log 2 ≤ 0.694 := by linarith only [Real.log_two_lt_d9]
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set lam : ℝ := (ln2W : ℝ) / 2 ^ 256 with hlam
  have hlam0 : 0 ≤ lam := by
    have : (0 : ℤ) ≤ ln2W := by decide +kernel
    rw [hlam]
    exact div_nonneg (by exact_mod_cast this) (by positivity)
  have hlam1 : lam ≤ 0.694 := n1.trans hl2
  have hlamd : |lam - Real.log 2| ≤ 1 / 2 ^ 256 := by
    have : (ln2W + 1 : ℝ) / 2 ^ 256 = lam + 1 / 2 ^ 256 := by rw [hlam]; ring
    rw [abs_le]
    constructor <;> linarith only [n1, n2, this]
  have h3 : |(A : ℝ) - lb * 2 ^ 192| ≤ 2 := by
    have e : (d : ℝ) / 2 ^ 128 - lb * 2 ^ 192 = ((d : ℝ) - lb * 2 ^ 320) / 2 ^ 128 := by
      rw [show (2 : ℝ) ^ 320 = 2 ^ 192 * 2 ^ 128 by rw [← pow_add]]
      field_simp
    have h4 : |(d : ℝ) / 2 ^ 128 - lb * 2 ^ 192| ≤ 1 := by
      rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128), div_le_one (by positivity)]
      exact hS.trans (by norm_num)
    have h5 := abs_sub_le (A : ℝ) ((d : ℝ) / 2 ^ 128) (lb * 2 ^ 192)
    exact h5.trans ((add_le_add h1 h4).trans (by norm_num))
  have h6 : |(A : ℝ) * ln2W / 2 ^ 256 - 2 ^ 192 * Real.log (val x)| ≤ 2 := by
    have e : (A : ℝ) * ln2W / 2 ^ 256 - 2 ^ 192 * Real.log (val x) =
        ((A : ℝ) - lb * 2 ^ 192) * lam + lb * 2 ^ 192 * (lam - Real.log 2) := by
      rw [hlog, hlam]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have i1 : |(A : ℝ) - lb * 2 ^ 192| * |lam| ≤ 2 * 0.694 := by
      rw [abs_of_nonneg hlam0]
      exact mul_le_mul h3 hlam1 hlam0 (by norm_num)
    have i2 : |lb * 2 ^ 192| * |lam - Real.log 2| ≤ 1075 * 2 ^ 192 * (1 / 2 ^ 256) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hlb (by positivity)) hlamd (abs_nonneg _)
        (by positivity)
    have i3 : (2 : ℝ) * 0.694 + 1075 * 2 ^ 192 * (1 / 2 ^ 256) ≤ 2 := by norm_num
    exact (add_le_add i1 i2).trans i3
  have h7 : ((A * ln2W : ℤ) : ℝ) = (A : ℝ) * ln2W := by push_cast; ring
  rw [h7] at h2
  have h8 := abs_sub_le (R : ℝ) ((A : ℝ) * ln2W / 2 ^ 256) (2 ^ 192 * Real.log (val x))
  exact h8.trans ((add_le_add h2 h6).trans (by norm_num))

end Mathri.Lgamma
