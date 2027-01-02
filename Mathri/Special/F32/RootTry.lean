/-
What the interval programs for `Mathri.TryIn` of a binary32 root `√S` (`cathetusf`, `hypot3f`) share,
in every rounding mode:

  * `root_ends`: the ends cut out of the word of `√p` (`Mathri.F32.truncF`), `p` within `8·2^-53` of `S`,
    are right where the test of the word passes;
  * `gap`, `pred_gap`, `succ_gap`: for the ends next to the largest argument made on the words, where the
    other arguments are below `2^-12` of it.
-/
module

public import Mathri.F32.TruncEnds
public import Mathri.F32.Interval
public import Mathri.F64.Mode
public import Mathri.F64.ModeSqrt
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Special.RootTry

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordVal wordAbs32 wordAbs32_bounds truncF truncOK EnclX)

set_option exponentiation.threshold 2000

/-- The magnitude of a finite binary32 is the value of its word without the sign. -/
theorem abs_word {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    F32.Fin32 x ∧ |F32.val x| = F32.wordVal (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
  have f : F32.Fin32 x := F32.fin_of_magword h
  have t := F32.toNatBits_abs32 x
  refine ⟨f, ?_⟩
  rw [← F32.val_abs f, F32.val_eq_wordVal (F32.abs_fin f) (by rw [t]; omega), t]

private theorem wordVal_exp {k : ℕ} (hk : 1 ≤ k) : F32.wordVal (k * 2 ^ 23) = 2 ^ ((k : ℤ) - 127) := by
  have h : ¬k * 2 ^ 23 < 2 ^ 23 := by omega
  rw [F32.wordVal, ite_eq_right h, wordAbs32, Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num),
    Nat.add_zero, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 1
  push_cast
  ring

/-- Words thirteen binades apart are a factor `2^12` apart. -/
theorem gap {a b : ℕ} (h : b + 13 * 2 ^ 23 ≤ a) : F32.wordVal b < F32.wordVal a / 4096 := by
  obtain ⟨e, he⟩ : ∃ e, e = a / 2 ^ 23 := ⟨_, rfl⟩
  have e13 : 13 ≤ e := by omega
  have l := F32.wordVal_le (show e * 2 ^ 23 ≤ a by omega)
  have r := F32.wordVal_lt (show b < (e - 12) * 2 ^ 23 by omega)
  rw [wordVal_exp (by omega)] at l r
  have p : (2 : ℝ) ^ (((e - 12 : ℕ) : ℤ) - 127) = 2 ^ ((e : ℤ) - 127) / 4096 := by
    rw [show ((e - 12 : ℕ) : ℤ) - 127 = (e : ℤ) - 127 - 12 by omega, zpow_sub₀ (by norm_num)]
    norm_num
  rw [p] at r
  linarith only [l, r]

private theorem normal_val {a : ℕ} (h : 2 ^ 23 ≤ a) :
    F32.wordVal a = ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) := by
  rw [F32.wordVal, ite_eq_right (not_lt.2 h), wordAbs32]

/-- The step above a normal word is at least `2^-24` of its value. -/
theorem succ_gap {a : ℕ} (h : 2 ^ 23 ≤ a) : F32.wordVal a + F32.wordVal a / 2 ^ 24 ≤ F32.wordVal (a + 1) := by
  have u0 : (0 : ℝ) < 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) := zpow_pos (by norm_num) _
  have M : ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) ≤ 2 ^ 24 := by
    have : 2 ^ 23 + a % 2 ^ 23 ≤ 2 ^ 24 := by omega
    exact_mod_cast this
  have n : F32.wordVal (a + 1) = F32.wordVal a + 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) := by
    rw [normal_val (show 2 ^ 23 ≤ a + 1 by omega), normal_val h]
    by_cases c : a % 2 ^ 23 + 1 < 2 ^ 23
    · rw [show (a + 1) / 2 ^ 23 = a / 2 ^ 23 by omega,
        show 2 ^ 23 + (a + 1) % 2 ^ 23 = 2 ^ 23 + a % 2 ^ 23 + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring
    · rw [show (a + 1) / 2 ^ 23 = a / 2 ^ 23 + 1 by omega, show 2 ^ 23 + (a + 1) % 2 ^ 23 = 2 ^ 23 by omega,
        show 2 ^ 23 + a % 2 ^ 23 = 2 ^ 24 - 1 by omega,
        show ((a / 2 ^ 23 + 1 : ℕ) : ℤ) - 150 = ((a / 2 ^ 23 : ℕ) : ℤ) - 150 + 1 by push_cast; ring,
        zpow_add_one₀ (by norm_num)]
      norm_num
      ring
  have k : F32.wordVal a / 2 ^ 24 ≤ 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) := by
    rw [normal_val h, div_le_iff₀ (by positivity), mul_comm (2 ^ _ : ℝ) (2 ^ 24)]
    exact mul_le_mul_of_nonneg_right M u0.le
  rw [n]
  linarith only [k]

/-- The step below a word above the first normal binade is at least `2^-24` of its value. -/
theorem pred_gap {a : ℕ} (h : 2 ^ 24 ≤ a) : F32.wordVal (a - 1) ≤ F32.wordVal a - F32.wordVal a / 2 ^ 24 := by
  have h1 : 2 ^ 23 ≤ a - 1 := by omega
  have s := succ_gap h1
  rw [show a - 1 + 1 = a by omega] at s
  have u0 : (0 : ℝ) < 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) := zpow_pos (by norm_num) _
  by_cases c : a % 2 ^ 23 = 0
  · have v : F32.wordVal a = 2 ^ 23 * 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) := by
      rw [normal_val (by omega), c, Nat.add_zero, Nat.cast_pow, Nat.cast_ofNat]
    have w : F32.wordVal (a - 1) = (2 ^ 24 - 1) * (2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) / 2) := by
      rw [normal_val h1, show (a - 1) / 2 ^ 23 = a / 2 ^ 23 - 1 by omega,
        show 2 ^ 23 + (a - 1) % 2 ^ 23 = 2 ^ 24 - 1 by omega,
        show (((a / 2 ^ 23 - 1 : ℕ)) : ℤ) - 150 = ((a / 2 ^ 23 : ℕ) : ℤ) - 150 - 1 by omega,
        zpow_sub_one₀ (by norm_num)]
      norm_num
      ring
    rw [v, w]
    linarith only [u0]
  · have n : F32.wordVal a = F32.wordVal (a - 1) + 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) := by
      rw [normal_val (by omega), normal_val h1, show (a - 1) / 2 ^ 23 = a / 2 ^ 23 by omega,
        show 2 ^ 23 + a % 2 ^ 23 = 2 ^ 23 + (a - 1) % 2 ^ 23 + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring
    have M : F32.wordVal a ≤ 2 ^ 24 * 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) := by
      rw [normal_val (by omega)]
      refine mul_le_mul_of_nonneg_right ?_ u0.le
      have : 2 ^ 23 + a % 2 ^ 23 ≤ 2 ^ 24 := by omega
      exact_mod_cast this
    linarith only [n, M]

/-- A rounding in the mode `m` of zero, or of a value far from the subnormals, errs by at most
`2·2^-53` relatively. -/
theorem round_bounds (m : Mode) {z : ℝ} (hz : z = 0 ∨ 1 / 2 ^ 1000 ≤ z) :
    (1 - 1 / 2 ^ 52) * z ≤ FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt F64.fmt z m ∧
      FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt F64.fmt z m ≤ (1 + 1 / 2 ^ 52) * z := by
  rcases hz with rfl | hz
  · rw [roundAtM_of_onGrid m onGrid_zero, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have z0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have r := roundAtM_relErr m (z := z) (by
    rw [abs_of_pos z0, show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
    have : (1 : ℝ) / 2 ^ 1022 ≤ 1 / 2 ^ 1000 := by norm_num
    exact this.trans hz)
  rw [abs_of_pos z0, show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at r
  have a := abs_le.1 r
  constructor <;> linarith only [a.1, a.2]

/-- **The ends cut out of `√p`** enclose `√S`, or the test of the word fails and they are `z`. -/
theorem root_ends (m : Mode) {p : Binary64} {S : ℝ} (fp : Fin64 p) (S0 : (1 / 2 ^ 124) ^ 2 ≤ S)
    (S1 : S ≤ (29 / 10 * 2 ^ 126) ^ 2) (hp : |val p - S| ≤ 8 * u * S)
    (z : Binary32 × Binary32) :
    truncF 64#32 (ExecFloat.Binary.sqrt p m) z = z ∨
      EnclX (truncF 64#32 (ExecFloat.Binary.sqrt p m) z).1 (truncF 64#32 (ExecFloat.Binary.sqrt p m) z).2
        (Real.sqrt S) := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have Sp : 0 < S := lt_of_lt_of_le (by positivity) S0
  have a := abs_le.1 hp
  have p0 : 0 ≤ val p := by
    have : 8 * u * S ≤ S := by rw [hu]; linarith only [Sp]
    linarith only [a.1, this]
  obtain ⟨fk, ek⟩ := sqrtM_err m fp p0
  set k := ExecFloat.Binary.sqrt p m with hk
  by_cases hc : truncOK 64#32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k)) = true
  swap
  · left
    unfold truncF
    dsimp only
    rw [ite_eq_right hc]
  right
  set h := Real.sqrt S with hh
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have hl : (1 / 2 ^ 124 : ℝ) ≤ h := by
    rw [hh, show (1 / 2 ^ 124 : ℝ) = Real.sqrt ((1 / 2 ^ 124) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt S0
  have hr : h ≤ 29 / 10 * 2 ^ 126 := by
    rw [hh, show (29 / 10 * 2 ^ 126 : ℝ) = Real.sqrt ((29 / 10 * 2 ^ 126) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt S1
  have hS : h ^ 2 = S := Real.sq_sqrt Sp.le
  have r1 : h * (1 - 5 / 2 ^ 53) ≤ Real.sqrt (val p) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, hS]
    have : (1 - 5 / 2 ^ 53 : ℝ) ^ 2 ≤ 1 - 8 / 2 ^ 53 := by norm_num
    have t := mul_le_mul_of_nonneg_left this Sp.le
    rw [hu] at a
    linarith only [t, a.1]
  have r2 : Real.sqrt (val p) ≤ h * (1 + 5 / 2 ^ 53) := by
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg h0 (by norm_num), ?_⟩
    rw [mul_pow, hS]
    have : 1 + 8 / 2 ^ 53 ≤ (1 + 5 / 2 ^ 53 : ℝ) ^ 2 := by norm_num
    have t := mul_le_mul_of_nonneg_left this Sp.le
    rw [hu] at a
    linarith only [t, a.2]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), show η = 1 / 2 ^ 1075 by
    unfold η
    rw [show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, one_div], hu] at ek
  have eta : (2 : ℝ) * (1 / 2 ^ 1075) ≤ h / 2 ^ 53 := by
    have : (2 : ℝ) * (1 / 2 ^ 1075) ≤ (1 / 2 ^ 124) / 2 ^ 53 := by norm_num
    linarith only [this, hl]
  have b := abs_le.1 ek
  have e1 : |val k - h| ≤ 10 / 2 ^ 53 * h := by
    rw [abs_le]
    constructor <;> linarith only [b.1, b.2, r1, r2, eta, h0]
  have c1 := abs_le.1 e1
  have kl : h * (1 - 10 / 2 ^ 53) ≤ val k := by linarith only [c1.1]
  have k0 : 0 ≤ val k := le_trans (mul_nonneg h0 (by norm_num)) kl
  have e2 : |val k - h| ≤ 16 / 2 ^ 53 * |val k| := by
    rw [abs_of_nonneg k0]
    refine e1.trans ?_
    linarith only [kl, h0]
  refine F32.trunc_enclX_ok (by decide) (by decide) z (ε := 16 / 2 ^ 53) fk ?_ ?_ (by positivity)
    (by norm_num) (by norm_num) e2 hc
  · rw [abs_of_nonneg k0, show (2 : ℝ) ^ (-125 : ℤ) = 1 / 2 ^ 125 by
      rw [show (-125 : ℤ) = -((125 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, one_div]]
    have : (1 : ℝ) / 2 ^ 125 ≤ (1 / 2 ^ 124) * (1 - 10 / 2 ^ 53) := by norm_num
    exact this.trans ((mul_le_mul_of_nonneg_right hl (by norm_num)).trans kl)
  · rw [abs_of_nonneg k0]
    have : (29 / 10 * 2 ^ 126 : ℝ) * (1 + 10 / 2 ^ 53) ≤ 3 / 2 * 2 ^ (127 : ℤ) := by norm_num
    refine le_trans ?_ this
    have : val k ≤ h * (1 + 10 / 2 ^ 53) := by linarith only [c1.2]
    exact this.trans (mul_le_mul_of_nonneg_right hr (by norm_num))

end Mathri.Special.RootTry
