/-
**`entrf` is faithful** (`entr_spec`), around a binary64 `log` within one ulp: `-(x·log(x))` in binary64 is
within `2^-50` relative of `-x·log x`, and the last rounding is that of `xlogyf`
(`Mathri.F32.XLog.rsign_spec`).
-/
module

public import Mathri.Special.Entr.F32.P0.Fn
public import Mathri.Special.F32.XLogSpec
public import Mathri.Log.Spec
import Mathri.Special.Xlogy.F32.P0.Spec
import Mathri.Special.F64.UlpRel
import Mathri.F64.TwoSum
import Mathri.F32.Sign
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Special.Entr.F32

open Mathri.F32 Mathri.F32.Pair Mathri.F32.XLog Mathri.Log FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem eker_spec {l : Binary64 → Binary64} (hb : IsLog l Real.log 0)
    {x : Binary32} (fx : Fin32 x) (hx : 0 < val x) : Close (eker l x) (value (val x)) 0 := by
  obtain ⟨fe, ve⟩ := F64.ext_spec fx
  obtain ⟨fL, hg, hL⟩ := hb x fx hx
  have x1 := (abs_val_lt x fx).le
  rw [abs_of_pos hx, show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 from zpow_natCast 2 128] at x1
  unfold eker value
  set L := l (F64.extF x)
  set G := Real.log (val x)
  set X := val x
  have aX : |X| = X := abs_of_pos hx
  have t400 : (2 : ℝ) ^ 128 * (1 / 2 ^ 400) ≤ 1 / 2 ^ 200 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e1 : |X * (F64.val L - G)| ≤ 1 / 2 ^ 50 * |X * G| + 1 / 2 ^ 200 := by
    rw [abs_mul, abs_mul, aX]
    have h1 := mul_le_mul_of_nonneg_left hL hx.le
    have h2 := mul_le_mul_of_nonneg_right x1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 400)
    generalize (1 : ℝ) / 2 ^ 200 = w at *
    generalize (1 : ℝ) / 2 ^ 400 = w' at *
    linarith only [h1, h2, t400]
  have e2 : |X * G| ≤ 2 ^ 136 := by
    rw [abs_mul, aX]
    exact (mul_le_mul x1 hg (abs_nonneg _) (by positivity)).trans (by norm_num)
  have t200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 160 / 4 := by norm_num
  have t1 : (1 : ℝ) / 2 ^ 160 ≤ 1 := by norm_num
  have e3 : |X * F64.val L| ≤ |X * G| * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 200 := by
    have := abs_add_le (X * G) (X * (F64.val L - G))
    rw [show X * G + X * (F64.val L - G) = X * F64.val L by ring] at this
    linarith only [this, e1]
  have big : (2 : ℝ) ^ 138 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e137 : (2 : ℝ) ^ 138 = 4 * 2 ^ 136 := by norm_num
  have one136 : (1 : ℝ) ≤ 2 ^ 136 := one_le_pow₀ (by norm_num)
  obtain ⟨fP, -, hP⟩ := F64.op_mul fe fL (by
    rw [ve]
    refine le_trans ?_ big
    rw [e137]
    generalize (2 : ℝ) ^ 136 = B at *
    linarith only [e3, e2, t200, t1, one136, abs_nonneg (X * G)])
  rw [ve] at hP
  refine rsign_spec (F64.neg_fin fP) ?_
  rw [F64.val_neg fP, show -F64.val (F64.extF x * L) - -(X * G) =
    -(F64.val (F64.extF x * L) - X * G) by ring, abs_neg, abs_neg]
  have t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have tri := abs_sub_le (F64.val (F64.extF x * L)) (X * F64.val L) (X * G)
  rw [← mul_sub] at tri
  generalize (1 : ℝ) / 2 ^ 1000 = w at *
  generalize (1 : ℝ) / 2 ^ 200 = w' at *
  linarith only [tri, hP, e1, e3, t200, t1000, abs_nonneg (X * G)]

/-- The main path is on the finite `x > 0`. -/
private theorem main_iff' (x : Binary32) :
    (wd x - 1#32).toNat < (0x7f7fffff#32).toNat ↔ Fin32 x ∧ 0 < val x := by
  have hw := bits32_lt x
  have e : (wd x - 1#32).toNat < (0x7f7fffff#32).toNat ↔
      0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
    rw [BitVec.toNat_sub, wd_toNat]; simp only [BitVec.toNat_ofNat]; omega
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    have f := fin_of_magword (x := x) (by omega)
    obtain ⟨a, -, b, -⟩ := val_word_sign x f
    exact ⟨f, lt_of_le_of_ne (a (by omega)) (b (by omega)).symm⟩
  · rintro ⟨f, h⟩
    have h1 := word_fin f
    have h2 := word_nonzero f h.ne'
    have h3 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      by_contra hc
      have := (val_word_sign x f).2.1 (not_lt.1 hc)
      linarith only [this, h]
    omega

private theorem shell_off {x : Binary32} (kr : Binary32 → Binary32) (h : ¬ (Fin32 x ∧ 0 < val x))
    (hn : ExecFloat.Binary.isNaN x = false) :
    shell kr x = if wAbs x = 0#32 then zero32 else ninf32 := by
  unfold shell
  rw [ite_eq_right (fun k => h ((main_iff' x).1 (of_decide_eq_true k))),
    ite_eq_right (fun k => by
      rw [(nan_iff_wAbs x).2 (of_decide_eq_true k)] at hn; exact Bool.noConfusion hn)]
  simp only [decide_eq_true_eq]
  rfl

private theorem shell_ends (kr : Binary32 → Binary32) : EntrEnds32 (shell kr) := by
  refine ⟨fun x h => ?_, fun x f h => ?_, fun x f h => ?_, ?_, ?_⟩
  · unfold shell
    rw [ite_eq_right (fun k => nan_not_fin h ((main_iff' x).1 (of_decide_eq_true k)).1),
      ite_eq_left (decide_eq_true
        (show (0x7f800000#32).toNat < (wAbs x).toNat from (nan_iff_wAbs x).1 h))]
    decide
  · rw [shell_off kr (fun k => k.2.ne' h) (not_nan_of_fin f), ite_eq_left]
    apply BitVec.eq_of_toNat_eq
    rw [wAbs_toNat, word_zero f h]; rfl
  · rw [shell_off kr (fun k => lt_asymm k.2 h) (not_nan_of_fin f), ite_eq_right]
    intro k
    have h1 := congrArg BitVec.toNat k
    rw [wAbs_toNat] at h1
    exact h.ne (zero_of_magword h1).2
  · rw [shell_off kr (fun k => absurd k.1 (by decide)) (by decide), ite_eq_right (by decide)]
  · rw [shell_off kr (fun k => absurd k.1 (by decide)) (by decide), ite_eq_right (by decide)]

/-- **`entrf` is faithful.** -/
theorem entr_spec (sfx : String) {l : IR.Fn1D} (h : LogSpec64 l.run 0) (name : String) :
    EntrSpec32 (entrFn sfx l name).run 0 := by
  rw [show (entrFn sfx l name).run = shell (eker l.run) from funext fun x => entrFn_run sfx l name x]
  refine ⟨fun x fx hx => ?_, shell_ends _⟩
  unfold shell
  rw [ite_eq_left (decide_eq_true ((main_iff' x).2 ⟨fx, hx⟩))]
  exact eker_spec (Xlogy.F32.isLog h) fx hx

end Mathri.Special.Entr.F32
