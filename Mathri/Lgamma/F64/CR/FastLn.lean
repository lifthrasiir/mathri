/-
The logarithm of the fast paths (`Mathri.Lgamma.lnDD`): for a positive normal double-double
`a = a.1 + a.2`, within `2^-78·(1 + |log a|)` of `log a` (`lnDD_spec`).

`a.1 = m·2^e`, `R` from the top bits of `m` with `v = (m + a.2·2^-e)·R - 1` small, `W = wd.1` and
`Wl = wd.2` its double-double (`ln_red`), the series of `log (1 + W + Wl)` to `W^11` (`ln_ser`),
then `-log R` and `e·log 2`.
-/
module

public import Mathri.Lgamma.F64.CR.FastHorn
public import Mathri.Lgamma.F64.CR.FastLnTab
import Mathri.Lgamma.F64.CR.FastLnQ
import Mathri.F64.FastSum
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.EndsZ
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

/-! ## Words -/

/-- The value of a positive normal word. -/
private theorem val_fw_norm {e f : ℕ} (he : 1 ≤ e) (he' : e ≤ 2046) (hf : f < 2 ^ 52) :
    Fin64 (fw (e * 2 ^ 52 + f)) ∧
      val (fw (e * 2 ^ 52 + f)) = ((2 ^ 52 + f : ℕ) : ℝ) * 2 ^ ((e : ℤ) - 1075) := by
  have hw : e * 2 ^ 52 + f < 0x7ff0000000000000 := by omega
  have fin : Fin64 (fw (e * 2 ^ 52 + f)) := fin_of_word hw
  refine ⟨fin, ?_⟩
  have ht : ExecFloat.Binary.toNatBits (fw (e * 2 ^ 52 + f)) = e * 2 ^ 52 + f :=
    bits_lt64 _ (by omega)
  have hmod : (e * 2 ^ 52 + f) % 2 ^ 63 = e * 2 ^ 52 + f := Nat.mod_eq_of_lt (by omega)
  have h := val_word fin (by rw [ht, hmod]; omega)
  rw [ht, hmod] at h
  have c : e * 2 ^ 52 + f < 2 ^ 63 := by omega
  rw [h]
  simp only [c, ↓reduceIte, one_mul]
  unfold wordAbs
  rw [show (e * 2 ^ 52 + f) % 2 ^ 52 = f by omega, show (e * 2 ^ 52 + f) / 2 ^ 52 = e by omega]

/-- The exponent and mantissa of a positive normal binary64. -/
private theorem pos_word {x : Binary64} (fx : Fin64 x) (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) :
    ∃ e f : ℕ, 1 ≤ e ∧ e ≤ 2046 ∧ f < 2 ^ 52 ∧ ExecFloat.Binary.toNatBits x = e * 2 ^ 52 + f ∧
      val x = ((2 ^ 52 + f : ℕ) : ℝ) * 2 ^ ((e : ℤ) - 1075) := by
  have h0 : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) hx
  obtain ⟨-, hlt⟩ := word_pos fx h0
  set w := ExecFloat.Binary.toNatBits x with hw
  have hx' : x = fw w := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  have h52 : 2 ^ 52 ≤ w := by
    by_contra h
    have hlt52 : w < 2 ^ 52 := not_le.1 h
    obtain ⟨-, v⟩ := val_sub_word hlt52
    rw [hx'] at hx
    change (2 : ℝ) ^ (-1022 : ℤ) ≤ val (ExecFloat.Binary.ofNatBits w : Binary64) at hx
    rw [v] at hx
    have h1 : (w : ℝ) < 2 ^ 52 := by exact_mod_cast hlt52
    have h2 := mul_lt_mul_of_pos_right h1 (two_zpow_pos (-1074))
    have h3 : (2 : ℝ) ^ 52 * 2 ^ (-1074 : ℤ) = 2 ^ (-1022 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
    linarith only [hx, h2, h3]
  refine ⟨w / 2 ^ 52, w % 2 ^ 52, by omega, by omega, Nat.mod_lt _ (by norm_num), by omega, ?_⟩
  have := (val_fw_norm (e := w / 2 ^ 52) (f := w % 2 ^ 52) (by omega) (by omega)
    (Nat.mod_lt _ (by norm_num))).2
  rw [show w / 2 ^ 52 * 2 ^ 52 + w % 2 ^ 52 = w by omega, ← hx'] at this
  exact this

private theorem val_one : Fin64 (fw 0x3ff0000000000000) ∧ val (fw 0x3ff0000000000000) = 1 := by
  have h := val_fw_norm (e := 1023) (f := 0) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1023 * 2 ^ 52 + 0 = 0x3ff0000000000000 by norm_num] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [show ((1023 : ℕ) : ℤ) - 1075 = -(52 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  norm_num

private theorem val_half : Fin64 (fw 0x3fe0000000000000) ∧ val (fw 0x3fe0000000000000) = 1 / 2 := by
  have h := val_fw_norm (e := 1022) (f := 0) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1022 * 2 ^ 52 + 0 = 0x3fe0000000000000 by norm_num] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [show ((1022 : ℕ) : ℤ) - 1075 = -(53 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  norm_num

/-- `-(x/2)`, exact but for the subnormal range. -/
private theorem neg_half {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 1) :
    Fin64 (-(fw 0x3fe0000000000000 * x)) ∧
      |val (-(fw 0x3fe0000000000000 * x)) - -(val x / 2)| ≤ 1 / 2 ^ 1000 := by
  obtain ⟨fh, vh⟩ := val_half
  have hb : |val (fw 0x3fe0000000000000) * val x| ≤ 2 ^ 1000 := by
    rw [vh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    linarith only [hx, h]
  obtain ⟨fm, vm, em⟩ := op_mul fh fx hb
  refine ⟨neg_fin fm, ?_⟩
  rw [val_neg fm]
  have key : |val (fw 0x3fe0000000000000 * x) - val x / 2| ≤ 1 / 2 ^ 1000 := by
    by_cases hg : OnGrid (val x / 2)
    · rw [vm, vh, show (1 : ℝ) / 2 * val x = val x / 2 by ring, roundAt_of_onGrid hg, sub_self,
        abs_zero]
      positivity
    have hsm : |val x| < 2 ^ (-1021 : ℤ) := by
      by_contra h
      obtain ⟨m, e, hm, hm', he⟩ := onGrid_val fx
      refine hg ⟨m, e - 1, by rw [hm, zpow_sub_one₀ (by norm_num)]; ring, hm', ?_⟩
      rcases eq_or_lt_of_le he with rfl | he'
      · exfalso
        rw [hm, abs_mul, abs_of_pos (two_zpow_pos _)] at h
        have e2 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ (53 : ℕ) * 2 ^ (-1074 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
        rw [e2, not_lt] at h
        have := le_of_mul_le_mul_right h (two_zpow_pos _)
        rw [← Int.cast_abs] at this
        have : (2 : ℤ) ^ 53 ≤ |m| := by exact_mod_cast this
        omega
      · omega
    have h1 := round_err (val (fw 0x3fe0000000000000) * val x)
    rw [← vm, vh, u_val] at h1
    have eη : η = 1 / 2 ^ 1075 := by
      show (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 ^ 1075
      rw [show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
    have eP : (2 : ℝ) ^ (-1021 : ℤ) = 1 / 2 ^ 1021 := by
      rw [show (-1021 : ℤ) = -((1021 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
    rw [eη] at h1
    rw [eP] at hsm
    have h2 : |1 / 2 * val x| = |val x| / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    rw [show (1 : ℝ) / 2 * val x = val x / 2 by ring] at h1
    rw [show |val x / 2| = |val x| / 2 by rw [abs_div, abs_two]] at h1
    have h3 : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 1021 / 2) + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 1000 := by norm_num
    have h4 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hsm.le (show (0 : ℝ) ≤ 2 by norm_num))
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    exact h1.trans (le_trans (add_le_add h4 le_rfl) h3)
  rw [show -val (fw 0x3fe0000000000000 * x) - -(val x / 2) =
    -(val (fw 0x3fe0000000000000 * x) - val x / 2) by ring, abs_neg]
  exact key

/-! ## The series -/

/-- `log (1 + W)` to `W^11`. -/
private theorem log_ser {W : ℝ} (hW : |W| ≤ 1 / 511) :
    |Real.log (1 + W) - (W - W ^ 2 / 2 + W ^ 3 * (1 / 3 - W / 4 + W ^ 2 / 5 - W ^ 3 / 6 +
      W ^ 4 / 7 - W ^ 5 / 8 + W ^ 6 / 9 - W ^ 7 / 10 + W ^ 8 / 11))| ≤ 1 / 2 ^ 107 := by
  have hW1 : |W| < 1 := hW.trans_lt (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := -W) (by rwa [abs_neg]) 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [show (1 : ℝ) - -W = 1 + W by ring, abs_neg] at h
  have e : |Real.log (1 + W) - (W - W ^ 2 / 2 + W ^ 3 * (1 / 3 - W / 4 + W ^ 2 / 5 - W ^ 3 / 6 +
      W ^ 4 / 7 - W ^ 5 / 8 + W ^ 6 / 9 - W ^ 7 / 10 + W ^ 8 / 11))| =
      |0 + (-W) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + (-W) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ) +
        (-W) ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ) + (-W) ^ (3 + 1) / ((3 : ℕ) + 1 : ℝ) +
        (-W) ^ (4 + 1) / ((4 : ℕ) + 1 : ℝ) + (-W) ^ (5 + 1) / ((5 : ℕ) + 1 : ℝ) +
        (-W) ^ (6 + 1) / ((6 : ℕ) + 1 : ℝ) + (-W) ^ (7 + 1) / ((7 : ℕ) + 1 : ℝ) +
        (-W) ^ (8 + 1) / ((8 : ℕ) + 1 : ℝ) + (-W) ^ (9 + 1) / ((9 : ℕ) + 1 : ℝ) +
        (-W) ^ (10 + 1) / ((10 : ℕ) + 1 : ℝ) + Real.log (1 + W)| := by
    congr 1; push_cast; ring
  rw [e]
  refine h.trans ?_
  have h1 : |W| ^ (11 + 1) ≤ (1 / 511) ^ 12 := pow_le_pow_left₀ (abs_nonneg _) hW 12
  have h2 : (510 : ℝ) / 511 ≤ 1 - |W| := by linarith only [hW]
  refine (div_le_div₀ (by positivity) h1 (by norm_num) h2).trans (by norm_num)

/-- `log (1 + W + Wl)` against the series the program computes. -/
private theorem ln_ser_log {W Wl : ℝ} (hW : |W| ≤ 1 / 512 + 1 / 2 ^ 45)
    (hWl : |Wl| ≤ 1 / 2 ^ 62 * (1 + 1 / 2 ^ 20)) {Q : ℝ}
    (hQ : Q = 1 / 3 - W / 4 + W ^ 2 / 5 - W ^ 3 / 6 + W ^ 4 / 7 - W ^ 5 / 8 + W ^ 6 / 9 -
      W ^ 7 / 10 + W ^ 8 / 11) :
    |Real.log (1 + (W + Wl)) - ((W - W ^ 2 / 2 + W ^ 3 * Q) + Wl - W * Wl)| ≤
      103 / 100 / 2 ^ 80 := by
  have hW511 : |W| ≤ 1 / 511 := hW.trans (by norm_num)
  have h1W : 0 < 1 + W := by
    have := neg_abs_le W; linarith only [this, hW511]
  have hsum : 0 < 1 + (W + Wl) := by
    have h1 := neg_abs_le W
    have h2 := neg_abs_le Wl
    have h3 : (1 : ℝ) / 511 + 1 / 2 ^ 62 * (1 + 1 / 2 ^ 20) < 1 := by norm_num
    linarith only [h1, h2, h3, hW511, hWl]
  set z := Wl / (1 + W) with hz
  have hlog : Real.log (1 + (W + Wl)) = Real.log (1 + W) + Real.log (1 + z) := by
    have e : 1 + (W + Wl) = (1 + W) * (1 + z) := by rw [hz]; field_simp; ring
    have h1z : 0 < 1 + z := by
      rw [e] at hsum; exact pos_of_mul_pos_right hsum h1W.le
    rw [e, Real.log_mul h1W.ne' h1z.ne']
  have hzb : |z| ≤ 1 / 2 ^ 61 := by
    rw [hz, abs_div, abs_of_pos h1W, div_le_iff₀ h1W]
    have h1 := neg_abs_le W
    have h2 : (1 : ℝ) / 2 ^ 62 * (1 + 1 / 2 ^ 20) ≤ 1 / 2 ^ 61 * (1 - 1 / 511) := by norm_num
    have h3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) - 1 / 511 ≤ 1 + W by
      linarith only [h1, hW511]) (show (0 : ℝ) ≤ 1 / 2 ^ 61 by norm_num)
    linarith only [hWl, h2, h3]
  have hl2 : |Real.log (1 + z) - z| ≤ 1 / 2 ^ 121 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -z)
      (by rw [abs_neg]; exact hzb.trans_lt (by norm_num)) 1
    simp only [Finset.sum_range_one] at h
    rw [show (1 : ℝ) - -z = 1 + z by ring, abs_neg] at h
    have e : Real.log (1 + z) - z = (-z) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + Real.log (1 + z) := by
      push_cast; ring
    rw [e]
    refine h.trans ?_
    have h1 : |z| ^ (1 + 1) ≤ (1 / 2 ^ 61) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hzb 2
    have h2 : (1 : ℝ) / 2 ≤ 1 - |z| := by
      have : (1 : ℝ) / 2 ^ 61 ≤ 1 / 2 := by norm_num
      linarith only [hzb, this]
    exact (div_le_div₀ (by positivity) h1 (by norm_num) h2).trans (by norm_num)
  have hzW : |z - (Wl - W * Wl)| ≤ 101 / 100 / 2 ^ 80 := by
    have e : z - (Wl - W * Wl) = W ^ 2 * Wl / (1 + W) := by rw [hz]; field_simp; ring
    rw [e, abs_div, abs_of_pos h1W, div_le_iff₀ h1W, abs_mul, abs_pow]
    have h1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hW 2) hWl (abs_nonneg _)
      (by positivity)
    have h2 := neg_abs_le W
    have h3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) - 1 / 511 ≤ 1 + W by
      linarith only [h2, hW511]) (show (0 : ℝ) ≤ 101 / 100 / 2 ^ 80 by positivity)
    have h4 : (1 / 512 + 1 / 2 ^ 45 : ℝ) ^ 2 * (1 / 2 ^ 62 * (1 + 1 / 2 ^ 20)) ≤
        101 / 100 / 2 ^ 80 * (1 - 1 / 511) := by norm_num
    exact h1.trans (h4.trans h3)
  have hs := log_ser hW511
  rw [← hQ] at hs
  have e : Real.log (1 + (W + Wl)) - ((W - W ^ 2 / 2 + W ^ 3 * Q) + Wl - W * Wl) =
      (Real.log (1 + W) - (W - W ^ 2 / 2 + W ^ 3 * Q)) + (Real.log (1 + z) - z) +
        (z - (Wl - W * Wl)) := by rw [hlog]; ring
  rw [e]
  have n : (1 : ℝ) / 2 ^ 107 + 1 / 2 ^ 121 + 101 / 100 / 2 ^ 80 ≤ 103 / 100 / 2 ^ 80 := by
    norm_num
  refine le_trans ?_ n
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hs hl2)) hzW)

/-! ## The terms and the sums -/

/-- The size and error of a rounded sum. -/
private theorem ln_add {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {A B : ℝ} (ha : |val a| ≤ A)
    (hb : |val b| ≤ B) (hA : A + B ≤ 2 ^ 20) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 53 * (A + B) + 1 / 2 ^ 1000 ∧
      |val (a + b)| ≤ (A + B) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1000 := by
  have h : |val a + val b| ≤ A + B := (abs_add_le _ _).trans (add_le_add ha hb)
  obtain ⟨f, -, e⟩ := op_add fa fb (h.trans (hA.trans (pow_le_pow_right₀ (by norm_num)
    (by norm_num))))
  have e' := e.trans (add_le_add (mul_le_mul_of_nonneg_left h
    (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)) le_rfl)
  refine ⟨f, e', ?_⟩
  have := abs_le_of_sub e'
  linarith only [this, h]

/-- The terms `W²/2` and `W³·q` of the series, computed. -/
private theorem ln_terms (nf : Bool) {W q : Binary64} (fW : Fin64 W) (fq : Fin64 q)
    (hW : |val W| ≤ 1 / 512 + 1 / 2 ^ 45) (hq : |val q| ≤ 336 / 1000) {Q : ℝ}
    (hQ : |val q - Q| ≤ 62 / 100 / 2 ^ 53) :
    let half : Binary64 := fw 0x3fe0000000000000
    let h := -(half * (W * W))
    let he := -(half * pdTP nf W W (W * W))
    let d := W * W * W * q
    Fin64 h ∧ Fin64 he ∧ Fin64 d ∧ |val h| ≤ 1 / 2 ^ 18 ∧ |val he| ≤ 1 / 2 ^ 71 ∧
      |val d| ≤ 337 / 1000 / 2 ^ 27 ∧ |val h + val he - -(val W ^ 2 / 2)| ≤ 1 / 2 ^ 200 ∧
      |val d - val W ^ 3 * Q| ≤ 165 / 100 / 2 ^ 80 := by
  intro half h he d
  set x := val W with hx
  set Z : ℝ := 1 / 512 + 1 / 2 ^ 45 with hZ
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have big1 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have hxx : |x * x| ≤ Z ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hW hW (abs_nonneg _) Z0
  obtain ⟨f21, -, e21⟩ := op_mul fW fW (hxx.trans (by
    rw [hZ]; exact le_trans (by norm_num) big1))
  rw [← hx] at e21
  set w21 := val (W * W) with hw21
  obtain ⟨-, f22, he22⟩ := op_tp nf fW fW (hW.trans (by rw [hZ]; norm_num))
    (hW.trans (by norm_num))
  set w22 := val (pdTP nf W W (W * W)) with hw22
  change |w22 - (x * x - w21)| ≤ _ at he22
  have e21' : |w21 - x * x| ≤ 1 / 2 ^ 53 * Z ^ 2 + 1 / 2 ^ 1000 :=
    e21.trans (add_le_add (mul_le_mul_of_nonneg_left hxx (by norm_num)) le_rfl)
  have w21b : |w21| ≤ Z ^ 2 * (1 + 1 / 2 ^ 40) := by
    have h1 := abs_le_of_sub e21'
    have h2 : Z ^ 2 + (1 / 2 ^ 53 * Z ^ 2 + 1 / 2 ^ 1000) ≤ Z ^ 2 * (1 + 1 / 2 ^ 40) := by
      rw [hZ]; norm_num
    exact h1.trans ((add_le_add hxx le_rfl).trans h2)
  have w22b : |w22| ≤ 101 / 100 / 2 ^ 71 := by
    have h1 := abs_le_of_sub he22
    rw [abs_sub_comm (x * x)] at h1
    have h2 : (1 : ℝ) / 2 ^ 290 + (1 / 2 ^ 53 * Z ^ 2 + 1 / 2 ^ 1000) ≤ 101 / 100 / 2 ^ 71 := by
      rw [hZ]; norm_num
    linarith only [h1, h2, e21']
  have w211 : |w21| ≤ 1 := w21b.trans (by rw [hZ]; norm_num)
  have w221 : |w22| ≤ 1 := w22b.trans (by norm_num)
  obtain ⟨fb, hb⟩ := neg_half f21 w211
  obtain ⟨fb2, hb2⟩ := neg_half f22 w221
  change Fin64 h at fb
  change Fin64 he at fb2
  change |val h - -(w21 / 2)| ≤ _ at hb
  change |val he - -(w22 / 2)| ≤ _ at hb2
  have hw21x : |w21 * x| ≤ Z ^ 3 * (1 + 1 / 2 ^ 40) := by
    rw [abs_mul]
    have := mul_le_mul w21b hW (abs_nonneg _) (by positivity)
    exact this.trans (le_of_eq (by ring))
  obtain ⟨fc', -, ec⟩ := op_mul f21 fW (hw21x.trans (le_trans (by rw [hZ]; norm_num) big1))
  set c := val (W * W * W) with hcd
  change |c - w21 * x| ≤ _ at ec
  have ec' : |c - w21 * x| ≤ 101 / 100 / 2 ^ 80 := by
    refine ec.trans ((add_le_add (mul_le_mul_of_nonneg_left hw21x (by norm_num)) le_rfl).trans ?_)
    rw [hZ]; norm_num
  have cb : |c| ≤ Z ^ 3 * (1 + 1 / 2 ^ 30) := by
    have h1 := abs_le_of_sub ec
    have h2' := mul_le_mul_of_nonneg_left hw21x (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h3 : 1 / 2 ^ 53 * (Z ^ 3 * (1 + 1 / 2 ^ 40)) + 1 / 2 ^ 1000 +
        Z ^ 3 * (1 + 1 / 2 ^ 40) ≤ Z ^ 3 * (1 + 1 / 2 ^ 30) := by rw [hZ]; norm_num
    linarith only [h1, h2', h3, hw21x]
  have hcq : |c * val q| ≤ Z ^ 3 * (1 + 1 / 2 ^ 30) * (336 / 1000) := by
    rw [abs_mul]; exact mul_le_mul cb hq (abs_nonneg _) (by positivity)
  obtain ⟨fd, -, ed⟩ := op_mul fc' fq (hcq.trans (le_trans (by rw [hZ]; norm_num) big1))
  change |val d - c * val q| ≤ _ at ed
  have ed' : |val d - c * val q| ≤ 34 / 100 / 2 ^ 80 := by
    refine ed.trans ((add_le_add (mul_le_mul_of_nonneg_left hcq (by norm_num)) le_rfl).trans ?_)
    rw [hZ]; norm_num
  have db : |val d| ≤ 337 / 1000 / 2 ^ 27 := by
    have h1 := abs_le_of_sub ed'
    have n : (34 : ℝ) / 100 / 2 ^ 80 + Z ^ 3 * (1 + 1 / 2 ^ 30) * (336 / 1000) ≤
        337 / 1000 / 2 ^ 27 := by rw [hZ]; norm_num
    linarith only [h1, hcq, n]
  refine ⟨fb, fb2, fd, ?_, ?_, db, ?_, ?_⟩
  · have h1 := abs_le_of_sub hb
    rw [abs_neg, abs_div, abs_two] at h1
    have n : (1 : ℝ) / 2 ^ 1000 + Z ^ 2 * (1 + 1 / 2 ^ 40) / 2 ≤ 1 / 2 ^ 18 := by
      rw [hZ]; norm_num
    linarith only [h1, w21b, n]
  · have h1 := abs_le_of_sub hb2
    rw [abs_neg, abs_div, abs_two] at h1
    have n : (1 : ℝ) / 2 ^ 1000 + 101 / 100 / 2 ^ 71 / 2 ≤ 1 / 2 ^ 71 := by norm_num
    linarith only [h1, w22b, n]
  · have e : val h + val he - -(x ^ 2 / 2) =
        (val h - -(w21 / 2)) + (val he - -(w22 / 2)) + -(w22 - (x * x - w21)) / 2 := by ring
    rw [e]
    have h3 : |-(w22 - (x * x - w21)) / 2| ≤ 1 / 2 ^ 290 := by
      rw [abs_div, abs_neg, abs_two]
      linarith only [he22, abs_nonneg (w22 - (x * x - w21))]
    have n : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 1000 + 1 / 2 ^ 290 ≤ 1 / 2 ^ 200 := by norm_num
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb hb2))
      h3)).trans n
  · have hw : |w21 - x ^ 2| ≤ 101 / 100 / 2 ^ 71 := by
      rw [sq x]
      refine e21'.trans ?_
      rw [hZ]; norm_num
    have e : val d - x ^ 3 * Q = (val d - c * val q) + (c - w21 * x) * val q +
        x * (w21 - x ^ 2) * val q + x ^ 3 * (val q - Q) := by ring
    rw [e]
    have h2 : |(c - w21 * x) * val q| ≤ 101 / 100 / 2 ^ 80 * (336 / 1000) := by
      rw [abs_mul]; exact mul_le_mul ec' hq (abs_nonneg _) (by positivity)
    have h3 : |x * (w21 - x ^ 2) * val q| ≤ Z * (101 / 100 / 2 ^ 71) * (336 / 1000) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hW hw (abs_nonneg _) Z0) hq (abs_nonneg _) (by positivity)
    have h4 : |x ^ 3 * (val q - Q)| ≤ Z ^ 3 * (62 / 100 / 2 ^ 53) := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hW 3) hQ (abs_nonneg _) (by positivity)
    have n : (34 : ℝ) / 100 / 2 ^ 80 + 101 / 100 / 2 ^ 80 * (336 / 1000) +
        Z * (101 / 100 / 2 ^ 71) * (336 / 1000) + Z ^ 3 * (62 / 100 / 2 ^ 53) ≤
        165 / 100 / 2 ^ 80 := by rw [hZ]; norm_num
    refine le_trans ?_ n
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ed' h2)) h3)) h4)

/-- **The sum** of `lnDD`: `x + h + y + t + log (1 + W + Wl)`, `x + y` for `e·log 2` and `h + t`
for `-log R`. -/
private theorem ln_sum (nf : Bool) {W Wl x y h t : Binary64} (fW : Fin64 W) (fWl : Fin64 Wl)
    (fx : Fin64 x) (fy : Fin64 y) (fh : Fin64 h) (ft : Fin64 t)
    (hW : |val W| ≤ 1 / 512 + 1 / 2 ^ 46) (hWl : |val Wl| ≤ 1 / 2 ^ 62 * (1 + 1 / 2 ^ 20))
    (hx : |val x| ≤ 717) (hy : |val y| ≤ 1 / 2 ^ 33) (hh : |val h| ≤ 1)
    (ht : |val t| ≤ 1 / 2 ^ 53) :
    let c : ℕ → Binary64 := fun k => fw (fc.getD (26 + k) 0)
    let q := pdMA nf (pdMA nf (pdMA nf (pdMA nf (c 8) W (c 7)) (W * W) (pdMA nf (c 6) W (c 5)))
      (W * W * (W * W))
      (pdMA nf (pdMA nf (c 4) W (c 3)) (W * W) (pdMA nf (c 2) W (c 1)))) W (c 0)
    let half : Binary64 := fw 0x3fe0000000000000
    let s1 := t2s x h
    let s2 := t2s s1.1 W
    let s3 := t2s s2.1 (-(half * (W * W)))
    let l := s1.2 + s2.2 + (s3.2 + -(half * pdTP nf W W (W * W))) + (y + t + (Wl - W * Wl)) +
      W * W * W * q
    let r := f2s s3.1 l
    Fin64 r.1 ∧ Fin64 r.2 ∧
      |val r.1 + val r.2 - (val x + val h + val y + val t + Real.log (1 + (val W + val Wl)))| ≤
        385 / 100 / 2 ^ 80 ∧
      |val r.2| ≤ 1 / 2 ^ 52 * |val x + val h + val y + val t +
        Real.log (1 + (val W + val Wl))| + 1 / 2 ^ 77 := by
  intro c q half s1 s2 s3 l r
  have hW45 : |val W| ≤ 1 / 512 + 1 / 2 ^ 45 := hW.trans (by norm_num)
  obtain ⟨fq, hqb, hqe⟩ := ln_q nf fW hW45
  change Fin64 q at fq
  change |val q| ≤ _ at hqb
  change |val q - _| ≤ _ at hqe
  obtain ⟨fhd, fhe, fd, hdb, heb, db, hde, de⟩ := ln_terms nf fW fq hW45 hqb hqe
  set hd := -(half * (W * W)) with hhd
  change Fin64 hd at fhd
  change |val hd| ≤ _ at hdb
  change |val hd + _ - _| ≤ _ at hde
  set he := -(half * pdTP nf W W (W * W)) with hhe
  change Fin64 he at fhe
  change |val he| ≤ _ at heb
  change |val hd + val he - _| ≤ _ at hde
  set d := W * W * W * q with hdd
  change Fin64 d at fd
  change |val d| ≤ _ at db
  change |val d - _| ≤ _ at de
  have big : ∀ z : ℝ, z ≤ 2 ^ 20 → z ≤ 2 ^ 900 := fun z h =>
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- the 2Sums
  have W1 : |val W| ≤ 1 / 500 := hW45.trans (by norm_num)
  obtain ⟨g1, g2, v1, e1⟩ := t2s_spec fx fh (big _ (hx.trans (by norm_num)))
    (big _ (hh.trans (by norm_num)))
  change Fin64 s1.1 at g1
  change Fin64 s1.2 at g2
  change val s1.1 = Model.roundAt fmt (val x + val h) at v1
  change val s1.1 + val s1.2 = val x + val h at e1
  have rnd : ∀ {z M : ℝ}, |z| ≤ M → M ≤ 1000 →
      |Model.roundAt fmt z| ≤ M + 1 / 2 ^ 40 ∧ |z - Model.roundAt fmt z| ≤ 1 / 2 ^ 43 := by
    intro z M hz hM
    have h1 := rerr z
    have h2 := mul_le_mul_of_nonneg_left (hz.trans hM) (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have n : (1 : ℝ) / 2 ^ 53 * 1000 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 43 := by norm_num
    have h3 : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 43 := by linarith only [h1, h2, n]
    have n' : (1 : ℝ) / 2 ^ 43 ≤ 1 / 2 ^ 40 := by norm_num
    have h4 := abs_le_of_sub h3
    exact ⟨by linarith only [h4, hz, n'], by rwa [abs_sub_comm]⟩
  have xh : |val x + val h| ≤ 718 :=
    (abs_add_le _ _).trans ((add_le_add hx hh).trans (by norm_num))
  obtain ⟨b1, r1⟩ := rnd xh (by norm_num)
  rw [← v1] at b1 r1
  have l1 : |val s1.2| ≤ 1 / 2 ^ 43 := by
    rw [show val s1.2 = val x + val h - val s1.1 by linear_combination e1]; exact r1
  have b1' : |val s1.1| ≤ 719 := b1.trans (by norm_num)
  obtain ⟨k1, k2, v2, e2⟩ := t2s_spec g1 fW (big _ (b1'.trans (by norm_num)))
    (big _ (W1.trans (by norm_num)))
  change Fin64 s2.1 at k1
  change Fin64 s2.2 at k2
  change val s2.1 = Model.roundAt fmt (val s1.1 + val W) at v2
  change val s2.1 + val s2.2 = val s1.1 + val W at e2
  have xh2 : |val s1.1 + val W| ≤ 720 :=
    (abs_add_le _ _).trans ((add_le_add b1' W1).trans (by norm_num))
  obtain ⟨b2, r2⟩ := rnd xh2 (by norm_num)
  rw [← v2] at b2 r2
  have l2 : |val s2.2| ≤ 1 / 2 ^ 43 := by
    rw [show val s2.2 = val s1.1 + val W - val s2.1 by linear_combination e2]; exact r2
  have b2' : |val s2.1| ≤ 721 := b2.trans (by norm_num)
  obtain ⟨m1, m2, v3, e3⟩ := t2s_spec k1 fhd (big _ (b2'.trans (by norm_num)))
    (big _ (hdb.trans (by norm_num)))
  change Fin64 s3.1 at m1
  change Fin64 s3.2 at m2
  change val s3.1 = Model.roundAt fmt (val s2.1 + val hd) at v3
  change val s3.1 + val s3.2 = val s2.1 + val hd at e3
  have xh3 : |val s2.1 + val hd| ≤ 722 :=
    (abs_add_le _ _).trans ((add_le_add b2' hdb).trans (by norm_num))
  obtain ⟨b3, r3⟩ := rnd xh3 (by norm_num)
  rw [← v3] at b3 r3
  have l3 : |val s3.2| ≤ 1 / 2 ^ 43 := by
    rw [show val s3.2 = val s2.1 + val hd - val s3.1 by linear_combination e3]; exact r3
  -- `Wl - W·Wl`
  have wwl : |val W * val Wl| ≤ 1 / 2 ^ 70 := by
    rw [abs_mul]
    exact (mul_le_mul hW45 hWl (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨fm, -, em⟩ := op_mul fW fWl (wwl.trans (le_trans (by norm_num)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 1000))))
  have em' : |val (W * Wl) - val W * val Wl| ≤ 1 / 2 ^ 120 := by
    refine em.trans ((add_le_add (mul_le_mul_of_nonneg_left wwl (by norm_num)) le_rfl).trans ?_)
    norm_num
  have mb : |val (W * Wl)| ≤ 1 / 2 ^ 69 := by
    have h1 := abs_le_of_sub em'
    have n : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 70 ≤ 1 / 2 ^ 69 := by norm_num
    linarith only [h1, wwl, n]
  have wlb : |val Wl| ≤ 1 / 2 ^ 61 := hWl.trans (by norm_num)
  have msb : |val Wl - val (W * Wl)| ≤ 1 / 2 ^ 60 :=
    (abs_sub _ _).trans ((add_le_add wlb mb).trans (by norm_num))
  obtain ⟨fs, -, es⟩ := op_sub fWl fm (msb.trans (le_trans (by norm_num)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 1000))))
  have es' : |val (Wl - W * Wl) - (val Wl - val (W * Wl))| ≤ 1 / 2 ^ 110 := by
    refine es.trans ((add_le_add (mul_le_mul_of_nonneg_left msb (by norm_num)) le_rfl).trans ?_)
    norm_num
  have sb : |val (Wl - W * Wl)| ≤ 1 / 2 ^ 59 := by
    have h1 := abs_le_of_sub es'
    have n : (1 : ℝ) / 2 ^ 110 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 59 := by norm_num
    linarith only [h1, msb, n]
  -- the low parts
  obtain ⟨fp, ep, pb⟩ := ln_add g2 k2 l1 l2 (by norm_num)
  obtain ⟨fu, eu, ub⟩ := ln_add m2 fhe l3 heb (by norm_num)
  have pb' : |val (s1.2 + s2.2)| ≤ 1 / 2 ^ 41 := pb.trans (by norm_num)
  have ub' : |val (s3.2 + he)| ≤ 1 / 2 ^ 42 := ub.trans (by norm_num)
  obtain ⟨fv, ev, vb⟩ := ln_add fp fu pb' ub' (by norm_num)
  have vb' : |val (s1.2 + s2.2 + (s3.2 + he))| ≤ 1 / 2 ^ 40 := vb.trans (by norm_num)
  obtain ⟨fa, ea, ab⟩ := ln_add fy ft hy ht (by norm_num)
  have ab' : |val (y + t)| ≤ 1 / 2 ^ 32 * (51 / 100) := ab.trans (by norm_num)
  obtain ⟨fb, eb, bb⟩ := ln_add fa fs ab' sb (by norm_num)
  have bb' : |val (y + t + (Wl - W * Wl))| ≤ 1 / 2 ^ 32 * (52 / 100) := bb.trans (by norm_num)
  obtain ⟨fw1, ew, wb⟩ := ln_add fv fb vb' bb' (by norm_num)
  have wb' : |val (s1.2 + s2.2 + (s3.2 + he) + (y + t + (Wl - W * Wl)))| ≤
      1 / 2 ^ 32 * (53 / 100) := wb.trans (by norm_num)
  obtain ⟨fl, el, lb⟩ := ln_add fw1 fd wb' db (by norm_num)
  change Fin64 l at fl
  change |val l - (val (s1.2 + s2.2 + (s3.2 + he) + (y + t + (Wl - W * Wl))) + val d)| ≤ _ at el
  change |val l| ≤ _ at lb
  have lb' : |val l| ≤ 357 / 1000 / 2 ^ 27 := lb.trans (by norm_num)
  have el' : |val l - (val (s1.2 + s2.2 + (s3.2 + he) + (y + t + (Wl - W * Wl))) + val d)| ≤
      355 / 1000 / 2 ^ 80 := el.trans (by norm_num)
  have m31 : |val s3.1| ≤ 2 ^ 20 := b3.trans (by norm_num)
  obtain ⟨o1, o2, -, oerr, olo⟩ := f2s_err m1 fl (big _ m31) (big _ (lb'.trans (by norm_num)))
  change Fin64 r.1 at o1
  change Fin64 r.2 at o2
  change |val r.1 + val r.2 - (val s3.1 + val l)| ≤ _ at oerr
  change |val r.2| ≤ _ at olo
  -- the exact value
  have lg := ln_ser_log hW45 hWl (Q := _) rfl
  set x0 := val W with hx0
  set z0 := val Wl with hz0
  generalize (1 / 3 - x0 / 4 + x0 ^ 2 / 5 - x0 ^ 3 / 6 + x0 ^ 4 / 7 - x0 ^ 5 / 8 + x0 ^ 6 / 9 -
    x0 ^ 7 / 10 + x0 ^ 8 / 11) = Q at lg de
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = val x + val h + val y + val t + Real.log (1 + (x0 + z0)) := ⟨_, rfl⟩
  rw [← hT]
  have core : |val s3.1 + val l - T| ≤ 313 / 100 / 2 ^ 80 := by
    have e : val s3.1 + val l - T =
        (val l - (val (s1.2 + s2.2 + (s3.2 + he) + (y + t + (Wl - W * Wl))) + val d)) +
        (val (s1.2 + s2.2 + (s3.2 + he) + (y + t + (Wl - W * Wl))) -
          (val (s1.2 + s2.2 + (s3.2 + he)) + val (y + t + (Wl - W * Wl)))) +
        (val (s1.2 + s2.2 + (s3.2 + he)) - (val (s1.2 + s2.2) + val (s3.2 + he))) +
        (val (s1.2 + s2.2) - (val s1.2 + val s2.2)) +
        (val (s3.2 + he) - (val s3.2 + val he)) +
        (val (y + t + (Wl - W * Wl)) - (val (y + t) + val (Wl - W * Wl))) +
        (val (y + t) - (val y + val t)) +
        (val (Wl - W * Wl) - (z0 - val (W * Wl))) - (val (W * Wl) - x0 * z0) +
        (val hd + val he - -(x0 ^ 2 / 2)) + (val d - x0 ^ 3 * Q) -
        (Real.log (1 + (x0 + z0)) - ((x0 - x0 ^ 2 / 2 + x0 ^ 3 * Q) + z0 - x0 * z0)) := by
      rw [hT]; linear_combination e1 + e2 + e3
    rw [e]
    have c1 := abs_le.1 el'
    have c2 := abs_le.1 (ew.trans (show _ ≤ (1 : ℝ) / 2 ^ 85 by norm_num))
    have c3 := abs_le.1 (ev.trans (show _ ≤ (1 : ℝ) / 2 ^ 92 by norm_num))
    have c4 := abs_le.1 (ep.trans (show _ ≤ (1 : ℝ) / 2 ^ 94 by norm_num))
    have c5 := abs_le.1 (eu.trans (show _ ≤ (1 : ℝ) / 2 ^ 94 by norm_num))
    have c6 := abs_le.1 (eb.trans (show _ ≤ (1 : ℝ) / 2 ^ 85 by norm_num))
    have c7 := abs_le.1 (ea.trans (show _ ≤ (1 : ℝ) / 2 ^ 85 by norm_num))
    have c8 := abs_le.1 es'
    have c9 := abs_le.1 em'
    have c10 := abs_le.1 hde
    have c11 := abs_le.1 de
    have c12 := abs_le.1 lg
    have n : (355 : ℝ) / 1000 / 2 ^ 80 + 1 / 2 ^ 85 + 1 / 2 ^ 92 + 1 / 2 ^ 94 + 1 / 2 ^ 94 +
        1 / 2 ^ 85 + 1 / 2 ^ 85 + 1 / 2 ^ 110 + 1 / 2 ^ 120 + 1 / 2 ^ 200 + 165 / 100 / 2 ^ 80 +
        103 / 100 / 2 ^ 80 ≤ 313 / 100 / 2 ^ 80 := by norm_num
    rw [abs_le]
    constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2,
      c6.1, c6.2, c7.1, c7.2, c8.1, c8.2, c9.1, c9.2, c10.1, c10.2, c11.1, c11.2, c12.1, c12.2, n]
  have T0 : |val s3.1 + val l| ≤ |T| + 313 / 100 / 2 ^ 80 := by
    have := abs_le_of_sub core
    linarith only [this]
  refine ⟨o1, o2, ?_, ?_⟩
  · have tri := abs_sub_le (val r.1 + val r.2) (val s3.1 + val l) T
    have h1 := mul_le_mul_of_nonneg_left lb' (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have hT' : |T| ≤ 1000 := by
      have l1' := Real.abs_log_sub_add_sum_range_le (x := -(x0 + z0)) (by
        rw [abs_neg]; exact (abs_add_le _ _).trans_lt
          ((add_le_add hW45 hWl).trans_lt (by norm_num))) 0
      simp only [Finset.sum_range_zero, zero_add, sub_neg_eq_add, abs_neg] at l1'
      have z1 : |x0 + z0| ≤ 1 / 500 := (abs_add_le _ _).trans
        ((add_le_add hW45 hWl).trans (by norm_num))
      have lb1 : |Real.log (1 + (x0 + z0))| ≤ 1 / 400 := by
        refine l1'.trans ?_
        rw [pow_one]
        have h1 : (499 : ℝ) / 500 ≤ 1 - |x0 + z0| := by linarith only [z1]
        exact (div_le_div₀ (by norm_num) z1 (by norm_num) h1).trans (by norm_num)
      have y1 : |val y| ≤ 1 := hy.trans (by norm_num)
      have t1 : |val t| ≤ 1 := ht.trans (by norm_num)
      rw [hT]
      refine (abs_add_le _ _).trans ?_
      have a1 := abs_add_le (val x + val h + val y) (val t)
      have a2 := abs_add_le (val x + val h) (val y)
      linarith only [a1, a2, xh, y1, t1, lb1]
    have h2 := mul_le_mul_of_nonneg_left (T0.trans (add_le_add hT' le_rfl))
      (show (0 : ℝ) ≤ 1 / 2 ^ 104 by positivity)
    have n : (1 : ℝ) / 2 ^ 52 * (357 / 1000 / 2 ^ 27) +
        1 / 2 ^ 104 * (1000 + 313 / 100 / 2 ^ 80) + 1 / 2 ^ 990 + 313 / 100 / 2 ^ 80 ≤
        385 / 100 / 2 ^ 80 := by norm_num
    linarith only [tri, h1, h2, oerr, core, n]
  · have h1 := mul_le_mul_of_nonneg_left lb' (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have h2 := mul_le_mul_of_nonneg_left T0 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (1 : ℝ) / 2 ^ 52 * (313 / 100 / 2 ^ 80) + 1 / 2 ^ 51 * (357 / 1000 / 2 ^ 27) +
        1 / 2 ^ 990 ≤ 1 / 2 ^ 77 := by norm_num
    linarith only [olo, h1, h2, n]

/-! ## The kernel -/

private theorem big_ge (x : ℝ) (h : x ≤ 2 ^ 20) : x ≤ 2 ^ 900 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- **The reduction**: `p = RN(m·R)`, `wd = W + Wl` the double-double of `m·R - 1 + ml·R`,
within `3·2^-100` of `v = (m + a2)·R - 1`. -/
private theorem ln_red (nf : Bool) {m R ml : Binary64} {a2 : ℝ} {i : ℕ} (fm : Fin64 m)
    (fR : Fin64 R) (fml : Fin64 ml) (hm1 : 1 + i / 256 ≤ val m)
    (hm2 : val m ≤ 1 + (i + 1) / 256) (hi : i < 256) (hR1 : 1 / 2 ≤ val R) (hR2 : val R ≤ 1)
    (hR3 : 511 / 512 ≤ val R * (1 + i / 256)) (hR4 : val R * (1 + (i + 1) / 256) ≤ 513 / 512)
    (ha2 : |a2| ≤ 1 / 2 ^ 49) (hml : |val ml - a2| ≤ 11 / 10 / 2 ^ 101) :
    let p := m * R
    let wd := f2s (p - fw 0x3ff0000000000000) (pdMA nf ml R (pdTP nf m R p))
    Fin64 wd.1 ∧ Fin64 wd.2 ∧ |(val m + a2) * val R - 1| ≤ 1 / 512 + 1 / 2 ^ 49 ∧
      |val wd.1 + val wd.2 - ((val m + a2) * val R - 1)| ≤ 3 / 2 ^ 100 ∧
      |val wd.1| ≤ 1 / 512 + 1 / 2 ^ 46 ∧ |val wd.2| ≤ 1 / 2 ^ 62 * (1 + 1 / 2 ^ 20) := by
  intro p wd
  obtain ⟨f1, v1⟩ := val_one
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hi1 : (i : ℝ) + 1 ≤ 256 := by exact_mod_cast hi
  have m1 : 1 ≤ val m := by
    have : (0 : ℝ) ≤ (i : ℝ) / 256 := by positivity
    linarith only [this, hm1]
  have m2 : val m ≤ 2 := by linarith only [hm2, hi1]
  have mR1 : 511 / 512 ≤ val m * val R := by
    have := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ val R by linarith only [hR1])
    linarith only [this, hR3, mul_comm (val m) (val R)]
  have mR2 : val m * val R ≤ 513 / 512 := by
    have := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ val R by linarith only [hR1])
    linarith only [this, hR4, mul_comm (val m) (val R)]
  have hmR : |val m * val R| ≤ 2 := by
    rw [abs_of_nonneg (by linarith only [mR1])]; linarith only [mR2]
  have mab : |val m| ≤ 2 ^ 64 := by
    rw [abs_of_nonneg (by linarith only [m1])]; exact m2.trans (by norm_num)
  have Rab : |val R| ≤ 2 ^ 64 := by
    rw [abs_of_nonneg (by linarith only [hR1])]; exact hR2.trans (by norm_num)
  have v0 : |(val m + a2) * val R - 1| ≤ 1 / 512 + 1 / 2 ^ 49 := by
    have h1 : |a2 * val R| ≤ 1 / 2 ^ 49 * 1 := by
      rw [abs_mul]
      exact mul_le_mul ha2 (by rw [abs_of_nonneg (by linarith only [hR1])]; exact hR2)
        (abs_nonneg _) (by positivity)
    have h2 := abs_le.1 h1
    rw [abs_le]
    have e : (val m + a2) * val R = val m * val R + a2 * val R := by ring
    rw [e]
    constructor <;> linarith only [h2.1, h2.2, mR1, mR2]
  obtain ⟨fp, fe, he⟩ := op_tp nf fm fR mab Rab
  have vp := mul_val fp
  have hpe := rerr (val m * val R)
  rw [← vp] at hpe
  change |val p - val m * val R| ≤ _ at hpe
  change Fin64 p at fp
  set e := pdTP nf m R p with hed
  change Fin64 e at fe
  change |val e - (val m * val R - val p)| ≤ _ at he
  have hpe' : |val p - val m * val R| ≤ 1 / 2 ^ 52 := by
    have h1 := mul_le_mul_of_nonneg_left hmR (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 53 * 2 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 52 + 1 / 2 ^ 1000 := by norm_num
    have h3 : (1 : ℝ) / 2 ^ 53 * |val m * val R| ≤ 1 / 2 ^ 53 * (513 / 512) :=
      mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith only [mR1])]; exact mR2)
        (by norm_num)
    have h4 : (1 : ℝ) / 2 ^ 53 * (513 / 512) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 52 := by norm_num
    exact hpe.trans ((add_le_add h3 le_rfl).trans h4)
  have pab := abs_le.1 hpe'
  have c52 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 1024 := by norm_num
  have p1 : 1 / 2 ≤ val p := by linarith only [pab.1, mR1, c52]
  have p2 : val p ≤ 2 := by linarith only [pab.2, mR2, c52]
  have hst : Model.roundAt fmt (val p - val (fw 0x3ff0000000000000)) =
      val p - val (fw 0x3ff0000000000000) :=
    sterbenz (onGrid_val fp) (onGrid_val f1) (by rw [v1]; linarith only [p2])
      (by rw [v1]; linarith only [p1])
  rw [v1] at hst
  have hp1 : |val p - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [p1, p2]
  have big1 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  obtain ⟨fd, vd, -⟩ := op_sub fp f1 (by rw [v1]; exact hp1.trans big1)
  rw [v1, hst] at vd
  set d := p - fw 0x3ff0000000000000
  -- `y`
  have hmlb : |val ml| ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 40) := by
    have h1 := abs_le_of_sub hml
    have h2 : (11 : ℝ) / 10 / 2 ^ 101 + 1 / 2 ^ 49 ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 40) := by
      norm_num
    linarith only [h1, h2, ha2]
  have hmlR : |val ml * val R| ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 40) := by
    rw [abs_mul]
    have := mul_le_mul hmlb (show |val R| ≤ 1 by
      rw [abs_of_nonneg (by linarith only [hR1])]; exact hR2) (abs_nonneg _) (by positivity)
    linarith only [this]
  have heb : |val e| ≤ 1 / 2 ^ 52 := by
    have h1 := abs_le_of_sub he
    have h2 : |val m * val R - val p| ≤ 1 / 2 ^ 53 * (513 / 512) + 1 / 2 ^ 1000 := by
      rw [abs_sub_comm]
      exact hpe.trans (add_le_add (mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (by linarith only [mR1])]; exact mR2) (by norm_num)) le_rfl)
    have h3 : (1 : ℝ) / 2 ^ 290 + (1 / 2 ^ 53 * (513 / 512) + 1 / 2 ^ 1000) ≤ 1 / 2 ^ 52 := by
      norm_num
    linarith only [h1, h2, h3]
  obtain ⟨fy, hy⟩ := op_ma nf fml fR fe (big_ge _ (hmlR.trans (by norm_num)))
    (big_ge _ (heb.trans (by norm_num)))
  set y := pdMA nf ml R e
  have hyb : |val y| ≤ 1 / 2 ^ 48 * (3 / 4) := by
    have h1 := abs_le_of_sub hy
    have h2 := abs_add_le (val ml * val R) (val e)
    have h3 : (1 : ℝ) / 2 ^ 49 * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 52 +
        3 / 2 ^ 53 * (1 / 2 ^ 49 * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 52) + 1 / 2 ^ 998 ≤
        1 / 2 ^ 48 * (3 / 4) := by norm_num
    have h4 := mul_le_mul_of_nonneg_left (add_le_add hmlR heb)
      (show (0 : ℝ) ≤ 3 / 2 ^ 53 by norm_num)
    linarith only [h1, h2, h3, h4, hmlR, heb]
  have hye : |val y - (val ml * val R + val e)| ≤ 1 / 2 ^ 100 := by
    have h4 := mul_le_mul_of_nonneg_left (add_le_add hmlR heb)
      (show (0 : ℝ) ≤ 3 / 2 ^ 53 by norm_num)
    have h3 : 3 / 2 ^ 53 * (1 / 2 ^ 49 * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 52) + 1 / 2 ^ 998 ≤
        (1 : ℝ) / 2 ^ 100 := by norm_num
    linarith only [hy, h4, h3]
  have hdb : |val d| ≤ 2 ^ 900 := by rw [vd]; exact big_ge _ (hp1.trans (by norm_num))
  obtain ⟨g1, g2, v1w, herr, -⟩ := f2s_err fd fy hdb (big_ge _ (hyb.trans (by norm_num)))
  change Fin64 wd.1 at g1
  change Fin64 wd.2 at g2
  change val wd.1 = Model.roundAt fmt (val d + val y) at v1w
  change |val wd.1 + val wd.2 - (val d + val y)| ≤ _ at herr
  rw [vd] at v1w herr
  -- `p - 1 + y` against `v`
  have hsum : |val p - 1 + val y - ((val m + a2) * val R - 1)| ≤ 1 / 2 ^ 100 * (8 / 5) := by
    have e1 : val p - 1 + val y - ((val m + a2) * val R - 1) =
        (val y - (val ml * val R + val e)) + (val e - (val m * val R - val p)) +
          (val ml - a2) * val R := by ring
    rw [e1]
    have h1 : |(val ml - a2) * val R| ≤ 11 / 10 / 2 ^ 101 * 1 := by
      rw [abs_mul]
      exact mul_le_mul hml (by rw [abs_of_nonneg (by linarith only [hR1])]; exact hR2)
        (abs_nonneg _) (by positivity)
    have h2 := abs_add_le ((val y - (val ml * val R + val e)) +
      (val e - (val m * val R - val p))) ((val ml - a2) * val R)
    have h3 := abs_add_le (val y - (val ml * val R + val e)) (val e - (val m * val R - val p))
    have h6 : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 290 + 11 / 10 / 2 ^ 101 * 1 ≤
        1 / 2 ^ 100 * (8 / 5) := by
      norm_num
    linarith only [h1, h2, h3, hye, he, h6]
  have hpy : |val p - 1 + val y| ≤ 1 / 512 + 1 / 2 ^ 48 := by
    have h1 := abs_le_of_sub hsum
    have h2 : (1 : ℝ) / 2 ^ 100 * (8 / 5) + (1 / 512 + 1 / 2 ^ 49) ≤ 1 / 512 + 1 / 2 ^ 48 := by
      norm_num
    linarith only [h1, h2, v0]
  have herr' : |val wd.1 + val wd.2 - (val p - 1 + val y)| ≤ 1 / 2 ^ 100 := by
    refine herr.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hyb (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hpy (show (0 : ℝ) ≤ 1 / 2 ^ 104 by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 48 * (3 / 4)) + 1 / 2 ^ 104 * (1 / 512 + 1 / 2 ^ 48) +
        1 / 2 ^ 990 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [h1, h2, h3]
  have htot : |val wd.1 + val wd.2 - ((val m + a2) * val R - 1)| ≤ 3 / 2 ^ 100 := by
    have h1 := abs_sub_le (val wd.1 + val wd.2) (val p - 1 + val y) ((val m + a2) * val R - 1)
    have h4 : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 100 * (8 / 5) ≤ 3 / 2 ^ 100 := by norm_num
    linarith only [h1, herr', hsum, h4]
  have h511 : |val wd.1 - (val p - 1 + val y)| ≤ 1 / 2 ^ 62 * (1 + 1 / 2 ^ 30) := by
    have h1 := rerr (val p - 1 + val y)
    rw [← v1w] at h1
    have h2 := mul_le_mul_of_nonneg_left hpy (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 53 * (1 / 512 + 1 / 2 ^ 48) + 1 / 2 ^ 1000 ≤
        1 / 2 ^ 62 * (1 + 1 / 2 ^ 30) := by norm_num
    linarith only [h1, h2, h3]
  refine ⟨g1, g2, v0, htot, ?_, ?_⟩
  · have h1 := abs_le_of_sub h511
    have h2 : (1 : ℝ) / 2 ^ 62 * (1 + 1 / 2 ^ 30) + (1 / 512 + 1 / 2 ^ 48) ≤
        1 / 512 + 1 / 2 ^ 46 := by norm_num
    linarith only [h1, h2, hpy]
  · have h1 := abs_sub_le (val wd.1 + val wd.2) (val p - 1 + val y) (val wd.1)
    rw [add_sub_cancel_left] at h1
    rw [abs_sub_comm (val p - 1 + val y)] at h1
    have h2 : |val wd.1 + val wd.2 - (val p - 1 + val y)| ≤ 1 / 2 ^ 100 := herr'
    have h3 : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 62 * (1 + 1 / 2 ^ 30) ≤
        1 / 2 ^ 62 * (1 + 1 / 2 ^ 20) := by norm_num
    linarith only [h1, h2, h3, h511]

/-! ## The logarithm -/

private theorem log_near {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  have key : ∀ x y : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ y → Real.log x - Real.log y ≤ 2 * |x - y| := by
    intro x y hx hy
    have x0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
    have y0 : 0 < y := lt_of_lt_of_le (by norm_num) hy
    rw [← Real.log_div x0.ne' y0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos x0 y0)).trans ?_
    rw [div_sub_one y0.ne', div_le_iff₀ y0]
    have h1 := le_abs_self (x - y)
    have h2 := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ 2 * |x - y| by positivity)
    linarith only [h1, h2]
  rw [abs_le]
  have h1 := key a b ha hb
  have h2 := key b a hb ha
  rw [abs_sub_comm] at h2
  exact ⟨by linarith only [h2], h1⟩

/-- The exponent `k` of a word, `(2^52 + e) - 2^52 - 1023`. -/
private theorem ln_exp {e : ℕ} (he : e ≤ 2046) :
    let ef : Binary64 := (fw (0x4330000000000000 + e) - fw 0x4330000000000000) -
      fw 0x408ff80000000000
    Fin64 ef ∧ val ef = (((e : ℤ) - 1023 : ℤ) : ℝ) := by
  intro ef
  have big : ∀ x : ℝ, x ≤ 2 ^ 60 → x ≤ 2 ^ 1000 :=
    fun x h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h1 := val_fw_norm (e := 1075) (f := e) (by norm_num) (by norm_num) (by omega)
  rw [show 1075 * 2 ^ 52 + e = 0x4330000000000000 + e by norm_num] at h1
  have h2 := val_fw_norm (e := 1075) (f := 0) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1075 * 2 ^ 52 + 0 = 0x4330000000000000 by norm_num] at h2
  have h3 := val_fw_norm (e := 1032) (f := 0xff80000000000) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show 1032 * 2 ^ 52 + 0xff80000000000 = 0x408ff80000000000 by norm_num] at h3
  obtain ⟨f1, v1⟩ := h1
  obtain ⟨f2, v2⟩ := h2
  obtain ⟨f3, v3⟩ := h3
  have e0 : ((1075 : ℕ) : ℤ) - 1075 = 0 := by norm_num
  rw [e0, zpow_zero, mul_one] at v1 v2
  have v3' : val (fw 0x408ff80000000000) = 1023 := by
    rw [v3, show ((1032 : ℕ) : ℤ) - 1075 = -(43 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    norm_num
  have d : val (fw (0x4330000000000000 + e)) - val (fw 0x4330000000000000) = (e : ℝ) := by
    rw [v1, v2]; push_cast; ring
  have eb : (e : ℝ) ≤ 2046 := by exact_mod_cast he
  have e0' : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  obtain ⟨g1, w1, -⟩ := op_sub f1 f2 (by
    rw [d, abs_of_nonneg e0']; exact big _ (eb.trans (by norm_num)))
  have ge : OnGrid (e : ℝ) := by
    have := onGrid_int (e : ℤ) (by rw [Nat.abs_cast]; omega)
    exact_mod_cast this
  rw [d, roundAt_of_onGrid ge] at w1
  have d2 : (e : ℝ) - 1023 = (((e : ℤ) - 1023 : ℤ) : ℝ) := by push_cast; ring
  have gk : OnGrid (((e : ℤ) - 1023 : ℤ) : ℝ) := by
    refine onGrid_int _ (lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) (show (2000 : ℤ) < 2 ^ 53 by norm_num))
      <;> omega
  obtain ⟨g2, w2, -⟩ := op_sub g1 f3 (by
    rw [w1, v3']
    refine big _ (le_trans (abs_le.2 ⟨?_, ?_⟩) (show (2000 : ℝ) ≤ 2 ^ 60 by norm_num))
    · linarith only [e0']
    · linarith only [eb])
  rw [w1, v3', d2, roundAt_of_onGrid gk] at w2
  exact ⟨g2, w2⟩

/-- `k·log 2` as `ef·ln2h` (exact) and `ef·ln2l`. -/
private theorem ln_k {ef : Binary64} {k : ℤ} (fe : Fin64 ef) (ve : val ef = k)
    (hk : |k| ≤ 1023) :
    Fin64 (ef * fcw 0) ∧ Fin64 (ef * fcw 1) ∧
      |val (ef * fcw 0) + val (ef * fcw 1) - k * Real.log 2| ≤ 1 / 2 ^ 84 ∧
      |val (ef * fcw 0)| ≤ 717 ∧ |val (ef * fcw 1)| ≤ 1 / 2 ^ 33 := by
  obtain ⟨fh, fl, ⟨n, hn⟩, h0, h7, hl, herr, -⟩ := lnConsts_spec
  change Fin64 (fcw 0) at fh
  change Fin64 (fcw 1) at fl
  change val (fcw 0) = _ at hn
  change 0 ≤ val (fcw 0) at h0
  change val (fcw 0) ≤ _ at h7
  change |val (fcw 1)| ≤ _ at hl
  change |val (fcw 0) + val (fcw 1) - _| ≤ _ at herr
  have big : ∀ x : ℝ, x ≤ 2 ^ 60 → x ≤ 2 ^ 900 :=
    fun x h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big1 : ∀ x : ℝ, x ≤ 2 ^ 60 → x ≤ 2 ^ 1000 :=
    fun x h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have kR : |(k : ℝ)| ≤ 1023 := by exact_mod_cast hk
  have k0 := abs_nonneg (k : ℝ)
  have hx : |(k : ℝ) * val (fcw 0)| ≤ |(k : ℝ)| * (7 / 10) := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left h7 k0
  have hy : |(k : ℝ) * val (fcw 1)| ≤ |(k : ℝ)| * (1 / 2 ^ 43) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hl k0
  have hx' : |(k : ℝ) * val (fcw 0)| ≤ 1023 := by
    have := hx.trans (mul_le_mul_of_nonneg_right kR (show (0 : ℝ) ≤ 7 / 10 by norm_num))
    exact this.trans (by norm_num)
  have hy' : |(k : ℝ) * val (fcw 1)| ≤ 1 / 2 ^ 33 :=
    hy.trans ((mul_le_mul_of_nonneg_right kR (by norm_num)).trans (by norm_num))
  have gx : OnGrid ((k : ℝ) * val (fcw 0)) := by
    refine ⟨k * n, -42, by rw [hn]; push_cast; ring, ?_, by norm_num⟩
    have h1 : |((k * n : ℤ) : ℝ)| ≤ 1023 * 2 ^ 42 := by
      have e : ((k * n : ℤ) : ℝ) = (k : ℝ) * val (fcw 0) * 2 ^ 42 := by
        rw [hn, zpow_neg, show (2 : ℝ) ^ (42 : ℤ) = 2 ^ (42 : ℕ) from zpow_natCast _ _]
        push_cast; field_simp
      rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 42 by positivity)]
      exact mul_le_mul_of_nonneg_right hx' (by positivity)
    have h2 : (1023 : ℝ) * 2 ^ 42 < 2 ^ 53 := by norm_num
    exact_mod_cast h1.trans_lt h2
  obtain ⟨f1, w1, -⟩ := op_mul fe fh (by rw [ve]; exact big1 _ (hx'.trans (by norm_num)))
  rw [ve, roundAt_of_onGrid gx] at w1
  obtain ⟨f2, -, e2⟩ := op_mul fe fl (by rw [ve]; exact big1 _ (hy'.trans (by norm_num)))
  rw [ve] at e2
  set x := val (ef * fcw 0)
  set y := val (ef * fcw 1) with hyd
  have e2' : |y - k * val (fcw 1)| ≤ 1 / 2 ^ 85 := by
    refine e2.trans ((add_le_add (mul_le_mul_of_nonneg_left hy' (by norm_num)) le_rfl).trans ?_)
    norm_num
  have yb : |y| ≤ 1 / 2 ^ 33 := by
    have h1 := abs_le_of_sub e2'
    have h2 : |(k : ℝ) * val (fcw 1)| ≤ 1023 * (1 / 2 ^ 43) :=
      hy.trans (mul_le_mul_of_nonneg_right kR (by norm_num))
    have h3 : (1 : ℝ) / 2 ^ 85 + 1023 * (1 / 2 ^ 43) ≤ 1 / 2 ^ 33 := by norm_num
    linarith only [h1, h2, h3]
  have xb : |x| ≤ 717 := by
    rw [w1]; exact hx.trans ((mul_le_mul_of_nonneg_right kR (by norm_num)).trans (by norm_num))
  refine ⟨f1, f2, ?_, xb, yb⟩
  have e : x + y - k * Real.log 2 =
      (y - k * val (fcw 1)) + k * (val (fcw 0) + val (fcw 1) - Real.log 2) := by
    rw [w1]; ring
  have h3 : |(k : ℝ) * (val (fcw 0) + val (fcw 1) - Real.log 2)| ≤ 1023 * (1 / 2 ^ 96) := by
    rw [abs_mul]; exact mul_le_mul kR herr (abs_nonneg _) (by norm_num)
  have n : (1 : ℝ) / 2 ^ 85 + 1023 * (1 / 2 ^ 96) ≤ 1 / 2 ^ 84 := by norm_num
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add e2' h3).trans n)

/-- **The logarithm of a double-double.** -/
theorem lnDD_spec (nf : Bool) {a : Binary64 × Binary64} (fa : Fin64 a.1) (fl : Fin64 a.2)
    (hpos : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a.1) (hl : |val a.2| ≤ val a.1 / 2 ^ 50) :
    Fin64 (lnDD nf a).1 ∧ Fin64 (lnDD nf a).2 ∧
      |val (lnDD nf a).1 + val (lnDD nf a).2 - Real.log (val a.1 + val a.2)| ≤
        1 / 2 ^ 78 ∧
      |val (lnDD nf a).2| ≤ (1 + |Real.log (val a.1 + val a.2)|) / 2 ^ 50 := by
  obtain ⟨e, f, e1, e2, hf, hw, va⟩ := pos_word fa hpos
  have a0 : 0 < val a.1 := lt_of_lt_of_le (two_zpow_pos _) hpos
  set i := f / 2 ^ 44 with hi_def
  have hi : i < 256 := by omega
  have q1 : (e * 2 ^ 52 + f) / 2 ^ 44 % 256 = i := by omega
  have q2 : (e * 2 ^ 52 + f) % 2 ^ 52 = f := by omega
  have q3 : (e * 2 ^ 52 + f) / 2 ^ 52 % 2048 = e := by omega
  -- the mantissa
  have hm := val_fw_norm (e := 1023) (f := f) (by norm_num) (by norm_num) hf
  rw [show 1023 * 2 ^ 52 + f = f + 0x3ff0000000000000 by omega] at hm
  obtain ⟨fm, vm⟩ := hm
  set m := fw (f + 0x3ff0000000000000) with hmd
  have vm' : val m = 1 + f / 2 ^ 52 := by
    rw [vm, show ((1023 : ℕ) : ℤ) - 1075 = -(52 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    push_cast; field_simp; norm_num
  have f0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  have fR52 : (f : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hf.le
  have hm1 : 1 + (i : ℝ) / 256 ≤ val m := by
    have h : (i : ℝ) * 2 ^ 44 ≤ f := by
      exact_mod_cast (show i * 2 ^ 44 ≤ f by omega)
    have e : (i : ℝ) / 256 = i * 2 ^ 44 / 2 ^ 52 := by ring
    rw [vm', e]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity))
  have hm2 : val m ≤ 1 + ((i : ℝ) + 1) / 256 := by
    have h : (f : ℝ) ≤ (i + 1) * 2 ^ 44 := by
      exact_mod_cast (show f ≤ (i + 1) * 2 ^ 44 by omega)
    have e : ((i : ℝ) + 1) / 256 = (i + 1) * 2 ^ 44 / 2 ^ 52 := by ring
    rw [vm', e]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity))
  -- the scale
  set k : ℤ := (e : ℤ) - 1023 with hkd
  have hk : |k| ≤ 1023 := by rw [abs_le]; omega
  have ak : val a.1 = val m * 2 ^ k := by
    rw [va, vm, mul_assoc, ← zpow_add₀ (two_ne_zero' ℝ)]
    congr 2
    push_cast; omega
  have m1 : 1 ≤ val m := by
    have : (0 : ℝ) ≤ (f : ℝ) / 2 ^ 52 := by positivity
    linarith only [vm', this]
  have m2 : val m ≤ 2 := by
    have : (f : ℝ) / 2 ^ 52 ≤ 1 := (div_le_one (by positivity)).2 fR52
    linarith only [vm', this]
  have m0 : 0 < val m := lt_of_lt_of_le one_pos m1
  have P0 := two_zpow_pos k
  have P1 := two_zpow_pos (-k)
  have PP : (2 : ℝ) ^ k * 2 ^ (-k) = 1 := by
    rw [← zpow_add₀ (two_ne_zero' ℝ), add_neg_cancel, zpow_zero]
  have quo : val m / val a.1 = 2 ^ (-k) := by
    rw [ak, div_mul_cancel_left₀ m0.ne', zpow_neg]
  -- `2^(1-k)` from the exponent bits
  have hsc := val_fw_norm (e := 2047 - e) (f := 0) (by omega) (by omega) (by norm_num)
  rw [show (2047 - e) * 2 ^ 52 + 0 = 0x7ff0000000000000 - e * 2 ^ 52 by omega] at hsc
  obtain ⟨fsc, vsc⟩ := hsc
  set sc := fw (0x7ff0000000000000 - e * 2 ^ 52) with hscd
  have vsc' : val sc = 2 * 2 ^ (-k) := by
    rw [vsc, show ((2047 - e : ℕ) : ℤ) - 1075 = 1 + -k - (52 : ℕ) by omega, zpow_sub₀
      (two_ne_zero' ℝ), zpow_add₀ (two_ne_zero' ℝ), zpow_natCast, zpow_one]
    push_cast; ring
  set a2 := val a.2 * 2 ^ (-k) with ha2d
  have ha2 : |a2| ≤ 1 / 2 ^ 49 := by
    rw [ha2d, abs_mul, abs_of_pos P1]
    have h1 := mul_le_mul_of_nonneg_right hl P1.le
    have h2 : val a.1 / 2 ^ 50 * 2 ^ (-k) = val m / 2 ^ 50 := by
      rw [ak]; linear_combination val m / 2 ^ 50 * PP
    rw [h2] at h1
    refine h1.trans ?_
    rw [show (1 : ℝ) / 2 ^ 49 = 2 / 2 ^ 50 by norm_num]
    exact div_le_div_of_nonneg_right m2 (by positivity)
  have big1 : ∀ x : ℝ, x ≤ 1 → x ≤ 2 ^ 1000 := fun x h => h.trans (one_le_pow₀ (by norm_num))
  have esc : val a.2 * val sc = 2 * a2 := by rw [vsc', ha2d]; ring
  have asc : |val a.2 * val sc| ≤ 1 / 2 ^ 48 := by
    rw [esc, abs_mul, abs_two]
    exact (mul_le_mul_of_nonneg_left ha2 (by norm_num)).trans (by norm_num)
  obtain ⟨fp1, -, ep1⟩ := op_mul fl fsc (big1 _ (asc.trans (by norm_num)))
  rw [esc] at ep1
  have ep1' : |val (a.2 * sc) - 2 * a2| ≤ 1 / 2 ^ 101 + 1 / 2 ^ 1000 := by
    rw [esc] at asc
    exact ep1.trans ((add_le_add (mul_le_mul_of_nonneg_left asc (by norm_num)) le_rfl).trans
      (by norm_num))
  have p1b : |val (a.2 * sc)| ≤ 1 / 2 ^ 48 * (1 + 1 / 2 ^ 20) := by
    have h1 := abs_le_of_sub ep1'
    have asc' : |2 * a2| ≤ 1 / 2 ^ 48 := by
      rw [abs_mul, abs_two]
      exact (mul_le_mul_of_nonneg_left ha2 (by norm_num)).trans (by norm_num)
    have n : (1 : ℝ) / 2 ^ 101 + 1 / 2 ^ 1000 + 1 / 2 ^ 48 ≤
        1 / 2 ^ 48 * (1 + 1 / 2 ^ 20) := by norm_num
    linarith only [h1, asc', n]
  obtain ⟨fha, vha⟩ := val_half
  have hp : |val (a.2 * sc) * val (fw 0x3fe0000000000000)| ≤
      1 / 2 ^ 49 * (1 + 1 / 2 ^ 20) := by
    rw [vha, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_right p1b (by norm_num)).trans (by norm_num)
  obtain ⟨fml, -, eml⟩ := op_mul fp1 fha (big1 _ (hp.trans (by norm_num)))
  have eml' : |val (a.2 * sc * fw 0x3fe0000000000000) - a2| ≤ 11 / 10 / 2 ^ 101 := by
    have h1 := abs_sub_le (val (a.2 * sc * fw 0x3fe0000000000000))
      (val (a.2 * sc) * val (fw 0x3fe0000000000000)) a2
    have h2 := eml.trans ((add_le_add (mul_le_mul_of_nonneg_left hp
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)) le_rfl))
    have h3 : |val (a.2 * sc) * val (fw 0x3fe0000000000000) - a2| ≤
        1 / 2 ^ 102 + 1 / 2 ^ 1000 := by
      rw [vha, show val (a.2 * sc) * (1 / 2) - a2 = (val (a.2 * sc) - 2 * a2) / 2 by ring,
        abs_div, abs_two]
      exact (div_le_div_of_nonneg_right ep1' (by norm_num)).trans (by norm_num)
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 49 * (1 + 1 / 2 ^ 20)) + 1 / 2 ^ 1000 +
        (1 / 2 ^ 102 + 1 / 2 ^ 1000) ≤
        11 / 10 / 2 ^ 101 := by norm_num
    linarith only [h1, h2, h3, n]
  obtain ⟨fR, fh, flo, hR1, hR2, hR3, hR4, hhb, hlb, htab⟩ := lnTab_spec hi
  set R := fw (lnR.getD i 0) with hRd
  obtain ⟨g1, g2, v0, htot, hW, hWl⟩ :=
    ln_red nf fm fR fml hm1 hm2 hi hR1 hR2 hR3 hR4 ha2 eml'
  set wd := f2s (m * R - fw 0x3ff0000000000000)
    (pdMA nf (a.2 * sc * fw 0x3fe0000000000000) R (pdTP nf m R (m * R))) with hwd
  obtain ⟨fe, ve⟩ := ln_exp (e := e) e2
  rw [← hkd] at ve
  set ef : Binary64 := (fw (0x4330000000000000 + e) - fw 0x4330000000000000) -
    fw 0x408ff80000000000 with hefd
  obtain ⟨v1, v2, verr, v1b, v2b⟩ := ln_k fe ve hk
  set h := fw (lnTh.getD i 0) with hhd
  set l := fw (lnTl.getD i 0) with hld
  obtain ⟨o1, o2, oerr, olo⟩ := ln_sum nf g1 g2 v1 v2 fh flo hW hWl v1b v2b hhb hlb
  set W := wd.1 with hWd
  generalize hr : f2s _ _ = r at o1 o2 oerr olo
  have eq : lnDD nf a = r := by
    rw [← hr]
    unfold lnDD
    simp only [hw, q1, q2, q3, ← hmd, ← hscd, ← hRd, ← hwd, ← hWd, ← hhd, ← hld, ← hefd]
  rw [eq]
  -- the logarithm
  have hsum : val a.1 + val a.2 = 2 ^ k * (val m + a2) := by
    rw [ak, ha2d]; linear_combination -(val a.2) * PP
  have c40 : (1 : ℝ) / 2 ^ 49 ≤ 1 / 2 ^ 40 := by norm_num
  have c41 : (1 : ℝ) / 2 ^ 40 ≤ 1 / 1000 := by norm_num
  have ma := abs_le.1 (ha2.trans c40)
  have ma0 : 0 < val m + a2 := by linarith only [ma.1, m1, c41]
  have hlog : Real.log (val a.1 + val a.2) = k * Real.log 2 + Real.log (val m + a2) := by
    rw [hsum, Real.log_mul P0.ne' ma0.ne', Real.log_zpow]
  have R0 : 0 < val R := lt_of_lt_of_le (by norm_num) hR1
  have hlm : Real.log (val m + a2) =
      -Real.log (val R) + Real.log (1 + ((val m + a2) * val R - 1)) := by
    rw [add_sub_cancel, Real.log_mul ma0.ne' R0.ne']; ring
  set v' := (val m + a2) * val R - 1 with hv'
  have vb := abs_le.1 v0
  have c49 : (1 : ℝ) / 2 ^ 49 ≤ 1 / 1024 := by norm_num
  have wb : |val W + val wd.2 - v'| ≤ 1 / 2 ^ 98 := htot.trans (by norm_num)
  have wc := abs_le.1 (wb.trans (show (1 : ℝ) / 2 ^ 98 ≤ 1 / 1024 by norm_num))
  have hln : |Real.log (1 + (val W + val wd.2)) - Real.log (1 + v')| ≤ 1 / 2 ^ 97 := by
    refine (log_near (by linarith only [wc.1, vb.1, c49]) (by linarith only [vb.1, c49])).trans ?_
    rw [show 1 + (val W + val wd.2) - (1 + v') = val W + val wd.2 - v' by ring]
    exact (mul_le_mul_of_nonneg_left wb (by norm_num)).trans (by norm_num)
  set T := val (ef * fcw 0) + val h + val (ef * fcw 1) + val l +
    Real.log (1 + (val W + val wd.2)) with hT
  have te : |T - Real.log (val a.1 + val a.2)| ≤ 1 / 2 ^ 84 + 1 / 2 ^ 100 + 1 / 2 ^ 97 := by
    rw [hlog, hlm]
    have e : T - (k * Real.log 2 + (-Real.log (val R) + Real.log (1 + v'))) =
        (val (ef * fcw 0) + val (ef * fcw 1) - k * Real.log 2) +
          (val h + val l - -Real.log (val R)) +
          (Real.log (1 + (val W + val wd.2)) - Real.log (1 + v')) := by rw [hT]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add verr htab)) hln)
  refine ⟨o1, o2, ?_, ?_⟩
  · have h1 := abs_sub_le (val r.1 + val r.2) T (Real.log (val a.1 + val a.2))
    have n : (385 : ℝ) / 100 / 2 ^ 80 + (1 / 2 ^ 84 + 1 / 2 ^ 100 + 1 / 2 ^ 97) ≤
        1 / 2 ^ 78 := by norm_num
    exact h1.trans ((add_le_add oerr te).trans n)
  · have h1 := abs_le_of_sub te
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have L0 := abs_nonneg (Real.log (val a.1 + val a.2))
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 84 + 1 / 2 ^ 100 + 1 / 2 ^ 97) + 1 / 2 ^ 77 ≤
        1 / 2 ^ 50 := by norm_num
    refine olo.trans ?_
    linarith only [h2, L0, n]

end Mathri.Lgamma
