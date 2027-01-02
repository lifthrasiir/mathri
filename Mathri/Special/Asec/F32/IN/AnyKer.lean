/-
The kernel of `mathri_asecf_in` of the caller's rounding mode (`Mathri.Special.Asec.F32.IN.AnyMode`): for a
finite `|x| > 1`, `arctan s` or `π - arctan s` with `s = √((x - 1)(x + 1))`, within `2^-42` in every mode for
either of the any-mode arctangents (`Mathri.Atan.amHL`, and without FMA `Mathri.Atan.anfHL`).
-/
module

public import Mathri.Special.Asec.F32.IN.AnySqrt
import Mathri.Real.Atan
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Decode
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Special.Asec.F32.IN.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Asec FloatLib.Floats
open _root_.Real
open Mathri.Atan (amHL anfHL amHLCall anfHLCall amHLCall_evalM anfHLCall_evalM)

set_option exponentiation.threshold 2000

/-- How far `arctan` moves when a positive argument moves by a relative `r`. -/
private theorem atan_rel {s S r : ℝ} (S0 : 0 < S) (r0 : 0 ≤ r) (r1 : r ≤ 1 / 2 ^ 10)
    (h : |s - S| ≤ r * S) : |arctan s - arctan S| ≤ 2 * r * arctan S := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have rS := mul_le_mul_of_nonneg_right r1 S0.le
  have s0 : 0 ≤ s := by linarith only [h1, rS, S0]
  have sS := mul_le_mul_of_nonneg_right (show (1 - r) * S ≤ s by linarith only [h1]) S0.le
  have p := mul_nonneg s0 S0.le
  refine (Mathri.Real.abs_arctan_sub_le (by linarith only [p])).trans ?_
  have hd : (1 - r) * (1 + S ^ 2) ≤ 1 + s * S := by
    linarith only [sS, r0]
  have D0 : 0 < 1 + s * S := by linarith only [p]
  have key := Mathri.Real.div_one_add_sq_le_arctan S0.le
  have A0 : 0 < 1 + S ^ 2 := by positivity
  rw [div_le_iff₀ D0]
  rw [div_le_iff₀ A0] at key
  have a0 : 0 ≤ arctan S := arctan_nonneg.2 S0.le
  have m1 := mul_le_mul_of_nonneg_left key r0
  have m2 := mul_le_mul_of_nonneg_left hd (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) r0) a0)
  have m3 := mul_nonneg (mul_nonneg r0 a0) (mul_nonneg (show (0 : ℝ) ≤ 1 - 2 * r by
    linarith only [r1]) A0.le)
  linarith only [h, m1, m2, m3]

private theorem asec_atan {v : ℝ} (h : 1 < |v|) :
    (0 < v → asecR v = arctan (√(v ^ 2 - 1))) ∧ (v < 0 → asecR v = π - arctan (√(v ^ 2 - 1))) := by
  have key : ∀ a : ℝ, 1 < a → arccos a⁻¹ = arctan (√(a ^ 2 - 1)) := fun a ha => by
    have a0 : 0 < a := lt_trans one_pos ha
    rw [arccos_eq_arctan (inv_pos.2 a0)]
    congr 1
    have e : 1 - a⁻¹ ^ 2 = (a ^ 2 - 1) / a ^ 2 := by field_simp
    rw [e, Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq a0.le]
    field_simp
  refine ⟨fun p => ?_, fun n => ?_⟩
  · rw [abs_of_pos p] at h; exact key v h
  · rw [abs_of_neg n] at h
    have := key (-v) h
    rw [neg_sq, inv_neg, arccos_neg] at this
    unfold asecR
    linarith only [this]

private theorem pi_word : Fin64 (f64w Mathri.Atan.wPIh) ∧ |val (f64w Mathri.Atan.wPIh) - π| ≤ 1 / 2 ^ 51 := by
  obtain ⟨o1, o2⟩ := of_decodes (w := Mathri.Atan.wPIh) (q := 884279719003555 / 281474976710656)
    (by decide +kernel)
  change val (f64w Mathri.Atan.wPIh) = _ at o2
  push_cast at o2
  refine ⟨o1, ?_⟩
  rw [o2, abs_le]
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  constructor
  · have : (3.14159265358979323847 : ℝ) - 884279719003555 / 281474976710656 ≤ 1 / 2 ^ 51 := by norm_num
    linarith only [h2, this]
  · have : (884279719003555 / 281474976710656 : ℝ) - 3.14159265358979323846 ≤ 1 / 2 ^ 51 := by norm_num
    linarith only [h1, this]

/-- **The kernel's error**, for an arctangent `hl` within `2^-62`. -/
theorem ker_near {hl : IR.Mode → Binary64 → Binary64 × Binary64} (m : IR.Mode)
    (hhl : ∀ s : Binary64, Fin64 s → 1 / 2 ^ 27 ≤ |val s| → |val s| < 2 ^ 400 →
      Fin64 (hl m s).1 ∧ Fin64 (hl m s).2 ∧
        |val (hl m s).1 + val (hl m s).2 - arctan (val s)| ≤ 1 / 2 ^ 62 * |arctan (val s)| ∧
        |val (hl m s).2| ≤ |arctan (val s)| / 2 ^ 15)
    {x : Binary32} (hx : F32.Fin32 x) (h1 : 1 + 1 / 2 ^ 23 ≤ |F32.val x|) :
    (2 : ℝ) ^ (-120 : ℤ) ≤ |asecR (F32.val x)| ∧ |asecR (F32.val x)| ≤ 2 ^ (127 : ℤ) ∧
      Fin64 (kerF hl m x) ∧ |val (kerF hl m x) - asecR (F32.val x)| ≤ 1 / 2 ^ 42 * |asecR (F32.val x)| := by
  obtain ⟨S, hS, SL, SU, sf, se⟩ := s_spec m hx h1
  have S0 : 0 < S := lt_of_lt_of_le (by positivity) SL
  set s := sF m x with hs
  have rS := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 49 ≤ 1 / 2) S0.le
  obtain ⟨e1, e2⟩ := abs_le.1 se
  have sv : 0 < val s := by linarith only [e1, rS, S0]
  obtain ⟨hf, lf, he, le⟩ := hhl s sf
    (by
      rw [abs_of_pos sv]
      have : (1 : ℝ) / 2 ^ 27 ≤ 1 / 2 ^ 12 / 2 := by norm_num
      linarith only [this, SL, e1, rS])
    (by
      rw [abs_of_pos sv]
      have : (2 : ℝ) ^ 128 * 2 < 2 ^ 400 := by norm_num
      linarith only [this, SU, e2, rS, S0])
  set A := arctan S with hA
  have A0 : 1 / 2 ^ 13 ≤ A := by
    have key := Mathri.Real.div_one_add_sq_le_arctan (x := 1 / 2 ^ 12) (by positivity)
    refine le_trans (le_trans (by norm_num) key) (arctan_strictMono.monotone SL)
  have Ap : 0 < A := lt_of_lt_of_le (by positivity) A0
  have A2 : A ≤ 2 := by
    have := arctan_lt_pi_div_two S
    have := pi_lt_d2
    linarith only [‹arctan S < π / 2›, this]
  have ar := atan_rel S0 (by positivity) (by norm_num) se
  rw [← hA] at ar
  set B := arctan (val s) with hB
  obtain ⟨b1, b2⟩ := abs_le.1 ar
  have rA := mul_le_mul_of_nonneg_right (by norm_num : 2 * (1 / 2 ^ 49) ≤ (1 : ℝ) / 2 ^ 47) Ap.le
  have rA' := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 47 ≤ 1 / 2) Ap.le
  have B0 : 0 < B := by linarith only [b1, rA, rA', Ap]
  rw [abs_of_pos B0] at he le
  set h := (hl m s).1
  set l := (hl m s).2
  have he' : |val h + val l - A| ≤ 1 / 2 ^ 46 * A := by
    have t := abs_sub_le (val h + val l) B A
    have m1 : 1 / 2 ^ 62 * B ≤ 1 / 2 ^ 62 * (2 * A) :=
      mul_le_mul_of_nonneg_left (by linarith only [b2, rA, rA', Ap]) (by norm_num)
    have m2 := mul_le_mul_of_nonneg_right
      (by norm_num : (2 : ℝ) / 2 ^ 62 + 2 * (1 / 2 ^ 49) ≤ 1 / 2 ^ 46) Ap.le
    linarith only [t, he, ar, m1, m2]
  obtain ⟨c1, c2⟩ := abs_le.1 he'
  have qA := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 46 ≤ 1 / 2) Ap.le
  have C0 : 0 < val h + val l := by linarith only [c1, qA, Ap]
  obtain ⟨vf, ve⟩ := addM_err (m := m) hf lf (big (by
    rw [abs_of_pos C0]
    have : (2 : ℝ) * 2 ≤ 2 ^ 300 := by norm_num
    linarith only [c2, qA, A2, this]))
  set v := ExecFloat.Binary.add h l m with hv
  have vr := rnd ve (by
    rw [abs_of_pos C0]
    have : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 14 := by norm_num
    have e : (1 : ℝ) / 2 ^ 14 = 1 / 2 ^ 13 / 2 := by norm_num
    linarith only [this, e, A0, c1, qA])
  rw [abs_of_pos C0] at vr
  have ve' : |val v - A| ≤ 1 / 2 ^ 45 * A := by
    have t := abs_sub_le (val v) (val h + val l) A
    have m1 : 1 / 2 ^ 51 * (val h + val l) ≤ 1 / 2 ^ 51 * (2 * A) :=
      mul_le_mul_of_nonneg_left (by linarith only [c2, qA, Ap]) (by norm_num)
    have m2 := mul_le_mul_of_nonneg_right
      (by norm_num : (2 : ℝ) / 2 ^ 51 + 1 / 2 ^ 46 ≤ 1 / 2 ^ 45) Ap.le
    linarith only [t, vr, he', m1, m2]
  have hX1 : 1 < |F32.val x| := lt_of_lt_of_le (by norm_num) h1
  have X0 : F32.val x ≠ 0 := abs_pos.1 (lt_trans one_pos hX1)
  obtain ⟨apos, aneg⟩ := asec_atan hX1
  rw [← hS, ← hA] at apos aneg
  have hsign := F32.val_word_sign x hx
  have hw := F32.bits32_lt x
  have eu : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have ec : (0x80000000#32).toNat = 2 ^ 31 := rfl
  have lo : (2 : ℝ) ^ (-120 : ℤ) ≤ A :=
    le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-120 : ℤ) ≤ -13))
      (by norm_num)) A0
  have h127 : (4 : ℝ) ≤ 2 ^ (127 : ℤ) :=
    le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (2 : ℤ) ≤ 127))
  unfold kerF
  dsimp only
  rw [← hs, ← hv, eu, ec]
  split_ifs with c
  · have p : 0 < F32.val x := lt_of_le_of_ne (hsign.1 c) (Ne.symm X0)
    rw [apos p, abs_of_pos Ap]
    refine ⟨lo, by linarith only [A2, h127], vf, ve'.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by norm_num) Ap.le
  · have n : F32.val x < 0 := lt_of_le_of_ne (hsign.2.1 (not_lt.1 c)) X0
    rw [aneg n]
    have p3 := pi_gt_three
    have p4 := pi_lt_four
    have Aπ : A ≤ π / 2 := (arctan_lt_pi_div_two S).le
    have R0 : 0 < π - A := by linarith only [Aπ, p3]
    obtain ⟨pf, pe⟩ := pi_word
    obtain ⟨d1, d2⟩ := abs_le.1 ve'
    obtain ⟨g1, g2⟩ := abs_le.1 pe
    have sA : 1 / 2 ^ 45 * A ≤ 1 / 2 ^ 44 := by
      have := mul_le_mul_of_nonneg_left A2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 45)
      exact this.trans_eq (by norm_num)
    have dd : |val (f64w Mathri.Atan.wPIh) - val v - (π - A)| ≤ 1 / 2 ^ 43 := by
      have : (1 : ℝ) / 2 ^ 44 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 43 := by norm_num
      rw [abs_le]; constructor <;> linarith only [d1, d2, g1, g2, sA, this]
    obtain ⟨k1, k2⟩ := abs_le.1 dd
    have small : (1 : ℝ) / 2 ^ 43 ≤ 1 / 2 := by norm_num
    have D0 : 1 / 2 ≤ val (f64w Mathri.Atan.wPIh) - val v := by linarith only [k1, small, Aπ, p3]
    obtain ⟨yf, ye⟩ := subM_err (m := m) pf vf (big (by
      rw [abs_of_pos (lt_of_lt_of_le one_half_pos D0)]
      have : (5 : ℝ) ≤ 2 ^ 300 := by norm_num
      linarith only [k2, small, p4, Ap, this]))
    have yr := rnd ye (by
      rw [abs_of_pos (lt_of_lt_of_le one_half_pos D0)]
      exact le_trans (by norm_num) D0)
    rw [abs_of_pos (lt_of_lt_of_le one_half_pos D0)] at yr
    rw [abs_of_pos R0]
    refine ⟨le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-120 : ℤ) ≤ 0))
      (by norm_num)) (show (1 : ℝ) ≤ π - A by linarith only [Aπ, p3]),
      by linarith only [p4, Ap, h127], yf, ?_⟩
    have t := abs_sub_le (val (ExecFloat.Binary.sub (f64w Mathri.Atan.wPIh) v m))
      (val (f64w Mathri.Atan.wPIh) - val v) (π - A)
    have D5 : val (f64w Mathri.Atan.wPIh) - val v ≤ 4 := by linarith only [k2, small, p4, Ap, A0, Aπ]
    have m1 := mul_le_mul_of_nonneg_left D5 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 51)
    have m2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ π - A by linarith only [Aπ, p3])
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 42)
    have n' : (1 : ℝ) / 2 ^ 51 * 4 + 1 / 2 ^ 43 ≤ 1 / 2 ^ 42 * 1 := by norm_num
    linarith only [t, yr, dd, m1, m2, n']

end Mathri.Special.Asec.F32.IN.AnyMode
