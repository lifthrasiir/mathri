/-
`mathri_csc_p0` outside round-to-nearest (`Mathri.AltMode64`): `Mathri.Special.Csc.F64.AnyMode.ccFn`,
in the caller's mode on every input, within one ulp, without FMA and without an axiom.
-/
module

public import Mathri.Special.Csc.F64.AnyMode.NoFmaFn
public import Mathri.Special.Csc.F64.P0.Gen
public import Mathri.Special.Cot.Promise
public import Mathri.Special.Csc.Promise
public import Mathri.Sin.F64.TableData
import Mathri.Special.F64.QuotMaskM.Spec
public import Mathri.Promise.Alt64
import Mathri.Sin.F64.CR.FastTable
import Mathri.Special.F64.UlpRel
import Mathri.Sin.F64.AnyMode.NoFma.Spec
import Mathri.Sin.F64.Core
import Mathri.Real.SinTaylor
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Csc.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Sin Mathri.Sin.F64.TableData FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

private theorem sin_near {y : ℝ} (hy : |y| < 1 / 2 ^ 27) :
    |Real.sin y - y| ≤ |y| / 2 ^ 56 := by
  have h := Mathri.Real.abs_sin_sub_self_le y
  have h2 : |y| ^ 2 ≤ 1 / 2 ^ 54 := by
    rw [sq]
    exact (mul_le_mul hy.le hy.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h3 : |y| ^ 3 = |y| ^ 2 * |y| := by ring
  have h4 := mul_le_mul_of_nonneg_right h2 (abs_nonneg y)
  have h5 : (1 : ℝ) / 2 ^ 54 * |y| / 6 ≤ |y| / 2 ^ 56 := by
    have : (1 : ℝ) / 2 ^ 54 / 6 ≤ 1 / 2 ^ 56 := by norm_num
    have := mul_le_mul_of_nonneg_right this (abs_nonneg y)
    linarith only [this]
  linarith only [h, h3, h4, h5]

/-- `1/sin y` against `1/y` for a tiny `y`: `|1/y - 1/sin y| ≤ |1/sin y| / 2^56`. -/
private theorem inv_near {y : ℝ} (h0 : y ≠ 0) (hy : |y| < 1 / 2 ^ 27) :
    Real.sin y ≠ 0 ∧ |1 / y - 1 / Real.sin y| ≤ |1 / Real.sin y| / 2 ^ 56 ∧ (0 < 1 / Real.sin y ↔ 0 < y) := by
  have ay : 0 < |y| := abs_pos.2 h0
  have h := sin_near hy
  have hs : Real.sin y ≠ 0 := by
    intro e
    rw [e, zero_sub, abs_neg] at h
    have : |y| / 2 ^ 56 < |y| := div_lt_self ay (by norm_num)
    linarith only [h, this]
  refine ⟨hs, ?_, ?_⟩
  · have e : 1 / y - 1 / Real.sin y = 1 / Real.sin y * ((Real.sin y - y) / y) := by
      field_simp
    rw [e, abs_mul, div_eq_mul_one_div |1 / Real.sin y|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_div, div_le_iff₀ ay, div_mul_eq_mul_div, one_mul]
    exact h
  · have h2 := abs_le.1 h
    have h3 : |y| / 2 ^ 56 ≤ |y| / 2 := div_le_div_of_nonneg_left ay.le (by norm_num) (by norm_num)
    rw [one_div, inv_pos]
    rcases lt_or_gt_of_ne h0 with n | p
    · rw [abs_of_neg n] at h2 h3
      exact ⟨fun c => by linarith only [c, h2.2, h3, n], fun c => absurd c (not_lt.2 n.le)⟩
    · rw [abs_of_pos p] at h2 h3
      exact ⟨fun _ => p, fun _ => by linarith only [h2.1, h3, p]⟩

/-- The magnitude of a subnormal from its word. -/
private theorem abs_sub64 {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52) :
    |val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := by
  have he : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 0 := by omega
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 52 = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  rw [val_of_word_sub x he, abs_mul, abs_mul, hs, one_mul, hm, abs_of_nonneg (by positivity),
    abs_of_pos (by positivity)]

private theorem c1074 : (2 : ℝ) ^ 50 * 2 ^ (-1074 : ℤ) = 1 / 2 ^ 1024 := by
  rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
    show (2 : ℝ) ^ 1074 = 2 ^ 50 * 2 ^ 1024 by rw [← pow_add]]
  field_simp

/-- **The overflow arm**: `|x| ≤ 2^-1024`. -/
private theorem ovf_arm {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 50 + 1) :
    Close64 (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then ExecFloat.Binary.ofNatBits 0x7ff0000000000000
      else ExecFloat.Binary.ofNatBits 0xfff0000000000000) (cscR (val x)) 0 := by
  have hp : 0 < |val x| := abs_pos.2 h0
  have hle : |val x| ≤ 1 / 2 ^ 1024 := by
    rw [abs_sub64 (by omega), ← c1074]
    have h1 : ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) ≤ 2 ^ 50 := by
      exact_mod_cast (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 2 ^ 50)
    exact mul_le_mul_of_nonneg_right h1 (two_zpow_pos _).le
  have small : |val x| < 1 / 2 ^ 27 := by
    refine hle.trans_lt ?_
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨hs, hn, hsg⟩ := inv_near h0 small
  have hbig : 2 ^ 1024 ≤ |1 / val x| := by
    rw [abs_div, abs_one, le_div_iff₀ hp]
    have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 ^ 1024)
    rwa [mul_one_div_cancel (by positivity)] at this
  have hFa : (1 - 1 / 2 ^ 55) * 2 ^ 1024 ≤ |1 / Real.sin (val x)| := by
    have a := abs_sub_abs_le_abs_sub (1 / val x) (1 / Real.sin (val x))
    have b : |1 / Real.sin (val x)| / 2 ^ 56 = |1 / Real.sin (val x)| * (1 / 2 ^ 56) := by ring
    have c : |1 / val x| ≤ |1 / Real.sin (val x)| * (1 + 1 / 2 ^ 56) := by linarith only [a, hn, b]
    have d : (1 - 1 / 2 ^ 55 : ℝ) * (1 + 1 / 2 ^ 56) ≤ 1 := by norm_num
    have e : (1 - 1 / 2 ^ 55) * |1 / val x| ≤ |1 / Real.sin (val x)| := by
      refine (mul_le_mul_of_nonneg_left c (by norm_num)).trans ?_
      rw [show ∀ a b c : ℝ, a * (b * c) = (a * c) * b by intros; ring]
      exact mul_le_of_le_one_left (abs_nonneg _) d
    exact (mul_le_mul_of_nonneg_left hbig (by norm_num)).trans e
  have sgn : (0 < 1 / Real.sin (val x)) ↔ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    rw [hsg]
    obtain ⟨sp, sn, -, -⟩ := val_word_sign x hx
    refine ⟨fun h => ?_, fun h => lt_of_le_of_ne (sp h) (Ne.symm h0)⟩
    by_contra c
    linarith only [h, sn (not_lt.1 c)]
  refine Or.inr ⟨?_, ?_⟩
  · unfold infOf64 cscR
    by_cases hs' : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [ite_eq_left hs', ite_eq_right (not_lt.2 (sgn.2 hs').le)]
    · have ne : 1 / Real.sin (val x) ≠ 0 := one_div_ne_zero hs
      rw [ite_eq_right hs', ite_eq_left (lt_of_le_of_ne (not_lt.1 (mt sgn.1 hs')) ne)]
  · unfold cscR
    rw [zpow_zero, one_mul, max64_def]
    have hu := ulp_ge (1 / Real.sin (val x))
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    have e : (2 : ℝ) ^ 971 = 1 / 2 ^ 53 * 2 ^ 1024 := by
      rw [show (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ 971 by rw [← pow_add]]; field_simp
    rw [e]
    have hT : (0 : ℝ) < 2 ^ 1024 := by positivity
    generalize (2 : ℝ) ^ 1024 = T at *
    linarith only [hu, hFa, hT]

/-- **The tiny arm**: `2^-1024 < |x| < 2^-27`. -/
private theorem tiny_arm {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 50 + 1)
    (small : |val x| < 1 / 2 ^ 27) : Close64 (cscT m x) (cscR (val x)) 0 := by
  have hlo : (1 + 1 / 2 ^ 50) * (1 / 2 ^ 1024) ≤ |val x| := by
    by_cases hsub : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · rw [abs_sub64 hsub]
      have h1 : (2 : ℝ) ^ 50 + 1 ≤ ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) := by
        exact_mod_cast not_lt.1 hw
      have h2 := mul_le_mul_of_nonneg_right h1 (two_zpow_pos (-1074)).le
      refine le_trans (le_of_eq ?_) h2
      rw [add_mul, ← c1074, one_mul]; ring
    · have := (le_abs_of_word hx (T := 1) le_rfl (by omega)).1
      refine le_trans ?_ this
      rw [show ((1 : ℕ) : ℤ) - 1023 = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
        show (2 : ℝ) ^ 1024 = 4 * 2 ^ 1022 by rw [show (1024 : ℕ) = 2 + 1022 by norm_num, pow_add]; norm_num,
        show (1 : ℝ) / (4 * 2 ^ 1022) = 1 / 4 * (2 ^ 1022)⁻¹ by rw [one_div, mul_inv, one_div]]
      have : (0 : ℝ) < (2 ^ 1022)⁻¹ := by positivity
      linarith only [this]
  have hp : 0 < |val x| := lt_of_lt_of_le (by positivity) hlo
  have h0 : val x ≠ 0 := abs_pos.1 hp
  obtain ⟨hs, hn, -⟩ := inv_near h0 small
  -- the scale
  obtain ⟨k, hk, fK, vK, xlo, xhi⟩ : ∃ k : ℤ, (k = 0 ∨ k = 650) ∧ Fin64 (cscK x) ∧
      val (cscK x) = 2 ^ k ∧ 2 ^ (-390 : ℤ) ≤ |val x| * 2 ^ k ∧ |val x| * 2 ^ k ≤ 2 ^ (390 : ℤ) := by
    have eM : wordAbs 0x2d30000000000000 = 2 ^ (-300 : ℤ) := by unfold wordAbs; norm_num
    have c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wMid.toNat ↔
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x2d30000000000000 := by
      rw [word64_abs_toNat]; rfl
    unfold cscK
    split_ifs with h
    · have lt := eM ▸ (word_cmp hx (c := 0x2d30000000000000) (by norm_num)).1 (c.1 h)
      obtain ⟨f, v⟩ := of_decodes (w := wUp) (q := 2 ^ 650) (by decide +kernel)
      push_cast at v
      refine ⟨650, .inr rfl, f, v.trans (by norm_cast), ?_, ?_⟩
      · have h1 : (2 : ℝ) ^ (-390 : ℤ) ≤ (1 / 2 ^ 1024) * 2 ^ (650 : ℤ) := by
          rw [show (1 : ℝ) / 2 ^ 1024 = 2 ^ (-1024 : ℤ) by rw [zpow_neg, one_div]; norm_cast,
            ← zpow_add₀ (by norm_num)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        refine h1.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hlo) (two_zpow_pos _).le)
        exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
      · refine (mul_le_mul_of_nonneg_right lt.le (two_zpow_pos _).le).trans ?_
        rw [← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · have ge := eM ▸ word_ge hx (c := 0x2d30000000000000) (by norm_num) (mt c.2 h)
      obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
      push_cast at v
      refine ⟨0, .inl rfl, f, by rw [v, zpow_zero], ?_, ?_⟩
      · rw [zpow_zero, mul_one]
        exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ge
      · rw [zpow_zero, mul_one]
        exact small.le.trans ((by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1).trans
          (one_le_zpow₀ (by norm_num) (by norm_num)))
  have pk := two_zpow_pos k
  have gx : OnGrid (val x * 2 ^ k) := by
    obtain ⟨n, e, hv, hn', he⟩ := onGrid_val hx
    rw [hv, mul_assoc, ← zpow_add₀ (by norm_num)]
    exact onGrid_of_int _ _ hn' (by rcases hk with rfl | rfl <;> omega)
  have hxK : |val x * 2 ^ k| = |val x| * 2 ^ k := by rw [abs_mul, abs_of_pos pk]
  obtain ⟨fD, vD⟩ := tq_scale m hx fK vK gx (by
    rw [hxK]; exact xhi.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fo, vo⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at vo vz
  -- `v' = v/2^k`
  set v := 1 / Real.sin (val x) with hv
  have v1 : 1 ≤ |v| := by
    rw [hv, abs_div, abs_one, le_div_iff₀ (abs_pos.2 hs), one_mul]
    exact Real.abs_sin_le_one _
  set w := v * 2 ^ (-k) with hw'
  have pk' := two_zpow_pos (-k)
  have aw : |w| = |v| * 2 ^ (-k) := by rw [hw', abs_mul, abs_of_pos pk']
  have wlo : (2 : ℝ) ^ (-600 : ℤ) ≤ |w| ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |w| := by
    have h1 : (2 : ℝ) ^ (-650 : ℤ) ≤ |w| := by
      rw [aw]
      have c : (-650 : ℤ) ≤ -k := by rcases hk with rfl | rfl <;> omega
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) c) (le_mul_of_one_le_left pk'.le v1)
    refine ⟨?_, (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h1⟩
    rcases hk with rfl | rfl
    · rw [aw, neg_zero, zpow_zero, mul_one]
      exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans v1
    · have h2 : (2 : ℝ) ^ (300 : ℤ) ≤ |v| := by
        have xs : |val x| < 2 ^ (-300 : ℤ) := by
          have := vK
          unfold cscK at this
          split_ifs at this with h
          · rw [word64_abs_toNat] at h
            have eM : wordAbs 0x2d30000000000000 = 2 ^ (-300 : ℤ) := by unfold wordAbs; norm_num
            exact eM ▸ (word_cmp hx (c := 0x2d30000000000000) (by norm_num)).1 h
          · obtain ⟨-, v0⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
            push_cast at v0
            rw [v0] at this
            have : (1 : ℝ) < 2 ^ (650 : ℤ) := one_lt_zpow₀ (by norm_num) (by norm_num)
            linarith
        have s2 : |Real.sin (val x)| ≤ 2 ^ (-300 : ℤ) := Real.abs_sin_le_abs.trans xs.le
        rw [hv, abs_div, abs_one, le_div_iff₀ (abs_pos.2 hs)]
        refine (mul_le_mul_of_nonneg_left s2 (two_zpow_pos _).le).trans ?_
        rw [← zpow_add₀ (by norm_num)]
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      rw [aw]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 pk'.le)
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have D0 : (2 : ℝ) ^ (-390 : ℤ) ≤ |val (ExecFloat.Binary.mul x (cscK x) m)| := by rw [vD, hxK]; exact xlo
  obtain ⟨fy, ey⟩ := qm_faithful hm (N := ExecFloat.Binary.ofNatBits wOne) (e1 := ExecFloat.Binary.ofNatBits 0)
    (D := ExecFloat.Binary.mul x (cscK x) m) (e2 := ExecFloat.Binary.ofNatBits 0)
    ⟨fo, fz, fD, fz, by rw [vo, abs_one]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num),
      by rw [vo, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num), D0,
      by rw [vD, hxK]; exact xhi, by rw [vz, abs_zero]; positivity, by rw [vz, abs_zero]; positivity⟩
    (v := w) wlo.1 (by
      rw [vo, vz, add_zero, vD, add_zero]
      have e : 1 / (val x * 2 ^ k) - w = (1 / val x - v) * 2 ^ (-k) := by
        rw [hw', zpow_neg]; field_simp
      rw [e, abs_mul, abs_of_pos pk', aw]
      refine (mul_le_mul_of_nonneg_right hn pk'.le).trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
  unfold cscT
  set y := qmF m (ExecFloat.Binary.ofNatBits wOne) (ExecFloat.Binary.ofNatBits 0)
    (ExecFloat.Binary.mul x (cscK x) m) (ExecFloat.Binary.ofNatBits 0) with hy
  have wv : w * 2 ^ k = v := by rw [hw', mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  have uv : ulp w * 2 ^ k = ulp v := by
    have h := ulp_mul_two_zpow (v := w) k wlo.2 (by
      rw [wv]; exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans v1)
    rw [wv] at h; exact h.symm
  have err : |val y * 2 ^ k - v| ≤ ulp v := by
    rw [← wv, ← sub_mul, abs_mul, abs_of_pos pk, wv, ← uv]
    exact mul_le_mul_of_nonneg_right ey pk.le
  -- below the overflow
  have vmax : |v| ≤ 2 ^ 1024 * (1 - 1 / 2 ^ 52) := by
    have small' := sin_near small
    have slo : (1 + 1 / 2 ^ 51) * (1 / 2 ^ 1024) ≤ |Real.sin (val x)| := by
      have a := abs_sub_abs_le_abs_sub (val x) (Real.sin (val x))
      rw [abs_sub_comm (val x) (Real.sin (val x))] at a
      have b : |val x| / 2 ^ 56 = |val x| * (1 / 2 ^ 56) := by ring
      have c : |val x| * (1 - 1 / 2 ^ 56) ≤ |Real.sin (val x)| := by linarith only [a, small', b]
      refine le_trans ?_ c
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hlo (by norm_num))
      have d : (1 + 1 / 2 ^ 51 : ℝ) ≤ (1 + 1 / 2 ^ 50) * (1 - 1 / 2 ^ 56) := by norm_num
      have := mul_le_mul_of_nonneg_right d (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1024)
      linarith only [this]
    rw [hv, abs_div, abs_one, div_le_iff₀ (abs_pos.2 hs)]
    have d : (1 : ℝ) ≤ (1 - 1 / 2 ^ 52) * (1 + 1 / 2 ^ 51) := by norm_num
    have a := mul_le_mul_of_nonneg_left slo
      (mul_nonneg (by positivity) (by norm_num) : (0 : ℝ) ≤ 2 ^ 1024 * (1 - 1 / 2 ^ 52))
    refine le_trans (d.trans (le_of_eq ?_)) a
    have hT : (2 : ℝ) ^ 1024 ≠ 0 := by positivity
    generalize (2 : ℝ) ^ 1024 = T at *
    field_simp
  have uvle : ulp v ≤ 1 / 2 ^ 52 * |v| :=
    ulp_le_rel_mul ((zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans v1)
  have ylt : |val y * 2 ^ k| < 2 ^ (1024 : ℤ) := by
    have a := abs_sub_abs_le_abs_sub (val y * 2 ^ k) v
    have b : |val y * 2 ^ k| ≤ |v| * (1 + 1 / 2 ^ 52) := by linarith only [a, err, uvle]
    refine b.trans_lt ((mul_le_mul_of_nonneg_right vmax (by positivity)).trans_lt ?_)
    rw [show (2 : ℝ) ^ (1024 : ℤ) = 2 ^ (1024 : ℕ) from zpow_natCast _ _, mul_assoc]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  have gy : OnGrid (val y * 2 ^ k) := by
    obtain ⟨n, e, hv', hn', he⟩ := onGrid_val fy
    rw [hv', mul_assoc, ← zpow_add₀ (by norm_num)]
    exact onGrid_of_int _ _ hn' (by rcases hk with rfl | rfl <;> omega)
  obtain ⟨fm, vm⟩ := tq_scale m fy fK vK gy ylt
  refine Or.inl ⟨fm, ?_⟩
  rw [vm, zpow_zero, one_mul]
  exact err

private theorem every (x : Binary64) : alt64Cond wEvery64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wEvery64.toNat = 2 ^ 64 - 1 by rfl]
  omega

/-- The test against the word of `∞`, on a finite input and off them. -/
private theorem inf_cond (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wInf.toNat ↔
      Fin64 x := by
  rw [word64_abs_toNat, show wInf.toNat = 2047 * 2 ^ 52 from rfl]
  have hw := toNatBits_lt64 x
  exact ⟨fun h => (fin_iff_word64 x).2 (by omega), fun h => by have := (fin_iff_word64 x).1 h; omega⟩

/-- **`csc` in the directed modes**, within one ulp. -/
theorem ccG_spec {M : Binary64 → Binary64} {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (hM : ∀ x, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → Fin64 (M x) ∧ |val (M x) - cscR (val x)| ≤ ulp (cscR (val x)))
    {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) : Close64 (ccG M m x) (cscR (val x)) 0 := by
  unfold ccG
  rw [ite_eq_left ((inf_cond x).2 hx)]
  have e1 : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
  have c1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLo.toNat ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000 := by rw [word64_abs_toNat]; rfl
  have c2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wOvf.toNat ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 50 + 1 := by rw [word64_abs_toNat]; rfl
  have c3 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat ↔
      ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]; rfl
  split_ifs with h h' h''
  · have := ovf_arm hx h0 (c2.1 h')
    rw [ite_eq_left (c3.1 h'')] at this
    exact this
  · have := ovf_arm hx h0 (c2.1 h')
    rw [ite_eq_right (mt c3.2 h'')] at this
    exact this
  · exact tiny_arm hm hx (mt c2.2 h') (e1 ▸ (word_cmp hx (c := 0x3e40000000000000) (by norm_num)).1 (c1.1 h))
  have hlo : 1 / 2 ^ 27 ≤ |val x| :=
    e1 ▸ word_ge hx (c := 0x3e40000000000000) (by norm_num) (mt c1.2 h)
  refine Or.inl ?_
  rw [zpow_zero, one_mul]
  exact hM x hx hlo

/-- **The middle arm without FMA.** -/
theorem ccM_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x : Binary64) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    Fin64 (ccM T.ws m x) ∧ |val (ccM T.ws m x) - cscR (val x)| ≤ ulp (cscR (val x)) := by
  unfold ccM
  have H := anNfSin_near T_ok d1TabCR_ok m hx hlo
  have sl := sin_low_all hx hlo
  have s1 := Real.abs_sin_le_one (val x)
  obtain ⟨fN, fe, n0, n1, ne, nv⟩ := tq_spec m H le_rfl sl s1
  obtain ⟨fo, vo⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at vo vz
  have hs : Real.sin (val x) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) sl)
  have big : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (390 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold cscR
  refine qm_faithful hm (N := ExecFloat.Binary.ofNatBits wOne) (e1 := ExecFloat.Binary.ofNatBits 0)
    ⟨fo, fz, fN, fe, ?_, ?_, ?_, ?_, ?_, ne⟩ ?_ ?_
  · rw [vo, abs_one]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  · rw [vo, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num)
  · refine le_trans ?_ n0
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact n1.trans ((zpow_one (2 : ℝ)).symm.le.trans big)
  · rw [vz, abs_zero]; positivity
  · have h1 : 1 ≤ |1 / Real.sin (val x)| := by
      rw [abs_div, abs_one, le_div_iff₀ (abs_pos.2 hs)]; linarith only [s1]
    exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans h1
  · rw [vo, vz, add_zero]
    refine (qm_quo (A := 1) hs ?_ nv).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num))
    rw [sub_self, abs_zero]; positivity

/-- `±∞` at `±0`. -/
private theorem ccF_zero (M : Binary64 → Binary64) (m : Mode) :
    ccG M m (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
      ccG M m (ExecFloat.Binary.ofNatBits 0x8000000000000000) =
        ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by
  have a : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 :=
    toNatBits_ofNatBits64 0 (by norm_num)
  have b : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x8000000000000000 : Binary64) =
      0x8000000000000000 := toNatBits_ofNatBits64 _ (by norm_num)
  have c1 : (0#64 &&& 0x7fffffffffffffff#64).toNat < wLo.toNat := by decide
  have c2 : (0#64 &&& 0x7fffffffffffffff#64).toNat < wOvf.toNat := by decide
  have d1 : (BitVec.ofNat 64 0x8000000000000000 &&& 0x7fffffffffffffff#64).toNat < wLo.toNat := by decide
  have d2 : (BitVec.ofNat 64 0x8000000000000000 &&& 0x7fffffffffffffff#64).toNat < wOvf.toNat := by
    decide
  unfold ccG
  rw [a, b]
  refine ⟨?_, ?_⟩
  · rw [ite_eq_left (by exact c1), ite_eq_left (by exact c2), ite_eq_left (by decide)]; rfl
  · rw [ite_eq_left d1, ite_eq_left d2, ite_eq_right (by decide)]; rfl

set_option compiler.extract_closed false in
/-- The program of `mathri_csc_p0` outside round-to-nearest. -/
def anyFn : Fn1D := ccGFn (ccMIR T.ws) "mathri_csc_p0_any"

/-- The entry behind the program `c`, which runs `anyFn`, with the middle arm `M`, of `mathri_csc_p0`. -/
def p0Of (c : Mathri.Special.Cot.CertifiedPole Mathri.Special.Csc.cscR)
    (hc : c.p = 0) (anyFn : Fn1D)
    (h : ∃ M : Mode → Binary64 → Binary64, (∀ m x, anyFn.runM m x = ccG (M m) m x) ∧
      ∀ m, (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ x, Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
        Fin64 (M m x) ∧ |val (M m x) - cscR (val x)| ≤ ulp (cscR (val x))) (thm : String) : AltMode64 where
  F := Csc.csc
  onRun g := fun | .cr => False | .p n => Cot.PoleSpec64 Csc.cscR g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Csc.ofCsc c
  alt := anyFn
  bound := wEvery64
  anyMode m hm := by
    obtain ⟨M, hr, hM⟩ := h
    change Cot.PoleSpec64 Csc.cscR (c.fn.runAlt64 anyFn wEvery64 m) c.p
    rw [hc]
    have hf : Cot.PoleSpec64 Csc.cscR c.fn.run 0 := hc ▸ c.sound
    have run : ∀ x : Binary64, m ≠ .nearest → ∀ g : Fn1D,
        g.runAlt64 anyFn wEvery64 m x = ccG (M m) m x := by
      intro x hn g
      unfold Fn1D.runAlt64
      rw [ite_eq_left ⟨hn, every x⟩]
      exact hr m x
    have other : ∀ x : Binary64, m = .nearest → ∀ g : Fn1D,
        g.runAlt64 anyFn wEvery64 m x = g.run x := by
      intro x h g
      unfold Fn1D.runAlt64
      exact ite_eq_right (fun c => c.1 h)
    have nf : ∀ x : Binary64, ¬ Fin64 x → ExecFloat.Binary.isNaN (ccG (M m) m x) = true := by
      intro x hx
      have c := mt (inf_cond x).1 hx
      unfold ccG
      rw [ite_eq_right (fun h => c (lt_trans h (by decide))), ite_eq_right c]
      decide
    have z0 : Fin64 (ExecFloat.Binary.ofNatBits 0 : Binary64) :=
      (of_decodes (w := 0) (q := 0) (by decide +kernel)).1
    have z1 : Fin64 (ExecFloat.Binary.ofNatBits 0x8000000000000000 : Binary64) :=
      (fin_iff_word64 _).2 (by rw [toNatBits_ofNatBits64 _ (by norm_num)]; norm_num)
    refine ⟨fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
    · show Close64 (Fn1D.runAlt64 _ anyFn wEvery64 m x) _ 0
      by_cases hn : m = .nearest
      · rw [other x hn]; exact hf.1 x hx h0
      · rw [run x hn]; exact ccG_spec (hm.resolve_left hn) (hM m (hm.resolve_left hn)) hx h0
    · show Fn1D.runAlt64 _ anyFn wEvery64 m _ = _
      by_cases hn : m = .nearest
      · rw [other _ hn]; exact hf.2.1
      · rw [run _ hn]; exact (ccF_zero _ m).1
    · show Fn1D.runAlt64 _ anyFn wEvery64 m _ = _
      by_cases hn : m = .nearest
      · rw [other _ hn]; exact hf.2.2.1
      · rw [run _ hn]; exact (ccF_zero _ m).2
    · show ExecFloat.Binary.isNaN (Fn1D.runAlt64 _ anyFn wEvery64 m x) = true
      by_cases hn : m = .nearest
      · rw [other x hn]; exact hf.2.2.2 x hx
      · rw [run x hn]; exact nf x hx
  theorem_ := thm

/-- The entry for `Mathri.Registry.altModes64NoFma`: behind the program without FMA. -/
def p0NoFma : AltMode64 :=
  p0Of Csc.F64.P0.Gen.noFma rfl anyFn
    ⟨ccM T.ws, fun m x => ccGFn_runM m x (ccMIR_evalM T.ws m x) _, fun _ hd => ccM_spec hd⟩
    "Mathri.Special.Csc.F64.AnyMode.p0NoFma"

end Mathri.Special.Csc.F64.AnyMode
