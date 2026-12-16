/-
**The binary64 `asinh_p1`, `acosh_p1` and `atanh_p1` are within 2 ulp**, with no axiom, given the
data of `mathri_log_p1` (`Mathri.Log2.LQ64Inst false`):

* `lnP1_mid`: on the reductions of `p0` (`th + tl` within `2^-98` of `T`), the kernel is within
  `2u·log T` of `log T` (`lnP1_spec`, then `p1_close`);
* `lnP1_big`: on `(a/2, 0)` with `off = 1022`, within `1.86u` of `log(2a)`, itself within
  `2^-52` of `arsinh a` and of `arcosh a` from `a = 2^25` up (`asinh_big64`, `acosh_big64`);
* `atanh`: the half of the kernel on `(1 + a)/(1 - a)`, exact;

and `2u·|f| ≤ 2·ulp f`. Tiny inputs return `x` (`Mathri.Asinh.asinh_tiny_real`, `atanh_tiny_real`).
-/
module

public import Mathri.Asinh.F64.P1.Fn
public import Mathri.Asinh.Spec
import Mathri.Asinh.F64.P1.KerSpec
import Mathri.Asinh.F64.P1.Err
import Mathri.Asinh.F64.RedSpec
import Mathri.Asinh.F64.AcoshRedSpec
import Mathri.Asinh.F64.AtanhRedSpec
import Mathri.Asinh.F64.Core
import Mathri.Asinh.F64.AcoshCore
import Mathri.Asinh.F64.AtanhCore
import Mathri.Asinh.F64.Spec
import Mathri.Asinh.F64.AcoshSpec
import Mathri.Asinh.F64.AtanhSpec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Ovf
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (sp64_wa_as)

set_option exponentiation.threshold 2000

/-- `2u·|f|` is at most `2` ulp. -/
private theorem p1_ulp {r f : ℝ} (h : |r - f| ≤ 2 * (1 / 2 ^ 53) * |f|) :
    |r - f| ≤ 2 ^ (1 : ℤ) * ulp f := by
  have := ulp_ge f
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  rw [zpow_one]; linarith only [this, h]

/-- **The middle branches**: the kernel on `th + tl ≈ T` is within `2u·log T` of `log T`. -/
theorem lnP1_mid {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {th tl : Binary64} (fth : Fin64 th)
    (ftl : Fin64 tl) {T : ℝ} (h1 : 1 ≤ val th) (h60 : val th ≤ 2 ^ 60)
    (htl : |val tl| ≤ val th / 2 ^ 48) (ht : |val th + val tl - T| ≤ T / 2 ^ 98) (hT1 : 1 ≤ T)
    (hT : 1 / 2 ^ 27 ≤ Real.log T) :
    Fin64 (lnP1 P th tl (d64 wOff1024)) ∧
      |val (lnP1 P th tl (d64 wOff1024)) - Real.log T| ≤ 2 * (1 / 2 ^ 53) * |Real.log T| := by
  obtain ⟨foff, voff⟩ := F64.of_decodes (w := wOff1024) (q := 1024) (by decide +kernel)
  push_cast at voff
  obtain ⟨x1, x2⟩ := abs_le.1 ht
  have hX : 0 < val th + val tl := by linarith only [x1, hT1]
  have kX : |Real.log (val th + val tl) - Real.log T| ≤ 1 / 2 ^ 97 := by
    refine abs_log_sub_le' hX (by linarith only [hT1]) ?_ ?_ <;> rw [abs_le] <;> constructor <;>
      linarith only [x1, x2, hT1]
  have hY28 : 1 / 2 ^ 28 ≤ Real.log (val th + val tl) := by
    have := (abs_le.1 kX).1; linarith only [this, hT]
  obtain ⟨f, h⟩ := lnP1_spec hI fth ftl foff (e := 0) (by norm_num) (by rw [voff]; norm_num) h1
    (h60.trans (by norm_num)) (Or.inr h60) htl hY28
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  refine ⟨f, p1_close rfl h ?_⟩
  rw [abs_of_pos (by linarith only [hT] : (0 : ℝ) < Real.log T)]
  have : (1 : ℝ) / 2 ^ 97 ≤ 1 / 2 ^ 27 / 2 ^ 56 := by norm_num
  linarith only [kX, hT, this]

/-- **The large branches**: the kernel on `(a/2, 0)` with `off = 1022` is within `1.86u` of
`log(2a)`. -/
theorem lnP1_big {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {a : Binary64} (fa : Fin64 a)
    (ha : 2 ^ 25 ≤ val a) :
    Fin64 (lnP1 P (a * d64 wHalfP1) (d64 0) (d64 wOff1022)) ∧
      |val (lnP1 P (a * d64 wHalfP1) (d64 0) (d64 wOff1022)) - Real.log (2 * val a)| ≤
        186 / 100 * (1 / 2 ^ 53) * |Real.log (2 * val a)| := by
  obtain ⟨foff, voff⟩ := F64.of_decodes (w := wOff1022) (q := 1022) (by decide +kernel)
  push_cast at voff
  obtain ⟨f0, v0⟩ := F64.of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v0
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) ha
  obtain ⟨fth, vth⟩ := half_exact64 fa (by
    rw [abs_of_pos ha0]; exact le_trans (by norm_num) ha)
  have hM := abs_val_le_max fa
  rw [posMax_eq, abs_of_pos ha0] at hM
  have hY : Real.log (val a / 2 + 0) + ((2 : ℕ) : ℝ) * Real.log 2 = Real.log (2 * val a) := by
    rw [add_zero, Real.log_div ha0.ne' (by norm_num), Real.log_mul (by norm_num) ha0.ne']
    push_cast; ring
  obtain ⟨f, h⟩ := lnP1_spec hI fth f0 foff (e := 2) (by norm_num) (by rw [voff]; norm_num)
    (by rw [vth]; linarith only [ha]) (by
      rw [vth]
      have : (9007199254740991 : ℝ) * 2 ^ (971 : ℤ) / 2 ≤ 2 ^ 1023 := by norm_num
      linarith only [hM, this])
    (Or.inl v0) (by rw [v0, vth, abs_zero]; positivity) (by
      rw [vth, v0, add_zero]
      have h0 : (0 : ℝ) < val a / 2 := by linarith only [ha0]
      have := (Mathri.Real.log_bounds h0).1
      have h2 : 1 / (val a / 2) ≤ 1 / 2 ^ 24 := by
        rw [div_le_div_iff₀ h0 (by norm_num)]; linarith only [ha]
      linarith only [this, h2])
  rw [vth, v0, hY] at h
  exact ⟨f, h⟩

/-! ## `asinh_p1` -/

set_option maxRecDepth 8000 in
/-- **`asinh_p1` is within 2 ulp**, with no axiom. -/
theorem asinhP1F_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) : AsinhSpec64 (asinhP1F P) 1 := by
  refine asinhS_spec (by norm_num) (by norm_num) (fun v hv => ?_) (fun a fa h1 h2 => ?_)
  · rw [sp64_wa_as, max_eq_left (by norm_num)] at hv
    have := rel_ulp64 (asinh_tiny_real hv)
    have h0 : (0 : ℝ) ≤ ulp (Real.arsinh v) :=
      (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
    exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) h0)
  have hp : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by omega
  have ha0 : 1 / 2 ^ 26 ≤ val a := by rw [← sp64_wa_as]; exact word_ge fa (by norm_num) h1 hp
  unfold asinhK1 asinhArg1
  rw [sp64_bits, wBig_toNat]
  split_ifs with hb
  · have ha1 : val a ≤ 2 ^ 25 := by rw [← wa_big]; exact (word_lt fa (by norm_num) hb hp).le
    obtain ⟨fth, ftl, h1, h27, htl, ht⟩ := asinhT_spec false fa ha0 ha1
    have hq : 1 ≤ √(1 + val a ^ 2) := Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg (val a)])
    obtain ⟨f, h⟩ := lnP1_mid hI fth ftl h1 (h27.trans (by norm_num)) htl ht
      (by linarith only [hq, ha0]) (arsinh_ge ha0)
    exact ⟨f, p1_ulp h⟩
  · have hA : 2 ^ 25 ≤ val a := by
      rw [← wa_big]; exact word_ge fa (by norm_num) (by omega) hp
    obtain ⟨f, h⟩ := lnP1_big hI fa hA
    exact ⟨f, p1_ulp (p1_close rfl h (asinh_big64 hA))⟩

/-! ## `acosh_p1` -/

set_option maxRecDepth 8000 in
/-- **`acosh_p1` is within 2 ulp**, with no axiom. -/
theorem acoshP1F_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) : AcoshSpec64 (acoshP1F P) 1 := by
  refine acoshS_spec (fun x fx h1 h2 => ?_)
  have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
  have hx0 : 1 + 1 / 2 ^ 52 ≤ val x := by rw [← wa_one1]; exact word_ge fx (by norm_num) h1 hp
  unfold acoshK1 acoshArg1
  rw [sp64_bits, wBig_toNat]
  split_ifs with hb
  · have hx1 : val x ≤ 2 ^ 25 := by rw [← wa_big]; exact (word_lt fx (by norm_num) hb hp).le
    obtain ⟨fth, ftl, h1, htl, ht⟩ := acoshT_spec false fx hx0 hx1
    set T := val x + √(val x ^ 2 - 1) with hTd
    have hq0 : 0 ≤ √(val x ^ 2 - 1) := Real.sqrt_nonneg _
    have hqx : √(val x ^ 2 - 1) ≤ val x := by
      rw [Real.sqrt_le_left (by linarith only [hx0])]; nlinarith only [hx0]
    have hT26 : T ≤ 2 ^ 26 := by linarith only [hqx, hx1]
    have h60 : val (acoshT false x).1 ≤ 2 ^ 60 := by
      obtain ⟨x1, x2⟩ := abs_le.1 ht
      obtain ⟨l1, l2⟩ := abs_le.1 htl
      linarith only [x2, l1, hT26, h1]
    obtain ⟨f, h⟩ := lnP1_mid hI fth ftl h1 h60 htl ht (by linarith only [hq0, hx0])
      ((arcosh_ge hx0).trans' (by norm_num))
    exact ⟨f, p1_ulp h⟩
  · have hA : 2 ^ 25 ≤ val x := by
      rw [← wa_big]; exact word_ge fx (by norm_num) (by omega) hp
    obtain ⟨f, h⟩ := lnP1_big hI fx hA
    exact ⟨f, p1_ulp (p1_close rfl h (acosh_big64 hA))⟩

/-! ## `atanh_p1` -/

set_option maxRecDepth 8000 in
/-- **`atanh_p1` is within 2 ulp**, with no axiom. -/
theorem atanhP1F_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) : AtanhSpec64 (atanhP1F P) 1 := by
  refine atanhS_spec (by norm_num) (by norm_num) (fun v hv => ?_) (fun a fa h1 h2 => ?_)
  · rw [sp64_wa_as, max_eq_left (by norm_num)] at hv
    have key : |v - Real.artanh v| ≤ |Real.artanh v| / 2 ^ 53 := by
      rcases le_total 0 v with h0 | h0
      · exact atanh_tiny_real h0 (by rwa [abs_of_nonneg h0] at hv)
      · have := atanh_tiny_real (v := -v) (by linarith only [h0]) (by rwa [abs_of_nonpos h0] at hv)
        rwa [artanh_odd, abs_neg, show -v - -Real.artanh v = -(v - Real.artanh v) by ring,
          abs_neg] at this
    have := rel_ulp64 key
    have h0 : (0 : ℝ) ≤ ulp (Real.artanh v) :=
      (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
    exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) h0)
  have hp : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by omega
  have ha0 : 1 / 2 ^ 26 ≤ val a := by rw [← sp64_wa_as]; exact word_ge fa (by norm_num) h1 hp
  have ha1 : val a ≤ 1 - 1 / 2 ^ 53 := by
    rw [← atanh_wa_lt1]
    have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a :=
      Nat.mod_eq_of_lt hp
    have k := word_cmp fa (c := 0x3fefffffffffffff) (by norm_num)
    rw [hm, abs_of_nonneg (le_trans (by norm_num) ha0)] at k
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits a) 0x3fefffffffffffff with h | h
    · exact (k.1 h).le
    · exact (k.2.1 (by omega)).le
  obtain ⟨fth, ftl, h1, h57, htl, ht⟩ := atanhT_spec false fa ha0 ha1
  have hA0 : 0 ≤ val a := le_trans (by norm_num) ha0
  have hA1 : val a < 1 := by linarith only [ha1]
  set T := (1 + val a) / (1 - val a) with hTd
  have hT1 : 1 ≤ T := by rw [hTd, le_div_iff₀ (by linarith only [hA1])]; linarith only [hA0]
  have hLT : val a ≤ Real.log T := log_atanhT_ge hA0 hA1
  obtain ⟨f, h⟩ := lnP1_mid hI fth ftl h1 (h57.trans (by norm_num)) htl ht hT1
    (by linarith only [hLT, ha0])
  have hL0 : 0 < Real.log T := by linarith only [hLT, ha0]
  set r := lnP1 P (atanhT false a).1 (atanhT false a).2 (d64 wOff1024)
  have hr : 2 ^ (-1021 : ℤ) ≤ |val r| := by
    have := abs_sub_abs_le_abs_sub (Real.log T) (val r)
    rw [abs_sub_comm] at this
    rw [abs_of_pos hL0] at h this
    have e : (2 : ℝ) ^ (-1021 : ℤ) ≤ 1 / 2 ^ 27 := by
      rw [show (1 : ℝ) / 2 ^ 27 = 2 ^ (-27 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h27 : 1 / 2 ^ 27 ≤ |val r| := by linarith only [this, h, hLT, ha0]
    exact e.trans h27
  obtain ⟨fm, vm⟩ := half_exact64 f hr
  unfold atanhK1
  refine ⟨fm, p1_ulp ?_⟩
  rw [vm, artanh_half hA0 hA1, ← hTd,
    show val r / 2 - Real.log T / 2 = (val r - Real.log T) / 2 by ring, abs_div, abs_two,
    abs_div, abs_two]
  linarith only [h]

end Mathri.Asinh
