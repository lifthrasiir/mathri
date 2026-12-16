/-
**The binary64 `asinh_p26`, `acosh_p26` and `atanh_p26` are within `2^26` ulp**, with no axiom,
given the data of `mathri_log_p1` (`Mathri.Log2.LQ64Inst false`):

* `ln26_mid`: on `th` within `2^-47` of `T`, with `log T ≥ 2^-14`, the kernel is within
  `2^-27·log T` of `log T` (`ln26_spec`, then `ln26_close`);
* `ln26_big`: on `a ≥ 2^25` with `off = 1023`, within `2^-28` of `log(2a)`, itself within
  `2^-56` of `arsinh a` and of `arcosh a` (`asinh_big64`, `acosh_big64`);
* `acosh`: `r = √(x² - 1)` below `2^-13` (`acosh26_small`), within `2^-27` of `arcosh x`;
* `atanh`: the half of the kernel on `(1 + a)/(1 - a)`, exact;

and `2^-27·|f|` is at most `2^26` ulp. Tiny inputs (below `2^-13`) return `x` (`asinh26_tiny`,
`atanh26_tiny`).
-/
module

public import Mathri.Asinh.F64.P26.Fn
public import Mathri.Asinh.Spec
public import Mathri.Log2.F64.P1.Core
import Mathri.Asinh.F64.P26.KerSpec
import Mathri.Asinh.F64.P26.Red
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
import Mathri.Real.Sinh
import Mathri.Real.HypTiny

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^-27·|f|` is at most `2^26` ulp. -/
private theorem p26_ulp {r f : ℝ} (h : |r - f| ≤ |f| / 2 ^ 27) :
    |r - f| ≤ 2 ^ (26 : ℤ) * ulp f := by
  have := ulp_ge f
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  have h2 : (2 : ℝ) ^ (26 : ℤ) = 2 ^ 26 := by norm_num
  rw [h2]; linarith only [this, h]

/-- The kernel's `2^-28`, and a target within `2^-32` of it: within `2^-27`. -/
private theorem ln26_close {r Y f : ℝ} (h : |r - Y| ≤ |Y| / 2 ^ 28) (hY : |Y - f| ≤ |f| / 2 ^ 32) :
    |r - f| ≤ |f| / 2 ^ 27 := by
  have h1 := abs_sub_abs_le_abs_sub Y f
  have h2 := abs_sub_le r Y f
  have h0 := abs_nonneg f
  linarith only [h, hY, h1, h2, h0]

/-- `log T ≥ 2^-14` from `T ≥ 1 + 1/8193`. -/
private theorem log_ge14 {T : ℝ} (h : 1 + 1 / 8193 ≤ T) : 1 / 2 ^ 14 ≤ Real.log T := by
  have hT0 : 0 < T := by linarith only [h]
  have k := (Mathri.Real.log_bounds hT0).1
  have : 1 / T ≤ 8193 / 8194 := by
    rw [div_le_div_iff₀ hT0 (by norm_num)]; linarith only [h]
  linarith only [k, this]

theorem wa_tiny26 : wordAbs 0x3f20000000000000 = 1 / 2 ^ 13 := by unfold wordAbs; norm_num

/-- **The middle branches**: the kernel on `th` within `2^-47` of `T` is within `2^-27·log T` of
`log T`. -/
theorem ln26_mid {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {th : Binary64} (fth : Fin64 th)
    {T : ℝ} (h1 : 1 ≤ val th) (ht : |val th - T| ≤ T / 2 ^ 47) (hT1 : 1 ≤ T)
    (hT : 1 / 2 ^ 14 ≤ Real.log T) :
    Fin64 (ln26 P th (d64 wOff1024)) ∧
      |val (ln26 P th (d64 wOff1024)) - Real.log T| ≤ |Real.log T| / 2 ^ 27 := by
  obtain ⟨foff, voff⟩ := F64.of_decodes (w := wOff1024) (q := 1024) (by decide +kernel)
  push_cast at voff
  obtain ⟨x1, x2⟩ := abs_le.1 ht
  have kX : |Real.log (val th) - Real.log T| ≤ 1 / 2 ^ 46 := by
    refine abs_log_sub_le' (by linarith only [h1]) (by linarith only [hT1]) ?_ ?_ <;>
      rw [abs_le] <;> constructor <;> linarith only [x1, x2, hT1]
  have hY28 : 1 / 2 ^ 28 ≤ Real.log (val th) := by
    have := (abs_le.1 kX).1; linarith only [this, hT]
  obtain ⟨f, h⟩ := ln26_spec hI fth foff (e := 0) (by norm_num) (by rw [voff]; norm_num) h1 hY28
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  refine ⟨f, ln26_close h ?_⟩
  rw [abs_of_pos (by linarith only [hT] : (0 : ℝ) < Real.log T)]
  have : (1 : ℝ) / 2 ^ 46 ≤ 1 / 2 ^ 14 / 2 ^ 32 := by norm_num
  linarith only [kX, hT, this]

/-- **The large branches**: the kernel on `a ≥ 2^25` with `off = 1023` is within `2^-28` of
`log(2a)`. -/
theorem ln26_big {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {a : Binary64} (fa : Fin64 a)
    (ha : 2 ^ 25 ≤ val a) :
    Fin64 (ln26 P a (d64 wOff1023)) ∧
      |val (ln26 P a (d64 wOff1023)) - Real.log (2 * val a)| ≤ |Real.log (2 * val a)| / 2 ^ 28 := by
  obtain ⟨foff, voff⟩ := F64.of_decodes (w := wOff1023) (q := 1023) (by decide +kernel)
  push_cast at voff
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) ha
  have hY : Real.log (val a) + ((1 : ℕ) : ℝ) * Real.log 2 = Real.log (2 * val a) := by
    rw [Real.log_mul (by norm_num) ha0.ne']; push_cast; ring
  obtain ⟨f, h⟩ := ln26_spec hI fa foff (e := 1) (by norm_num) (by rw [voff]; norm_num)
    (by linarith only [ha]) (by
      have := (Mathri.Real.log_bounds ha0).1
      have h2 : 1 / val a ≤ 1 / 2 ^ 25 := by
        rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith only [ha]
      linarith only [this, h2])
  rw [hY] at h
  exact ⟨f, h⟩

/-- **Tiny `asinh`**: `x` within `|arsinh x|/2^27` of `arsinh x`, for `|x| ≤ 2^-13`. -/
theorem asinh26_tiny {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 13) :
    |x - Real.arsinh x| ≤ |Real.arsinh x| / 2 ^ 27 := by
  have key : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 ^ 13 → |v - Real.arsinh v| ≤ |Real.arsinh v| / 2 ^ 27 := by
    intro v hv0 hv1
    set b := Real.arsinh v with hbd
    have hb0 : 0 ≤ b := Real.arsinh_nonneg_iff.2 hv0
    have hsb : Real.sinh b = v := Real.sinh_arsinh v
    have hbv : b ≤ v := by rw [← hsb]; exact Real.self_le_sinh_iff.2 hb0
    have hb1 : b ≤ 1 / 2 ^ 13 := hbv.trans hv1
    have k := Mathri.Real.sinh_taylor9 hb0 (hb1.trans (by norm_num))
    rw [hsb] at k
    have hb2 : b ^ 2 ≤ 1 / 2 ^ 26 := by
      have := pow_le_pow_left₀ hb0 hb1 2; rw [div_pow, ← pow_mul] at this; norm_num at this ⊢
      exact this
    have p3 : b ^ 3 ≤ b / 2 ^ 26 := by
      rw [show b ^ 3 = b * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb0; linarith only [this]
    have hb3 : 0 ≤ b ^ 3 := by positivity
    have p5 : b ^ 5 ≤ b ^ 3 := by
      rw [show b ^ 5 = b ^ 3 * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb3; linarith only [this, hb3]
    have hb5 : 0 ≤ b ^ 5 := by positivity
    have p7 : b ^ 7 ≤ b ^ 5 := by
      rw [show b ^ 7 = b ^ 5 * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb5; linarith only [this, hb5]
    have hb7 : 0 ≤ b ^ 7 := by positivity
    have p9 : b ^ 9 ≤ b ^ 7 := by
      rw [show b ^ 9 = b ^ 7 * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb7; linarith only [this, hb7]
    have hb9 : 0 ≤ b ^ 9 := by positivity
    have p11 : b ^ 11 ≤ b ^ 9 := by
      rw [show b ^ 11 = b ^ 9 * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb9; linarith only [this, hb9]
    have hvb : v - b ≤ b / 2 ^ 28 := by
      have := (abs_le.1 k).2; linarith only [this, p3, p5, p7, p9, p11, hb3]
    rw [abs_of_nonneg hb0, abs_of_nonneg (by linarith only [hbv])]
    linarith only [hvb, hb0]
  rcases le_total 0 x with h0 | h0
  · exact key x h0 (by rwa [abs_of_nonneg h0] at hx)
  · have := key (-x) (by linarith only [h0]) (by rwa [abs_of_nonpos h0] at hx)
    rwa [Real.arsinh_neg, abs_neg, show -x - -Real.arsinh x = -(x - Real.arsinh x) by ring,
      abs_neg] at this

/-- **Tiny `atanh`**: `x` within `|artanh x|/2^27` of `artanh x`, for `|x| ≤ 2^-13`. -/
theorem atanh26_tiny {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 13) :
    |x - Real.artanh x| ≤ |Real.artanh x| / 2 ^ 27 := by
  have key : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 ^ 13 → |v - Real.artanh v| ≤ |Real.artanh v| / 2 ^ 27 := by
    intro v hv0 hv1
    rcases hv0.lt_or_eq with hv | hv
    · obtain ⟨k1, k2⟩ := Mathri.Real.artanh_tiny hv (by linarith only [hv1])
      have h2 : v ^ 2 ≤ 1 / 2 ^ 26 := by
        have := pow_le_pow_left₀ hv0 hv1 2; rw [div_pow, ← pow_mul] at this; norm_num at this ⊢
        exact this
      have h3 : v ^ 3 ≤ v / 2 ^ 26 := by
        rw [show v ^ 3 = v * v ^ 2 by ring]
        have := mul_le_mul_of_nonneg_left h2 hv0; linarith only [this]
      rw [abs_sub_comm, abs_of_pos (by linarith only [k1] : (0 : ℝ) < Real.artanh v - v),
        abs_of_pos (by linarith only [k1, hv] : (0 : ℝ) < Real.artanh v)]
      linarith only [k1, k2, h3]
    · rw [← hv, Real.artanh_zero]; simp
  rcases le_total 0 x with h0 | h0
  · exact key x h0 (by rwa [abs_of_nonneg h0] at hx)
  · have := key (-x) (by linarith only [h0]) (by rwa [abs_of_nonpos h0] at hx)
    rwa [artanh_odd, abs_neg, show -x - -Real.artanh x = -(x - Real.artanh x) by ring,
      abs_neg] at this

/-- **Small `acosh`**: `r` within `2^-48` of `R = √(x² - 1) < 2^-13·(1 + 2^-47)` is within
`2^-27` of `arcosh x`. -/
theorem acosh26_small {X R r : ℝ} (hX : 1 ≤ X) (hR : R = √(X ^ 2 - 1))
    (hr : |r - R| ≤ R / 2 ^ 48) (hrs : r < 1 / 2 ^ 13) :
    |r - Real.arcosh X| ≤ |Real.arcosh X| / 2 ^ 27 := by
  set b := Real.arcosh X with hbd
  have hb0 : 0 ≤ b := Real.arcosh_nonneg hX
  have hsb : Real.sinh b = R := by rw [hR, hbd, Real.sinh_arcosh hX]
  have hbR : b ≤ R := by rw [← hsb]; exact Real.self_le_sinh_iff.2 hb0
  have hR0 : 0 ≤ R := by rw [hR]; exact Real.sqrt_nonneg _
  have hR1 : R ≤ 1 / 2 ^ 12 := by
    have := (abs_le.1 hr).1; linarith only [this, hrs, hR0]
  have hb1 : b ≤ 1 / 2 ^ 12 := hbR.trans hR1
  have k := Mathri.Real.sinh_taylor9 hb0 (hb1.trans (by norm_num))
  rw [hsb] at k
  -- `b² ≤ R² ≤ 2^-26·(1 + 2^-40)`
  have hR2 : R ≤ 1 / 2 ^ 13 * (1 + 1 / 2 ^ 40) := by
    have := (abs_le.1 hr).1
    have h2 : R * (1 - 1 / 2 ^ 48) ≤ 1 / 2 ^ 13 := by linarith only [this, hrs]
    nlinarith only [h2, hR0]
  have hb2 : b ^ 2 ≤ 1 / 2 ^ 26 * (1 + 1 / 2 ^ 38) := by
    have h1 := hbR.trans hR2
    have := pow_le_pow_left₀ hb0 h1 2
    nlinarith only [this]
  have p3 : b ^ 3 ≤ b * (1 / 2 ^ 26 * (1 + 1 / 2 ^ 38)) := by
    rw [show b ^ 3 = b * b ^ 2 by ring]; exact mul_le_mul_of_nonneg_left hb2 hb0
  have hb3 : 0 ≤ b ^ 3 := by positivity
  have hb2' : b ^ 2 ≤ 1 := by nlinarith only [hb2]
  have p5 : b ^ 5 ≤ b ^ 3 / 2 ^ 20 := by
    rw [show b ^ 5 = b ^ 3 * b ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left hb2 hb3; nlinarith only [this, hb3]
  have hb5 : 0 ≤ b ^ 5 := by positivity
  have p7 : b ^ 7 ≤ b ^ 5 := by
    rw [show b ^ 7 = b ^ 5 * b ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left hb2' hb5; linarith only [this, hb5]
  have hb7 : 0 ≤ b ^ 7 := by positivity
  have p9 : b ^ 9 ≤ b ^ 7 := by
    rw [show b ^ 9 = b ^ 7 * b ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left hb2' hb7; linarith only [this, hb7]
  have hb9 : 0 ≤ b ^ 9 := by positivity
  have p11 : b ^ 11 ≤ b ^ 9 := by
    rw [show b ^ 11 = b ^ 9 * b ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left hb2' hb9; linarith only [this, hb9]
  have hRb : R - b ≤ b / 2 ^ 28 := by
    have := (abs_le.1 k).2; linarith only [this, p3, p5, p7, p9, p11, hb3, hb0]
  rw [abs_of_nonneg hb0]
  have e1 : r - b = (r - R) + (R - b) := by ring
  rw [e1]
  have h1 := abs_add_le (r - R) (R - b)
  rw [abs_of_nonneg (by linarith only [hbR] : (0 : ℝ) ≤ R - b)] at h1
  linarith only [h1, hr, hRb, hbR]

/-! ## `asinh_p26` -/

set_option maxRecDepth 8000 in
/-- **`asinh_p26` is within `2^26` ulp**, with no axiom. -/
theorem asinhP26F_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) : AsinhSpec64 (asinhP26F P) 26 := by
  refine asinhS_spec (by norm_num [wTiny26]) (by norm_num [wTiny26]) (fun v hv => ?_)
    (fun a fa h1 h2 => ?_)
  · rw [wTiny26, wa_tiny26, max_eq_left (by norm_num)] at hv
    exact p26_ulp (asinh26_tiny hv)
  have hp : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by omega
  have ha0 : 1 / 2 ^ 13 ≤ val a := by
    rw [← wa_tiny26]; exact word_ge fa (by norm_num) h1 hp
  unfold asinhK26 asinhArg26
  rw [sp64_bits, wBig_toNat]
  split_ifs with hb
  · have ha1 : val a ≤ 2 ^ 25 := by rw [← wa_big]; exact (word_lt fa (by norm_num) hb hp).le
    obtain ⟨fth, h1, ht⟩ := asinh26_red fa ha0 ha1
    have hq : 1 ≤ √(1 + val a ^ 2) := Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg (val a)])
    obtain ⟨f, h⟩ := ln26_mid hI fth h1 (ht.trans (by
      have : 0 ≤ val a + √(1 + val a ^ 2) := by linarith only [hq, ha0]
      linarith only [this])) (by linarith only [hq, ha0])
      (log_ge14 (by linarith only [hq, ha0]))
    exact ⟨f, p26_ulp h⟩
  · have hA : 2 ^ 25 ≤ val a := by
      rw [← wa_big]; exact word_ge fa (by norm_num) (by omega) hp
    obtain ⟨f, h⟩ := ln26_big hI fa hA
    have k := asinh_big64 hA
    exact ⟨f, p26_ulp (ln26_close h (k.trans (by
      have := abs_nonneg (Real.arsinh (val a)); linarith only [this])))⟩

/-! ## `acosh_p26` -/

set_option maxRecDepth 8000 in
/-- **`acosh_p26` is within `2^26` ulp**, with no axiom. -/
theorem acoshP26F_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) : AcoshSpec64 (acoshP26F P) 26 := by
  refine acoshS_spec (fun x fx h1 h2 => ?_)
  have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
  have hx0 : 1 + 1 / 2 ^ 52 ≤ val x := by rw [← wa_one1]; exact word_ge fx (by norm_num) h1 hp
  unfold acoshK26 acoshArg26
  simp only [sp64_bits, wBig_toNat]
  have hsetup : ExecFloat.Binary.toNatBits x < 0x4180000000000000 →
      Fin64 (acoshR26 x) ∧ |val (acoshR26 x) - √(val x ^ 2 - 1)| ≤ √(val x ^ 2 - 1) / 2 ^ 48 ∧
      Fin64 (x + acoshR26 x) ∧ 1 ≤ val (x + acoshR26 x) ∧
      |val (x + acoshR26 x) - (val x + √(val x ^ 2 - 1))| ≤ (val x + √(val x ^ 2 - 1)) / 2 ^ 47 ∧
      0 < √(val x ^ 2 - 1) ∧ ExecFloat.Binary.toNatBits (acoshR26 x) < 2 ^ 63 := by
    intro hb
    have hx1 : val x ≤ 2 ^ 25 := by rw [← wa_big]; exact (word_lt fx (by norm_num) hb hp).le
    obtain ⟨fr, hr, fth, h1, ht⟩ := acosh26_red fx hx0 hx1
    have hR0 : 0 < √(val x ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith only [hx0])
    have hrp : 0 < val (acoshR26 x) := by have := (abs_le.1 hr).1; linarith only [this, hR0]
    refine ⟨fr, hr, fth, h1, ht, hR0, ?_⟩
    by_contra hc
    have := ((val_word_sign _ fr).2.1 (by omega)); linarith only [this, hrp]
  split_ifs with hb hs hs
  · obtain ⟨fr, hr, -, -, -, -, hrp'⟩ := hsetup hb
    dsimp only at hs ⊢
    have hrs : val (acoshR26 x) < 1 / 2 ^ 13 := by
      rw [← wa_tiny26]; exact word_lt fr (by norm_num) hs hrp'
    exact ⟨fr, p26_ulp (acosh26_small (by linarith only [hx0]) rfl hr hrs)⟩
  · obtain ⟨fr, hr, fth, h1, ht, hR0, hrp'⟩ := hsetup hb
    dsimp only at hs ⊢
    have hrs : 1 / 2 ^ 13 ≤ val (acoshR26 x) := by
      rw [← wa_tiny26]; exact word_ge fr (by norm_num) (by unfold wTiny26 at hs; omega) hrp'
    have hRs : 1 / 8193 ≤ √(val x ^ 2 - 1) := by
      have := (abs_le.1 hr).2; linarith only [this, hrs, hR0]
    have hT1 : 1 ≤ val x + √(val x ^ 2 - 1) := by linarith only [hx0, hR0]
    obtain ⟨f, h⟩ := ln26_mid hI fth h1 ht hT1 (log_ge14 (by linarith only [hx0, hRs]))
    exact ⟨f, p26_ulp h⟩
  · dsimp only at hs; unfold wTiny26 at hs; omega
  · dsimp only
    have hA : 2 ^ 25 ≤ val x := by
      rw [← wa_big]; exact word_ge fx (by norm_num) (by omega) hp
    obtain ⟨f, h⟩ := ln26_big hI fx hA
    have k := acosh_big64 hA
    exact ⟨f, p26_ulp (ln26_close h (k.trans (by
      have := abs_nonneg (Real.arcosh (val x)); linarith only [this])))⟩

/-! ## `atanh_p26` -/

set_option maxRecDepth 8000 in
/-- **`atanh_p26` is within `2^26` ulp**, with no axiom. -/
theorem atanhP26F_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) : AtanhSpec64 (atanhP26F P) 26 := by
  refine atanhS_spec (by norm_num [wTiny26]) (by norm_num [wTiny26]) (fun v hv => ?_)
    (fun a fa h1 h2 => ?_)
  · rw [wTiny26, wa_tiny26, max_eq_left (by norm_num)] at hv
    exact p26_ulp (atanh26_tiny hv)
  have hp : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by omega
  have ha0 : 1 / 2 ^ 13 ≤ val a := by rw [← wa_tiny26]; exact word_ge fa (by norm_num) h1 hp
  have ha1 : val a ≤ 1 - 1 / 2 ^ 53 := by
    rw [← atanh_wa_lt1]
    have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a :=
      Nat.mod_eq_of_lt hp
    have k := word_cmp fa (c := 0x3fefffffffffffff) (by norm_num)
    rw [hm, abs_of_nonneg (le_trans (by norm_num) ha0)] at k
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits a) 0x3fefffffffffffff with h | h
    · exact (k.1 h).le
    · exact (k.2.1 (by omega)).le
  obtain ⟨fq, h1, ht⟩ := atanh26_red fa ha0 ha1
  have hA0 : 0 ≤ val a := le_trans (by norm_num) ha0
  have hA1 : val a < 1 := by linarith only [ha1]
  set T := (1 + val a) / (1 - val a) with hTd
  have hT1 : 1 ≤ T := by rw [hTd, le_div_iff₀ (by linarith only [hA1])]; linarith only [hA0]
  have hLT : val a ≤ Real.log T := log_atanhT_ge hA0 hA1
  obtain ⟨f, h⟩ := ln26_mid hI fq h1 (ht.trans (by linarith only [hT1]))
    hT1 (by linarith only [hLT, ha0])
  have hL0 : 0 < Real.log T := by linarith only [hLT, ha0]
  set r := ln26 P ((d64 wOne26 + a) / (d64 wOne26 - a)) (d64 wOff1024)
  have hr : 2 ^ (-1021 : ℤ) ≤ |val r| := by
    have := abs_sub_abs_le_abs_sub (Real.log T) (val r)
    rw [abs_sub_comm] at this
    rw [abs_of_pos hL0] at h this
    have e : (2 : ℝ) ^ (-1021 : ℤ) ≤ 1 / 2 ^ 14 := by
      rw [show (1 : ℝ) / 2 ^ 14 = 2 ^ (-14 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h14 : 1 / 2 ^ 14 ≤ |val r| := by linarith only [this, h, hLT, ha0]
    exact e.trans h14
  obtain ⟨fm, vm⟩ := half_exact64 f hr
  unfold atanhK26
  refine ⟨fm, p26_ulp ?_⟩
  rw [vm, artanh_half hA0 hA1, ← hTd,
    show val r / 2 - Real.log T / 2 = (val r - Real.log T) / 2 by ring, abs_div, abs_two,
    abs_div, abs_two]
  linarith only [h]

end Mathri.Asinh
