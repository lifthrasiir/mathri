/-
`sincpif` from a binary64 `sinpi` within `2^p` ulp, `p ≤ 9`, whose body the program calls (`spfFn`): `1`
below `|x| < 2^-16`, then `rnd(sinpi(X)/RN(π·X))` with `X = x` in binary64. The numerator and the
denominator are within `2^-43` relatively, the quotient within `2^-40`, and the one binary32 rounding makes
the result faithful (`spfFn_spec`); at a nonzero integer the numerator is a zero. It has an FMA only where
`sinpi` has.
-/
module

public import Mathri.Special.Sincpi.Spec
public import Mathri.Pi.Spec
public import Mathri.Special.F32.WideShell
public import Mathri.Special.F64.CallD
import Mathri.Special.Sinc.Real
import Mathri.Special.Real.RelErr
import Mathri.F32.Class
import Mathri.F64.Class
import Mathri.F64.Bits
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sincpi.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `rnd(sinpi(X)/RN(X·π))` in the context `[X, …]`, `sinpi` the program `s` as the C function
`cn`. -/
def spfK (cn : String) (s : Fn1D) : Exp [.f64, .u32, .f32] .f32 :=
  .rnd (.div64 (callD cn s (v# 0)) (.mul64 (v# 0) (.f64 0x400921fb54442d18)))

/-- The program. -/
def spfFn (name cn : String) (s : Fn1D) : Fn1 :=
  ⟨name, F32.wideIR (0x37800000#32) (0x3f800000#32) (0#32) (spfK cn s)⟩

theorem spfFn_run (name cn : String) (s : Fn1D) :
    (spfFn name cn s).run = F32.wideF (0x37800000#32) (0x3f800000#32) (0#32)
      (fun _ X _ => rndF (s.run X / (X * d64 0x400921fb54442d18))) :=
  F32.wideIR_run _ _ _ _ _ _ fun _ _ _ => rfl

theorem thr : F32.wordAbs32 (0x37800000#32).toNat = 1 / 2 ^ 16 := by
  rw [show (0x37800000#32).toNat = 0x37800000 from rfl, F32.wordAbs32]; norm_num

/-- `1` is within an ulp of a `v` within `2^-30` of it. -/
theorem one_p0 {v : ℝ} (h : |1 - v| ≤ 1 / 2 ^ 30) :
    F32.Fin32 one32 ∧ |F32.val one32 - v| ≤ 2 ^ (0 : ℤ) * F32.ulp v := by
  obtain ⟨f, e⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [one32, e, zpow_zero, one_mul]
  push_cast
  have h1 := F32.ulp_ge v
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
  have h2 := (abs_le.1 h).2
  have h3 := le_abs_self v
  norm_num at h h1 h2 ⊢
  linarith only [h, h1, h2, h3]

/-- `sinpi` within `2^-43` relatively, and `0` at the integers. -/
theorem num_err {s : Binary64 → Binary64} {p : ℤ} (hs : Pi.SinPiSpec64 s (some p)) (hp : p ≤ 9)
    {X : Binary64} (fX : Fin64 X) :
    Fin64 (s X) ∧ |val (s X) - Real.sin (Real.pi * val X)| ≤
      1 / 2 ^ 43 * |Real.sin (Real.pi * val X)| + 1 / 2 ^ 1000 ∧
      ∀ n : ℤ, val X = n → val (s X) = 0 := by
  by_cases h : ∃ n : ℤ, val X = n
  · obtain ⟨n, hn⟩ := h
    have hw := hs.2.1 X fX n hn
    have hm : ExecFloat.Binary.toNatBits (s X) % 2 ^ 63 = 0 := by
      rw [hw]; unfold Pi.zeroOf64; omega
    obtain ⟨f, h0⟩ := zero_of_magword hm
    refine ⟨f, ?_, fun _ _ => h0⟩
    rw [h0, hn, mul_comm, Real.sin_int_mul_pi]
    norm_num
  · obtain ⟨f, h1⟩ := hs.1 X fX (fun n hn => h ⟨n, hn⟩)
    exact ⟨f, rel_of_ulp hp h1, fun n hn => absurd ⟨n, hn⟩ h⟩

/-- `RN(X·π)`, of a finite `2^-16 ≤ |X| < 2^128`. -/
theorem den_err {X : Binary64} (fX : Fin64 X) (h : 1 / 2 ^ 16 ≤ |val X|) (hM : |val X| < 2 ^ 128) :
    Fin64 (X * d64 0x400921fb54442d18) ∧ |val (X * d64 0x400921fb54442d18) - Real.pi * val X| ≤
      1 / 2 ^ 43 * |Real.pi * val X| := by
  obtain ⟨fp, ep⟩ := of_decodes (w := 0x400921fb54442d18) (q := 884279719003555 / 281474976710656)
    (by decide +kernel)
  push_cast at ep
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hpi := Real.pi_pos
  have hX := abs_nonneg (val X)
  have hd : |val (d64 0x400921fb54442d18) - Real.pi| ≤ 1 / 2 ^ 50 := by
    rw [ep, abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]
  have hpp : |val (d64 0x400921fb54442d18)| ≤ 4 := by rw [ep]; norm_num [abs_le]
  have f : Fin64 (X * d64 0x400921fb54442d18) := mul_fin fX fp (by
    rw [abs_mul]
    calc |val X| * |val (d64 0x400921fb54442d18)| ≤ 2 ^ 128 * 4 := by gcongr
      _ = 2 ^ (130 : ℤ) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  refine ⟨f, ?_⟩
  rw [mul_val f]
  have h3 := rn64 (val X * val (d64 0x400921fb54442d18))
  have h4 := abs_sub_le (Model.roundAt fmt (val X * val (d64 0x400921fb54442d18)))
    (val X * val (d64 0x400921fb54442d18)) (Real.pi * val X)
  have h5 : |val X * val (d64 0x400921fb54442d18) - Real.pi * val X| ≤ |val X| * (1 / 2 ^ 50) := by
    rw [show val X * val (d64 0x400921fb54442d18) - Real.pi * val X =
      val X * (val (d64 0x400921fb54442d18) - Real.pi) by ring, abs_mul]
    gcongr
  have h6 : |val X * val (d64 0x400921fb54442d18)| ≤ |val X| * 4 := by rw [abs_mul]; gcongr
  have h7 : 3 * |val X| ≤ |Real.pi * val X| := by
    rw [abs_mul, abs_of_pos hpi]
    have := Real.pi_gt_three
    gcongr
  have b1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 := by
    apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  generalize (1 : ℝ) / 2 ^ 1000 = β at *
  have b2 : (1 : ℝ) / 2 ^ 80 = 1 / 2 ^ 64 * (1 / 2 ^ 16) := by norm_num
  have h8 : (1 : ℝ) / 2 ^ 64 * (1 / 2 ^ 16) ≤ 1 / 2 ^ 64 * |val X| := by gcongr
  linarith only [h3, h4, h5, h6, h7, h8, b1, b2, hX]

/-- **The kernel**, for a finite `2^-16 ≤ |X| < 2^128`. -/
theorem spf_core {s : Binary64 → Binary64} {p : ℤ} (hs : Pi.SinPiSpec64 s (some p)) (hp : p ≤ 9)
    {X : Binary64} (fX : Fin64 X) (h : 1 / 2 ^ 16 ≤ |val X|) (hM : |val X| < 2 ^ 128) :
    (F32.Fin32 (rndF (s X / (X * d64 0x400921fb54442d18))) ∧
      |F32.val (rndF (s X / (X * d64 0x400921fb54442d18))) - sincpiR (val X)| ≤
        2 ^ (0 : ℤ) * F32.ulp (sincpiR (val X))) ∧
    ∀ n : ℤ, val X = n → F32.val (rndF (s X / (X * d64 0x400921fb54442d18))) = 0 := by
  obtain ⟨fS, hS, hz⟩ := num_err hs hp fX
  obtain ⟨fD, hD⟩ := den_err fX h hM
  have hX0 : val X ≠ 0 := by
    intro h0; rw [h0, abs_zero] at h; norm_num at h
  have hpi := Real.pi_gt_three
  have hd : 1 / 2 ^ 16 ≤ |Real.pi * val X| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have h0 := abs_nonneg (val X)
    have : 1 * |val X| ≤ Real.pi * |val X| := by gcongr; linarith only [hpi]
    linarith only [this, h]
  obtain ⟨hD0, h2⟩ := Mathri.Real.quot_err (by positivity) (by norm_num) (by positivity)
    (by positivity) hd hS hD
  have hdef : sincpiR (val X) = Real.sin (Real.pi * val X) / (Real.pi * val X) :=
    Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hX0)
  have hv : |sincpiR (val X)| ≤ 1 := Real.abs_sinc_le_one _
  rw [← hdef] at h2
  set v := sincpiR (val X)
  set D := X * d64 0x400921fb54442d18
  set q := val (s X) / val D with hqd
  have b1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 240 := by
    apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have rn : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 := rn64
  have e1 : 2 * (1 / 2 ^ 1000 : ℝ) / (1 / 2 ^ 16) = 131072 * (1 / 2 ^ 1000) := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [e1] at h2
  generalize (1 : ℝ) / 2 ^ 1000 = β at *
  have b2 : (2 : ℝ) ^ 20 * (1 / 2 ^ 240) ≤ 1 / 2 ^ 200 := by norm_num
  have b3 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 4 := by norm_num
  have v0 := abs_nonneg v
  have hq : |q| ≤ 2 * |v| + 131072 * β := by
    have := abs_sub_abs_le_abs_sub q v
    linarith only [this, h2, v0]
  have fq : Fin64 (s X / D) := div_fin fS fD hD0 (by
    have : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      calc (4 : ℝ) = 2 ^ (2 : ℤ) := by norm_num
        _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, hq, hv, b1, b2, b3, b0])
  have h5 : |val (s X / D) - v| ≤ 1 / 2 ^ 40 * |v| + 262144 * β := by
    rw [div_val fD fq]
    have h4 := rn q
    have := abs_sub_le (Model.roundAt fmt q) q v
    linarith only [this, h4, h2, hq, v0, b0]
  refine ⟨rnd_p0 fq ?_ ?_, fun n hn => ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (s X / D)) v
    linarith only [this, h5, hv, v0, b0, b1, b2, b3, show (4 : ℝ) ≤ 2 ^ (127 : ℤ) by norm_num]
  · linarith only [h5, b0, b1, b2, v0]
  · refine (rnd_zero fq ?_).2
    rw [div_val fD fq, hz n hn, zero_div]
    exact roundAt_of_onGrid onGrid_zero

/-- **`sincpif` within an ulp** on every finite input. -/
theorem spfFn_spec {s : Fn1D} {p : ℤ} (hs : Pi.SinPiSpec64 s.run (some p)) (hp : p ≤ 9)
    (name cn : String) : SincpiSpec32 (spfFn name cn s).run 0 := by
  have ht : 2 ^ 23 ≤ (0x37800000#32).toNat := by decide
  have ht' : (0x37800000#32).toNat ≤ 0x7f800000 := by decide
  have hM : ∀ x : Binary32, F32.Fin32 x → |val (extF x)| < 2 ^ 128 := fun x hx => by
    rw [(ext_spec hx).2]; exact_mod_cast F32.abs_val_lt x hx
  rw [spfFn_run]
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, (F32.wideF_inf ht').1, (F32.wideF_inf ht').2,
    fun x hx n hn hv => ?_, fun x hx => F32.wideF_nan ht' hx⟩
  · rcases lt_or_ge |F32.val x| (F32.wordAbs32 (0x37800000#32).toNat) with h | h
    · rw [F32.wideF_small ht hx h]
      rw [thr] at h
      have h4 := Real.pi_lt_four
      have h5 : |Real.pi * F32.val x| ≤ 13 / 4 * (1 / 2 ^ 16) := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        have := Real.pi_lt_d2
        gcongr; linarith only [this]
      refine one_p0 ((Sinc.sinc_small (h5.trans (by norm_num))).trans ?_)
      rw [← sq_abs]
      have := mul_self_le_mul_self (abs_nonneg _) h5
      norm_num at this ⊢
      linarith only [this]
    · rw [F32.wideF_fin ht hx h]
      obtain ⟨fX, eX⟩ := ext_spec hx
      rw [thr, ← eX] at h
      rw [← eX]
      exact (spf_core hs hp fX h (hM x hx)).1
  · refine F32.wideF_small ht hx ?_
    rw [h0, abs_zero, thr]; positivity
  · have h : F32.wordAbs32 (0x37800000#32).toNat ≤ |F32.val x| := by
      rw [thr, hv]
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      exact le_trans (by norm_num) this
    rw [F32.wideF_fin ht hx h]
    obtain ⟨fX, eX⟩ := ext_spec hx
    rw [thr, ← eX] at h
    exact (spf_core hs hp fX h (hM x hx)).2 n (by rw [eX, hv])

end Mathri.Special.Sincpi.F32
