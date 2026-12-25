/-
The kernels on their data (`Mathri.Special.Erfinv.F64.Data`, checked in `Mathri.Special.Erfinv.F64.Cert`) and with
the faithful binary64 logarithm without FMA (`Mathri.Log.F64.Inst.p0NoFma`): what the three
functions use, in units of `u = 2^-53`.

* `cen_err`: `cenK` within `3.4·u·|erf⁻¹ t| + 2^-1075` for `|t| ≤ 1/2`, and `±0` at `±0`;
* `tail_err`: `tail` within `3.95·u·erfc⁻¹ v` for `0 < v ≤ 1/2`, with `erfc⁻¹ v` in `[2/5, 32]`;
* `close_of_rel`, `close32_of_rel`: such a bound in ulps, of the binary64 result and after a last
  rounding to binary32.
-/
module

public import Mathri.Special.Erfinv.F64.Fn
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Log.F64.Inst
public import Mathri.F64.Cvt
import Mathri.Special.Erfinv.F64.Cert
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F32.EFT
import Mathri.F64.Sign
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- The logarithm's program. -/
def logIR : IR.Exp [.f64] .f64 := Log.F64.Inst.p0NoFma.fn.body

/-- The tail on its data. -/
def tail (v : Binary64) : Binary64 := tailF F64.Data.T logIR v

/-- The center on its data. -/
def cen (t : Binary64) : Binary64 := cenK F64.Data.Z t

theorem cen_err {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 2) :
    Fin64 (cen t) ∧ |val (cen t) - erfInv (val t)| ≤ 34 / 10 * u * |erfInv (val t)| + η :=
  cenK_spec F64.Cert.cen_ok ft ht

private theorem eq_of_wordAbs {x : Binary64} (fx : Fin64 x) {c : ℕ} {v : ℝ} (hv : 0 < v)
    (hc : wordAbs c = v) (h52 : 2 ^ 52 ≤ c) (h : val x = v) : x = f64w c := by
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hge
    have := (val_word_sign x fx).2.1 (by omega); linarith only [this, h, hv]
  obtain ⟨a, -, b⟩ := word_cmp fx h52
  rw [hc, h, abs_of_pos hv, Nat.mod_eq_of_lt hs] at a b
  have k : ExecFloat.Binary.toNatBits x = c := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) c with k | k | k
    · exact absurd (a k) (lt_irrefl _)
    · exact k
    · exact absurd (b k) (lt_irrefl _)
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, k]

/-- `cen (±0) = ±0`. -/
theorem cen_zero {t : Binary64} (ft : Fin64 t) (h0 : val t = 0) : cen t = t := by
  have hw := sp64_zero ft h0
  have hlt := toNatBits_lt64 t
  have h1 : cen (d64 0) = d64 0 := by
    apply Configured.Family.toModel_injective; decide +kernel
  have h2 : cen (d64 (2 ^ 63)) = d64 (2 ^ 63) := by
    apply Configured.Family.toModel_injective; decide +kernel
  rcases (by omega : ExecFloat.Binary.toNatBits t = 0 ∨ ExecFloat.Binary.toNatBits t = 2 ^ 63) with h | h
  · have e : t = d64 0 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits t, h]
    rw [e]; exact h1
  · have e : t = d64 (2 ^ 63) := by rw [← ExecFloat.Binary.ofNatBits_toNatBits t, h]
    rw [e]; exact h2

/-- `ulp v ≤ 2^-52·|v| + 2^-1074`. -/
private theorem ulp_le_abs (v : ℝ) : ulp v ≤ 1 / 2 ^ 52 * |v| + 1 / 2 ^ 1074 := by
  have e2 : (2 : ℝ) ^ ((-1021 : ℤ) - 53) = 1 / 2 ^ 1074 := by norm_num
  have hn : 0 ≤ 1 / 2 ^ 52 * |v| := by positivity
  by_cases hv : v = 0
  · subst hv
    have := Model.ulpAt_mono fmt (x := (0 : ℝ)) (y := 2 ^ (-1022 : ℤ))
      (by rw [abs_zero]; exact abs_nonneg _)
    have h2 := ulp_le_of_lt (v := 2 ^ (-1022 : ℤ)) (by positivity) (E := -1021) (by norm_num)
      (by rw [abs_of_pos (by positivity)]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
    rw [e2] at h2
    exact (this.trans h2).trans (by linarith only [hn])
  · obtain ⟨E, h1, h2⟩ := exists_binade hv
    by_cases hE : -1022 ≤ E
    · have h3 := ulp_le_of_lt hv (E := E + 1) (by omega) h2
      have e : (2 : ℝ) ^ (E + 1 - 53) = 1 / 2 ^ 52 * 2 ^ E := by
        rw [show E + 1 - 53 = -52 + E by ring, zpow_add₀ (by norm_num)]; norm_num
      rw [e] at h3
      have h4 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have h5 : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
      linarith only [h3, h4, h5]
    · have h3 := ulp_le_of_lt hv (E := -1021) (by norm_num)
        (h2.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega)))
      rw [e2] at h3; linarith only [h3, hn]

/-- The words of `1` and `1/2` from their values. -/
theorem eq_one {x : Binary64} (fx : Fin64 x) (h : val x = 1) : x = f64w wOne64 :=
  eq_of_wordAbs fx (by norm_num) (by unfold wordAbs wOne64; norm_num) (by unfold wOne64; norm_num) h

theorem eq_half {x : Binary64} (fx : Fin64 x) (h : val x = 1 / 2) : x = f64w 0x3fe0000000000000 :=
  eq_of_wordAbs fx (by norm_num) (by unfold wordAbs; norm_num) (by norm_num) h

theorem erfcInv_le {v : ℝ} (h0 : 1 / 2 ^ 1074 ≤ v) (h1 : v ≤ 1 / 2) : erfcInv v ≤ 33 := by
  have hv : 0 < v := lt_of_lt_of_le (by positivity) h0
  have h := erfInv_lt_natCast (y := 1 - v) (abs_lt.2 ⟨by linarith only [h1], by linarith only [hv]⟩)
    (b := 33) (by norm_num) (by
      have : (1 : ℝ) / 2 ^ (33 ^ 2) < 1 / 2 ^ 1074 :=
        one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))
      linarith only [this, h0])
  unfold erfcInv; push_cast at h; exact h.le

/-- **The tail.** -/
theorem tail_err {v : Binary64} (fv : Fin64 v) (h0 : 0 < val v) (h1 : val v ≤ 1 / 2) :
    Fin64 (tail v) ∧ 2 / 5 ≤ erfcInv (val v) ∧ erfcInv (val v) ≤ 33 ∧
      |val (tail v) - erfcInv (val v)| ≤ 395 / 100 * u * erfcInv (val v) := by
  obtain ⟨fL, eL⟩ := Log.F64.Inst.p0NoFma.sound.1 v fv h0
  rw [show Log.F64.Inst.p0NoFma.p = 0 from rfl, zpow_zero, one_mul] at eL
  set Lf : Binary64 → Binary64 := Log.F64.Inst.p0NoFma.fn.run with hLf
  have hmin : 1 / 2 ^ 1074 ≤ val v := by
    obtain ⟨m, e, hme, -, he⟩ := onGrid_val fv
    have hm : 1 ≤ m := by
      by_contra hle
      have : (m : ℝ) ≤ 0 := by exact_mod_cast (by omega : m ≤ 0)
      have := mul_nonpos_of_nonpos_of_nonneg this (show (0 : ℝ) ≤ 2 ^ e by positivity)
      linarith only [this, h0, hme]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    have h3 : (1 : ℝ) / 2 ^ 1074 = 2 ^ (-1074 : ℤ) := by norm_num
    rw [hme, h3]
    calc _ ≤ 1 * (2 : ℝ) ^ e := by rw [one_mul]; exact h2
      _ ≤ _ := mul_le_mul_of_nonneg_right hm' (by positivity)
  set σ := -Real.log (val v) with hσ
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hσ0 : 69 / 100 ≤ σ := by
    have := Real.log_le_log h0 h1
    rw [one_div, Real.log_inv] at this; linarith only [this, l1, hσ]
  have hσ1 : σ ≤ 750 := by
    have := Real.log_le_log (by positivity) hmin
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this; linarith only [this, l2, hσ]
  have fs : Fin64 (-Lf v) := neg_fin fL
  have hs : |val (-Lf v) - σ| ≤ 1 / 2 ^ 52 * σ + 1 / 2 ^ 1074 := by
    have e : val (-Lf v) - σ = -(val (Lf v) - Real.log (val v)) := by rw [val_neg fL, hσ]; ring
    rw [e, abs_neg]
    have := ulp_le_abs (Real.log (val v))
    rw [show |Real.log (val v)| = σ by rw [hσ, ← abs_neg, abs_of_pos (by linarith only [hσ0, hσ])]] at this
    exact eL.trans this
  have hsm : (1 : ℝ) / 2 ^ 52 * σ + 1 / 2 ^ 1074 ≤ 1 / 2 ^ 40 := by
    have : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 200 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [this, hσ1]
  obtain ⟨a, b⟩ := abs_le.1 (hs.trans hsm)
  have hs0 : 11 / 16 ≤ val (-Lf v) := by linarith only [a, hσ0]
  have hs1 : val (-Lf v) < 1024 := by linarith only [b, hσ1]
  obtain ⟨i0, i1, hi⟩ := rowI_spec fs hs0 hs1
  obtain ⟨e, he, hA⟩ := F64.Cert.rows _ i0 i1
  have h := tailR_spec he hA fs (by linarith only [hs0]) hs1 hi hs
  have hev : Real.exp (-σ) = val v := by rw [hσ, neg_neg, Real.exp_log h0]
  rw [hev] at h
  have hm : tail v = tailR F64.Data.T (rowI (-Lf v)) (-Lf v) :=
    tailF_eq (by decide +kernel) (Lf := Lf) (fun _ => rfl) v i0 i1
  rw [hm]
  exact ⟨h.1, h.2.1, erfcInv_le hmin h1, h.2.2⟩

/-- `|erfc⁻¹ v| ≤ 33` at every binary64 of `(0, 2)`. -/
theorem erfcInv_abs_le {v : Binary64} (fv : Fin64 v) (h0 : 0 < val v) (h2 : val v < 2) :
    |erfcInv (val v)| ≤ 33 := by
  rcases le_total (val v) (1 / 2) with h | h
  · obtain ⟨-, a, b, -⟩ := tail_err fv h0 h
    rw [abs_of_pos (by linarith only [a])]; exact b
  rcases le_total (val v) (3 / 2) with h' | h'
  · exact (erfInv_abs_lt (by rw [abs_le]; constructor <;> linarith only [h, h'])).trans (by norm_num)
  · -- `2 - v` is a multiple of `2^-53`
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fv) (-1) (by
      rw [abs_of_pos h0]; norm_num; exact h)
    have h3 : (1 : ℝ) ≤ 2 ^ 54 - n := by
      have h4 : (n : ℝ) < 2 ^ 54 := by
        have : (n : ℝ) = val v * 2 ^ 53 := by rw [hn]; norm_num; ring
        rw [this]; linarith only [h2]
      have h5 : n < 2 ^ 54 := by exact_mod_cast h4
      exact_mod_cast (by omega : (1 : ℤ) ≤ 2 ^ 54 - n)
    have h6 : 1 / 2 ^ 53 ≤ 2 - val v := by
      have : (n : ℝ) = val v * 2 ^ 53 := by rw [hn]; norm_num; ring
      rw [this] at h3; linarith only [h3]
    have h7 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 53 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h8 := erfcInv_le (h7.trans h6) (by linarith only [h'])
    have h9 : 0 ≤ erfcInv (2 - val v) := by
      unfold erfcInv
      rw [le_erfInv_iff (abs_lt.2 ⟨by linarith only [h'], by linarith only [h2]⟩), erf_zero]
      linarith only [h']
    rw [erfcInv_two_sub h0 h2] at h8 h9
    rw [abs_le]; constructor <;> linarith only [h8, h9]

/-- `|erf⁻¹ t| ≤ 33` at every binary64 of `(-1, 1)`. -/
theorem erfInv_abs_le {t : Binary64} (ft : Fin64 t) (h : |val t| < 1) : |erfInv (val t)| ≤ 33 := by
  rcases le_total |val t| (1 / 2) with h' | h'
  · exact (erfInv_abs_lt h').trans (by norm_num)
  · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val ft) (-1) (by norm_num; exact h')
    have e : |(n : ℝ)| = |val t| * 2 ^ 53 := by
      rw [hn, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ ((-1 : ℤ) - 52) by positivity)]; norm_num; ring
    have h3 : (1 : ℝ) ≤ 2 ^ 53 - |(n : ℝ)| := by
      have h4 : |(n : ℝ)| < 2 ^ 53 := by rw [e]; linarith only [h]
      have h5 : |n| < 2 ^ 53 := by exact_mod_cast h4
      exact_mod_cast (by omega : (1 : ℤ) ≤ 2 ^ 53 - |n|)
    have h6 : 1 / 2 ^ 53 ≤ 1 - |val t| := by rw [e] at h3; linarith only [h3]
    have h7 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 53 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h8 := erfcInv_le (h7.trans h6) (by linarith only [h'])
    have h9 : erfcInv (1 - |val t|) = erfInv |val t| := by unfold erfcInv; rw [sub_sub_cancel]
    have h10 : 0 ≤ erfInv |val t| := by
      rw [le_erfInv_iff (by rw [abs_abs]; exact h), erf_zero]; exact abs_nonneg _
    rw [h9] at h8
    rcases le_total 0 (val t) with k | k
    · rw [abs_of_nonneg k] at h8 h10; rw [abs_of_nonneg h10]; exact h8
    · rw [abs_of_nonpos k, erfInv_neg h] at h8 h10
      rw [abs_le]; constructor <;> linarith only [h8, h10]

/-! ## Ulps -/

theorem ulp_ge_u (y : ℝ) : u * |y| ≤ ulp y := ulp_ge y

/-- `3.95·u` relatively is within 4 ulp. -/
theorem close_tail {z y : ℝ} (h : |z - y| ≤ 395 / 100 * u * |y|) : |z - y| ≤ 2 ^ (2 : ℤ) * ulp y := by
  have a := ulp_ge_u y
  have b := (mul_nonneg (show (0 : ℝ) ≤ u by positivity) (abs_nonneg y)).trans a
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  generalize u = U at h a
  linarith only [h, a, b]

/-- `3.4·u` relatively and `2^-1075` are within 4 ulp. -/
theorem close_cen {z y : ℝ} (h : |z - y| ≤ 34 / 10 * u * |y| + η) : |z - y| ≤ 2 ^ (2 : ℤ) * ulp y := by
  have a := ulp_ge_u y
  have b : 2 * η ≤ ulp y := by
    have := ulp64_ge_min y
    rwa [show (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) by
      rw [← zpow_one_add₀ (by norm_num)]; norm_num] at this
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  have c : 0 ≤ ulp y := (mul_nonneg (show (0 : ℝ) ≤ u by positivity) (abs_nonneg y)).trans a
  generalize u = U at h a
  generalize η = H at h b
  linarith only [h, a, b, c]

/-- `2^p` binary64 ulp, `p ≤ 3`, become one binary32 ulp after the last rounding. -/
theorem close32 {z : Binary64} {y : ℝ} {p : ℤ} (hp : p ≤ 3) (fz : Fin64 z) (hy : |y| ≤ 100)
    (h : |val z - y| ≤ 2 ^ p * ulp y) :
    F32.Fin32 (rndF z) ∧ |F32.val (rndF z) - y| ≤ 2 ^ (0 : ℤ) * F32.ulp y := by
  have h8 : (2 : ℝ) ^ p ≤ 8 := by
    calc (2 : ℝ) ^ p ≤ 2 ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp
      _ = 8 := by norm_num
  have hu := ulp_le_abs y
  have hu0 : 0 ≤ ulp y := (mul_nonneg (show (0 : ℝ) ≤ u by positivity) (abs_nonneg y)).trans (ulp_ge_u y)
  have h1 : |val z - y| ≤ 8 * (1 / 2 ^ 52 * |y| + 1 / 2 ^ 1074) :=
    h.trans (mul_le_mul h8 hu hu0 (by norm_num))
  have t : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨c, hc, hcu, hcs, -⟩ := F32.ulp_spec y
  have g1 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp y := by
    rw [hcu]; exact zpow_le_zpow_right₀ (by norm_num) hc
  have g2 : |y| ≤ 2 ^ 24 * F32.ulp y := by
    rw [hcu]; refine hcs.le.trans (le_of_eq ?_)
    rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
  have g1' : (1 : ℝ) / 2 ^ 149 ≤ F32.ulp y := by
    rwa [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at g1
  have hz : |val z| ≤ 2 ^ (127 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val z) y
    have b : (200 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, h1, hy, t, b]
  obtain ⟨fr, vr⟩ := rnd_spec fz hz
  refine ⟨fr, ?_⟩
  rw [vr, zpow_zero, one_mul]
  refine F32.faithful_of_le le_rfl ?_
  linarith only [h1, g1', g2, t, (by norm_num : (8 : ℝ) * (1 / 2 ^ 200) ≤ 1 / 4 * (1 / 2 ^ 149))]

end Mathri.Special.Erfinv
