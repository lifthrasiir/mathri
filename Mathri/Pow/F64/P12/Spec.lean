/-
The binary64 powers within `2^12` ulp (`Mathri.Pow.pqMagW`), with no axiom.

* `pq_log`: `L` is within `2^-51·|log2 a| + 2^-1072` of `log2 a`: `log2_p1`'s fast path is within
  2 ulp, and below `2^-1022`, where `|log2 a| > 1022`, the subtraction of `52` adds half an ulp.
* `pq_t`: for `|y| < 2^64`, `t = RN(y·L)` is within `5.001u·|X| + 2^-1000` of `X = y·log2 a`.
* `pq_exp`: `exp2_p1` (within 2 ulp) on such a `t` is within `2^12` ulp of `2^X`: the exponent's
  error, `|X|·5.001u ≤ 1081·5.001u` below the overflow threshold, costs `2^X·(2^(5407u) - 1)`, less
  than `3748` ulp, and the 2 ulp of `exp2_p1` at `2^t` at most `6` ulp of `2^X`. From `t = 1024` on,
  `X ≥ 1024 - 5122u`, and `+∞` is within `2^12` ulp of `2^X`.

From `|y| = 2^64` on the core is p0's (`pd_big`), and `pown` with `|n| > 2^53` runs p0's core.
-/
module

public import Mathri.Pow.F64.P12.Fn
public import Mathri.Pow.Spec
public import Mathri.Exp2.Spec
public import Mathri.Log2.F64.P1.Kernel
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.P0.SpecN
import Mathri.Pow.F64.Big
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Kernel
import Mathri.Pow.F64.CoreN
import Mathri.Pow.F64.Split
public import Mathri.Pow.F64.ShellR
public import Mathri.Pow.F64.ShellN
import Mathri.Log2.F64.P1.Core
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Spec
import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.Log2 (LQ64Words LQ64Inst L64Words L64Inst lq64Fast l64Pre wMinN w2p52)
open Mathri.Exp2 (E64Words E64Inst Exp2Spec64)

set_option exponentiation.threshold 2000

/-! ## ulp -/

/-- `ulp v ≤ 2^-52·|v|` for a normal `v`. -/
private theorem ulp_le_rel64 {v : ℝ} (hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) :
    F64.ulp v ≤ 2 ^ (-52 : ℤ) * |v| := by
  have hv0 : v ≠ 0 := by
    intro h; rw [h, abs_zero] at hv; exact absurd hv (not_le.2 (by positivity))
  unfold F64.ulp Model.ulpAt
  rw [Formats.Flocq.ulp.of_ne_zero _ _ _ hv0]
  unfold cexp Model.fexpOf fltExp
  have hm := abs_lt_bpow_magnitude binaryRadix v
  have hm1 := bpow_magnitude_sub_one_le binaryRadix v hv0
  set M := magnitude binaryRadix v
  simp only [bpow, binaryRadix, Radix.toReal, fmt_frac, fmt_minSub] at hm hm1 ⊢
  push_cast at hm hm1 ⊢
  have hM : -1022 < M := by
    have := hv.trans_lt hm
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  rw [max_eq_left (by omega), show M - 53 = -52 + (M - 1) by ring, zpow_add₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left hm1 (by positivity)

/-- `ulp v ≤ 2^-52·|v| + 2^-1074`. -/
theorem ulp_le_abs64 (v : ℝ) : F64.ulp v ≤ 1 / 2 ^ 52 * |v| + 1 / 2 ^ 1074 := by
  have e1 : (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 := by norm_num
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|
  · have := ulp_le_rel64 h; rw [e1] at this; linarith only [this, show (0 : ℝ) < 1 / 2 ^ 1074 by positivity]
  · push Not at h
    have hn : 0 ≤ 1 / 2 ^ 52 * |v| := by positivity
    by_cases hv : v = 0
    · subst hv
      have : F64.ulp 0 = 1 / 2 ^ 1074 := by
        unfold F64.ulp; rw [Model.ulpAt_zero, fmt_minSub, bpow_two]; norm_num
      rw [this]; linarith only [hn]
    · have := ulp_le_of_lt hv (E := -1021) (by norm_num)
        (h.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
      have e2 : (2 : ℝ) ^ ((-1021 : ℤ) - 53) = 1 / 2 ^ 1074 := by norm_num
      rw [e2] at this; linarith only [this, hn]

/-! ## Close64 -/

/-- `Close64` at a larger `p`. -/
theorem close64_mono {z : Binary64} {r : ℝ} {m n : ℤ} (h : Close64 z r m) (hmn : m ≤ n) :
    Close64 z r n := by
  have hu : 0 ≤ ulp r := le_trans (two_zpow_pos _).le (ulp64_ge_min _)
  have hp : (2 : ℝ) ^ m * ulp r ≤ 2 ^ n * ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · exact Or.inl ⟨hf, hb.trans hp⟩
  · exact Or.inr ⟨hi, by linarith only [hb, hp]⟩

/-- `|z|` keeps `Close64` to a positive value. -/
theorem close64_absP {z : Binary64} {r : ℝ} {p : ℤ} (hr : 0 < r) (h : Close64 z r p) :
    Close64 (ofW64 (word64 z &&& 0x7fffffffffffffff#64)) r p := by
  rw [ofW64_ax]
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · refine Or.inl ⟨abs_fin hf, ?_⟩
    rw [val_abs hf]
    refine le_trans ?_ hb
    have := abs_abs_sub_abs_le_abs_sub (val z) r
    rwa [abs_of_pos hr] at this
  · refine Or.inr ⟨?_, hb⟩
    rw [hi]
    unfold infOf64
    rw [ite_eq_right (not_lt.2 hr.le)]
    apply Configured.Family.toModel_injective
    decide

/-! ## The power of two -/

/-- `|X| ≤ 1081` and `2^t` against `2^X`, for `t` in `(-1080, 1024)`. -/
private theorem pq_mid {t X : ℝ} (hX : |t - X| ≤ 5001 / 1000 / 2 ^ 53 * |X| + 1 / 2 ^ 1000)
    (h1 : -1080 < t) (h2 : t < 1024) :
    |(2 : ℝ) ^ t - 2 ^ X| ≤ 3748 / 2 ^ 53 * 2 ^ X ∧ (2 : ℝ) ^ t ≤ 2 ^ X * (1 + 1 / 2 ^ 40) := by
  have hXb : |X| ≤ 1081 := by
    have := abs_sub_abs_le_abs_sub X t
    rw [abs_sub_comm X t] at this
    have ht : |t| ≤ 1080 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
    linarith only [this, hX, ht, abs_nonneg X]
  set d := t - X with hd
  have hdb : |d| ≤ 5407 / 2 ^ 53 := by linarith only [hX, hXb]
  have hL1 : Real.log 2 < 6931472 / 10000000 := by
    have := Real.log_two_lt_d9; linarith only [this]
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsm := two_rpow_small (a := d) (hdb.trans (by norm_num))
  have hdl : |d * Real.log 2| ≤ 5407 / 2 ^ 53 * (6931472 / 10000000) := by
    rw [abs_mul, abs_of_pos hL0]
    exact mul_le_mul hdb hL1.le hL0.le (by norm_num)
  have hsq : (d * Real.log 2) ^ 2 ≤ 1 / 2 ^ 70 := by
    rw [← sq_abs]
    have h1 : |d * Real.log 2| ≤ 1 / 2 ^ 35 := hdl.trans (by norm_num)
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2; norm_num at this ⊢; linarith only [this]
  have hq : |(2 : ℝ) ^ d - 1| ≤ 3748 / 2 ^ 53 := by
    have e : (2 : ℝ) ^ d - 1 = ((2 : ℝ) ^ d - (1 + d * Real.log 2)) + d * Real.log 2 := by ring
    rw [e]
    have := abs_add_le ((2 : ℝ) ^ d - (1 + d * Real.log 2)) (d * Real.log 2)
    linarith only [this, hsm, hsq, hdl]
  have hP := Mathri.Real.two_rpow_pos X
  have et : (2 : ℝ) ^ t = 2 ^ X * 2 ^ d := by
    rw [← Mathri.Real.two_rpow_add]; congr 1; rw [hd]; ring
  refine ⟨?_, ?_⟩
  · rw [et, show (2 : ℝ) ^ X * 2 ^ d - 2 ^ X = 2 ^ X * (2 ^ d - 1) by ring, abs_mul,
      abs_of_pos hP, mul_comm (3748 / 2 ^ 53 : ℝ)]
    exact mul_le_mul_of_nonneg_left hq hP.le
  · rw [et]
    apply mul_le_mul_of_nonneg_left _ hP.le
    have := (abs_le.1 hq).2; linarith only [this]

set_option maxRecDepth 10000 in
/-- **The power of two**: an `exp2` within 2 ulp on a `t` within `5.001u·|X| + 2^-1000` of `X` is
within `2^12` ulp of `2^X`. -/
theorem pq_exp {e : Binary64 → Binary64} (he : Exp2Spec64 e 1) {t : Binary64} (ft : Fin64 t)
    {X : ℝ} (hX : |val t - X| ≤ 5001 / 1000 / 2 ^ 53 * |X| + 1 / 2 ^ 1000) :
    Close64 (e t) ((2 : ℝ) ^ X) 12 := by
  obtain ⟨hmain, hhi, -, -, -, -⟩ := he
  have hr0 := Mathri.Real.two_rpow_pos X
  have hge := ulp_ge ((2 : ℝ) ^ X)
  rw [abs_of_pos hr0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hge
  have hmin := ulp64_ge_min ((2 : ℝ) ^ X)
  rw [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by norm_num] at hmin
  have h12 : (2 : ℝ) ^ (12 : ℤ) = 4096 := by norm_num
  by_cases c1 : 1024 ≤ val t
  · -- `+∞`
    rw [hhi t ft c1]
    refine Or.inr ⟨?_, ?_⟩
    · unfold infOf64; rw [ite_eq_right (not_lt.2 hr0.le)]; rfl
    · rw [abs_of_pos hr0, max64_def, h12]
      have hu0 : 0 ≤ ulp ((2 : ℝ) ^ X) := le_trans (by positivity) hmin
      by_cases hX4 : 1024 ≤ X
      · have h1 := Mathri.Real.two_rpow_le hX4
        have h2 : (2 : ℝ) ^ (1024 : ℝ) = 2 ^ 1024 := by norm_cast
        have h3 : (0 : ℝ) < 2 ^ 971 := by positivity
        linarith only [h1, h2, h3, hu0]
      push Not at hX4
      have hX0 : 0 ≤ X := by
        by_contra hn; push Not at hn
        rw [abs_of_neg hn] at hX
        have h1 := (abs_le.1 hX).2
        have h2 : (5001 / 1000 / 2 ^ 53 : ℝ) * -X ≤ 1 / 2 * -X :=
          mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hn])
        linarith only [h1, h2, c1, hn]
      rw [abs_of_nonneg hX0] at hX
      set d := 1024 - X with hd
      have hd0 : 0 ≤ d := by linarith only [hX4]
      have hdb : d ≤ 5122 / 2 ^ 53 := by
        have h1 := (abs_le.1 hX).2
        have h2 : (5001 / 1000 / 2 ^ 53 : ℝ) * X ≤ 5001 / 1000 / 2 ^ 53 * 1024 :=
          mul_le_mul_of_nonneg_left hX4.le (by norm_num)
        rw [hd]; linarith only [h1, h2, c1]
      -- `2^X ≥ 2^1024·(1 - d·log 2)`
      have hL1 : Real.log 2 < 6931472 / 10000000 := by
        have := Real.log_two_lt_d9; linarith only [this]
      have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hexp : 1 - d * Real.log 2 ≤ (2 : ℝ) ^ (-d) := by
        rw [Mathri.Real.two_rpow_eq]
        have := Real.add_one_le_exp (-d * Real.log 2)
        linarith only [this]
      have eX : (2 : ℝ) ^ X = 2 ^ (1024 : ℝ) * 2 ^ (-d) := by
        rw [← Mathri.Real.two_rpow_add]; congr 1; rw [hd]; ring
      have h2 : (2 : ℝ) ^ (1024 : ℝ) = 2 ^ 1024 := by norm_cast
      rw [h2] at eX
      have hdl : d * Real.log 2 ≤ 5122 / 2 ^ 53 * (6931472 / 10000000) :=
        mul_le_mul hdb hL1.le hL0.le (by norm_num)
      have hXlo : (2 : ℝ) ^ 1024 * (1 - 5122 / 2 ^ 53 * (6931472 / 10000000)) ≤ 2 ^ X := by
        rw [eX]; apply mul_le_mul_of_nonneg_left _ (by positivity); linarith only [hexp, hdl]
      -- `ulp(2^X) ≥ 2^971`
      have hX23 : (2 : ℝ) ^ (1023 : ℤ) ≤ |(2 : ℝ) ^ X| := by
        rw [abs_of_pos hr0, ← Mathri.Real.two_rpow_int]
        exact Mathri.Real.two_rpow_le (by push_cast; linarith only [hdb, hd])
      have hu := ulp_ge_pow hX23
      rw [show (1023 : ℤ) - 52 = 971 by norm_num] at hu
      have e971 : (2 : ℝ) ^ (971 : ℤ) = 2 ^ 971 := by norm_cast
      rw [e971] at hu
      have : (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ 971 := by norm_num
      nlinarith [show (0 : ℝ) < 2 ^ 971 by positivity]
  push Not at c1
  obtain ⟨fe, hb⟩ := hmain t ft c1
  rw [show (2 : ℝ) ^ (1 : ℤ) = 2 by norm_num] at hb
  refine Or.inl ⟨fe, ?_⟩
  rw [h12]
  have hut := ulp_le_abs64 ((2 : ℝ) ^ val t)
  rw [abs_of_pos (Mathri.Real.two_rpow_pos _)] at hut
  by_cases c2 : -1080 < val t
  · obtain ⟨hm, hup⟩ := pq_mid hX c2 c1
    have := abs_sub_le (val (e t)) ((2 : ℝ) ^ val t) ((2 : ℝ) ^ X)
    have h1 : 1 / 2 ^ 52 * (2 : ℝ) ^ val t ≤ 1 / 2 ^ 52 * (2 ^ X * (1 + 1 / 2 ^ 40)) :=
      mul_le_mul_of_nonneg_left hup (by norm_num)
    nlinarith
  · push Not at c2
    -- `X ≤ -1079`
    have hXn : X ≤ -1079 := by
      by_contra hn; push Not at hn
      rcases le_or_gt 0 X with h0 | h0
      · rw [abs_of_nonneg h0] at hX
        have := (abs_le.1 hX).1
        nlinarith
      · rw [abs_of_neg h0] at hX
        have := (abs_le.1 hX).1
        nlinarith
    have hpX : (2 : ℝ) ^ X ≤ 1 / 2 ^ 1079 := by
      have := Mathri.Real.two_rpow_le hXn
      rw [show (2 : ℝ) ^ (-1079 : ℝ) = 1 / 2 ^ 1079 by
        rw [Real.rpow_neg (by norm_num)]; norm_num] at this
      exact this
    have hpt : (2 : ℝ) ^ val t ≤ 1 / 2 ^ 1080 := by
      have := Mathri.Real.two_rpow_le c2
      rw [show (2 : ℝ) ^ (-1080 : ℝ) = 1 / 2 ^ 1080 by
        rw [Real.rpow_neg (by norm_num)]; norm_num] at this
      exact this
    have := abs_sub_le (val (e t)) ((2 : ℝ) ^ val t) ((2 : ℝ) ^ X)
    have h2 : |(2 : ℝ) ^ val t - 2 ^ X| ≤ 2 ^ val t + 2 ^ X := by
      have := abs_sub ((2 : ℝ) ^ val t) (2 ^ X)
      rw [abs_of_pos (Mathri.Real.two_rpow_pos _), abs_of_pos hr0] at this; exact this
    have hu0 : 0 ≤ ulp ((2 : ℝ) ^ X) := le_trans (by positivity) hmin
    linarith

end Mathri.Pow
