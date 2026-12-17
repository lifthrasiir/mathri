/-
The binary64 `exp10`'s `p0` (`Mathri.Exp10.e10F64`) is faithful (`e10F64_spec`).

The shell of `exp2` (`Mathri.Exp2.e64ShellG`) runs with the words of `exp10`'s ends: the least
binary64 above `1024·log10 2`, and that above `1075·log10 2` (negated). Below the first,
`x·log2 10 ≤ 1024 - 2^-45`; below the second, `x·log2 10 > -1075`; the word `wSubT64` tests
`x·log2 10 ≥ -1022`. Each is a rational comparison against the enclosure of `log2 10`
(`hiT_ge` … `subT_gt`). On `x·log2 10` the kernel keeps `exp2`'s promise
(`Mathri.Exp10.e10Ker64_spec`), and `exp2`'s main path is faithful on `2^(x·log2 10)`, which is
`10^x`.
-/
module

public import Mathri.Exp10.F64.Kernel
public import Mathri.Exp10.Spec
import Mathri.Exp.F64.Spec
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (word_le)

set_option exponentiation.threshold 2000

/-! ## The ends against `log2 10` -/

/-- The bounds of `log2 10` as reals. -/
private theorem L_lo : (((ln10Lo / Mathri.Real.ln2Hi : ℚ)) : ℝ) ≤ Real.log 10 / Real.log 2 :=
  log2_10_lohi.1
private theorem L_hi : Real.log 10 / Real.log 2 ≤ (((ln10Hi / Mathri.Real.ln2Lo : ℚ)) : ℝ) :=
  log2_10_lohi.2

/-- `c·log2 10` from below, for `c ≥ 0`. -/
private theorem mul_L_ge {c a : ℝ} (hc : 0 ≤ c) (h : a ≤ c * (((ln10Lo / Mathri.Real.ln2Hi : ℚ)) : ℝ)) :
    a ≤ c * (Real.log 10 / Real.log 2) :=
  h.trans (mul_le_mul_of_nonneg_left L_lo hc)

/-- `c·log2 10` from above, for `c ≥ 0`. -/
private theorem mul_L_le {c a : ℝ} (hc : 0 ≤ c) (h : c * (((ln10Hi / Mathri.Real.ln2Lo : ℚ)) : ℝ) ≤ a) :
    c * (Real.log 10 / Real.log 2) ≤ a :=
  (mul_le_mul_of_nonneg_left L_hi hc).trans h

theorem wordAbs_hiT : wordAbs 0x40734413509f79ff = 5422874305198591 / 2 ^ 44 := by
  unfold wordAbs; norm_num
theorem wordAbs_hiT' : wordAbs 0x40734413509f79fe = 2711437152599295 / 2 ^ 43 := by
  unfold wordAbs; norm_num
theorem wordAbs_loT : wordAbs 0x407439b746e36b53 = 5692958865320787 / 2 ^ 44 := by
  unfold wordAbs; norm_num
theorem wordAbs_loT' : wordAbs 0x407439b746e36b52 = 2846479432660393 / 2 ^ 43 := by
  unfold wordAbs; norm_num
private theorem wordAbs_subT : wordAbs 0x40733a7146f72a41 = 5412282753821249 / 2 ^ 44 := by
  unfold wordAbs; norm_num
private theorem wordAbs_subT' : wordAbs 0x40733a7146f72a42 = 2706141376910625 / 2 ^ 43 := by
  unfold wordAbs; norm_num

theorem hiT_ge : 1024 ≤ (5422874305198591 : ℝ) / 2 ^ 44 * (Real.log 10 / Real.log 2) :=
  mul_L_ge (by norm_num) (by unfold ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num)
theorem hiT_le : (2711437152599295 : ℝ) / 2 ^ 43 * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45 :=
  mul_L_le (by norm_num) (by unfold ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num)
theorem loT_ge : 1075 ≤ (5692958865320787 : ℝ) / 2 ^ 44 * (Real.log 10 / Real.log 2) :=
  mul_L_ge (by norm_num) (by unfold ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num)
private theorem loT_le : (2846479432660393 : ℝ) / 2 ^ 43 * (Real.log 10 / Real.log 2) ≤
    1075 - 1 / 2 ^ 45 :=
  mul_L_le (by norm_num) (by unfold ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num)
private theorem loT_lt : (2846479432660393 : ℝ) / 2 ^ 43 * (Real.log 10 / Real.log 2) < 1075 :=
  lt_of_le_of_lt loT_le (by norm_num)
private theorem subT_le : (5412282753821249 : ℝ) / 2 ^ 44 * (Real.log 10 / Real.log 2) ≤ 1022 :=
  mul_L_le (by norm_num) (by unfold ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num)
private theorem subT_gt : 1022 < (2706141376910625 : ℝ) / 2 ^ 43 * (Real.log 10 / Real.log 2) :=
  lt_of_lt_of_le (by norm_num : (1022 : ℝ) < 1022 + 1 / 2 ^ 50) (mul_L_ge (by norm_num)
    (by unfold ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num))

theorem c_hiT : wHiT64.toNat = 0x40734413509f79ff := rfl
private theorem c_loT : wLoT64.toNat = 2 ^ 63 + 0x407439b746e36b53 := rfl
private theorem c_subT : wSubT64.toNat = 2 ^ 63 + 0x40733a7146f72a41 + 1 := rfl

theorem hiT_ok : 967 * 2 ^ 52 ≤ wHiT64.toNat ∧ wHiT64.toNat ≤ 2 ^ 63 := by rw [c_hiT]; omega
private theorem loT_ok : 2 ^ 63 + wHiT64.toNat ≤ wLoT64.toNat := by rw [c_loT, c_hiT]; omega

private theorem L_pos : 0 < Real.log 10 / Real.log 2 := div_pos log10_pos Mathri.Real.log2_pos

/-- `x ≥ c ≥ 0` gives `x·L ≥ c·L`. -/
private theorem ge_mul {x c : ℝ} (h : c ≤ x) : c * (Real.log 10 / Real.log 2) ≤
    x * (Real.log 10 / Real.log 2) := mul_le_mul_of_nonneg_right h L_pos.le

/-- A binary64 with `x·log2 10` above `-1075` is at least `2^-45` above it. -/
theorem e10_lo_margin {x : Binary64} (hx : Fin64 x)
    (hlo : -1075 < val x * (Real.log 10 / Real.log 2)) :
    -(1075 - 1 / 2 ^ 45) ≤ val x * (Real.log 10 / Real.log 2) := by
  have hL := L_pos
  rcases le_or_gt 0 (val x) with h0 | h0
  · have := mul_nonneg h0 hL.le; linarith only [this]
  have hw := toNatBits_lt64 x
  rcases lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x407439b746e36b53 with h | h
  · have hb := word_le hx (c := 0x407439b746e36b52) (by norm_num) (by omega)
    rw [wordAbs_loT', abs_of_neg h0] at hb
    have := ge_mul (show -((2846479432660393 : ℝ) / 2 ^ 43) ≤ val x by linarith only [hb])
    rw [neg_mul] at this
    linarith only [this, loT_le]
  · have hb := word_ge hx (c := 0x407439b746e36b53) (by norm_num) (by omega)
    rw [wordAbs_loT, abs_of_neg h0] at hb
    have := ge_mul (show val x ≤ -((5692958865320787 : ℝ) / 2 ^ 44) by linarith only [hb])
    rw [neg_mul] at this
    linarith only [this, loT_ge, hlo]

/-! ## The shell -/

set_option maxRecDepth 100000 in
/-- **The shell on finite inputs below `1024·log10 2`.** -/
theorem e10Shell_fin (main : Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    (hhi : val x * (Real.log 10 / Real.log 2) < 1024) :
    (val x * (Real.log 10 / Real.log 2) ≤ -1075 ∧ e64ShellG wHiT64 wLoT64 main x = zero64) ∨
      (|val x| < 1 / 2 ^ 56 ∧ e64ShellG wHiT64 wLoT64 main x = d64 wOne64) ∨
      (-1075 < val x * (Real.log 10 / Real.log 2) ∧
        val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45 ∧
        1 / 2 ^ 56 ≤ |val x| ∧ e64ShellG wHiT64 wLoT64 main x = main x) := by
  have hw := toNatBits_lt64 x
  rcases e64ShellG_fin wHiT64 wLoT64 main hx hiT_ok.1 hiT_ok.2 loT_ok with
    ⟨hn, hl, he⟩ | ⟨hp, hh, -⟩ | h | ⟨ht, hp, hn, he⟩
  · left
    rw [c_loT] at hl
    have hb := word_ge hx (c := 0x407439b746e36b53) (by norm_num) (by omega)
    rw [wordAbs_loT] at hb
    have := (sign_word hx (by omega)).2 hn
    rw [abs_of_neg this] at hb
    have := ge_mul hb
    rw [neg_mul] at this
    exact ⟨by linarith only [this, loT_ge], he⟩
  · exfalso
    rw [c_hiT] at hh
    have hb := word_ge hx (c := 0x40734413509f79ff) (by norm_num) (by omega)
    rw [wordAbs_hiT] at hb
    have := (sign_word hx (by omega)).1 hp
    rw [abs_of_pos this] at hb
    have := ge_mul hb
    linarith only [this, hiT_ge, hhi]
  · right; left; exact h
  · right; right
    have h0 := word_normal ht
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := hp hs
      rw [c_hiT] at this
      have hb := word_le hx (c := 0x40734413509f79fe) (by norm_num) (by omega)
      rw [wordAbs_hiT'] at hb
      have hpos := (sign_word hx h0).1 hs
      rw [abs_of_pos hpos] at hb
      have h1 := ge_mul hb
      have h2 := mul_pos hpos L_pos
      refine ⟨by linarith only [h2], by linarith only [h1, hiT_le], ht, he⟩
    · have := hn (by omega)
      rw [c_loT] at this
      have hb := word_le hx (c := 0x407439b746e36b52) (by norm_num) (by omega)
      rw [wordAbs_loT'] at hb
      have hneg := (sign_word hx h0).2 (by omega)
      rw [abs_of_neg hneg] at hb
      have h1 := ge_mul hb
      rw [neg_mul] at h1
      have h2 := mul_neg_of_neg_of_pos hneg L_pos
      refine ⟨by linarith only [h1, loT_lt], by linarith only [h2], ht, he⟩

set_option maxRecDepth 100000 in
/-- **The ends and the non-finite inputs**, for any main path. -/
theorem e10Shell_ends (main : Binary64 → Binary64) :
    Exp10SpecEnds64 (e64ShellG wHiT64 wLoT64 main) := by
  obtain ⟨hn, hi, hni⟩ := e64ShellG_special wHiT64 wLoT64 main
  have hL := L_pos
  have hL3 : 3 < Real.log 10 / Real.log 2 := by have := log2_10_mem.1; linarith only [this]
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, hn, hi, hni⟩
  · have h' := le_mul_log10_iff.1 h
    have hw := toNatBits_lt64 x
    have hxp : 0 < val x := by
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc hL.le; linarith only [this, h']
    have hxb : 1 ≤ val x := by
      by_contra hc; push Not at hc
      have := mul_lt_mul_of_pos_right hc hL
      have : (Real.log 10 / Real.log 2) < 4 := by have := log2_10_mem.2; linarith only [this]
      linarith
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      word_normal (by rw [abs_of_pos hxp]; linarith only [hxb])
    rcases e64ShellG_fin wHiT64 wLoT64 main hx hiT_ok.1 hiT_ok.2 loT_ok with
      ⟨hn, -, -⟩ | ⟨-, -, he⟩ | ⟨ht, -⟩ | ⟨-, hp, -, -⟩
    · have := (sign_word hx h0).2 hn
      linarith only [this, hxp]
    · exact he
    · rw [abs_of_pos hxp] at ht; linarith only [ht, hxb]
    · have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
        by_contra hc
        have := (sign_word hx h0).2 (by omega); linarith only [this, hxp]
      have := hp hs
      rw [c_hiT] at this
      have hb := word_le hx (c := 0x40734413509f79fe) (by norm_num) (by omega)
      rw [wordAbs_hiT', abs_of_pos hxp] at hb
      have := ge_mul hb
      linarith only [this, hiT_le, h']
  · have h' := mul_log10_le_iff.1 h
    have hw := toNatBits_lt64 x
    have hxn : val x < 0 := by
      by_contra hc; push Not at hc
      have := mul_nonneg hc hL.le; linarith only [this, h']
    have hxb : val x ≤ -1 := by
      by_contra hc; push Not at hc
      have := mul_lt_mul_of_pos_right hc hL
      have : (Real.log 10 / Real.log 2) < 4 := by have := log2_10_mem.2; linarith only [this]
      linarith
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      word_normal (by rw [abs_of_neg hxn]; linarith only [hxb])
    have hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra hc
      have := (sign_word hx h0).1 (by omega); linarith only [this, hxn]
    rcases e64ShellG_fin wHiT64 wLoT64 main hx hiT_ok.1 hiT_ok.2 loT_ok with
      ⟨-, -, he⟩ | ⟨hp, -, -⟩ | ⟨ht, -⟩ | ⟨-, -, hn, -⟩
    · exact he
    · omega
    · rw [abs_of_neg hxn] at ht; linarith only [ht, hxb]
    · have := hn hs
      rw [c_loT] at this
      have hb := word_le hx (c := 0x407439b746e36b52) (by norm_num) (by omega)
      rw [wordAbs_loT', abs_of_neg hxn] at hb
      have := ge_mul hb
      rw [neg_mul] at this
      linarith only [this, loT_lt, h']

/-- The word `wSubT64` tests `x·log2 10 ≥ -1022`. -/
theorem wordT_sub_iff {x : Binary64} (hx : Fin64 x) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    ExecFloat.Binary.toNatBits x < wSubT64.toNat ↔ -1022 ≤ val x * (Real.log 10 / Real.log 2) := by
  have hL := L_pos
  rw [c_subT]
  have h0 := word_normal htiny
  have hw := toNatBits_lt64 x
  constructor
  · intro hs
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := (sign_word hx h0).1 hp
      have := mul_pos this hL; linarith only [this]
    · have hn := (sign_word hx h0).2 (by omega)
      have hb := word_le hx (c := 0x40733a7146f72a41) (by norm_num) (by omega)
      rw [wordAbs_subT, abs_of_neg hn] at hb
      have := ge_mul hb
      rw [neg_mul] at this
      linarith only [this, subT_le]
  · intro hl
    by_contra hs
    have hb := word_ge hx (c := 0x40733a7146f72a42) (by norm_num) (by omega)
    have hn := (sign_word hx h0).2 (by omega)
    rw [wordAbs_subT', abs_of_neg hn] at hb
    have := ge_mul hb
    rw [neg_mul] at this
    linarith only [this, subT_gt, hl]

/-! ## `p0` -/

private theorem exp10_le_m1075 {x : ℝ} (h : x * (Real.log 10 / Real.log 2) ≤ -1075) :
    (10 : ℝ) ^ x ≤ 2 ^ (-1075 : ℤ) := by
  rw [exp10_eq_two_rpow, ← Mathri.Real.two_rpow_int]
  exact Mathri.Real.two_rpow_le (by push_cast; exact h)

/-- What `p0` needs of a kernel: `E64KerOK` on `x·log2 10` for every input the shell leaves. -/
def E10KerGood (ker : Ker64) : Prop :=
  ∀ x : Binary64, Fin64 x → -1075 < val x * (Real.log 10 / Real.log 2) →
    val x * (Real.log 10 / Real.log 2) < 1024 →
    E64KerOK (val x * (Real.log 10 / Real.log 2)) (ker x)

set_option maxRecDepth 100000 in
/-- **`p0` is faithful**, around any kernel that meets `E64KerOK`. -/
theorem e10FG_spec {ker : Ker64} (hK : E10KerGood ker) :
    Exp10Spec64 (e64ShellG wHiT64 wLoT64 (e64MainG wSubT64 ker)) 0 := by
  refine ⟨fun x hx hhi => ?_, e10Shell_ends _⟩
  rw [zpow_zero, one_mul]
  have hhi' := mul_log10_lt_iff.1 hhi
  have h0 := exp10_pos (val x)
  rcases e10Shell_fin (e64MainG wSubT64 ker) hx hhi' with
    ⟨hl, he⟩ | ⟨ht, he⟩ | ⟨hl, hX, ht, he⟩
  · rw [he]
    obtain ⟨fz, vz⟩ := zero64_spec
    refine ⟨fz, ?_⟩
    have hu := ulp64_ge_min ((10 : ℝ) ^ val x)
    rw [vz, zero_sub, abs_neg, abs_of_pos h0]
    have := exp10_le_m1075 hl
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  · rw [he]
    obtain ⟨f1, v1⟩ := wOne64_spec
    refine ⟨f1, ?_⟩
    have hw : |val x * Real.log 10| ≤ 3 / 2 ^ 56 := by
      rw [abs_mul, abs_of_pos log10_pos]
      have : Real.log 10 ≤ 3 := by
        have := ln10_mem.2
        have : (ln10Hi : ℝ) ≤ 3 := by unfold ln10Hi; norm_num
        linarith
      have := mul_le_mul ht.le this log10_pos.le (by norm_num)
      linarith
    have ht' : |(10 : ℝ) ^ val x - 1| ≤ 6 / 2 ^ 56 := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      have := Real.abs_exp_sub_one_le (x := val x * Real.log 10) (by linarith only [hw])
      linarith only [this, hw]
    have hg := ulp_ge ((10 : ℝ) ^ val x)
    rw [abs_of_pos h0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
    rw [v1, abs_sub_comm]
    refine ht'.trans ?_
    have := abs_le.1 ht'
    linarith only [this.1, hg]
  · rw [he]
    have := e64MainG_spec (hK x hx hl (by linarith only [hX])) hl hX (wordT_sub_iff hx ht)
    rwa [← exp10_eq_two_rpow] at this

/-- **`p0` is faithful.** -/
theorem e10F64_spec {E : E10Words} {inv : ℚ} {M : ℕ} {l2l c1 c2 c3 c4 : ℚ}
    (hI : E10Inst64 E inv M l2l c1 c2 c3 c4) : Exp10Spec64 (e10F64 E) 0 :=
  e10FG_spec fun _ hx hl hhi => e10Ker64_spec hI hx hl hhi

/-- **`p0` as a program is faithful.** -/
theorem e10Fn64_spec {E : E10Words} {inv : ℚ} {M : ℕ} {l2l c1 c2 c3 c4 : ℚ}
    (hI : E10Inst64 E inv M l2l c1 c2 c3 c4) (name : String) :
    Exp10Spec64 (e10Fn64 E name).run 0 := by
  rw [show (e10Fn64 E name).run = e10F64 E from funext (e10Fn64_run E name)]
  exact e10F64_spec hI

end Mathri.Exp10
