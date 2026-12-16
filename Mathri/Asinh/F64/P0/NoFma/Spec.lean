/-
**The FMA-free binary64 `asinh_p0`, `acosh_p0` and `atanh_p0` are faithful**
(`asinhPNF_faithful`, `acoshPNF_faithful`, `atanhPNF_faithful`), with no axiom, given the kernel
data of the binary64 `log2` (`Mathri.Log2.L64Inst`, `l64PolyOK7`):

* below `2^-26` (`asinh`, `atanh`), `±∞`, NaN, `acosh` off its domain: as `p0`;
* `asinh`, `2^-26 ≤ a < 2^1022`, and `acosh`, `1 < x < 2^1022`: `asinh_cr`'s FMA-free arguments
  (`asArgCR_spec`, `acCRArg_spec`) put `log X + c` within `2^-68·ℓ` of `ℓ`, so that `lnPN` is
  within `ℓ/2^54` before its last rounding (`lnPN_spec`): faithful (`rn_faithful`);
* from `2^1022` up: `log a + LH`, within `2^-60·ℓ` of `ℓ` (`asinh_huge_real`, `acosh_huge_real`);
* `atanh`, `2^-26 ≤ a < 1`: `lnPN` on `atanh_cr`'s arguments (`atCRArg_spec`), within
  `log t/2^54` of `log t = 2·artanh a`, then the exact halving (`atanh_half_ulp`).
-/
module

public import Mathri.Asinh.F64.P0.NoFma.Fn
public import Mathri.Asinh.Spec
import Mathri.Asinh.F64.P0.NoFma.Core
import Mathri.Asinh.F64.Spec
import Mathri.Asinh.F64.AcoshSpec
import Mathri.Asinh.F64.AtanhSpec
import Mathri.Asinh.F64.Core
import Mathri.Asinh.F64.AtanhCore
import Mathri.Asinh.F64.CR.Spec
import Mathri.Asinh.F64.CR.FastArg
import Mathri.Asinh.F64.CR.AcoshFastArg
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (sp64_wa_as sp64_dom)

set_option exponentiation.threshold 2000

/-- `LH` against `log 2`. -/
private theorem lnH_near : Fin64 (d64 wLnH) ∧ |val (d64 wLnH) - Real.log 2| ≤ 1 / 2 ^ 54 ∧
    0 ≤ val (d64 wLnH) ∧ val (d64 wLnH) ≤ 7 / 10 := by
  obtain ⟨fH, -, hHL, hLL, hH1, hH2⟩ := lnw64_spec
  refine ⟨fH, ?_, by linarith only [hH1], hH2⟩
  have := abs_sub (val (d64 wLnH) + val (d64 wLnL) - Real.log 2) (val (d64 wLnL))
  rw [show val (d64 wLnH) + val (d64 wLnL) - Real.log 2 - val (d64 wLnL) =
    val (d64 wLnH) - Real.log 2 by ring] at this
  linarith only [this, hHL, hLL]

/-- `2^-1022 ≤ a` from `2^1022 ≤ a`. -/
private theorem lo_huge {A : ℝ} (hA : 2 ^ 1022 ≤ A) : 2 ^ (-1022 : ℤ) ≤ A := by
  have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  linarith only [this, hA, (by norm_num : (1 : ℝ) ≤ 2 ^ 1022)]

/-- `ℓ/2^20 ≤ ℓ/16` and `ℓ/2^68 ≤ ℓ/2^60`. -/
private theorem div_wide {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : ℓ / 2 ^ 20 ≤ ℓ / 16 ∧ ℓ / 2 ^ 68 ≤ ℓ / 2 ^ 60 :=
  ⟨div_le_div_of_nonneg_left hℓ (by norm_num) (by norm_num),
    div_le_div_of_nonneg_left hℓ (by norm_num) (by norm_num)⟩

/-! ## `asinh` -/

set_option maxRecDepth 40000 in
/-- **`asinh a`** without FMA on a finite `a ≥ 2^-26`, given the branches the word tests take. -/
private theorem asPNK_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 26 ≤ val a)
    (hh : (F64.bits64 a).toNat < wHuge.toNat → val a < 2 ^ 1022)
    (hH : ¬ (F64.bits64 a).toNat < wHuge.toNat → 2 ^ 1022 ≤ val a)
    (hs : (F64.bits64 a).toNat < wBig.toNat → val a ≤ 2 ^ 25)
    (hb : ¬ (F64.bits64 a).toNat < wBig.toNat → 2 ^ 25 ≤ val a) :
    Fin64 (lnPN W (asPNArg a).2 (asPNArg a).1) ∧
      |val (lnPN W (asPNArg a).2 (asPNArg a).1) - Real.arsinh (val a)| ≤
        ulp (Real.arsinh (val a)) := by
  have hL := arsinh_ge ha0
  have hL0 : 0 ≤ Real.arsinh (val a) := le_trans (by norm_num) hL
  obtain ⟨w1, w2⟩ := div_wide hL0
  unfold asPNArg
  by_cases h : (F64.bits64 a).toNat < wHuge.toNat
  · simp only [h, ↓reduceIte]
    obtain ⟨fc, fX, hlo, h1, h2⟩ := asArgCR_spec true fa ha0 (hh h) hs hb
    have hℓ1 := asL_le (abs_logb2_normal fX hlo) hL0 h1 h2
    obtain ⟨fy, v, hv, ev⟩ := lnPN_spec hI hP fX hlo fc (le_trans (by norm_num) hL) hℓ1
      (h2.trans w1) (h1.trans w2)
    exact ⟨fy, by rw [hv]; exact rn_faithful hL0 ev⟩
  · simp only [h, ↓reduceIte]
    have hA := hH h
    have hlo := lo_huge hA
    obtain ⟨fH, hLH, hH0, hH1⟩ := lnH_near
    obtain ⟨r1, r2, r3, r4⟩ := asinh_huge_real hA (abs_logb2_normal fa hlo) hLH hH0 hH1
    obtain ⟨fy, v, hv, ev⟩ := lnPN_spec hI hP fa hlo fH r3 r4 r2 r1
    exact ⟨fy, by rw [hv]; exact rn_faithful hL0 ev⟩

set_option maxRecDepth 8000 in
/-- `asinh` without FMA on NaN, `±∞` and `±0`. -/
private theorem asinhPNF_ends (W : L64Words) : AsinhEnds64 (asinhPNF W) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold asinhPNF Mathri.F64.inf64
    rw [sp64_absW, sp64_inf_val]; norm_num
  · unfold asinhPNF Mathri.F64.ninf64
    rw [sp64_absW, sp64_ninf_val]; norm_num
  · have h := sp64_nan_word hx
    unfold asinhPNF
    rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact hx
  · have h := sp64_zero hx h0
    unfold asinhPNF
    rw [sp64_absW, h, wTiny_toNat]; norm_num

set_option maxRecDepth 8000 in
/-- **`asinh_p0` without FMA is faithful**, with no axiom. -/
theorem asinhPNF_faithful {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    AsinhSpec64 (asinhPNF W) 0 := by
  refine ⟨fun x hx => ?_, asinhPNF_ends W⟩
  have hfl := sp64_fin_lt hx
  unfold asinhPNF
  rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), wTiny_toNat]
  split_ifs with h2
  · -- tiny: `x`
    refine ⟨hx, rel_ulp64 ?_⟩
    have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
    rw [sp64_wa_as, max_eq_left (by norm_num)] at this
    exact asinh_tiny_real this
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (F64.bits64 (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hm := asPNK_spec (W := W) hI hP fa
      (by rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
      (fun h => by
        rw [hb, wHuge_toNat] at h; rw [va, ← wa_huge]; exact sp64_lt hn h)
      (fun h => by
        rw [hb, wHuge_toNat] at h; rw [va, ← wa_huge]; exact sp64_le (by norm_num) (by omega))
      (fun h => by
        rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le hn h.le)
      (fun h => by
        rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le (by norm_num) (by omega))
    rw [va] at hm
    exact sp64_odd Real.arsinh_neg hx hn hm.1 hm.2

/-! ## `acosh` -/

set_option maxRecDepth 40000 in
/-- **`acosh x`** without FMA on a finite `x ≥ 1 + 2^-52`, given the branches the word tests
take. -/
private theorem acPNK_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) {x : Binary64} (fx : Fin64 x)
    (hx0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (hh : (F64.bits64 x).toNat < wHuge.toNat → val x < 2 ^ 1022)
    (hH : ¬ (F64.bits64 x).toNat < wHuge.toNat → 2 ^ 1022 ≤ val x)
    (hs : (F64.bits64 x).toNat < wBig.toNat → val x ≤ 2 ^ 25)
    (hb : ¬ (F64.bits64 x).toNat < wBig.toNat → 2 ^ 25 ≤ val x) :
    Fin64 (lnPN W (acPNArg x).2 (acPNArg x).1) ∧
      |val (lnPN W (acPNArg x).2 (acPNArg x).1) - Real.arcosh (val x)| ≤
        ulp (Real.arcosh (val x)) := by
  have hL := arcosh_ge hx0
  have hL0 : 0 ≤ Real.arcosh (val x) := le_trans (by norm_num) hL
  obtain ⟨w1, w2⟩ := div_wide hL0
  unfold acPNArg
  by_cases h : (F64.bits64 x).toNat < wHuge.toNat
  · simp only [h, ↓reduceIte]
    obtain ⟨fc, fX, hlo, h1, h2⟩ := acCRArg_spec true fx hx0 (hh h) hs hb
    have hℓ1 := asL_le (abs_logb2_normal fX hlo) hL0 h1 h2
    obtain ⟨fy, v, hv, ev⟩ := lnPN_spec hI hP fX hlo fc (le_trans (by norm_num) hL) hℓ1
      (h2.trans w1) (h1.trans w2)
    exact ⟨fy, by rw [hv]; exact rn_faithful hL0 ev⟩
  · simp only [h, ↓reduceIte]
    have hA := hH h
    have hlo := lo_huge hA
    obtain ⟨fH, hLH, hH0, hH1⟩ := lnH_near
    obtain ⟨r1, r2, r3, r4⟩ := acosh_huge_real hA (abs_logb2_normal fx hlo) hLH hH0 hH1
    obtain ⟨fy, v, hv, ev⟩ := lnPN_spec hI hP fx hlo fH r3 r4 r2 r1
    exact ⟨fy, by rw [hv]; exact rn_faithful hL0 ev⟩

set_option maxRecDepth 8000 in
/-- `acosh` without FMA off its domain, on NaN and `+∞`. -/
private theorem acoshPNF_ends (W : L64Words) : AcoshEnds64 (acoshPNF W) := by
  refine ⟨?_, fun x hx hi => ?_⟩
  · unfold acoshPNF Mathri.F64.inf64
    rw [sp64_bits, sp64_inf_val]; norm_num
  have hw := toNatBits_lt64 x
  unfold acoshPNF
  rw [sp64_bits]
  by_cases h1 : ExecFloat.Binary.toNatBits x < 0x7ff0000000000000
  · obtain ⟨fx, h0⟩ := acosh_pos_word h1
    have h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by
      by_contra h2
      exact hx ⟨fx, acosh_one_le fx h0 (by omega)⟩
    rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left h2]; decide
  · rw [ite_eq_right h1]
    have h3 : ¬ ExecFloat.Binary.toNatBits x < 0x7ff0000000000001 := by
      intro h3
      apply hi
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, show ExecFloat.Binary.toNatBits x =
        0x7ff0000000000000 by omega]
      rfl
    rw [ite_eq_right h3]; decide

set_option maxRecDepth 8000 in
/-- **`acosh_p0` without FMA is faithful**, with no axiom. -/
theorem acoshPNF_faithful {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    AcoshSpec64 (acoshPNF W) 0 := by
  refine ⟨fun x hx h1 => ?_, acoshPNF_ends W⟩
  rw [zpow_zero, one_mul]
  have hw := toNatBits_lt64 x
  have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign x hx).2.1 (by omega); linarith only [this, h1]
  have hfl := sp64_fin_lt hx
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt hp
  rw [hm] at hfl
  have hlo : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x := by
    by_contra hc
    have := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).1 (by omega)
    rw [wa_one, abs_of_nonneg (by linarith only [h1])] at this
    linarith only [this, h1]
  unfold acoshPNF
  rw [sp64_bits, ite_eq_left (by omega)]
  by_cases h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000001
  · -- `x = 1`: `+0`
    rw [ite_eq_left h2, ite_eq_right (by omega)]
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by omega
    have hv := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).2.1 he
    rw [wa_one, abs_of_nonneg (by linarith only [h1])] at hv
    obtain ⟨f0, v0⟩ := sp64_zero64
    refine ⟨f0, ?_⟩
    show |val (d64 Mathri.F64.wZero64) - _| ≤ _
    rw [v0, hv, Real.arcosh_zero, sub_zero, abs_zero]
    have := ulp_ge 0
    rw [abs_zero, mul_zero] at this
    exact this
  · rw [ite_eq_right h2]
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have va : val x = wordAbs (ExecFloat.Binary.toNatBits x) := by
      rw [sp64_val_sign hx hn, ite_eq_left hp, one_mul, hm]
    have hb : (F64.bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
    exact acPNK_spec hI hP hx
      (by rw [va, ← wa_one1]; exact sp64_le (by norm_num) (by omega))
      (fun h => by
        rw [hb, wHuge_toNat] at h; rw [va, ← wa_huge]; exact sp64_lt (by omega) h)
      (fun h => by
        rw [hb, wHuge_toNat] at h; rw [va, ← wa_huge]; exact sp64_le (by norm_num) (by omega))
      (fun h => by
        rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le (by omega) h.le)
      (fun h => by
        rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le (by norm_num) (by omega))

/-! ## `atanh` -/

set_option maxRecDepth 8000 in
/-- **`atanh a`** without FMA on a finite `2^-26 ≤ a ≤ 1 - 2^-53`. -/
private theorem atPNK_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a ≤ 1 - 1 / 2 ^ 53) :
    Fin64 (atanhPNK W a) ∧
      |val (atanhPNK W a) - Real.artanh (val a)| ≤ ulp (Real.artanh (val a)) := by
  obtain ⟨fc, fX, hlo, h1, h2⟩ := atCRArg_spec true fa ha0 ha1
  set A := val a
  have hA0 : 0 ≤ A := le_trans (by norm_num) ha0
  have hA1 : A < 1 := by linarith only [ha1]
  have hD : 0 < 1 - A := by linarith only [hA1]
  have hT1 : 1 ≤ (1 + A) / (1 - A) := by rw [one_le_div hD]; linarith only [hA0]
  have hTL : 1 / 2 ^ 26 ≤ Real.log ((1 + A) / (1 - A)) := ha0.trans (log_atanhT_ge hA0 hA1)
  have hT : Real.log ((1 + A) / (1 - A)) ≤ 2 ^ 54 := by
    have k := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hT1)
    have : (1 + A) / (1 - A) ≤ 2 ^ 54 := by
      rw [div_le_iff₀ hD]; linarith only [ha1]
    linarith only [k, this]
  have hL0 : 0 ≤ Real.log ((1 + A) / (1 - A)) := le_trans (by norm_num) hTL
  obtain ⟨w1, w2⟩ := div_wide hL0
  have hℓ1 := asL_le (abs_logb2_normal fX hlo) hL0 h1 h2
  obtain ⟨fy, v, hv, ev⟩ := lnPN_spec hI hP fX hlo fc (le_trans (by norm_num) hTL) hℓ1
    (h2.trans w1) (h1.trans w2)
  unfold atanhPNK
  rw [artanh_half hA0 hA1]
  exact atanh_half_ulp fy hv hTL hT ev

set_option maxRecDepth 8000 in
/-- `atanh` without FMA at `±1`, off `[-1, 1]` and on `±0`. -/
private theorem atanhPNF_ends (W : L64Words) : AtanhEnds64 (atanhPNF W) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold atanhPNF; rfl
  · unfold atanhPNF; rfl
  · unfold atanhPNF
    rw [sp64_absW]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < F64.wOne64 + 1 :=
      fun h => hx (sp64_dom h)
    unfold F64.wOne64 at h1
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact sp64_isNaN_nan
  · have h := sp64_zero hx h0
    unfold atanhPNF; rw [sp64_absW, h]; norm_num

set_option maxRecDepth 8000 in
/-- **`atanh_p0` without FMA is faithful**, with no axiom. -/
theorem atanhPNF_faithful {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    AtanhSpec64 (atanhPNF W) 0 := by
  refine ⟨fun x hx hx1 => ?_, atanhPNF_ends W⟩
  unfold atanhPNF
  rw [sp64_absW]
  split_ifs with h1 h2 h3
  · -- tiny: `x`
    refine ⟨hx, rel_ulp64 ?_⟩
    have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
    rw [sp64_wa_as, max_eq_left (by norm_num)] at this
    exact atanh_tiny_abs this
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hm := atPNK_spec (W := W) hI hP fa
      (by rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← atanh_wa_lt1]; exact sp64_le hn (by omega))
    rw [va] at hm
    exact sp64_odd artanh_odd hx hn hm.1 hm.2
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = F64.wOne64 := by
      unfold F64.wOne64; omega
    rw [he, sp64_wa_one] at hv
    exact absurd hx1 (by rw [hv]; norm_num)
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := F64.wOne64 + 1) (c := ExecFloat.Binary.toNatBits x % 2 ^ 63)
      (by unfold F64.wOne64; norm_num) (by unfold F64.wOne64; omega)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1.le)

end Mathri.Asinh
