/-
**The binary64 `acosh_p0` is faithful** (`acosh64F_faithful`), with no axiom, given the kernel
data of the binary64 `log2` (`Mathri.Log2.L64Inst`):

* `x = 1`: `+0`;
* `1 < x < 2^25`: `log(th + tl)` on a kernel `K` that keeps `LnAddSpec` (`lnDD_spec` on
  `acoshT_spec`), within `arcosh x/2^54` before the last rounding (`acosh_mid_real`);
* `x ≥ 2^25`: `log x + RN(log 2)` (`lnAdd_spec`), within `arcosh x/2^54` before the last rounding
  (`acosh_big_real`).

`+∞` returns `+∞`, every other input that is not a finite `x ≥ 1` a NaN.
-/
module

public import Mathri.Asinh.F64.AcoshFn
import Mathri.Asinh.F64.AcoshRedSpec
import Mathri.Asinh.F64.AcoshCore
public import Mathri.Asinh.F64.Spec
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- **`acosh x`** on a finite `x ≥ 1 + 2^-52`, given the branch the word test takes. -/
private theorem acoshKF_spec {K : Binary64 → Binary64 → Binary64} (hK : LnAddSpec K)
    {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (hx0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (hs : (F64.bits64 x).toNat < wBig.toNat → val x ≤ 2 ^ 25)
    (hb : ¬ (F64.bits64 x).toNat < wBig.toNat → 2 ^ 25 ≤ val x) :
    Fin64 (acoshKF K W x) ∧
      |val (acoshKF K W x) - Real.arcosh (val x)| ≤ ulp (Real.arcosh (val x)) := by
  have hL := arcosh_ge hx0
  have hL0 : 0 ≤ Real.arcosh (val x) := le_trans (by norm_num) hL
  unfold acoshKF
  by_cases h : (F64.bits64 x).toNat < wBig.toNat
  · simp only [h, ↓reduceIte]
    obtain ⟨fth, ftl, h1, htl, ht⟩ := acoshT_spec false fx hx0 (hs h)
    obtain ⟨fy, v, hv, ev⟩ := lnDD_spec hK fth ftl h1 htl
    refine ⟨fy, ?_⟩
    rw [hv]
    exact rn_faithful hL0 (acosh_mid_real hx0 h1 htl ht ev)
  · simp only [h, ↓reduceIte]
    have hA := hb h
    obtain ⟨fH, -, hHL, hLL, hH1, hH2⟩ := lnw64_spec
    have hLH : |val (d64 wLnH) - Real.log 2| ≤ 1 / 2 ^ 54 := by
      have := abs_sub (val (d64 wLnH) + val (d64 wLnL) - Real.log 2) (val (d64 wLnL))
      rw [show val (d64 wLnH) + val (d64 wLnL) - Real.log 2 - val (d64 wLnL) =
        val (d64 wLnH) - Real.log 2 by ring] at this
      linarith only [this, hHL, hLL]
    obtain ⟨fy, v, hv, ev⟩ := lnAdd_spec hI fx (le_trans (by norm_num) hA) fH
      (by rw [abs_of_nonneg (by linarith only [hH1])]; linarith only [hH2])
    refine ⟨fy, ?_⟩
    rw [hv]
    exact rn_faithful hL0 (acosh_big_real hA hLH (by linarith only [hH1]) hH2 ev)

theorem wa_one : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

theorem wa_one1 : wordAbs 0x3ff0000000000001 = 1 + 1 / 2 ^ 52 := by unfold wordAbs; norm_num

/-- A finite `x` whose word is below `0x7ff0000000000000`: positive or zero. -/
theorem acosh_pos_word {x : Binary64} (h : ExecFloat.Binary.toNatBits x < 0x7ff0000000000000) :
    Fin64 x ∧ 0 ≤ val x := by
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  exact ⟨hx, (val_word_sign x hx).1 (by omega)⟩

/-- A finite `x ≥ 0` with its word at least that of `1` is at least `1`. -/
theorem acosh_one_le {x : Binary64} (hx : Fin64 x) (h0 : 0 ≤ val x)
    (h : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) : 1 ≤ val x := by
  have hc := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
  rw [wa_one, abs_of_nonneg h0] at hc
  rcases h.lt_or_eq with h | h
  · exact (hc.2.2 h).le
  · exact (hc.2.1 h.symm).ge

set_option maxRecDepth 8000 in
/-- `acosh` off its domain, on NaN and `+∞`. -/
private theorem acosh64F_ends (K : Binary64 → Binary64 → Binary64) (W : L64Words) :
    AcoshEnds64 (acosh64F K W) := by
  refine ⟨?_, fun x hx hi => ?_⟩
  · unfold acosh64F Mathri.F64.inf64
    rw [sp64_bits, sp64_inf_val]; norm_num
  have hw := toNatBits_lt64 x
  unfold acosh64F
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
/-- **`acosh_p0` is faithful**, with no axiom. -/
theorem acosh64F_faithful {K : Binary64 → Binary64 → Binary64} (hK : LnAddSpec K)
    {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : AcoshSpec64 (acosh64F K W) 0 := by
  refine ⟨fun x hx h1 => ?_, acosh64F_ends K W⟩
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
  unfold acosh64F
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
    exact acoshKF_spec hK hI hx
      (by rw [va, ← wa_one1]; exact sp64_le (by norm_num) (by omega))
      (fun h => by
        rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le (by omega) h.le)
      (fun h => by
        rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le (by norm_num) (by omega))

end Mathri.Asinh
