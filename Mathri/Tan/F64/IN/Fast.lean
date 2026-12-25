/-
The fast path of the binary64 `tan_in`: the quotient `q + ql` of `mathri_tan_cr`'s pair kernel
(within `2^-61·|tan x|`, `Mathri.Tan.tanPair_spec`), then the test and the step toward zero of
`Mathri.Sin.zStep` with `e = 2^-60` in place of Ziv's test. When the test passes, the result is a
strict truncation of `tan x` (`Mathri.F64.TruncOK`).
-/
module

public import Mathri.Tan.F64.CR.Fn
public import Mathri.Sin.F64.IN.Near
import Mathri.Cos.F64.Lower

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 10000

/-- The quotient kernel of `tan_in` at the table entries `i` and `i + 64` (`wE80`). -/
def tanKerZIn (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 :=
  zStep (ExecFloat.Binary.ofNatBits wE80) (tanPair kp i rh rl).1 (tanPair kp i rh rl).2

/-- **The promise of a kernel of `tan_in`**: as `TanKerCROK`, a non-finite value (the test failed)
or a strict truncation of `tan x`. -/
def TanKerZOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - (x - K * Real.pi / 128)| ≤ 1 / 2 ^ 102 * |x - K * Real.pi / 128| + 1 / 2 ^ 128 →
    1 / 2 ^ 61 ≤ |Real.sin x| → 1 / 2 ^ 61 ≤ |Real.cos x| →
    ¬ Fin64 (ker i rh rl) ∨ TruncOK (ker i rh rl) (Real.tan x)

/-- **The test and step toward zero on a quotient within `K·|tan x|`** with width `wE` give a
strict truncation of `tan x` or a non-finite value. -/
theorem tanZStepG_ok {wE : ℕ} {h l : Binary64} {x K e : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (fE : Fin64 (ExecFloat.Binary.ofNatBits wE : Binary64))
    (vE : val (ExecFloat.Binary.ofNatBits wE : Binary64) = e)
    (he0 : 0 < e) (he1 : e ≤ 1 / 2 ^ 50) (hK0 : 0 ≤ K) (hK1 : K ≤ 1 / 2 ^ 58)
    (hKe : K * (1 + 1 / 2 ^ 9) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 120 ≤ e * (1 - 1 / 2 ^ 52))
    (hrel : |val h + val l - Real.tan x| ≤ K * |Real.tan x|)
    (hlr : |val l| ≤ 1 / 2 ^ 10 * |Real.tan x|)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    ¬ Fin64 (zStep (ExecFloat.Binary.ofNatBits wE) h l) ∨
      TruncOK (zStep (ExecFloat.Binary.ofNatBits wE) h l) (Real.tan x) := by
  have hC0 : (0 : ℝ) < |Real.cos x| := lt_of_lt_of_le (by norm_num) hC
  have hT : |Real.tan x| ≤ 2 ^ 61 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ hC0]
    have := Real.abs_sin_le_one x
    calc |Real.sin x| ≤ 1 := this
      _ = 2 ^ 61 * (1 / 2 ^ 61) := by norm_num
      _ ≤ 2 ^ 61 * |Real.cos x| := by gcongr
  have hTl : 1 / 2 ^ 61 ≤ |Real.tan x| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ hC0]
    have := Real.abs_cos_le_one x
    have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 61)
    linarith only [this, hS]
  exact zStep_ok fh fl fE vE he0 he1 hK0 hK1 hKe hrel hlr hTl (hT.trans (by norm_num))

/-- **The test and step toward zero on a quotient within `75·2^-69·|tan x|`** (`wE80`). -/
theorem tanZStep_ok {h l : Binary64} {x : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hrel : |val h + val l - Real.tan x| ≤ 75 / 2 ^ 69 * |Real.tan x|)
    (hlr : |val l| ≤ 1 / 2 ^ 48 * |Real.tan x|)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    ¬ Fin64 (zStep (ExecFloat.Binary.ofNatBits wE80) h l) ∨
      TruncOK (zStep (ExecFloat.Binary.ofNatBits wE80) h l) (Real.tan x) := by
  obtain ⟨fE, vE⟩ := wE80_val
  exact tanZStepG_ok (e := 5 / 2 ^ 65) fh fl fE (by rw [vE]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hrel
    (hlr.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hS hC

/-- **The kernel of `tan_in` keeps its promise.** -/
theorem tanKerZIn_ok {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64KerPOK kp) : TanKerZOK (tanKerZIn kp) := by
  intro i K rh rl x hi frh frl hh hl hrh0 hr hred hS hC
  obtain ⟨fh, fl, hrel, hlr⟩ := tanPair_spec hk hi frh frl hh hl hrh0 hr hred hS hC
  exact tanZStep_ok fh fl hrel hlr hS hC

/-- A fast path's promise for `tan_in`: on a finite `x` with `|x| ≥ 2^-27`, a non-finite value or
a strict truncation of `tan x`. -/
def TanFastZOK (F : Binary64 → Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → ¬ Fin64 (F x) ∨ TruncOK (F x) (Real.tan (val x))

set_option maxRecDepth 10000 in
/-- **The fast path of `tan_in` is a strict truncation or not finite**: the `sin` family's dispatch
(`c64FastG`) with a kernel that keeps `TanKerZOK`. -/
theorem tanFastZ_ok {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hcw : C64CWOK cw) (hk : TanKerZOK ker) :
    TanFastZOK (c64FastG cw ker) := by
  intro x hx hlo
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hS := sin_lower27 hx hlo
  have hC := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  unfold c64FastG
  rw [word64_abs_toNat, c3, hux, c4]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52
  · -- Cody–Waite
    simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [e30] at hhi
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := hcw hx hlo hhi
    refine hk (K := K) ?_ frh frl hh hl hrh0 hr hred hS hC
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := toNatBits_lt64 (cw x).1
    omega
  -- Payne–Hanek, on `|x|`
  simp only [hc, ↓reduceIte]
  obtain ⟨hlo30, hpos, hneg⟩ := le_abs_of_word hx (T := 1053) (by norm_num) (by omega)
  rw [e30] at hlo30
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := d1PH_spec hx hlo30
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact hS
    · rw [Real.sin_neg, abs_neg]; exact hS
  have hC' : 1 / 2 ^ 61 ≤ |Real.cos (|val x|)| := by rwa [Real.cos_abs]
  have hres := hk hidx frh frl hh hl hrh0 (x := |val x|) hr hred hS' hC'
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · simp only [hs, ↓reduceIte]
    rw [abs_of_nonneg (hpos hs)] at hres
    exact hres
  · simp only [hs, ↓reduceIte]
    have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
    rw [hn, Real.tan_neg] at hres
    have hfn : ∀ y : Binary64, Fin64 (-y) ↔ Fin64 y := fun y => by
      unfold Fin64; rw [ExecFloat.Binary.isFinite_neg]
    rcases hres with h | h
    · left; rwa [hfn]
    · right
      have := truncOK_neg h
      rwa [neg_neg] at this

/-! ## The tight test

On the reductions of `tan` the quotient is within `(2^-69 + 2^-96)·|tan x|` (`tanPairT_spec`), as the second
stage of `mathri_tan_cr` uses, and the test is `3·2^-69` wide (`wE3`). -/

/-- The quotient kernel with the tight test. -/
def tanKerZT (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 :=
  zStep (ExecFloat.Binary.ofNatBits wE3) (tanPair kp i rh rl).1 (tanPair kp i rh rl).2

/-- **The promise of the kernel**: `TanKerCROK` with a strict truncation of `tan x` in place of `RN(tan x)`. -/
def TanKerZTOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x t : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → 0 ≤ t → t ≤ 1 / 2 ^ 76 →
    t ≤ 1 / 2 ^ 22 * (|Real.sin x| * |Real.cos x|) → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + t →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - (x - K * Real.pi / 128)| ≤ 1 / 2 ^ 102 * |x - K * Real.pi / 128| + 1 / 2 ^ 51 * t →
    1 / 2 ^ 61 ≤ |Real.sin x| → 1 / 2 ^ 61 ≤ |Real.cos x| →
    ¬ Fin64 (ker i rh rl) ∨ TruncOK (ker i rh rl) (Real.tan x)

/-- **The kernel keeps its promise.** -/
theorem tanKerZT_ok {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64KerPTOK kp) : TanKerZTOK (tanKerZT kp) := by
  intro i K rh rl x t hi frh frl hh ht0 ht1 hts hl hrh0 hr hred hS hC
  obtain ⟨fh, fl, hrel, hlr⟩ := tanPairT_spec hk hi frh frl hh ht0 ht1 hts hl hrh0 hr hred hS hC
  obtain ⟨fE, vE⟩ := wE3_val
  exact tanZStepG_ok (e := 3 / 2 ^ 69) fh fl fE (by rw [vE]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hrel
    (hlr.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hS hC

set_option maxRecDepth 10000 in
/-- **The fast path with the tight test is a strict truncation or not finite.** -/
theorem tanFastZT_ok {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hcw : C64CWTOK cw) (hk : TanKerZTOK ker) :
    TanFastZOK (c64FastG cw ker) := by
  intro x hx hlo
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hS := sin_lower27 hx hlo
  have hC := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  unfold c64FastG
  rw [word64_abs_toNat, c3, hux, c4]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52
  · -- Cody–Waite
    simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [e30] at hhi
    obtain ⟨K, t, hidx, frh, frl, hr, hh, ht0, ht1, hts, hl, hrh0, hred⟩ := hcw hx hlo hhi
    refine hk (K := K) ?_ frh frl hh ht0 ht1 hts hl hrh0 hr hred hS hC
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := toNatBits_lt64 (cw x).1
    omega
  -- Payne–Hanek, on `|x|`
  simp only [hc, ↓reduceIte]
  obtain ⟨hlo30, hpos, hneg⟩ := le_abs_of_word hx (T := 1053) (by norm_num) (by omega)
  rw [e30] at hlo30
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := d1PH_specT hx hlo30
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact hS
    · rw [Real.sin_neg, abs_neg]; exact hS
  have hC' : 1 / 2 ^ 61 ≤ |Real.cos (|val x|)| := by rwa [Real.cos_abs]
  have hres := hk hidx frh frl hh (t := 1 / 2 ^ 84) (by norm_num) (by norm_num) (sc_of_lower hS' hC') hl
    hrh0 (x := |val x|) hr (hred.trans (add_le_add le_rfl (by norm_num))) hS' hC'
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · simp only [hs, ↓reduceIte]
    rw [abs_of_nonneg (hpos hs)] at hres
    exact hres
  · simp only [hs, ↓reduceIte]
    have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
    rw [hn, Real.tan_neg] at hres
    have hfn : ∀ y : Binary64, Fin64 (-y) ↔ Fin64 y := fun y => by
      unfold Fin64; rw [ExecFloat.Binary.isFinite_neg]
    rcases hres with h | h
    · left; rwa [hfn]
    · right
      have := truncOK_neg h
      rwa [neg_neg] at this

end Mathri.Tan
