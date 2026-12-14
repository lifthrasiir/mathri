/-
**The binary64 `atanh_cr` is correctly rounded** (`atanhCRF_spec`), given its accurate path on
`2^-27 ≤ |x| < 1` (`AtAccSpec`):

* `|x| < 2^-27`: `x` (`atCR_tiny`, no axiom);
* `2^-27 ≤ |x| < 2^-26`: the accurate path;
* `2^-26 ≤ |x| < 1`: when the ends of Ziv's test are the same binary64, it is `RN(log t)`,
  `t = (1 + |x|)/(1 - |x|)` (`asZiv_spec` on `atCRArg_spec`); halved, `RN(log t/2) = RN(artanh |x|)`
  (`atCR_half`), the sign of `x` put back (`as_odd_cr`); otherwise the accurate path;
* `±1`: `±∞`; every other input outside `(-1, 1)`: NaN.
-/
module

public import Mathri.Asinh.F64.CR.AtanhFn
import Mathri.Asinh.F64.CR.AtanhTiny
import Mathri.Asinh.F64.CR.Spec
public import Mathri.Asinh.F64.AtanhSpec
import Mathri.Atan.F64.SpecWord
import Mathri.Log.F64.CR.Spec

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (sp64_wa_as sp64_dom)

set_option exponentiation.threshold 2000

/-- What the accurate path promises, on the word of `x`. -/
def AtAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 1 →
    Fin64 (acc (F64.bits64 x)) ∧
      val (acc (F64.bits64 x)) = Model.roundAt fmt (Real.artanh (val x))

theorem atCRwTiny_toNat : atCRwTiny.toNat = 0x3e40000000000000 := rfl

theorem atCR_wa27 : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num

/-- **The halving**: `RN(ℓ)·0.5 = RN(ℓ/2)`, exact, for `2^-30 ≤ ℓ ≤ 2^10`. -/
private theorem atCR_half {z : Binary64} (fz : Fin64 z) {ℓ : ℝ} (hz : val z = Model.roundAt fmt ℓ)
    (h1 : 1 / 2 ^ 30 ≤ ℓ) (h2 : ℓ ≤ 2 ^ 10) :
    Fin64 (z * d64 wHalfAt) ∧ val (z * d64 wHalfAt) = Model.roundAt fmt (ℓ / 2) := by
  obtain ⟨fh, vh⟩ := atanh_half_spec
  have g1 : OnGrid ((1 : ℤ) * (2 : ℝ) ^ (-30 : ℤ)) :=
    onGrid_of_int 1 (-30) (by norm_num) (by norm_num)
  have g2 : OnGrid ((1 : ℤ) * (2 : ℝ) ^ (10 : ℤ)) := onGrid_of_int 1 10 (by norm_num) (by norm_num)
  have y1 : (2 : ℝ) ^ (-30 : ℤ) ≤ val z := by
    have := Model.roundAt_mono fmt (show ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-30 : ℤ) ≤ ℓ by
      norm_num; linarith only [h1])
    rwa [roundAt_of_onGrid g1, ← hz, Int.cast_one, one_mul] at this
  have y2 : val z ≤ 2 ^ (10 : ℤ) := by
    have := Model.roundAt_mono fmt (show ℓ ≤ ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (10 : ℤ) by
      norm_num; linarith only [h2])
    rwa [roundAt_of_onGrid g2, ← hz, Int.cast_one, one_mul] at this
  have hz0 : 0 < val z := lt_of_lt_of_le (zpow_pos (by norm_num) _) y1
  have p : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-31 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e31 : (2 : ℝ) ^ (-30 : ℤ) * 2 ^ (-1 : ℤ) = 2 ^ (-31 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have hzh : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z * 2 ^ (-1 : ℤ)| := by
    rw [abs_of_pos (mul_pos hz0 (zpow_pos (by norm_num) _))]
    refine p.trans ?_
    rw [← e31]; exact mul_le_mul_of_nonneg_right y1 (zpow_pos (by norm_num) _).le
  have hz1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z| := by
    rw [abs_of_pos hz0]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) y1
  have fm : Fin64 (z * d64 wHalfAt) := mul_fin fz fh (by
    rw [vh, abs_of_pos (mul_pos hz0 (zpow_pos (by norm_num) _))]
    have : (2 : ℝ) ^ (10 : ℤ) * 2 ^ (-1 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_right y2 (zpow_pos (by norm_num) _).le) this)
  refine ⟨fm, ?_⟩
  have hl0 : 0 < ℓ := lt_of_lt_of_le (by norm_num) h1
  have hl1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |ℓ| := by
    rw [abs_of_pos hl0]
    refine le_trans ?_ h1
    rw [show (1 : ℝ) / 2 ^ 30 = 2 ^ (-30 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hl2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |ℓ * 2 ^ (-1 : ℤ)| := by
    rw [abs_of_pos (mul_pos hl0 (zpow_pos (by norm_num) _))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (-30 : ℤ) ≤ ℓ by
      rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]; exact h1) (zpow_pos (by norm_num) _).le)
    rw [e31]; exact p
  rw [mul_val fm, vh, roundAt_mul_two_zpow (-1) hz1 hzh, roundAt_of_onGrid (onGrid_val fz),
    show ℓ / 2 = ℓ * 2 ^ (-1 : ℤ) by rw [zpow_neg_one, div_eq_mul_inv],
    roundAt_mul_two_zpow (-1) hl1 hl2, hz]

set_option maxRecDepth 20000 in
/-- **Ziv's test, the halving and the choice** on `a = |x|`, `2^-26 ≤ a ≤ 1 - 2^-53`. -/
private theorem atCRSel_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : AtAccSpec acc) {x a : Binary64} (hx : Fin64 x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (fa : Fin64 a)
    (va : val a = wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)) (hxa : |val x| = val a)
    (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a ≤ 1 - 1 / 2 ^ 53) :
    Fin64 (atCRSel (asZivN nf W (atCRArg nf a).2 (atCRArg nf a).1) acc x) ∧
      val (atCRSel (asZivN nf W (atCRArg nf a).2 (atCRArg nf a).1) acc x) =
        Model.roundAt fmt (Real.artanh (val x)) := by
  unfold atCRSel
  split_ifs with hxor
  · exact hA x hx (by rw [hxa]; exact le_trans (by norm_num) ha0)
      (by rw [hxa]; linarith only [ha1])
  · have heq := eq_of_xor hxor
    obtain ⟨fc, fX, hlo, h1, h2⟩ := atCRArg_spec nf fa ha0 ha1
    have hA0 : 0 ≤ val a := le_trans (by norm_num) ha0
    have hA1 : val a < 1 := by linarith only [ha1]
    have hTL : 1 / 2 ^ 26 ≤ Real.log ((1 + val a) / (1 - val a)) :=
      ha0.trans (log_atanhT_ge hA0 hA1)
    have hℓ0 : 0 ≤ Real.log ((1 + val a) / (1 - val a)) := le_trans (by norm_num) hTL
    have hℓ1 := asL_le (abs_logb2_normal fX hlo) hℓ0 h1 h2
    obtain ⟨fz, vz⟩ := asZivN_spec nf hI fX hlo fc (le_trans (by norm_num) hTL) hℓ1 h2 h1 heq
    obtain ⟨fh, vh⟩ := atCR_half fz vz (le_trans (by norm_num) hTL) (by linarith only [hℓ1])
    rw [← artanh_half hA0 hA1, va] at vh
    exact as_odd_cr artanh_odd hx hn fh vh

set_option maxRecDepth 8000 in
/-- `atanh_cr` at `±1`, off `[-1, 1]` and on `±0`. -/
private theorem atanhCRF_ends (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) :
    AtanhEnds64 (atanhCRF nf W acc) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold atanhCRF; rfl
  · unfold atanhCRF; rfl
  · unfold atanhCRF
    rw [sp64_absW]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < F64.wOne64 + 1 :=
      fun h => hx (sp64_dom h)
    unfold F64.wOne64 at h1
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact sp64_isNaN_nan
  · have h := sp64_zero hx h0
    unfold atanhCRF; rw [sp64_absW, h, atCRwTiny_toNat]; norm_num

set_option maxRecDepth 8000 in
/-- **`atanh_cr` is correctly rounded**, given its accurate path. -/
private theorem atanhCRF_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : AtAccSpec acc) : AtanhSpec64CR (atanhCRF nf W acc) := by
  refine ⟨fun x hx hx1 => ?_, atanhCRF_ends nf W acc⟩
  have hfl := sp64_fin_lt hx
  unfold atanhCRF
  rw [sp64_absW, atCRwTiny_toNat, wTiny_toNat]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000
    · -- tiny: `x`
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      refine ⟨hx, ?_⟩
      have := sp64_abs_le_of hx (c := 0x3e40000000000000) (by norm_num) h2
      rw [atCR_wa27, max_eq_left (by norm_num)] at this
      exact (atCR_tiny hx this).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa ta va
      by_cases h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
        exact hA x hx (by rw [hxa, ← atCR_wa27]; exact sp64_le (by norm_num) (by omega)) hx1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
        exact atCRSel_spec nf hI hA hx hn fa va (by rw [hxa, va])
          (by rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
          (by rw [va, ← atanh_wa_lt1]; exact sp64_le hn (by omega))
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := F64.wOne64) (c := ExecFloat.Binary.toNatBits x % 2 ^ 63)
      (by unfold F64.wOne64; norm_num) (by unfold F64.wOne64; omega)
    rw [sp64_wa_one, ← hv] at this
    exact absurd hx1 (not_lt.2 this)

/-- **`atanh_cr` as a program is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem atanhCRFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : AtAccSpec accF) (name : String) :
    AtanhSpec64CR (atanhCRFn nf W acc name).run := by
  rw [show (atanhCRFn nf W acc name).run = atanhCRF nf W accF from
    funext (atanhCRFn_run nf W hacc name)]
  exact atanhCRF_spec nf hI hA

end Mathri.Asinh
