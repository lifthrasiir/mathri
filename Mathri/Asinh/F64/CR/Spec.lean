/-
**The binary64 `asinh_cr` is correctly rounded** (`asinhCRF_spec`), given its accurate path on
`|x| ≥ 2^-26` (`AsAccSpec`):

* `|x| < 2^-26`: `x` (`asCR_tiny`, no axiom);
* `2^-26 ≤ |x| < 2^1022`: when the ends of Ziv's test are the same binary64, it is `RN(asinh |x|)`
  (`asZiv_spec` on `asArgCR_spec`), the sign of `x` put back (`Mathri.Atan.fk_odd_cr`); otherwise the
  accurate path;
* `|x| ≥ 2^1022`: the accurate path;
* `±∞` and NaN: `x`.
-/
module

public import Mathri.Asinh.F64.CR.FastArg
public import Mathri.Asinh.F64.CR.FastZivF
import Mathri.Asinh.F64.CR.Tiny
public import Mathri.Asinh.F64.Spec
import Mathri.Log.F64.CR.Spec
import Mathri.Asinh.F64.Core

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (sp64_wa_as)

set_option exponentiation.threshold 2000

/-- What the accurate path promises, on the word of `x`. -/
def AsAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| →
    Fin64 (acc (F64.bits64 x)) ∧
      val (acc (F64.bits64 x)) = Model.roundAt fmt (Real.arsinh (val x))

theorem wHuge_toNat : wHuge.toNat = 0x7fd0000000000000 := rfl

theorem wa_huge : wordAbs 0x7fd0000000000000 = 2 ^ 1022 := by unfold wordAbs; norm_num

/-- `ℓ ≤ 750` from `log X ≤ 745`. -/
theorem asL_le {X c ℓ : ℝ} (hX : |Real.logb 2 X| ≤ 1074) (hℓ : 0 ≤ ℓ)
    (h1 : |Real.log X + c - ℓ| ≤ ℓ / 2 ^ 68) (h2 : |c| ≤ ℓ / 2 ^ 20) : ℓ ≤ 750 := by
  have hL := Mathri.Real.log2_lt
  have hL0 := Mathri.Real.log2_pos
  have hlog : Real.log X ≤ 745 := by
    rw [Mathri.Real.log_eq_logb2]
    have := (abs_le.1 hX).2
    nlinarith only [this, hL, hL0, (abs_le.1 hX).1]
  have a := (abs_le.1 h1).1
  have b := (abs_le.1 h2).2
  have : ℓ / 2 ^ 68 + ℓ / 2 ^ 20 ≤ ℓ / 2 := by
    have : ℓ / 2 ^ 68 ≤ ℓ / 4 := div_le_div_of_nonneg_left hℓ (by norm_num) (by norm_num)
    have : ℓ / 2 ^ 20 ≤ ℓ / 4 := div_le_div_of_nonneg_left hℓ (by norm_num) (by norm_num)
    linarith
  linarith only [a, b, this, hlog]

/-- **The odd shell**: the sign of `x` put on `RN(g(|x|))` gives `RN(g(x))` (as
`Mathri.Atan.fk_odd_cr`). -/
theorem as_odd_cr {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x z : Binary64} (hx : Fin64 x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (fz : Fin64 z)
    (hv : val z = Model.roundAt fmt (g (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)))) :
    Fin64 (Mathri.F64.a64Sgn z x) ∧ val (Mathri.F64.a64Sgn z x) = Model.roundAt fmt (g (val x)) := by
  rw [sp64_sgn, sp64_val_sign hx hn]
  split_ifs
  · rw [one_mul]; exact ⟨fz, hv⟩
  · refine ⟨neg_fin fz, ?_⟩
    rw [val_neg fz, neg_one_mul, hodd, Model.roundAt_neg_nearest, hv]

set_option maxRecDepth 20000 in
/-- **Ziv's test and the choice** on `a = |x|`, `2^-26 ≤ a < 2^1022`. -/
private theorem asSel_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : AsAccSpec acc) {x a : Binary64} (hx : Fin64 x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (fa : Fin64 a)
    (va : val a = wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)) (hxa : |val x| = val a)
    (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a < 2 ^ 1022)
    (hs : (F64.bits64 a).toNat < wBig.toNat → val a ≤ 2 ^ 25)
    (hb : ¬ (F64.bits64 a).toNat < wBig.toNat → 2 ^ 25 ≤ val a) :
    Fin64 (asSel (asZivN nf W (asArgCR nf a).2 (asArgCR nf a).1) acc x) ∧
      val (asSel (asZivN nf W (asArgCR nf a).2 (asArgCR nf a).1) acc x) =
        Model.roundAt fmt (Real.arsinh (val x)) := by
  unfold asSel
  split_ifs with hxor
  · exact hA x hx (by rw [hxa]; exact ha0)
  · have heq := eq_of_xor hxor
    obtain ⟨fc, fX, hlo, h1, h2⟩ := asArgCR_spec nf fa ha0 ha1 hs hb
    have hL := arsinh_ge ha0
    have hℓ1 := asL_le (abs_logb2_normal fX hlo) (le_trans (by norm_num) hL) h1 h2
    obtain ⟨fz, vz⟩ := asZivN_spec nf hI fX hlo fc (le_trans (by norm_num) hL) hℓ1 h2 h1 heq
    rw [va] at vz
    exact as_odd_cr Real.arsinh_neg hx hn fz vz

set_option maxRecDepth 8000 in
/-- `asinh_cr` on NaN, `±∞` and `±0`. -/
private theorem asinhCRF_ends (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) :
    AsinhEnds64 (asinhCRF nf W acc) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold asinhCRF Mathri.F64.inf64
    rw [sp64_absW, sp64_inf_val]; norm_num
  · unfold asinhCRF Mathri.F64.ninf64
    rw [sp64_absW, sp64_ninf_val]; norm_num
  · have h := sp64_nan_word hx
    unfold asinhCRF
    rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact hx
  · have h := sp64_zero hx h0
    unfold asinhCRF
    rw [sp64_absW, h, wTiny_toNat]; norm_num

set_option maxRecDepth 8000 in
/-- **`asinh_cr` is correctly rounded**, given its accurate path. -/
private theorem asinhCRF_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : AsAccSpec acc) : AsinhSpec64CR (asinhCRF nf W acc) := by
  refine ⟨fun x hx => ?_, asinhCRF_ends nf W acc⟩
  have hfl := sp64_fin_lt hx
  unfold asinhCRF
  rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), wTiny_toNat, wHuge_toNat]
  split_ifs with h2 h3
  · -- tiny: `x`
    refine ⟨hx, ?_⟩
    have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
    rw [sp64_wa_as, max_eq_left (by norm_num)] at this
    exact (asCR_tiny hx this).symm
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (F64.bits64 (F64.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    exact asSel_spec nf hI hA hx hn fa va (by rw [hxa, va])
      (by rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← wa_huge]; exact sp64_lt hn h3)
      (fun h => by
        rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le hn h.le)
      (fun h => by
        rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le (by norm_num) (by omega))
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
    refine hA x hx ?_
    rw [hxa, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega)

/-- **`asinh_cr` as a program is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem asinhCRFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : AsAccSpec accF) (name : String) :
    AsinhSpec64CR (asinhCRFn nf W acc name).run := by
  rw [show (asinhCRFn nf W acc name).run = asinhCRF nf W accF from
    funext (asinhCRFn_run nf W hacc name)]
  exact asinhCRF_spec nf hI hA

end Mathri.Asinh
