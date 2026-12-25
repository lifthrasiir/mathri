/-
**The correctly rounded binary64 `atanpi`** (axiom `Mathri.TMD.atanpi_tmd`): the model
`atanpi64CRF` around the cold accurate path `atanpiColdF` keeps `AtanpiSpec64CR`
(`atanpi64CRF_spec`).

* the cold path rounds right below `2^54` (`atanpiColdF_spec`): the tiny path below `2^-60`
  (`Mathri.Atanpi.tiny_rn`), `atanpiAcc` above (`atanpiAcc_spec`), and keeps the signed zeros;
* the fast path's pair, `atan`'s times `1/π`, meets Ziv's test at `2^-62` (`mulZ_ziv`, `ziv62`);
* `|x| ≥ 2^54` gives `±1/2`: `arctan x/π` is within `2^-54/π < 2^-55` of `±1/2`.
-/
module

public import Mathri.Atanpi.F64.CR.Fn
public import Mathri.Atanpi.Spec
public import Mathri.Atan.F64.CR.AccInst
import Mathri.Atanpi.F64.AccSpec
import Mathri.Atanpi.F64.CR.TMD
import Mathri.Atanpi.F64.TinySpec
import Mathri.Atanpi.F64.Ziv
import Mathri.Atan.F64.CR.FastSpecAtan
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Atan.F64.CR.AccSpecErr
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real

variable {fm : Bool}

theorem fk_E62 : Fin64 (d64 wE62) ∧ val (d64 wE62) = 1 / 2 ^ 62 := by
  have := of_decodes (w := wE62) (q := 1 / 2 ^ 62) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

theorem fk_half : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 := by
  have := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

/-- **Ziv's test at `2^-62`.** -/
theorem ap_sel {k : Binary64 × Binary64} {y : ℝ} (hz : ZivIn62 k y) {acc : BitVec 64 → Binary64}
    {x : Binary64} {P : Binary64 → Prop} (hacc : P (acc (bits64 x)))
    (hf : ∀ z : Binary64, Fin64 z → val z = Model.roundAt fmt y → P (a64Sgn z x)) :
    P (ap64Sel k acc x) := by
  unfold ap64Sel
  by_cases hb : 0 < (bits64 (ap64Ziv k).1 ^^^ bits64 (ap64Ziv k).2).toNat
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]; exact hacc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
    have heq : k.1 + (k.2 - k.1 * d64 wE62) = k.1 + (k.2 + k.1 * d64 wE62) := fk_xor_eq hb
    obtain ⟨fh, fl, hy, hl, hlow, hy1⟩ := hz
    obtain ⟨fE, vE⟩ := fk_E62
    obtain ⟨f, v⟩ := ziv62 fh fl fE vE hy hl hlow hy1 (by rw [heq])
    exact hf _ f v

theorem atanpiR_neg (t : ℝ) : atanpiR (-t) = -atanpiR t := by
  unfold atanpiR; rw [arctan_neg, neg_div]

/-- **`|x| ≥ 2^54`**: `RN(arctan t/π) = 1/2`. -/
theorem rn_atanpi_big {t : ℝ} (ht : 2 ^ 54 ≤ t) : Model.roundAt fmt (atanpiR t) = 1 / 2 := by
  have hg : OnGrid (1 / 2 : ℝ) := by
    have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have e := arctan_inv_of_pos ht0
  have hi0 : 0 ≤ arctan t⁻¹ := arctan_nonneg.2 (inv_nonneg.2 ht0.le)
  have hi1 : arctan t⁻¹ ≤ 1 / 2 ^ 54 := by
    have h1 : arctan t⁻¹ ≤ t⁻¹ := by
      have := Mathri.Real.abs_arctan_le t⁻¹
      rw [abs_of_nonneg hi0, abs_of_nonneg (inv_nonneg.2 ht0.le)] at this; exact this
    have h2 : t⁻¹ ≤ 1 / 2 ^ 54 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) ht
    linarith only [h1, h2]
  have hp := pi_pos
  have hp3 := pi_gt_three
  refine fk_rn_near hg (-2) (by norm_num) ?_
  have hv : atanpiR t - 1 / 2 = -(arctan t⁻¹ / π) := by
    unfold atanpiR; rw [e]; field_simp; ring
  rw [hv, abs_neg, abs_of_nonneg (by positivity), show (-2 : ℤ) - 52 = -54 by norm_num]
  have : arctan t⁻¹ / π ≤ 1 / 2 ^ 54 / 3 := by
    rw [div_le_div_iff₀ hp (by norm_num)]; nlinarith only [hi0, hi1, hp3]
  have h54 : (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 := by norm_num
  rw [h54]; linarith only [this]

private theorem tpOut_zero {w : ℕ} (hw : w < 2 ^ 64) (h : w % 2 ^ 63 = 0) : tpOut false w = w := by
  have hE : arcE w = 0 := by unfold arcE; rw [h]; rfl
  have hK : tpK w = 0 := by unfold tpK; rw [ite_eq_left hE]; omega
  have hN : tpN w = 0 := by
    unfold tpN tpT0; rw [ite_eq_left (by omega), hK]; simp
  unfold tpOut arcS
  rw [hN]
  by_cases hs : 2 ^ 63 ≤ w
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hs]; omega
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hs]; omega

/-- **The cold accurate path keeps the signed zeros.** -/
theorem atanpiColdF_zero (D : ArcAccData) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    atanpiColdF D (bits64 x) = x := by
  have hz := sp64_zero hx h0
  have hb := sp64_bits x
  rw [atanpiColdF_tiny D (by rw [hb, hz]; unfold wTiny60; norm_num), hb,
    tpOut_zero (toNatBits_lt64 x) hz, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **The cold accurate path rounds right** below `2^54`. -/
theorem atanpiColdF_spec {D : ArcAccData} (hI : ArcAccInst D) (hL : ArcLinOK D = true) {x : Binary64}
    (hx : Fin64 x) (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4350000000000000) :
    Fin64 (atanpiColdF D (bits64 x)) ∧
      val (atanpiColdF D (bits64 x)) = Model.roundAt fmt (atanpiR (val x)) := by
  have hb := sp64_bits x
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny60
  · rw [atanpiColdF_tiny D (by rw [hb]; exact h1), hb]
    by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0
    · rw [tpOut_zero (toNatBits_lt64 x) hz, ExecFloat.Binary.ofNatBits_toNatBits]
      have hv : val x = 0 := by
        rw [val_of_word_sub x (by omega), show ExecFloat.Binary.toNatBits x % 2 ^ 52 = 0 by omega]
        simp
      refine ⟨hx, ?_⟩
      rw [hv]; unfold atanpiR; rw [arctan_zero, zero_div, roundAt_of_onGrid onGrid_zero]
    · exact tiny_rn hx h1 hz atanpi_tiny atanpiR_neg le_rfl (Mathri.TMD.atanpi_tmd x hx trivial)
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wTiny60 at h1; omega
    obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
    have hlo : 1 / 2 ^ 60 ≤ |val x| := by
      rw [hxa, show (1 : ℝ) / 2 ^ 60 = wordAbs wTiny60 by unfold wordAbs wTiny60; norm_num]
      exact sp64_le (by unfold wTiny60; norm_num) (by omega)
    have hhi : |val x| < 2 ^ 54 := by rw [hxa, ← sp64_wa_huge]; exact sp64_lt hn hw
    obtain ⟨hP, f, v⟩ := atanpiAcc_spec hI hx hlo hhi
    rw [atanpiColdF_acc hL (by rw [hb]; exact h1) (by rw [hb]; exact hP), hb]
    exact ⟨f, v⟩

/-- `atanpi` on NaN, `±∞` and `±0`. -/
private theorem atanpi64CRF_ends (W : A64CRWords) {acc accT : BitVec 64 → Binary64}
    (h0 : ∀ x : Binary64, Fin64 x → val x = 0 → accT (bits64 x) = x) :
    AtanpiEnds64 (atanpi64CRF fm W acc accT) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx hz => ?_⟩
  · have h := sp64_nan_word hx
    unfold atanpi64CRF; rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact sp64_isNaN_nan
  · unfold atanpi64CRF; rw [sp64_absW, sp64_inf_val, sp64_sgn, sp64_inf_val]
    simp only [show 0x7ff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; rfl
  · unfold atanpi64CRF; rw [sp64_absW, sp64_ninf_val, sp64_sgn, sp64_ninf_val]
    simp only [show 0xfff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; decide
  · have h := sp64_zero hx hz
    unfold atanpi64CRF; rw [sp64_absW, h]; norm_num
    exact h0 x hx hz

/-- **`atanpi` `cr` is correctly rounded**, given its accurate path below `2^54`. -/
theorem atanpi64CRF_spec {W : A64CRWords} (hI : A64CRInst W) {acc accT : BitVec 64 → Binary64}
    (hacc : ∀ x : Binary64, Fin64 x → ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4350000000000000 →
      Fin64 (acc (bits64 x)) ∧ val (acc (bits64 x)) = Model.roundAt fmt (atanpiR (val x)))
    (haccT : ∀ x : Binary64, Fin64 x → ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4350000000000000 →
      Fin64 (accT (bits64 x)) ∧ val (accT (bits64 x)) = Model.roundAt fmt (atanpiR (val x)))
    (h0 : ∀ x : Binary64, Fin64 x → val x = 0 → accT (bits64 x) = x) :
    AtanpiSpec64CR (atanpi64CRF fm W acc accT) := by
  refine ⟨fun x hx => ?_, atanpi64CRF_ends (fm := fm) W h0⟩
  have hfl := sp64_fin_lt hx
  unfold atanpi64CRF
  rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  split_ifs with h1 h2
  · exact haccT x hx h1
  · -- main
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hlo : 1 / 2 ^ 27 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      rw [← sp64_wa_at]; exact sp64_le (by norm_num) (by omega)
    have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 2 ^ 54 := by
      rw [← sp64_wa_huge]; exact sp64_lt hn h1
    have hz := fk_atanF (fm := fm) (a64K2_ok hI) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
      (fun h => by
        rw [hb] at h; rw [va, ← sp64_wa_one]
        exact sp64_le hn (by unfold wOne64 at h ⊢; omega))
      (fun h => by
        rw [hb] at h
        have := sp64_le (by unfold wOne64; norm_num) (not_lt.1 h)
        rw [sp64_wa_one1] at this; rw [va]
        exact lt_of_lt_of_le (by norm_num) this)
    have hT0 : 1 / 2 ^ 59 ≤ Real.arctan (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) := by
      rw [va]; exact le_trans (by norm_num) (arc_atan_lb hlo)
    have hT1 : Real.arctan (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) ≤ 7 / 2 := by
      have := arctan_lt_pi_div_two (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)))
      linarith only [this, pi_lt_d2]
    have hz2 := mulZ_ziv fm hz hT0 hT1
    refine ap_sel (P := fun z => Fin64 z ∧ val z = Model.roundAt fmt (atanpiR (val x))) hz2
      (hacc x hx (by omega)) (fun z fz vz => ?_)
    rw [va, mul_one_div] at vz
    exact fk_odd_cr atanpiR_neg hx hn fz vz
  · -- huge: `±1/2`
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have hw : 2 ^ 54 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)
    refine fk_odd_cr atanpiR_neg hx hn fk_half.1 ?_
    rw [fk_half.2, rn_atanpi_big hw]

end Mathri.Atanpi
