/-
`Mathri.Atan.ArcRow.asinRest` and `acosRest` (`Mathri.Atan.F32.CR.ArcRow.Small`) keep the promises of
`mathri_asinf_cr` and `mathri_acosf_cr` in every rounding mode when the slow path does, from the cell axioms and
the evaluation of the inputs that these list (`asinRest_spec`, `acosRest_spec`).
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Small
public import Mathri.Atan.F32.CR.CellPoly.TMD
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.F32.Bits
import Mathri.F32.CellIn
import Mathri.F32.CellReal
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Grid
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F64.Bits
import Mathri.Real.ArcTiny
import Mathri.Real.ArcsinTaylor
import Mathri.F64.Err
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan.ArcRow

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Log2 FloatLib.Floats _root_.Real
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## `|x| < 2^-12` -/

private theorem round_grid (m : Mode) {g : ℝ} (h : F32.OnGrid g) : Model.roundAt F32.fmt g m = g :=
  Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 h) m

private theorem round_le_one (m : Mode) {a : ℝ} (h : |a| ≤ 1) : |Model.roundAt F32.fmt a m| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have g1 : F32.OnGrid (1 : ℝ) := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
  have g2 : F32.OnGrid (-1 : ℝ) := ⟨-1, 0, by norm_num, by norm_num, by norm_num⟩
  rw [abs_le]
  exact ⟨(round_grid m g2).symm.le.trans (Model.roundAt_mono F32.fmt h1 m),
    (Model.roundAt_mono F32.fmt h2 m).trans (round_grid m g1).le⟩

private theorem one_le_maxR : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num

/-- `x·(1 + 2^-25)` rounds as `arcsin x`. -/
private theorem tiny_round (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hlt : |F32.val x| < 1 / 4096) :
    Model.roundAt F32.fmt (F32.val x * (1 + 1 / 2 ^ 25)) m = Model.roundAt F32.fmt (arcsin (F32.val x)) m := by
  have htp : 0 < |F32.val x| := abs_pos.2 h0
  obtain ⟨K, N, hK, hN, hKN, hlo, hw⟩ := tiny_cell_up hx
  obtain ⟨g1, g2⟩ := F32.g25_cellIdx hK hN hKN
  have hpK : (0 : ℝ) < 2 ^ K := by positivity
  have hup : ((N : ℝ) + 1) * 2 ^ K = |F32.val x| + 2 ^ K := by rw [← hlo]; ring
  have hN' : (N : ℝ) < 2 ^ 25 := by exact_mod_cast hN
  have hw' : |F32.val x| < 2 ^ 25 * 2 ^ K := by rw [← hlo]; exact mul_lt_mul_of_pos_right hN' hpK
  -- the product, exact in binary64
  obtain ⟨fe, ve⟩ := extM_spec m hx
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x3ff0000008000000) (q := 1 + 1 / 2 ^ 25) (by decide +kernel)
  obtain ⟨mm, e, hme, hm, he⟩ := F32.onGrid_val hx
  have hprod : val (extM m x) * val (ExecFloat.Binary.ofNatBits 0x3ff0000008000000 : Binary64) =
      F32.val x * (1 + 1 / 2 ^ 25) := by rw [ve, vc]; push_cast; ring
  have hc0 : (0 : ℝ) < 1 + 1 / 2 ^ 25 := by norm_num
  have hsz : |F32.val x * (1 + 1 / 2 ^ 25)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hc0]
    refine (mul_le_mul_of_nonneg_right hlt.le hc0.le).trans (by norm_num)
  obtain ⟨fy, vy⟩ := mulM_exact m fe fc
    (by rw [hprod]; exact hsz.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
    (by
      rw [hprod, hme]
      have e1 : (mm : ℝ) * 2 ^ e * (1 + 1 / 2 ^ 25) = ((mm * (2 ^ 25 + 1) : ℤ) : ℝ) * 2 ^ (e - 25) := by
        rw [zpow_sub₀ (by norm_num)]; push_cast; ring
      rw [e1]
      refine onGrid_of_int _ _ ?_ (by omega)
      rw [abs_mul, show |(2 : ℤ) ^ 25 + 1| = 2 ^ 25 + 1 by norm_num]
      have h1 : |mm| * (2 ^ 25 + 1) ≤ 2 ^ 24 * (2 ^ 25 + 1) := mul_le_mul_of_nonneg_right hm.le (by norm_num)
      omega)
  rw [hprod] at vy
  have hyabs : |F32.val x * (1 + 1 / 2 ^ 25)| = |F32.val x| + |F32.val x| / 2 ^ 25 := by
    rw [abs_mul, abs_of_pos hc0]; ring
  have hat := Mathri.Real.arcsin_tiny htp hlt
  have hA : |arcsin (F32.val x)| = arcsin |F32.val x| := abs_arcsin _
  have hcube : |F32.val x| ^ 3 / 2 < 2 ^ K := by
    have h2 : |F32.val x| ^ 2 ≤ 1 / 2 ^ 24 := by
      have := pow_le_pow_left₀ htp.le hlt.le 2
      exact this.trans (by norm_num)
    have e3 : |F32.val x| ^ 3 = |F32.val x| * |F32.val x| ^ 2 := by ring
    have := mul_le_mul_of_nonneg_left h2 htp.le
    rw [e3]; linarith only [this, hw', hpK]
  have hneg : arcsin (F32.val x) < 0 ↔ F32.val x < 0 := by
    constructor
    · intro h; by_contra hc; exact absurd (arcsin_nonneg.2 (not_lt.1 hc)) (not_le.2 h)
    · intro h; by_contra hc; exact absurd (arcsin_nonneg.1 (not_lt.1 hc)) (not_le.2 h)
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have key := F32.isRound_of_cell_signed m (Mathri.F32.cellIdx K N) fy
    (by rw [vy]; exact mul_ne_zero h0 hc0.ne') (v := arcsin (F32.val x))
    (by
      rw [vy, hneg]
      constructor
      · intro h; by_contra hc; exact absurd (mul_nonneg (not_lt.1 hc) hc0.le) (not_le.2 h)
      · intro h; exact mul_neg_of_neg_of_pos h hc0)
    (by rw [vy]; exact hsz.trans hM)
    (by rw [g1, vy, hyabs, hlo]; linarith only [htp])
    (by rw [g2, vy, hyabs, hup]; linarith only [hw'])
    (by rw [g1, hA, hlo]; exact hat.1) (by rw [g2, hA, hup]; linarith only [hat.2, hcube])
  have hv := F32.rndM_roundAt m fy (by rw [vy]; exact hsz.trans hM)
  rw [vy] at hv
  have ha : |arcsin (F32.val x)| ≤ 1 := by
    rw [hA]; have h3 : |F32.val x| ^ 3 ≤ 1 := pow_le_one₀ htp.le (by linarith only [hlt])
    linarith only [hat.2, h3, hlt]
  have hb := round_le_one m ha
  unfold F32.IsRound at key
  rw [ite_eq_left (hb.trans hM)] at key
  exact hv.2.symm.trans key.2.1

/-- **`0 < |x| < 2^-12`**: `fma(x, 2^-25, x)` is the rounding of `arcsin x` in every mode. -/
theorem asinTiny_isRound (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    F32.IsRound m (arcsin (F32.val x)) (asinTiny m x) := by
  have hlt : |F32.val x| < 1 / 4096 := by
    have h := (F32.word_cmp32 hx (c := 0x39800000) (by norm_num)).1 ht
    have hc : F32.wordAbs32 0x39800000 = 1 / 4096 := by unfold F32.wordAbs32; norm_num
    rwa [hc] at h
  have htp : 0 < |F32.val x| := abs_pos.2 h0
  obtain ⟨fc, vc⟩ := F32.of_decodes (w := 0x33000000) (q := 1 / 2 ^ 25) (by decide +kernel)
  have e : F32.val x * F32.val (ExecFloat.Binary.ofNatBits 0x33000000 : Binary32) + F32.val x =
      F32.val x * (1 + 1 / 2 ^ 25) := by rw [vc]; push_cast; ring
  have hsz : |F32.val x * (1 + 1 / 2 ^ 25)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 25)]
    refine (mul_le_mul_of_nonneg_right hlt.le (by norm_num)).trans (by norm_num)
  have hf : F32.Fin32 (asinTiny m x) ∧ F32.val (asinTiny m x) =
      Model.roundAt F32.fmt (F32.val x * (1 + 1 / 2 ^ 25)) m := by
    rw [← e] at hsz ⊢
    unfold asinTiny F32.Fin32 F32.val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_fma]
    exact Model.fma_finite_roundAt F32.fmt_ieee hx fc hx (hsz.trans one_le_maxR)
  have ha := Mathri.Real.arcsin_tiny htp hlt
  have hA : |arcsin (F32.val x)| = arcsin |F32.val x| := abs_arcsin _
  have ha1 : |arcsin (F32.val x)| ≤ 1 := by
    rw [hA]; have h3 : |F32.val x| ^ 3 ≤ 1 := pow_le_one₀ htp.le (by linarith only [hlt])
    linarith only [ha.2, h3, hlt]
  unfold F32.IsRound
  rw [ite_eq_left ((round_le_one m ha1).trans one_le_maxR)]
  refine ⟨hf.1, hf.2.trans (tiny_round m hx h0 hlt), fun hz => ?_⟩
  -- the rounding is not zero: `x` lies between
  exfalso
  have gx := round_grid m (F32.onGrid_val hx)
  rcases lt_or_gt_of_ne h0 with h | h
  · have h1 : arcsin (F32.val x) ≤ F32.val x := by
      rw [abs_of_neg h, arcsin_neg] at ha; linarith only [ha.1]
    have := Model.roundAt_mono F32.fmt h1 m
    rw [hz, gx] at this; linarith only [this, h]
  · have h1 : F32.val x ≤ arcsin (F32.val x) := by rw [abs_of_pos h] at ha; exact ha.1.le
    have := Model.roundAt_mono F32.fmt h1 m
    rw [hz, gx] at this; linarith only [this, h]

/-! ## The promises -/

private theorem c12 : (0x39800000#32).toNat = 0x39800000 := rfl
private theorem c6 : (0x3c800000#32).toNat = 0x3c800000 := rfl

/-- **The arcsine** below the rows keeps the promise in the mode `m`. -/
theorem asinRest_spec (m : Mode) {slow : Binary32 → Binary32} (hs : AsinSpec32RM m slow)
    (hN : nearOddS m (asinSmall m) 0x39800000 Mathri.TMD.asinfCellNear = true) :
    AsinSpec32RM m (asinRest m slow) := by
  have big : ∀ x, ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000 → asinRest m slow x = slow x :=
    fun x h => by
      unfold asinRest; rw [F32.ax_toNat, c12, c6, ite_eq_right (by omega), ite_eq_right h]
  refine ⟨fun x hx h1 h0 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000
    swap
    · rw [big x h]; exact hs.1 x hx h1 h0
    unfold asinRest
    rw [F32.ax_toNat, c12, c6]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
    · rw [ite_eq_left ht]; exact asinTiny_isRound m hx h0 ht
    rw [ite_eq_right ht, ite_eq_left h]
    obtain ⟨-, hlt⟩ := small_abs h
    have hl : 1 / 4096 ≤ |F32.val x| := by
      have := (arc_abs_bounds hx).1 (by omega); norm_num at this ⊢; exact this
    have hA := le_abs_arcsin hlt.le
    obtain ⟨fy, hy⟩ := asinSmall_acc m hx hlt.le
    have hsg := F32.val_word_sign x hx
    have hneg : arcsin (F32.val x) < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      constructor
      · intro h'; by_contra hc; exact absurd (arcsin_nonneg.2 (hsg.1 (by omega))) (not_le.2 h')
      · intro h'; by_contra hc
        exact absurd (arcsin_nonneg.1 (not_lt.1 hc)) (not_le.2 (lt_of_le_of_ne (hsg.2.1 h') h0))
    obtain ⟨f, v⟩ := arcAbs hx
    have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
        (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32) = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      rw [F32.ax_toNat, F32.bits_lt32 _ (by omega)]
    have hax := Mathri.TMD.asinf_cell _ f (by rw [v]; norm_num at hl ⊢; exact hl)
      (by rw [v]; linarith only [hlt])
    rw [hb, v] at hax
    unfold Mathri.TMD.asinfCellB at hax
    refine odd_small (M := 49) (by norm_num) (abs_pos.1 (by linarith only [hA, hl]))
      ?_ fy ?_ hN (by omega) h hneg (by rw [abs_arcsin]; exact hax)
    · have := Real.arcsin_le_pi_div_two |F32.val x|
      rw [abs_arcsin]; linarith only [this, Real.pi_le_four]
    · refine hy.trans ?_
      linarith only [hA, hl]
  · rw [big x fun h => hx ⟨(small_abs h).1, by linarith only [(small_abs h).2]⟩]; exact hs.2.1 x hx
  · have hw := F32.word_zero hx h0
    have hb := F32.bits32_lt x
    have e : asinRest m slow x = asinTiny m x := by
      unfold asinRest; rw [F32.ax_toNat, c12, ite_eq_left (by omega)]
    rw [e]
    have hx' := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 31)
      with e | e <;> rw [e] at hx' <;> rw [hx'] <;> cases m <;> decide +kernel

/-- `acosSmall` at `±0`. -/
private theorem acos_zero (m : Mode) (neg : Bool) :
    cpInCellMS m 2140282805 false (acosSmall m (ExecFloat.Binary.ofNatBits (if neg then 2 ^ 31 else 0))) = true := by
  cases m <;> cases neg <;> decide +kernel

/-- **The arccosine** below the rows keeps the promise in the mode `m`. -/
theorem acosRest_spec (m : Mode) {slow : Binary32 → Binary32} (hs : AcosSpec32RM m slow)
    (hN : nearPosS m (acosSmall m) Mathri.TMD.acosfCellNear = true) :
    AcosSpec32RM m (acosRest m slow) := by
  have big : ∀ x, ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000 → acosRest m slow x = slow x :=
    fun x h => by unfold acosRest; rw [F32.ax_toNat, c6, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_⟩
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000
    swap
    · rw [big x h]; exact hs.1 x hx h1
    unfold acosRest
    rw [F32.ax_toNat, c6, ite_eq_left h]
    by_cases h0 : F32.val x = 0
    · have hw := F32.word_zero hx h0
      have hb := F32.bits32_lt x
      have hx' := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
      have hc : cpInCellMS m 2140282805 false (acosSmall m x) = true := by
        rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 31)
          with e | e <;> rw [e] at hx' <;> rw [hx']
        · exact acos_zero m false
        · exact acos_zero m true
      have g1 : F32.g25 2140282805 = 26353589 / 16777216 := by rw [← g25Q_eq]; norm_num [g25Q]
      have g2 : F32.g25 (2140282805 + 1) = 13176795 / 8388608 := by rw [← g25Q_eq]; norm_num [g25Q]
      have p1 := pi_gt_d20
      have p2 := pi_lt_d20
      have hp : 0 < π / 2 := by positivity
      rw [h0, arccos_zero]
      refine cpInCellMS_spec hc (iff_of_false (not_lt.2 hp.le) (by simp)) ?_ ?_ <;> rw [abs_of_pos hp]
      · rw [g1]; linarith only [p1]
      · rw [g2]; linarith only [p2]
    obtain ⟨-, hlt⟩ := small_abs h
    obtain ⟨fy, hy⟩ := acosSmall_acc m hx hlt.le
    have hax := Mathri.TMD.acosf_cell x hx h0 (by linarith only [hlt])
    unfold Mathri.TMD.acosfCellB at hax
    have hF : 31 / 20 ≤ arccos (F32.val x) := by
      have t := abs_le_of_sub (Mathri.Real.arcsin_taylor7 hlt.le)
      have h3 := Real.pi_gt_d2
      have ha0 := abs_nonneg (F32.val x)
      have hP : |Mathri.Real.arcsinP7 (F32.val x)| ≤ 1 / 60 := by
        have e : Mathri.Real.arcsinP7 (F32.val x) = F32.val x + F32.val x ^ 3 / 6 +
          3 * F32.val x ^ 5 / 40 + 5 * F32.val x ^ 7 / 112 := rfl
        have q3 := pow_le_pow_left₀ ha0 hlt.le 3
        have q5 := pow_le_pow_left₀ ha0 hlt.le 5
        have q7 := pow_le_pow_left₀ ha0 hlt.le 7
        have k := abs_add4 (F32.val x) (F32.val x ^ 3 / 6) (3 * F32.val x ^ 5 / 40) (5 * F32.val x ^ 7 / 112)
        rw [abs_div, abs_div, abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (by norm_num : (0 : ℝ) < 40),
          abs_of_pos (by norm_num : (0 : ℝ) < 112), abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 5)] at k
        rw [e]; norm_num at q3 q5 q7; linarith only [k, q3, q5, q7, hlt]
      have q9 := pow_le_pow_left₀ ha0 hlt.le 9
      rw [Real.arccos_eq_pi_div_two_sub_arcsin]
      have := (abs_le.1 (le_refl |arcsin (F32.val x)|)).2
      norm_num at q9 h3; linarith only [this, t, hP, h3, q9]
    have hF0 : 0 < arccos (F32.val x) := by linarith only [hF]
    have ha := abs_of_pos hF0
    refine pos_small (M := 49) (by norm_num) hF0.ne' ?_ fy ?_ hF0 hN h hax
    · rw [ha]; exact (Real.arccos_le_pi _).trans Real.pi_le_four
    · rw [ha]; refine hy.trans ?_; linarith only [hF]
  · rw [big x fun h => hx ⟨(small_abs h).1, by linarith only [(small_abs h).2]⟩]; exact hs.2 x hx

end Mathri.Atan.ArcRow
