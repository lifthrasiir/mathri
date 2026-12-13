/-
The correctly rounded binary64 `sinh` against its promise (`SinhSpec64CR`), around any paths that
return `RN(sinh |x|)` on their ranges (`sinhCRG_spec`).

Below `2^-26` the shell returns `x`, which is `RN(sinh x)` there (`roundAt_sinh_tiny`):
`|sinh x - x| < |x|³/4` (Taylor's bound, `Mathri.Real.sinh_taylor9`), which is below half the
spacing around `x` (`shCR_roundAt_near`, as `Mathri.Sin.roundAt_sin_tiny64`). Elsewhere the shell
puts the sign of `x` back on `RN(sinh |x|)` (`shCR_sgn`, rounding to nearest being odd), and from the
word `wHiCh64` up returns `±∞` (`Mathri.Sinh.sinh_ge_of_word`), as `p0`'s does.
-/
module

public import Mathri.Sinh.F64.CR.SinhFastFn
public import Mathri.Sinh.F64.SinhSpec
import Mathri.Sin.F64.CR.Tiny
public import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Tiny inputs -/

/-- `roundAt y = x` for a grid point `0 < |x| < 2^-26` and `y` within `|x|³/4` of it. -/
private theorem shCR_roundAt_near {x y : ℝ} (hg : OnGrid x) (hx0 : x ≠ 0) (hx : |x| < 1 / 2 ^ 26)
    (hs : |y - x| < |x| ^ 3 / 4) : Model.roundAt fmt y = x := by
  obtain ⟨E, hE1, hE2⟩ := exists_binade hx0
  have hax : 0 < |x| := abs_pos.2 hx0
  -- `RN(y)` is within `|x|³/2` of `x`
  have hd : |Model.roundAt fmt y - x| < |x| ^ 3 / 2 := by
    have hr := round_nearest hg y
    have e : Model.roundAt fmt y - x = (Model.roundAt fmt y - y) + (y - x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_sub_comm x] at hr
    linarith
  have hx2 : |x| ^ 2 < 1 / 2 ^ 52 := by
    have : |x| ^ 2 < (1 / 2 ^ 26) ^ 2 := pow_lt_pow_left₀ hx (abs_nonneg _) (by norm_num)
    linarith [show ((1 : ℝ) / 2 ^ 26) ^ 2 = 1 / 2 ^ 52 by norm_num]
  have hgE : (0 : ℝ) < 2 ^ E := by positivity
  have hE52 : (2 : ℝ) ^ (E - 52) = 2 ^ E / 2 ^ 52 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have hE1' : (2 : ℝ) ^ (E + 1) = 2 * 2 ^ E := by rw [zpow_add_one₀ (by norm_num)]; ring
  have h3 : |x| ^ 3 = |x| * |x| ^ 2 := by ring
  rcases eq_or_lt_of_le hE1 with heq | hgt
  · -- `|x| = 2^E`: the spacing below is `2^(E-53)`
    have hsmall : |x| ^ 3 / 2 < 2 ^ (E - 1 - 52) := by
      rw [show E - 1 - 52 = E - 53 by ring, zpow_sub₀ (by norm_num), h3, heq]
      have : |x| * |x| ^ 2 < |x| * (1 / 2 ^ 52) := mul_lt_mul_of_pos_left hx2 hax
      have e : |x| / (2 : ℝ) ^ (53 : ℤ) = |x| * (1 / 2 ^ 52) / 2 := by
        rw [show ((2 : ℝ) ^ (53 : ℤ)) = 2 * 2 ^ 52 by norm_num]; ring
      rw [e]; linarith
    have hE1m : (2 : ℝ) ^ (E - 1) = 2 ^ E / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
    apply Mathri.Sin.grid_eq_of_close64 (onGrid_roundAt _) hg (E - 1)
    · have := abs_sub_abs_le_abs_sub x (Model.roundAt fmt y)
      rw [abs_sub_comm] at this
      have : (2 : ℝ) ^ (E - 1 - 52) ≤ 2 ^ E / 2 := by
        rw [← hE1m]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [hE1m]; linarith
    · rw [hE1m]; linarith
    · linarith
  · -- `|x| > 2^E`: then `|x| ≥ 2^E + 2^(E-52)` and `RN(y)` stays in the binade
    have hsmall : |x| ^ 3 / 2 < 2 ^ (E - 52) := by
      rw [hE52, h3]
      rw [hE1'] at hE2
      have : |x| * |x| ^ 2 < (2 * 2 ^ E) * (1 / 2 ^ 52) :=
        mul_lt_mul'' hE2 hx2 (abs_nonneg _) (by positivity)
      have e : (2 * (2 : ℝ) ^ E) * (1 / 2 ^ 52) = 2 * (2 ^ E / 2 ^ 52) := by ring
      linarith
    have hstep : (2 : ℝ) ^ E + 2 ^ (E - 52) ≤ |x| := by
      obtain ⟨n, hn⟩ := exists_int_of_le hg E hE1
      have hp : (0 : ℝ) < 2 ^ (E - 52) := by positivity
      have hE : (2 : ℝ) ^ E = (2 ^ 52 : ℤ) * 2 ^ (E - 52) := by
        rw [zpow_sub₀ (by norm_num)]; push_cast; field_simp; norm_num
      rw [hn, abs_mul, abs_of_pos hp] at hgt ⊢
      rw [hE] at hgt ⊢
      have hlt : ((2 ^ 52 : ℤ) : ℝ) < |(n : ℝ)| := lt_of_mul_lt_mul_right hgt hp.le
      have hlt' : (2 ^ 52 : ℤ) < |n| := by rw [← Int.cast_abs] at hlt; exact_mod_cast hlt
      have hle : ((2 ^ 52 + 1 : ℤ) : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast hlt'
      push_cast at hle ⊢
      nlinarith
    apply Mathri.Sin.grid_eq_of_close64 (onGrid_roundAt _) hg E
    · have := abs_sub_abs_le_abs_sub x (Model.roundAt fmt y)
      rw [abs_sub_comm] at this
      linarith
    · exact hE1
    · linarith

/-- `|sinh x - x| < |x|³/4` for `0 < |x| ≤ 2^-26`. -/
private theorem shCR_sinh_sub_lt {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1 / 2 ^ 26) :
    |Real.sinh x - x| < |x| ^ 3 / 4 := by
  have pos : ∀ y : ℝ, 0 < y → y ≤ 1 / 2 ^ 26 → |Real.sinh y - y| < y ^ 3 / 4 := fun y hy hy1 => by
    have ht := abs_le.1 (Mathri.Real.sinh_taylor9 hy.le (hy1.trans (by norm_num)))
    have hs := Real.self_le_sinh_iff.2 hy.le
    have h2 : y ^ 2 ≤ 1 := by nlinarith only [hy, hy1]
    have h30 : 0 < y ^ 3 := by positivity
    have h5 : y ^ 5 ≤ y ^ 3 := by
      have := mul_le_mul_of_nonneg_left h2 h30.le
      rw [show y ^ 5 = y ^ 3 * y ^ 2 by ring]; linarith only [this]
    have h7 : y ^ 7 ≤ y ^ 3 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ y ^ 5)
      rw [show y ^ 7 = y ^ 5 * y ^ 2 by ring]; linarith only [this, h5]
    have h9 : y ^ 9 ≤ y ^ 3 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ y ^ 7)
      rw [show y ^ 9 = y ^ 7 * y ^ 2 by ring]; linarith only [this, h7]
    have h11 : y ^ 11 ≤ y ^ 3 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ y ^ 9)
      rw [show y ^ 11 = y ^ 9 * y ^ 2 by ring]; linarith only [this, h9]
    rw [abs_of_nonneg (by linarith only [hs])]
    linarith only [ht.2, h5, h7, h9, h11, h30]
  rcases lt_or_gt_of_ne hx0 with h | h
  · have := pos (-x) (by linarith) (by rw [abs_of_neg h] at hx; linarith)
    rw [Real.sinh_neg, show -Real.sinh x - -x = -(Real.sinh x - x) by ring, abs_neg] at this
    rwa [abs_of_neg h]
  · have := pos x h (by rwa [abs_of_pos h] at hx)
    rwa [abs_of_pos h]

/-- **`RN(sinh x) = x`** for a binary64 `|x| < 2^-26`. -/
private theorem roundAt_sinh_tiny {x : Binary64} (hx : Fin64 x) (h : |val x| < 1 / 2 ^ 26) :
    Model.roundAt fmt (Real.sinh (val x)) = val x := by
  by_cases h0 : val x = 0
  · rw [h0, Real.sinh_zero, ← h0]; exact roundAt_of_onGrid (onGrid_val hx)
  · exact shCR_roundAt_near (onGrid_val hx) h0 h (shCR_sinh_sub_lt h0 h.le)

/-! ## The shell -/

private theorem c_polyShCR : wPolyShCR.toNat = 0x3fb0000000000000 := rfl

/-- What the shell returns from the word `w` of `|x|` up. -/
def shCRPaths (poly mid big : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000 then poly (ExecFloat.Binary.abs x)
  else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000 then
    mid (ExecFloat.Binary.abs x)
  else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e then
    big (ExecFloat.Binary.abs x)
  else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 + 1 then inf64
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

set_option maxRecDepth 100000 in
private theorem sinhCRG_eq (poly mid big : Binary64 → Binary64) (x : Binary64) :
    sinhCRG poly mid big x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000 then x
      else sgnF x (shCRPaths poly mid big x) := by
  unfold sinhCRG sgnF shCRPaths
  simp only [word64_abs_toNat, ← abs_eq_word, word64_toNat, c_sign64, c_tinyS, c_polyShCR, c_midC,
    c_hiC, c_inf1]
  rfl

/-- A path returns `RN(sinh |x|)` on `|x|` for the words of `|x|` in `[lo, hi]`. -/
def ShPathOK (p : Binary64 → Binary64) (lo hi : ℕ) : Prop :=
  ∀ x : Binary64, Fin64 x → ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ hi →
    Fin64 (p (ExecFloat.Binary.abs x)) ∧
      val (p (ExecFloat.Binary.abs x)) = Model.roundAt fmt (Real.sinh (|val x|))

/-- The sign of `x` put back on `RN(sinh |x|)`. -/
private theorem shCR_sgn {x r : Binary64} (hx : Fin64 x) (hr : Fin64 r)
    (h : val r = Model.roundAt fmt (Real.sinh (|val x|))) :
    Fin64 (sgnF x r) ∧ val (sgnF x r) = Model.roundAt fmt (Real.sinh (val x)) := by
  obtain ⟨hs0, hs1, -, -⟩ := val_word_sign x hx
  unfold sgnF
  split_ifs with hw
  · exact ⟨hr, by rw [h, abs_of_nonneg (hs0 hw)]⟩
  · refine ⟨neg_fin hr, ?_⟩
    rw [val_neg hr, h, abs_of_nonpos (hs1 (by omega)), Real.sinh_neg, Model.roundAt_neg_nearest,
      neg_neg]

set_option maxRecDepth 100000 in
/-- From the word `wHiCh64` up, the shell returns `±∞` by the sign of `x`. -/
private theorem sinhCRG_ovf (poly mid big : Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    (hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e) :
    sinhCRG poly mid big x = sgnF x inf64 := by
  rw [sinhCRG_eq]
  unfold shCRPaths
  have := fin_lt_inf1 hx
  simp only [show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000 by omega,
    show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000 by omega,
    show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000 by omega, hw, this,
    ite_true, ite_false]

set_option maxRecDepth 100000 in
/-- **`cr` is correctly rounded**, around paths that are. -/
theorem sinhCRG_spec {poly mid big : Binary64 → Binary64}
    (hp : ShPathOK poly 0x3e50000000000000 0x3fafffffffffffff)
    (hm : ShPathOK mid 0x3fb0000000000000 0x4039ffffffffffff)
    (hb : ShPathOK big 0x403a000000000000 0x408633ce8fb9f87d) :
    SinhSpec64CR (sinhCRG poly mid big) := by
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx hle => ?_, ?_, ?_, fun x hx => ?_,
    fun x hx h0 => ?_⟩
  · rw [sinhCRG_eq]
    by_cases hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e
    · split_ifs with hw1
      · have ha := (word_cmp hx (c := 0x3e50000000000000) (by norm_num)).1 hw1
        rw [wordAbs_tinyS] at ha
        exact ⟨hx, (roundAt_sinh_tiny hx ha).symm⟩
      · unfold shCRPaths
        split_ifs with h1 h2
        · obtain ⟨f, e⟩ := hp x hx hw1 (by omega); exact shCR_sgn hx f e
        · obtain ⟨f, e⟩ := hm x hx h1 (by omega); exact shCR_sgn hx f e
        · obtain ⟨f, e⟩ := hb x hx h2 (by omega); exact shCR_sgn hx f e
    · have := sinh_ge_of_word hx hw2
      rw [← Real.abs_sinh] at this
      linarith only [this, hlt]
  · have hp : 0 < val x := Real.sinh_pos_iff.1 (by linarith only [hge])
    have hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e := by
      intro hw
      have h1 := cosh_lt_of_word hx hw
      have h2 := Real.sinh_lt_cosh (val x)
      linarith only [h1, h2, hge]
    have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := (val_word_sign x hx).2.1 (by omega); linarith only [this, hp]
    rw [sinhCRG_ovf _ _ _ hx hw]
    unfold sgnF; simp only [hs, ite_true]
  · have hn : val x < 0 := Real.sinh_neg_iff.1 (by linarith only [hle])
    have hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e := by
      intro hw
      have h1 := cosh_lt_of_word hx hw
      have h2 := Real.sinh_lt_cosh (-val x)
      rw [Real.sinh_neg, Real.cosh_neg] at h2
      linarith only [h1, h2, hle]
    have hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      intro hc
      have := (val_word_sign x hx).1 hc; linarith only [this, hn]
    rw [sinhCRG_ovf _ _ _ hx hw]
    unfold sgnF; simp only [hs, ite_false]; decide
  · unfold sinhCRG inf64; simp +decide only [ite_true, ite_false]
  · unfold sinhCRG ninf64; simp +decide only [ite_true, ite_false]
  · have hnf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hw := toNatBits_lt64 x
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      intro h
      exact hnf ((fin_iff_word64 x).2 (by omega))
    have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 2047 * 2 ^ 52 := by
      intro h
      have h' : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
          ExecFloat.Binary.toNatBits x = 0xfff0000000000000 := by omega
      have e := ExecFloat.Binary.ofNatBits_toNatBits x
      rcases h' with h' | h' <;> rw [h'] at e <;> rw [← e] at hx <;> revert hx <;> decide
    rw [sinhCRG_eq]
    unfold shCRPaths sgnF
    simp only [show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000 by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000 by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000 by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 + 1 by omega, ite_false]
    split_ifs <;> decide
  · obtain ⟨-, -, h3, -⟩ := val_word_sign x hx
    have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra hc; exact h3 hc h0
    rw [sinhCRG_eq]
    simp only [hw, show 0 < 0x3e50000000000000 by norm_num, ite_true]

end Mathri.Sinh
