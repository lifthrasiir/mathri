/-
The fast paths of the binary64 `exp2m1_in`, past the test of the step toward zero:

* the small path (`smP`, `2^-53 ≤ |x| < 23/256`): `stepZ y d` truncates `2^x - 1` strictly
  (`smStep_trunc`), from `SmOK` and `|2^x - 1| ≥ |x|/2`;
* the exp path (`emExpP` on `exp2`'s kernel, `ExpOK2`): the scaled step truncates `2^x - 1`
  strictly (`e2ExpStep_trunc`), as `expm1_in`'s `Mathri.Expm1.emExpStep_trunc`.

With the accurate paths (`Mathri.Exp2m1.F64.IN.AccPath`) they give the truncations of the two ranges
(`smZ_trunc`, `e2ExpZ_trunc`).
-/
module

public import Mathri.Exp2m1.F64.CR.ExpPath
public import Mathri.Exp2m1.F64.CR.Small
public import Mathri.Exp2m1.F64.IN.LinIR
public import Mathri.Expm1.F64.IN.Fn
public import Mathri.Exp2.F64.Spec
public import Mathri.F64.EndsZ
import Mathri.Exp2m1.F64.IN.AccPath
import Mathri.Expm1.F64.IN.Near
import Mathri.Expm1.F64.IN.Poly
import Mathri.Sinh.F64.IN.FastCosh
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.F64.Word
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 Mathri.Exp2 Mathri.Expm1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The small path -/

/-- The small path to its truncation, with the accurate path `acc`. -/
def smZ (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  let p := smP hor lo x
  emZS stepZ (acc (wordOf x)) p.2.2 p.1 p.2.1

/-- `|2^X - 1| ≥ |X|/2` on `|X| < 23/256`. -/
theorem e2_abs_ge {X : ℝ} (h : |X| < 23 / 256) : |X| / 2 ≤ |(2 : ℝ) ^ X - 1| := by
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  have hb : |Real.log 2 * X| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num))]
    nlinarith only [h, hl1, abs_nonneg X]
  have := (em_abs_near hb).1
  rw [Real.rpow_def_of_pos (by norm_num)]
  rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num))] at this
  nlinarith only [this, hl0, abs_nonneg X]

/-- `|2^X - 1| < 1` on `|X| < 23/256`. -/
theorem e2_abs_lt {X : ℝ} (h : |X| < 23 / 256) : |(2 : ℝ) ^ X - 1| < 1 := by
  have hl1 := Real.log_two_lt_d9
  have hb : |Real.log 2 * X| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num))]
    nlinarith only [h, hl1, abs_nonneg X]
  have := (em_abs_near hb).2
  rw [Real.rpow_def_of_pos (by norm_num)]
  linarith only [this, hb]

set_option maxRecDepth 10000 in
/-- **The small path's step**: past the test, `stepZ y d` truncates `2^x - 1` strictly. -/
theorem smStep_trunc {hor : Binary64 → Binary64} {lo : Binary64 → Binary64 → Binary64 → Binary64}
    (hH : HorGood hor) (hL : LoGood lo) {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 53 ≤ |val x|)
    (ha1 : |val x| < 23 / 256)
    (ht : ExecFloat.Binary.toNatBits (smP hor lo x).2.2 % 2 ^ 63 <
      ExecFloat.Binary.toNatBits ((smP hor lo x).1 - ((smP hor lo x).1 + (smP hor lo x).2.1) +
        (smP hor lo x).2.1) % 2 ^ 63) :
    TruncOK (stepZ ((smP hor lo x).1 + (smP hor lo x).2.1)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ((smP hor lo x).1 -
        ((smP hor lo x).1 + (smP hor lo x).2.1) + (smP hor lo x).2.1))))
      ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨fs, fl, fw, B, hB, hW, hw0, -, -, -, hBx, hlx⟩ := smP_spec hH hL hx ha0 ha1
  have hv1 := e2_abs_ge ha1
  have hv2 := e2_abs_lt ha1
  have hWa : |val (smP hor lo x).2.2| = val (smP hor lo x).2.2 := abs_of_nonneg hw0
  refine emStep_trunc fs fl fw (B := B) ?_ (by rw [hWa]; exact hW) hB ?_ ?_ ?_ ht
  · linarith only [hBx, hv1, abs_nonneg (val x)]
  · linarith only [hlx, hv1]
  · linarith only [hv1, ha0]
  · linarith only [hv2]

/-- **The small path's truncation.** -/
theorem smZ_trunc {hor : Binary64 → Binary64} {lo : Binary64 → Binary64 → Binary64 → Binary64}
    (hH : HorGood hor) (hL : LoGood lo) {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 53 ≤ |val x|)
    (ha1 : |val x| < 23 / 256) :
    TruncOK (smZ hor lo accSZF x) ((2 : ℝ) ^ val x - 1) := by
  unfold smZ emZS
  simp only [and_mask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  split_ifs with ht
  · exact smStep_trunc hH hL hx ha0 ha1 ht
  · exact e2AccSZPath_trunc hx ha0 ha1

/-! ## The exp path -/

set_option maxRecDepth 10000 in
private theorem w128_spec : Fin64 (ExecFloat.Binary.ofNatBits 0x3f80000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3f80000000000000 : Binary64) = 1 / 128 := by
  have := of_decodes (w := 0x3f80000000000000) (q := 1 / 128) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 10000 in
/-- **The exp path's step**: past the test, the scaled step truncates `2^x - 1` strictly. -/
theorem e2ExpStep_trunc {x : Binary64} {p : Binary64 × Binary64 × Binary64 × BitVec 64}
    (hok : ExpOK2 x p)
    (ht : ExecFloat.Binary.toNatBits p.2.2.1 % 2 ^ 63 <
      ExecFloat.Binary.toNatBits (p.1 - (p.1 + p.2.1) + p.2.1) % 2 ^ 63) :
    TruncOK (emFin x p.2.2.2 (stepZ (p.1 + p.2.1)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (p.1 - (p.1 + p.2.1) + p.2.1)))))
      ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨ie, Y, hK, hie, ⟨δ, fs, fl, fw, hd, hW, hw0, -, hl, hs⟩, hwY, hY, hYb, hE⟩ := hok
  have hY0 : 0 < Y := lt_of_lt_of_le (by norm_num) hY
  have hYa : |Y| = Y := abs_of_pos hY0
  have hWa : |val p.2.2.1| = val p.2.2.1 := abs_of_nonneg hw0
  have hl0 := abs_nonneg (val p.2.1)
  have hd0 : 0 ≤ δ := le_trans (abs_nonneg _) hd
  have hδ : δ ≤ val p.2.2.1 := by
    have : 0 ≤ (|val p.2.1| + val p.2.2.1) / 2 ^ 53 := by positivity
    linarith only [hW, this]
  have hlw : |val p.2.1| / 2 ^ 53 ≤ val p.2.2.1 := by
    have : 0 ≤ val p.2.2.1 / 2 ^ 53 := by positivity
    have e : (|val p.2.1| + val p.2.2.1) / 2 ^ 53 = |val p.2.1| / 2 ^ 53 + val p.2.2.1 / 2 ^ 53 := by ring
    linarith only [hW, this, hd0, e]
  have hYup : Y ≤ 2 ^ 61 := by
    have a := abs_le.1 hd
    have r1 := le_abs_self (val p.1)
    have r2 := le_abs_self (val p.2.1)
    have : δ ≤ Y / 2 ^ 56 := hδ.trans hwY
    linarith only [a.1, r1, r2, hs, hl, this]
  have t0 := emStep_trunc fs fl fw (s := Y) (B := δ) (by rw [hYa]; linarith only [hδ, hwY])
    (by rw [hWa]; exact hW) hd (by rw [hYa]; linarith only [hlw, hwY])
    (by rw [hYa]; linarith only [hY]) (by rw [hYa]; linarith only [hYup]) ht
  set c := stepZ (p.1 + p.2.1) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (p.1 - (p.1 + p.2.1) + p.2.1)))
  obtain ⟨f8, v8⟩ := w128_spec
  have hc8 := Mathri.Sinh.truncOK_abs_ge t0 f8 (by rw [v8, hYa]; norm_num; linarith only [hY])
  have hc0 : 0 < val c := by
    have := t0.2.1
    by_contra hn; rw [not_lt] at hn; nlinarith only [this, hn, hY0]
  rw [v8, abs_of_pos hc0, abs_of_pos (show (0 : ℝ) < 1 / 128 by norm_num)] at hc8
  have hpow : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-7 : ℤ) * 2 ^ ie := by
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hck : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c * 2 ^ ie := by
    refine hpow.trans (mul_le_mul_of_nonneg_right ?_ (two_zpow_pos ie).le)
    rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]; exact hc8
  have hc : (2 : ℝ) ^ (-1022 : ℤ) ≤ val c := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 128 := by
      rw [show (1 : ℝ) / 128 = 2 ^ (-7 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans hc8
  have hz : (0 : ℝ) < 2 ^ (1024 : ℤ) := by positivity
  have hv : Y * 2 ^ ie < 2 ^ (1024 : ℤ) := by nlinarith only [hYb, hz]
  have hv1 : Y < 2 ^ (1024 : ℤ) := by
    have : Y ≤ 2 ^ (62 : ℤ) := by
      rw [show (2 : ℝ) ^ (62 : ℤ) = 2 ^ 62 by norm_num]; linarith only [hYup]
    exact lt_of_le_of_lt this (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have t1 := truncOK_scaleZ t0 hc hck hv hv1
  rw [hK, hE]
  unfold emFin sgnOf
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x),
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  split_ifs
  · rw [one_mul]; exact t1
  · rw [neg_one_mul]; exact truncOK_neg t1

set_option maxRecDepth 100000 in
/-- **The exp path's truncation** on `23/256 ≤ |x|`, `-54 < x ≤ 1024 - 2^-45`, `x` no integer. -/
theorem e2ExpZ_trunc {ker : Ker64} (hK : E64KerGood ker) {D : A64Data} (hD : A64DataOK D = true)
    (hLn : A64LinOK D = true) {x : Binary64} (hx : Fin64 x) (ha : 23 / 256 ≤ |val x|)
    (hlo : -54 < val x) (hhi : val x ≤ 1024 - 1 / 2 ^ 45) (hint : ∀ n : ℤ, val x ≠ n) :
    TruncOK (emExpZ ker (accPZF D) (accNZF D) x) ((2 : ℝ) ^ val x - 1) := by
  have hK' := hK x hx (by linarith only [hlo]) (by linarith only [hhi])
    (le_trans (by norm_num) ha)
  have hok := e2ExpP_spec hx hK' ha hlo hhi
  have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have := (word_cmp hx (c := 0x3fb0000000000000) (by norm_num)).1 (by omega)
    rw [wordAbs_emPoly] at this
    linarith only [this, ha]
  unfold emExpZ emZS
  simp only [and_mask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  split_ifs with ht h
  · exact e2ExpStep_trunc hok ht
  · have hp := (sign_word hx h0).1 h
    rw [abs_of_pos hp] at ha
    exact e2AccPZPath_trunc hD hLn hx ha hhi hint
  · have hn := (sign_word hx h0).2 (by omega)
    rw [abs_of_neg hn] at ha
    exact e2AccNZPath_trunc hD hLn hx (by linarith only [ha]) hlo hint

end Mathri.Exp2m1
