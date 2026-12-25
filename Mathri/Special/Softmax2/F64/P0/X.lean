/-
The argument of `2^X` in the binary64 `softmax2`: `m - M` as an exact sum `dh + dl`
(`diff_spec`), and `(dh + dl)/log 2` as a double-double (`xpart_spec`).
-/
module

public import Mathri.Special.Softmax2.F64.P0.Fn
import Mathri.F64.Dd.F2s
import Mathri.F64.Dd.Mul
import Mathri.F64.FastSum
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.Exp.F64.CR.AccRed

@[expose] public section

namespace Mathri.Special.Softmax2.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **`m - M`, exactly**, where it is above `-801`. -/
theorem diff_spec {M m : Binary64} (fM : Fin64 M) (fm : Fin64 m) (h : val m ≤ val M)
    (hD : -801 ≤ val m - val M) :
    Fin64 (diff M m).1 ∧ Fin64 (diff M m).2 ∧
      val (diff M m).1 = Model.roundAt fmt (val m - val M) ∧
      val (diff M m).1 + val (diff M m).2 = val m - val M := by
  have fn := neg_fin fM
  have vn := val_neg fM
  obtain ⟨f1, v1⟩ := of_decodes (w := wn60) (q := -2 ^ 60) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := w60) (q := 2 ^ 60) (by decide +kernel)
  push_cast at v1 v2
  have v1' : val (d64 wn60) = -2 ^ 60 := v1
  have v2' : val (d64 w60) = 2 ^ 60 := v2
  have h60 : (2 : ℝ) ^ 60 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e60 : (4000 : ℝ) ≤ 2 ^ 60 := by norm_num
  -- off the 2Sum: the difference is exact
  have far : ((2 : ℝ) ^ 60 ≤ val M ∨ val m ≤ -2 ^ 60) →
      Fin64 (m + -M) ∧ val (m + -M) = Model.roundAt fmt (val m - val M) ∧
        val (m + -M) = val m - val M := by
    intro hs
    have b3 : |val m - val M| ≤ 801 := by rw [abs_le]; constructor <;> linarith only [h, hD]
    have f : Fin64 (m + -M) :=
      add_fin fm fn (by rw [vn, ← sub_eq_add_neg]; exact big64 (b3.trans (by norm_num)))
    have e1 : Model.roundAt fmt (val m - val M) = val m - val M := by
      generalize (2 : ℝ) ^ 60 = B at hs e60
      rcases hs with hs | hs
      · exact sterbenz (onGrid_val fm) (onGrid_val fM) (by linarith only [h, hD, hs, e60])
          (by linarith only [h, hD, hs, e60])
      · have := sterbenz (onGrid_neg (onGrid_val fM)) (onGrid_neg (onGrid_val fm))
          (by linarith only [h, hD, hs, e60]) (by linarith only [h, hD, hs, e60])
        rwa [show -val M - -val m = val m - val M by ring] at this
    have v : val (m + -M) = Model.roundAt fmt (val m - val M) := by
      rw [add_val f, vn, ← sub_eq_add_neg]
    exact ⟨f, v, v.trans e1⟩
  obtain ⟨z0, zv⟩ := zero64_spec
  have z0' : Fin64 (d64 0) := z0
  have zv' : val (d64 0) = 0 := zv
  have hd1 : (diff M m).1 = m + -M := rfl
  have hd2 : (diff M m).2 = if decide (d64 wn60 < m) then if decide (M < d64 w60) then
      (t2s m (-M)).2 else d64 0 else d64 0 := rfl
  rw [hd1, hd2]
  by_cases h1 : d64 wn60 < m
  · by_cases h2 : M < d64 w60
    · have h1' := (lt_iff f1 fm).1 h1
      have h2' := (lt_iff fM f2).1 h2
      rw [v1'] at h1'; rw [v2'] at h2'
      obtain ⟨a, b, c, d⟩ := t2s_spec fm fn
        (by rw [abs_le]; constructor <;> linarith only [h1', h2', h60, h])
        (by rw [vn, abs_neg, abs_le]; constructor <;> linarith only [h1', h2', h60, h])
      rw [vn, ← sub_eq_add_neg] at c d
      rw [ite_eq_left (decide_eq_true h1), ite_eq_left (decide_eq_true h2)]
      exact ⟨a, b, c, d⟩
    · have h2' := not_lt.1 (fun k => h2 ((lt_iff fM f2).2 k))
      rw [v2'] at h2'
      obtain ⟨a, b, c⟩ := far (.inl h2')
      rw [ite_eq_left (decide_eq_true h1), ite_eq_right (fun k => h2 (of_decide_eq_true k))]
      exact ⟨a, z0', b, by rw [zv', add_zero, c]⟩
  · have h1' := not_lt.1 (fun k => h1 ((lt_iff f1 fm).2 k))
    rw [v1'] at h1'
    obtain ⟨a, b, c⟩ := far (.inr h1')
    rw [ite_eq_right (fun k => h1 (of_decide_eq_true k))]
    exact ⟨a, z0', b, by rw [zv', add_zero, c]⟩

/-- `1/log 2` as `I1 + I2`. -/
private theorem inv_ln2 : |(3248660424278399 / 2251799813685248 +
    1651415998432073 / 81129638414606681695789005144064 : ℝ) - 1 / Real.log 2| ≤ 1 / 2 ^ 105 := by
  obtain ⟨h1, h2⟩ := Mathri.Exp.ln2_mem192
  have l0 : (0 : ℝ) < Mathri.Exp.ln2Lo192 := by unfold Mathri.Exp.ln2Lo192; norm_num
  have p : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have a : 1 / Real.log 2 ≤ 1 / (Mathri.Exp.ln2Lo192 : ℝ) := one_div_le_one_div_of_le l0 h1
  have b : 1 / (Mathri.Exp.ln2Hi192 : ℝ) ≤ 1 / Real.log 2 := one_div_le_one_div_of_le p h2
  unfold Mathri.Exp.ln2Lo192 at a
  unfold Mathri.Exp.ln2Hi192 at b
  push_cast at a b
  rw [abs_le]
  constructor
  · linarith only [a]
  · linarith only [b]

/-- **`(dh + dl)/log 2`** within `2^-90`, its low part at most half an ulp of the high one. -/
theorem xpart_spec {dh dl : Binary64} (f1 : Fin64 dh) (f2 : Fin64 dl) (h1 : -801 ≤ val dh)
    (h2 : val dh ≤ -(1 / 2 ^ 70)) (hl : |val dl| ≤ -val dh / 2 ^ 52) :
    Fin64 (xpart dh dl).1 ∧ Fin64 (xpart dh dl).2 ∧
      |val (xpart dh dl).2| ≤ |val (xpart dh dl).1| / 2 ^ 52 ∧
      |val (xpart dh dl).2| ≤ -val dh * (3 / 2) / 2 ^ 53 ∧
      |val (xpart dh dl).1 + val (xpart dh dl).2 - (val dh + val dl) / Real.log 2| ≤ 1 / 2 ^ 90 := by
  obtain ⟨g1, v1⟩ := of_decodes (w := wI1) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  obtain ⟨g2, v2⟩ := of_decodes (w := wI2) (q := 1651415998432073 / 81129638414606681695789005144064)
    (by decide +kernel)
  push_cast at v1 v2
  have v1' : val (d64 wI1) = 3248660424278399 / 2251799813685248 := v1
  have v2' : val (d64 wI2) = 1651415998432073 / 81129638414606681695789005144064 := v2
  obtain ⟨T, hT⟩ : ∃ T, T = -val dh := ⟨_, rfl⟩
  have ht : val dh = -T := by rw [hT, neg_neg]
  rw [← hT] at hl ⊢
  have w0 : (0 : ℝ) < 1 / 2 ^ 70 := by positivity
  have hT0 : 1 / 2 ^ 70 ≤ T := by linarith only [h2, hT]
  have hT1 : T ≤ 801 := by linarith only [h1, hT]
  have T0 : 0 < T := by linarith only [hT0, w0]
  have hta : |val dh| = T := by rw [ht, abs_neg, abs_of_pos T0]
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ T / 2 ^ 130 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 70 / 2 ^ 130 := by
      rw [div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact this.trans (div_le_div_of_nonneg_right hT0 (by positivity))
  have big : ∀ z : ℝ, |z| ≤ 2 ^ 20 → |z| ≤ 2 ^ 1000 := fun z h =>
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have z484 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 70 := by
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have z500 : (801 : ℝ) ≤ 2 ^ (500 : ℤ) := le_trans (by norm_num : (801 : ℝ) ≤ 2 ^ (10 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have z1000 : (2000 : ℝ) ≤ 2 ^ (1000 : ℤ) := le_trans (by norm_num : (2000 : ℝ) ≤ 2 ^ (11 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have a1 : |val dh * val (d64 wI1)| = T * (3248660424278399 / 2251799813685248) := by
    rw [abs_mul, hta, v1', abs_of_pos (by norm_num)]
  have a2 : |val dh * val (d64 wI2)| = T * (1651415998432073 / 81129638414606681695789005144064) := by
    rw [abs_mul, hta, v2', abs_of_pos (by norm_num)]
  have c1a : |val (d64 wI1)| = 3248660424278399 / 2251799813685248 := by
    rw [v1', abs_of_pos (by norm_num)]
  obtain ⟨fp, fk, vk⟩ := dkP_spec f1 g1 (by rw [hta]; exact z484.trans hT0)
    (by rw [hta]; exact hT1.trans z500) (by rw [c1a]; exact z484.trans (by norm_num))
    (by rw [c1a]; exact le_trans (by norm_num) z500)
    (by rw [a1]; exact le_trans (by linarith only [hT1, T0]) z1000)
  have ep := rerr (val dh * val (d64 wI1))
  rw [← mul_val fp, a1] at ep
  obtain ⟨fq, -, eq⟩ := op_mul f1 g2 (big _ (by rw [a2]; linarith only [hT1, T0]))
  rw [a2] at eq
  have a3 : |val dl * val (d64 wI1)| ≤ T * (3 / 2) / 2 ^ 52 := by
    rw [abs_mul, c1a]
    have := mul_le_mul_of_nonneg_right hl
      (by norm_num : (0 : ℝ) ≤ 3248660424278399 / 2251799813685248)
    linarith only [this, T0]
  obtain ⟨fr, -, er⟩ := op_mul f2 g1 (big _ (a3.trans (by linarith only [hT1, T0])))
  set ph := dh * d64 wI1
  set k := dkP dh (d64 wI1) ph
  set q := dh * d64 wI2
  set r := dl * d64 wI1
  obtain ⟨e1, e2⟩ := abs_le.1 ep
  obtain ⟨e3, e4⟩ := abs_le.1 eq
  obtain ⟨e5, e6⟩ := abs_le.1 er
  obtain ⟨e7, e8⟩ := abs_le.1 a3
  have vk1 : |val k| ≤ T * (146 / 100) / 2 ^ 53 := by
    rw [vk, abs_sub_comm]; linarith only [ep, tiny, T0]
  have vq : val dh * val (d64 wI2) = -(T * (1651415998432073 / 81129638414606681695789005144064)) := by
    rw [ht, v2']; ring
  rw [vq] at e3 e4
  obtain ⟨e9, e10⟩ := abs_le.1 vk1
  have b1 : |val q + val k| ≤ T * (165 / 100) / 2 ^ 53 := by
    rw [abs_le]; constructor <;> linarith only [e3, e4, e9, e10, tiny, T0]
  obtain ⟨fu, -, eu⟩ := op_add fq fk (big _ (b1.trans (by linarith only [hT1, T0])))
  obtain ⟨e11, e12⟩ := abs_le.1 eu
  obtain ⟨e13, e14⟩ := abs_le.1 b1
  have b2 : |val (q + k) + val r| ≤ T * (5 / 1) / 2 ^ 53 := by
    rw [abs_le]
    constructor <;> linarith only [e11, e12, e13, e14, b1, e5, e6, e7, e8, a3, tiny, T0]
  obtain ⟨fb, -, eb⟩ := op_add fu fr (big _ (b2.trans (by linarith only [hT1, T0])))
  obtain ⟨e15, e16⟩ := abs_le.1 eb
  obtain ⟨e17, e18⟩ := abs_le.1 b2
  have hX : xpart dh dl = (ph + (q + k + r), (q + k + r) - (ph + (q + k + r) - ph)) := rfl
  rw [hX]
  have vI1 : val dh * val (d64 wI1) = -(T * (3248660424278399 / 2251799813685248)) := by
    rw [ht, v1']; ring
  set b := q + k + r
  rw [vI1] at e1 e2 vk
  have pa : T * (144 / 100) ≤ |val ph| := by
    have := neg_abs_le (val ph); linarith only [this, e2, tiny, T0]
  have pa2 : |val ph| ≤ T * (145 / 100) := by
    rw [abs_le]; constructor <;> linarith only [e1, e2, tiny, T0]
  have ba : |val b| ≤ T * (6 / 1) / 2 ^ 53 := by
    rw [abs_le]; constructor <;> linarith only [e15, e16, e17, e18, b2, tiny, T0]
  obtain ⟨fs, fl, vs, hsum, hlow⟩ := ddl_f2s fp fb (by linarith only [pa2, hT1])
    (.inl (by linarith only [ba, pa, T0]))
  have es := rerr (val ph + val b)
  rw [← vs] at es
  refine ⟨fs, fl, hlow, ?_, ?_⟩
  · have h3 : val (b - (ph + b - ph)) = -(val (ph + b) - (val ph + val b)) := by
      linarith only [hsum]
    rw [h3, abs_neg]
    have h4 := abs_add_le (val ph) (val b)
    linarith only [es, h4, pa2, ba, tiny, T0]
  · rw [hsum]
    have hD : |val dh + val dl| ≤ 802 := by
      obtain ⟨k1, k2⟩ := abs_le.1 hl
      rw [ht, abs_le]; constructor <;> linarith only [k1, k2, hT1, T0]
    have hi : |(val dh + val dl) * ((3248660424278399 / 2251799813685248 +
        1651415998432073 / 81129638414606681695789005144064 : ℝ) - 1 / Real.log 2)| ≤
          802 * (1 / 2 ^ 105) := by
      rw [abs_mul]; exact mul_le_mul hD inv_ln2 (abs_nonneg _) (by norm_num)
    -- the product `dl·I2` the program leaves out
    have hd : |val dl * (1651415998432073 / 81129638414606681695789005144064)| ≤ T / 2 ^ 107 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1651415998432073 / 81129638414606681695789005144064)]
      have := mul_le_mul_of_nonneg_right hl
        (by norm_num : (0 : ℝ) ≤ 1651415998432073 / 81129638414606681695789005144064)
      linarith only [this, T0]
    rw [v1'] at e5 e6
    obtain ⟨i1, i2⟩ := abs_le.1 hi
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    have hv : (val dh + val dl) / Real.log 2 = (val dh + val dl) * (1 / Real.log 2) := by ring
    rw [v1'] at a3
    rw [hv]
    generalize 1 / Real.log 2 = c at *
    rw [ht] at i1 i2 ⊢
    rw [abs_le]
    constructor <;> linarith only [i1, i2, d1, d2, e15, e16, b2, e11, e12, b1, e5, e6, a3, e3, e4, vk,
      tiny, T0, hT1]

end Mathri.Special.Softmax2.F64
