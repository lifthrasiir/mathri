/-
The reductions of the binary32 `asin` and `acos` kernels in a rounding mode `m`
(`Mathri.Atan.asinKerM`, `Mathri.Atan.acosKerM`): from `a = |x|`, `s = RM(√RM(1 - a·a))` and
`q = RM(a/s)` (`a < 1/√2`) or `q = RM(s/a)` (otherwise) is within `Q/2^46 + 2^-99` of
`Q = a/√(1 - a²)` or `√(1 - a²)/a`, in `[0, 1]`, and `0` with `Q` (`QOkM`).

`a·a` is exact in any mode; above `1/2`, so is `1 - a·a`, and at `a = 1` the root is a zero
(`sqrtM_zero`).
-/
import Mathri.Atan.F32.AsinRed
import Mathri.Atan.F32.AtanKer
import Mathri.Atan.F32.AnyMode.Err
import Mathri.Atan.F32.AnyMode.Fn
import Mathri.Atan.F32.AnyMode.Ops
import Mathri.F64.ModeDiv

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- What the core needs of its argument `q` in any mode, and how close `q` is to `Q`. -/
def QOkM (q : Binary64) (Q : ℝ) : Prop :=
  Fin64 q ∧ 0 ≤ val q ∧ val q ≤ 1 ∧ |val q - Q| ≤ Q / 2 ^ 46 + 1 / 2 ^ 99 ∧ 0 ≤ Q ∧ Q ≤ 1 ∧
    (Q = 0 → val q = 0)

/-- A rounded quotient of nonnegative numbers is nonnegative. -/
theorem divM_nonneg (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (ha0 : 0 ≤ val a)
    (hb0 : 0 < val b) (hr : |val a / val b| ≤ 2 ^ (1023 : ℤ)) :
    0 ≤ val (div64M m a b) := by
  obtain ⟨-, v⟩ := divM_spec m ha hb hb0.ne' hr
  rw [v, ← roundAtM_of_onGrid m onGrid_zero]
  exact Model.roundAt_mono fmt (div_nonneg ha0 hb0.le) m

/-- A rounded quotient of a zero is zero. -/
theorem divM_zero (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (ha0 : val a = 0)
    (hb0 : val b ≠ 0) : Fin64 (div64M m a b) ∧ val (div64M m a b) = 0 := by
  obtain ⟨f, v⟩ := divM_spec m ha hb hb0 (by rw [ha0, zero_div, abs_zero]; positivity)
  rw [ha0, zero_div, roundAtM_of_onGrid m onGrid_zero] at v
  exact ⟨f, v⟩

/-- `a·a` in any mode, for a binary32 `a ∈ [0, 1]`. -/
theorem mul_selfM (m : Mode) {a : Binary64} (ha : Fin64 a) (hg : F32.OnGrid (val a))
    (h0 : 0 ≤ val a) (h1 : val a ≤ 1) :
    Fin64 (mul64M m a a) ∧ val (mul64M m a a) = val a ^ 2 := by
  have h2 : val a * val a ≤ 1 := by nlinarith only [h0, h1]
  obtain ⟨f, v⟩ := mulM_exact m ha ha (by
    rw [big1023, abs_of_nonneg (mul_nonneg h0 h0)]
    linarith only [h2, show (1 : ℝ) ≤ 2 ^ 1023 by norm_num]) (sq_onGrid hg)
  exact ⟨f, v.trans (sq _).symm⟩

/-- `1 - a·a` in any mode. -/
theorem one_subM (m : Mode) {a : Binary64} (ha : Fin64 a) (hg : F32.OnGrid (val a))
    (h0 : 0 ≤ val a) (h1 : val a ≤ 1) :
    Fin64 (sub64M m (f64w wOne) (mul64M m a a)) ∧
      val (sub64M m (f64w wOne) (mul64M m a a)) = Model.roundAt fmt (1 - val a ^ 2) m := by
  obtain ⟨pf, pv⟩ := mul_selfM m ha hg h0 h1
  obtain ⟨f1, v1⟩ := wOne_spec
  have h2 : val a ^ 2 ≤ 1 := by nlinarith only [h0, h1]
  obtain ⟨f, v⟩ := subM_spec m f1 pf (by
    rw [v1, pv, big1023, abs_le]
    constructor <;> norm_num <;> linarith only [h2, sq_nonneg (val a)])
  rw [v1, pv] at v
  exact ⟨f, v⟩

/-- `s` against `S = √(1 - A²)` when `A ≤ 11863283·2^-24`, in any mode. -/
theorem co_smallM {A w s : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 11863283 / 2 ^ 24) (hw0 : 0 ≤ w)
    (hw : |w - (1 - A ^ 2)| ≤ |1 - A ^ 2| / 2 ^ 52 + 1 / 2 ^ 100)
    (hs : |s - √w| ≤ 6 * u * √w + 2 * η) :
    7 / 10 ≤ √(1 - A ^ 2) ∧ √(1 - A ^ 2) ≤ 1 ∧ |s - √(1 - A ^ 2)| ≤ √(1 - A ^ 2) / 2 ^ 48 := by
  have hA2 : A ^ 2 ≤ 1 / 2 := (pow_le_pow_left₀ hA0 hA 2).trans (by norm_num)
  have hA20 : 0 ≤ A ^ 2 := sq_nonneg A
  set W := 1 - A ^ 2 with hWd
  have hW : 1 / 2 ≤ W := by linarith only [hA2]
  have hW1 : W ≤ 1 := by linarith only [hA20]
  have hS7 : 7 / 10 ≤ √W := Real.le_sqrt_of_sq_le (by linarith only [hW])
  have hS1 : √W ≤ 1 := Real.sqrt_le_one.mpr hW1
  refine ⟨hS7, hS1, ?_⟩
  have hη := η_le1070
  rw [u_eq] at hs
  rw [abs_of_nonneg (show (0 : ℝ) ≤ W by linarith only [hW])] at hw
  have hw' : |w - W| ≤ 1 / 2 ^ 51 * W := by linarith only [hw, hW]
  have hp := sqrt_pert (by linarith only [hW]) hw0 hw' (by norm_num) (by norm_num)
  set D := |√w - √W| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  have hsw : √w ≤ √W + D := by
    have := le_abs_self (√w - √W); linarith only [this]
  have e : s - √W = (s - √w) + (√w - √W) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [hs, hsw, hp, hη, hS7, hD0, hS1]

/-- **The small branch in any mode**: `q = RM(a/s)` for `0 ≤ a ≤ 11863283·2^-24`. -/
theorem small_qM (m : Mode) {a : Binary64} (ha : Fin64 a) (hg : F32.OnGrid (val a))
    (h0 : 0 ≤ val a) (hlo : val a ≤ 11863283 / 2 ^ 24) :
    QOkM (div64M m a (atCoM m a)) (val a / √(1 - val a ^ 2)) := by
  have h1 : val a ≤ 1 := hlo.trans (by norm_num)
  obtain ⟨hwf, hwv⟩ := one_subM m ha hg h0 h1
  have hwe := wM (x := val (sub64M m (f64w wOne) (mul64M m a a))) (z := 1 - val a ^ 2)
    (by rw [hwv]; exact roundAtM_err m (1 - val a ^ 2))
  have hA2 : val a ^ 2 ≤ 1 / 2 := (pow_le_pow_left₀ h0 hlo 2).trans (by norm_num)
  have hw0 : 0 ≤ val (sub64M m (f64w wOne) (mul64M m a a)) := by
    have := (abs_le.1 hwe).1
    rw [abs_of_nonneg (by linarith only [hA2])] at this
    linarith only [this, hA2, sq_nonneg (val a)]
  obtain ⟨hsf, hse⟩ := sqrtM_err' m hwf hw0
  change Fin64 (atCoM m a) at hsf
  change |val (atCoM m a) - _| ≤ _ at hse
  obtain ⟨hS7, hS1, hs⟩ := co_smallM h0 hlo hw0 hwe hse
  set S := √(1 - val a ^ 2) with hSd
  set s := atCoM m a with hsd
  have hs0 : 1 / 2 ≤ val s := by have := (abs_le.1 hs).1; linarith only [this, hS7, hS1]
  have hqr : |val a / val s| ≤ 2 ^ (1023 : ℤ) := by
    rw [big1023, abs_div, abs_of_nonneg h0, abs_of_pos (by linarith only [hs0]),
      div_le_iff₀ (by linarith only [hs0])]
    nlinarith only [h1, hs0]
  obtain ⟨hqf, hq⟩ := divM_err m ha hsf (by linarith only [hs0]) hqr
  have hqn := divM_nonneg m ha hsf h0 (by linarith only [hs0]) hqr
  replace hq := wM hq
  have hQ1 : val a / S ≤ 1 - 1 / 2 ^ 30 := by
    rw [div_le_iff₀ (by linarith only [hS7])]
    have hc : (0 : ℝ) ≤ 1 - 1 / 2 ^ 30 := by norm_num
    have hle : val a ^ 2 ≤ ((1 - 1 / 2 ^ 30) * S) ^ 2 := by
      rw [mul_pow, hSd, Real.sq_sqrt (by linarith only [hA2])]
      have := pow_le_pow_left₀ h0 hlo 2
      nlinarith only [this]
    exact (pow_le_pow_iff_left₀ h0 (mul_nonneg hc (by linarith only [hS7])) two_ne_zero).1 hle
  have hS0 : 0 < S := by linarith only [hS7]
  have hQ0 : 0 ≤ val a / S := div_nonneg h0 hS0.le
  -- `A/s` against `A/S`
  have hs0' : 0 < val s := by linarith only [hs0]
  have e : val a / val s - val a / S = val a / S * ((S - val s) / val s) := by field_simp
  have hr : |S - val s| / val s ≤ 1 / 2 ^ 47 := by
    rw [div_le_iff₀ hs0', abs_sub_comm]
    have := (abs_le.1 hs).1
    linarith only [this, hs, hS1, hS7]
  have ht : |val a / val s - val a / S| ≤ val a / S / 2 ^ 47 := by
    rw [e, abs_mul, abs_of_nonneg hQ0, abs_div, abs_of_pos hs0', div_eq_mul_one_div (val a / S)]
    exact mul_le_mul_of_nonneg_left hr hQ0
  have hta : |val a / val s| ≤ 2 * (val a / S) := by
    have := abs_le_of_sub ht; rw [abs_of_nonneg hQ0] at this; linarith only [this, hQ0]
  have hqQ : |val (div64M m a s) - val a / S| ≤ val a / S / 2 ^ 46 + 1 / 2 ^ 99 := by
    have e2 : val (div64M m a s) - val a / S =
        (val (div64M m a s) - val a / val s) + (val a / val s - val a / S) := by ring
    rw [e2]; refine (abs_add_le _ _).trans ?_
    linarith only [hq, ht, hta, hQ0]
  refine ⟨hqf, hqn, ?_, hqQ, hQ0, hQ1.trans (by norm_num), fun hz => ?_⟩
  · have := (abs_le.1 hqQ).2; linarith only [this, hQ1]
  · have hA : val a = 0 := by
      rcases (div_eq_zero_iff.1 hz) with h | h
      · exact h
      · exact absurd h hS0.ne'
    exact (divM_zero m ha hsf hA (by linarith only [hs0])).2

/-- **The large branch in any mode**: `q = RM(s/a)` for `11863284·2^-24 ≤ a ≤ 1`. -/
theorem large_qM (m : Mode) {a : Binary64} (ha : Fin64 a) (hg : F32.OnGrid (val a))
    (hhi : 11863284 / 2 ^ 24 ≤ val a) (h1 : val a ≤ 1) :
    QOkM (div64M m (atCoM m a) a) (√(1 - val a ^ 2) / val a) := by
  have hA2 : 1 / 2 ≤ val a := le_trans (by norm_num) hhi
  have h0 : 0 ≤ val a := le_trans (by norm_num) hA2
  obtain ⟨hwf, hwv⟩ := one_subM m ha hg h0 h1
  obtain ⟨k, hk0, hk1, hk⟩ := one_sub_sq_int hg hA2 h1
  rw [← sq] at hk
  have hwv' : val (sub64M m (f64w wOne) (mul64M m a a)) = 1 - val a ^ 2 := by
    rw [hwv, roundAtM_of_onGrid m ⟨k, -48, ?_, ?_, by norm_num⟩]
    · rw [hk, show (2 : ℝ) ^ (-48 : ℤ) = 1 / 2 ^ 48 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  have hk0r : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  have hw0 : 0 ≤ val (sub64M m (f64w wOne) (mul64M m a a)) := by
    rw [hwv', hk]; positivity
  have hQ1 : √(1 - val a ^ 2) / val a ≤ 1 - 1 / 2 ^ 30 := by
    rw [div_le_iff₀ (by linarith only [hA2])]
    have hc : (0 : ℝ) ≤ (1 - 1 / 2 ^ 30) * val a := by positivity
    apply Real.sqrt_le_iff.2 ⟨hc, ?_⟩
    have := pow_le_pow_left₀ (by norm_num) hhi 2
    rw [mul_pow]
    nlinarith only [this]
  have hQ0 : 0 ≤ √(1 - val a ^ 2) / val a := div_nonneg (Real.sqrt_nonneg _) h0
  have ha0 : val a ≠ 0 := by linarith only [hA2]
  rcases eq_or_lt_of_le hk0 with hz | hpos
  · have hW : 1 - val a ^ 2 = 0 := by rw [hk, ← hz]; simp
    obtain ⟨hsf, hs0⟩ := sqrtM_zero m hwf (by rw [hwv', hW])
    obtain ⟨hqf, hq0⟩ := divM_zero m hsf ha hs0 ha0
    change Fin64 (div64M m (atCoM m a) a) at hqf
    change val (div64M m (atCoM m a) a) = 0 at hq0
    have hQ : √(1 - val a ^ 2) / val a = 0 := by rw [hW, Real.sqrt_zero, zero_div]
    refine ⟨hqf, hq0.ge, by rw [hq0]; norm_num, ?_, hQ0, hQ1.trans (by norm_num), fun _ => hq0⟩
    rw [hq0, hQ]; norm_num
  · have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hpos
    have hW : 1 / 2 ^ 48 ≤ 1 - val a ^ 2 := by
      rw [hk]; exact div_le_div_of_nonneg_right hk1r (by positivity)
    obtain ⟨hsf, hse⟩ := sqrtM_err' m hwf hw0
    change Fin64 (atCoM m a) at hsf
    change |val (atCoM m a) - _| ≤ _ at hse
    rw [hwv'] at hse
    set S := √(1 - val a ^ 2) with hSd
    have hS : 1 / 2 ^ 24 ≤ S := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hW])
    have hS1 : S ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [sq_nonneg (val a)])
    have hs : |val (atCoM m a) - S| ≤ S / 2 ^ 50 := by
      have hη := η_le1070
      rw [u_eq] at hse
      linarith only [hse, hη, hS]
    have hsn : 0 ≤ val (atCoM m a) := by have := (abs_le.1 hs).1; linarith only [this, hS]
    have hsa : |val (atCoM m a)| ≤ 2 := by
      rw [abs_of_nonneg hsn]; have := (abs_le.1 hs).2; linarith only [this, hS1]
    have hqr : |val (atCoM m a) / val a| ≤ 2 ^ (1023 : ℤ) := by
      rw [big1023, abs_div, abs_of_nonneg h0, div_le_iff₀ (by linarith only [hA2])]
      nlinarith only [hsa, hA2]
    obtain ⟨hqf, hq⟩ := divM_err m hsf ha ha0 hqr
    replace hq := wM hq
    have hqn := divM_nonneg m hsf ha hsn (by linarith only [hA2]) hqr
    have hA0 : 0 < val a := by linarith only [hA2]
    have ht : |val (atCoM m a) / val a - S / val a| ≤ S / val a / 2 ^ 50 := by
      rw [← sub_div, abs_div, abs_of_pos hA0, show S / val a / 2 ^ 50 = S / 2 ^ 50 / val a by ring]
      exact div_le_div_of_nonneg_right hs hA0.le
    have hQA : 0 ≤ S / val a := hQ0
    have hta : |val (atCoM m a) / val a| ≤ 2 * (S / val a) := by
      have := abs_le_of_sub ht; rw [abs_of_nonneg hQA] at this; linarith only [this, hQA]
    have hqQ : |val (div64M m (atCoM m a) a) - S / val a| ≤ S / val a / 2 ^ 46 + 1 / 2 ^ 99 := by
      have e2 : val (div64M m (atCoM m a) a) - S / val a =
          (val (div64M m (atCoM m a) a) - val (atCoM m a) / val a) +
            (val (atCoM m a) / val a - S / val a) := by ring
      rw [e2]; refine (abs_add_le _ _).trans ?_
      linarith only [hq, ht, hta, hQA]
    refine ⟨hqf, hqn, ?_, hqQ, hQ0, hQ1.trans (by norm_num), fun hz => ?_⟩
    · have := (abs_le.1 hqQ).2; linarith only [this, hQ1]
    · have : S = 0 := by
        rcases (div_eq_zero_iff.1 hz) with h | h
        · exact h
        · exact absurd h ha0
      linarith only [this, hS]

end Mathri.Atan
