/-
The operations of the row kernel in binary32 arithmetic (`Mathri.Atan2.Row.ker32`), with FMA and
without (`ma32`, `num32`), and its quotient (`quot32_err`): within
`(8·|H| + 4·a/b)·2^-24` of `H = (a - c·b)/(c·a + b)`.
-/
module

public import Mathri.Atan2.Row.Arg
public import Mathri.F32.Decode
import Mathri.Atan2.F32.Pn.Spec
import Mathri.F32.EFT
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.F64 (f64w)

set_option exponentiation.threshold 2000

/-- `a·b + c`, with FMA or in two roundings. -/
def ma32 (fm : Bool) (a b c : Binary32) : Binary32 := if fm then ExecFloat.Binary.fma a b c else a * b + c

/-- The numerator of `h`, `a - c·b`. -/
def num32 (fm : Bool) (a b c : Binary32) : Binary32 :=
  if fm then ExecFloat.Binary.fma (-c) b a else a - c * b

/-- `h`. -/
def quot32 (fm : Bool) (a b c : Binary32) : Binary32 := num32 fm a b c / ma32 fm c a b

theorem rn_err32 (z : ℝ) : |Model.roundAt F32.fmt z - z| ≤ 1 / 2 ^ 24 * |z| + 1 / 2 ^ 150 := by
  have := (Model.abs_roundAt_sub_le F32.fmt z).trans (F32.halfUlp_le z)
  rw [F32.u_eq, F32.η_eq] at this
  refine this.trans (le_of_eq ?_); norm_num

private theorem p127 {z : ℝ} (h : |z| ≤ 2 ^ 127) : |z| ≤ 2 ^ (127 : ℤ) := by
  rwa [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 from zpow_natCast _ _]

/-- A product `p` near `P` and then a sum `r` with it, on reals. -/
private theorem two_real {P p c r : ℝ} (hp : |p - P| ≤ 1 / 2 ^ 24 * |P| + 1 / 2 ^ 150)
    (hr : |r - (p + c)| ≤ 1 / 2 ^ 24 * |p + c| + 1 / 2 ^ 150) :
    |r - (P + c)| ≤ 1 / 2 ^ 24 * |P + c| + 1.001 / 2 ^ 24 * |P| + 2.1 / 2 ^ 150 := by
  have h1 := abs_sub_le r (p + c) (P + c)
  rw [show p + c - (P + c) = p - P by ring] at h1
  have h2 := abs_sub_abs_le_abs_sub (p + c) (P + c)
  rw [show p + c - (P + c) = p - P by ring] at h2
  have h3 := abs_nonneg P
  linarith only [h1, h2, h3, hp, hr]

private theorem p_big {P p : ℝ} (hp : |p - P| ≤ 1 / 2 ^ 24 * |P| + 1 / 2 ^ 150) (h : |P| ≤ 2 ^ 126) :
    |p - P| ≤ 2 ^ 125 := by
  have : (1 : ℝ) / 2 ^ 24 * 2 ^ 126 + 1 / 2 ^ 150 ≤ 2 ^ 125 := by norm_num
  linarith only [hp, h, this]

/-- **`ma32`.** -/
theorem ma32_err (fm : Bool) {a b c : Binary32} (ha : F32.Fin32 a) (hb : F32.Fin32 b)
    (hc : F32.Fin32 c) (h1 : |F32.val a * F32.val b| ≤ 2 ^ 126)
    (h : |F32.val a * F32.val b + F32.val c| ≤ 1.5 * 2 ^ 126) :
    F32.Fin32 (ma32 fm a b c) ∧ |F32.val (ma32 fm a b c) - (F32.val a * F32.val b + F32.val c)| ≤
      1 / 2 ^ 24 * |F32.val a * F32.val b + F32.val c| + 1.001 / 2 ^ 24 * |F32.val a * F32.val b| +
        2.1 / 2 ^ 150 := by
  have p6 : (0 : ℝ) < 2 ^ 126 := by positivity
  have p7 : (2 : ℝ) ^ 127 = 2 * 2 ^ 126 := by norm_num
  have p5 : (2 : ℝ) ^ 126 = 2 * 2 ^ 125 := by norm_num
  cases fm
  · have fp := F32.mul_fin ha hb (p127 (h1.trans (by linarith only [p6, p7])))
    have ep := rn_err32 (F32.val a * F32.val b)
    rw [← F32.mul_val fp] at ep
    have e3 := p_big ep h1
    have fs := F32.add_fin fp hc (p127 (by
      have := abs_sub_abs_le_abs_sub (F32.val (a * b) + F32.val c) (F32.val a * F32.val b + F32.val c)
      rw [show F32.val (a * b) + F32.val c - (F32.val a * F32.val b + F32.val c) =
        F32.val (a * b) - F32.val a * F32.val b by ring] at this
      linarith only [this, e3, h, p6, p7, p5]))
    have es := rn_err32 (F32.val (a * b) + F32.val c)
    rw [← F32.add_val fs] at es
    exact ⟨fs, two_real ep es⟩
  · have f := F32.fma_fin ha hb hc (p127 (h.trans (by linarith only [p6, p7])))
    have e := rn_err32 (F32.val a * F32.val b + F32.val c)
    rw [← F32.fma_val f] at e
    refine ⟨f, ?_⟩
    show |F32.val (ExecFloat.Binary.fma a b c) - _| ≤ _
    linarith only [e, (by positivity : 0 ≤ 1.001 / 2 ^ 24 * |F32.val a * F32.val b|)]

/-- **`num32`.** -/
private theorem num32_err (fm : Bool) {a b c : Binary32} (ha : F32.Fin32 a) (hb : F32.Fin32 b)
    (hc : F32.Fin32 c) (h1 : |F32.val c * F32.val b| ≤ 2 ^ 126)
    (h : |F32.val a - F32.val c * F32.val b| ≤ 1.5 * 2 ^ 126) :
    F32.Fin32 (num32 fm a b c) ∧ |F32.val (num32 fm a b c) - (F32.val a - F32.val c * F32.val b)| ≤
      1 / 2 ^ 24 * |F32.val a - F32.val c * F32.val b| + 1.001 / 2 ^ 24 * |F32.val c * F32.val b| +
        2.1 / 2 ^ 150 := by
  have p6 : (0 : ℝ) < 2 ^ 126 := by positivity
  have p7 : (2 : ℝ) ^ 127 = 2 * 2 ^ 126 := by norm_num
  have p5 : (2 : ℝ) ^ 126 = 2 * 2 ^ 125 := by norm_num
  cases fm
  · have fp := F32.mul_fin hc hb (p127 (h1.trans (by linarith only [p6, p7])))
    have ep := rn_err32 (F32.val c * F32.val b)
    rw [← F32.mul_val fp] at ep
    have e3 := p_big ep h1
    have fs := F32.sub_fin ha fp (p127 (by
      have := abs_sub_abs_le_abs_sub (F32.val a - F32.val (c * b)) (F32.val a - F32.val c * F32.val b)
      rw [show F32.val a - F32.val (c * b) - (F32.val a - F32.val c * F32.val b) =
        -(F32.val (c * b) - F32.val c * F32.val b) by ring, abs_neg] at this
      linarith only [this, e3, h, p6, p7, p5]))
    have es := rn_err32 (F32.val a - F32.val (c * b))
    rw [← F32.sub_val fs] at es
    refine ⟨fs, ?_⟩
    have := two_real (P := -(F32.val c * F32.val b)) (p := -F32.val (c * b)) (c := F32.val a)
      (r := F32.val (a - c * b)) (by rw [← neg_sub', abs_neg, abs_neg]; exact ep) (by
        rw [show -F32.val (c * b) + F32.val a = F32.val a - F32.val (c * b) by ring]; exact es)
    rw [show -(F32.val c * F32.val b) + F32.val a = F32.val a - F32.val c * F32.val b by ring,
      abs_neg] at this
    exact this
  · have e1 : F32.val (-c) * F32.val b + F32.val a = F32.val a - F32.val c * F32.val b := by
      rw [F32.val_neg hc]; ring
    have f := F32.fma_fin (F32.neg_fin hc) hb ha (p127 (by rw [e1]; exact h.trans (by linarith only [p6, p7])))
    have e := rn_err32 (F32.val (-c) * F32.val b + F32.val a)
    rw [← F32.fma_val f, e1] at e
    refine ⟨f, ?_⟩
    show |F32.val (ExecFloat.Binary.fma (-c) b a) - _| ≤ _
    linarith only [e, (by positivity : 0 ≤ 1.001 / 2 ^ 24 * |F32.val c * F32.val b|)]

/-- The quotient, on real numbers, for `a ≥ 2^-126`. -/
private theorem quot_real {a b c n d r H : ℝ} (ha : 1 / 2 ^ 126 ≤ a) (hab : a ≤ b) (hc0 : 0 ≤ c)
    (hH : H = (a - c * b) / (c * a + b)) (hH1 : |H| ≤ 0.0387)
    (hn : |n - (a - c * b)| ≤ 1 / 2 ^ 24 * |a - c * b| + 1.001 / 2 ^ 24 * |c * b| + 2.1 / 2 ^ 150)
    (hd : |d - (c * a + b)| ≤ 1 / 2 ^ 24 * |c * a + b| + 1.001 / 2 ^ 24 * |c * a| + 2.1 / 2 ^ 150)
    (hr : |r - n / d| ≤ 1 / 2 ^ 24 * |n / d| + 1 / 2 ^ 150) :
    0 < d ∧ |n / d| ≤ 1 ∧ |r - H| ≤ (8 * |H| + 4 * (a / b)) / 2 ^ 24 + 1 / 2 ^ 150 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hca := mul_nonneg hc0 ha0.le
  obtain ⟨D, hD⟩ : ∃ D, D = c * a + b := ⟨_, rfl⟩
  have hDb : b ≤ D := by linarith only [hD, hca]
  have hD0 : 0 < D := hb0.trans_le hDb
  have hcb := mul_nonneg hc0 hb0.le
  have tn : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 24 * a := by
    have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 24)
    exact le_trans (by norm_num) this
  rw [← hD] at hH hd
  rw [abs_of_pos hD0, abs_of_nonneg hca] at hd
  rw [abs_of_nonneg hcb] at hn
  have hN : a - c * b = H * D := by rw [hH]; field_simp
  rw [hN, abs_mul, abs_of_pos hD0] at hn
  have hd1 : |d - D| ≤ 4.2 / 2 ^ 24 * D := by
    linarith only [hd, tn, hab, hDb, hD, hD0, hb0]
  have hd2 : 0.999 * D ≤ d := by
    have : (4.2 : ℝ) / 2 ^ 24 * D ≤ 0.001 * D := mul_le_mul_of_nonneg_right (by norm_num) hD0.le
    linarith only [(abs_le.1 hd1).1, this]
  have hdp : 0 < d := by linarith only [hd2, hD0]
  have hQ : a ≤ a / b * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb0]; exact mul_le_mul_of_nonneg_left hDb ha0.le
  have hQ0 : 0 < a / b := div_pos ha0 hb0
  have hQ1 : a / b ≤ 1 := (div_le_one hb0).2 hab
  have hHn := abs_nonneg H
  have hcbD : c * b ≤ (a / b + |H|) * D := by
    have h1 := mul_le_mul_of_nonneg_right (neg_le_abs H) hD0.le
    linarith only [hN, h1, hQ]
  have key : |n / d - H| ≤ (6.3 * |H| + 3.2 * (a / b)) / 2 ^ 24 := by
    have e : n / d - H = ((n - H * D) - H * (d - D)) / d := by field_simp; ring
    rw [e, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hd1 hHn
    have h2 := mul_le_mul_of_nonneg_left hd2
      (by positivity : 0 ≤ (6.3 * |H| + 3.2 * (a / b)) / 2 ^ 24)
    have h3 := mul_nonneg hHn hD0.le
    have h4 := mul_nonneg hQ0.le hD0.le
    linarith only [hn, h1, h2, h3, h4, tn, hQ, hcbD]
  have c1 : (1 : ℝ) / 2 ^ 24 ≤ 0.0001 := by norm_num
  have hnd : |n / d| ≤ |H| + (6.3 * |H| + 3.2 * (a / b)) / 2 ^ 24 := by
    have := abs_sub_abs_le_abs_sub (n / d) H; linarith only [this, key]
  have hs : (6.3 * |H| + 3.2 * (a / b)) / 2 ^ 24 ≤ 0.001 := by
    have : (6.3 * |H| + 3.2 * (a / b)) * (1 / 2 ^ 24) ≤ 10 * 0.0001 :=
      mul_le_mul (by linarith only [hH1, hQ1]) c1 (by positivity) (by norm_num)
    linarith only [this]
  refine ⟨hdp, by linarith only [hnd, hs, hH1], ?_⟩
  have t := abs_sub_le r (n / d) H
  have h5 : 1 / 2 ^ 24 * |n / d| ≤ 1 / 2 ^ 24 * (1.001 * |H| + 0.001 * (a / b)) := by
    refine mul_le_mul_of_nonneg_left (hnd.trans ?_) (by positivity)
    have : (6.3 * |H| + 3.2 * (a / b)) * (1 / 2 ^ 24) ≤ (6.3 * |H| + 3.2 * (a / b)) * 0.0001 :=
      mul_le_mul_of_nonneg_left c1 (by positivity)
    linarith only [this, hHn, hQ0]
  linarith only [t, key, h5, hr, hHn, hQ0]

/-- **The quotient `h`.** -/
theorem quot32_err (fm : Bool) {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g)
    {a' b' c' : Binary32} (fc : F32.Fin32 c') (vc : F32.val c' = F64.val c) (fa : F32.Fin32 a')
    (fb : F32.Fin32 b') (va : F32.val a' = F64.val a) (vb : F32.val b' = F64.val b)
    (ha : 1 / 2 ^ 126 ≤ F64.val a) (hb : F64.val b ≤ 2 ^ 125) :
    F32.Fin32 (quot32 fm a' b' c') ∧ |F32.val (quot32 fm a' b' c') - H| ≤
      (8 * |H| + 4 * (F64.val a / F64.val b)) / 2 ^ 24 + 1 / 2 ^ 150 := by
  have ha0 : 0 < F64.val a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < F64.val b := ha0.trans_le A.ab
  have hcb0 := mul_nonneg A.c0 hb0.le
  have hcb1 := mul_le_of_le_one_left hb0.le A.c1
  have hca0 := mul_nonneg A.c0 ha0.le
  have hca1 := mul_le_of_le_one_left ha0.le A.c1
  have hab := A.ab
  have e1 : F32.val a' - F32.val c' * F32.val b' = F64.val a - F64.val c * F64.val b := by
    rw [vc, va, vb]
  have e2 : F32.val c' * F32.val a' + F32.val b' = F64.val c * F64.val a + F64.val b := by
    rw [vc, va, vb]
  have e3 : F32.val c' * F32.val b' = F64.val c * F64.val b := by rw [vc, vb]
  have e4 : F32.val c' * F32.val a' = F64.val c * F64.val a := by rw [vc, va]
  have hb5 : F64.val b ≤ 1 / 2 * 2 ^ 126 := hb.trans (by norm_num)
  obtain ⟨f1, r1⟩ := num32_err fm fa fb fc
    (by rw [e3, abs_of_nonneg hcb0]; linarith only [hcb1, hb5, hb0])
    (by rw [e1, abs_le]; constructor <;> linarith only [hcb0, hcb1, ha0, hab, hb5, hb0])
  obtain ⟨f2, r2⟩ := ma32_err fm fc fa fb
    (by rw [e4, abs_of_nonneg hca0]; linarith only [hca1, hab, hb5, hb0])
    (by rw [e2, abs_le]; constructor <;> linarith only [hca0, hca1, hab, hb5, hb0])
  rw [e1, e3] at r1
  rw [e2, e4] at r2
  unfold quot32
  generalize num32 fm a' b' c' = n at *
  generalize ma32 fm c' a' b' = d at *
  -- the quotient
  have q0 : 0 < F32.val d ∧ |F32.val n / F32.val d| ≤ 1 ∧
      ∀ r : ℝ, |r - F32.val n / F32.val d| ≤ 1 / 2 ^ 24 * |F32.val n / F32.val d| + 1 / 2 ^ 150 →
        |r - H| ≤ (8 * |H| + 4 * (F64.val a / F64.val b)) / 2 ^ 24 + 1 / 2 ^ 150 := by
    have h0 := quot_real ha hab A.c0 A.eH A.H0 r1 r2 (r := F32.val n / F32.val d) (by
      rw [sub_self, abs_zero]; positivity)
    exact ⟨h0.1, h0.2.1, fun r hr => (quot_real ha hab A.c0 A.eH A.H0 r1 r2 hr).2.2⟩
  obtain ⟨hd, hq1, hq⟩ := q0
  have f3 := Pn.div_fin32 f1 f2 hd.ne' (p127 (hq1.trans (by norm_num)))
  exact ⟨f3, hq (F32.val (n / d)) (by rw [Pn.div_val32 f2 f3]; exact rn_err32 _)⟩

end Mathri.Atan2.Row
