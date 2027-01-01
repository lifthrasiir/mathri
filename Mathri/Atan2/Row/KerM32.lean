/-
The kernel of `Mathri.Atan2.Row` with FMA in any rounding mode: `v` is within `2^-46` of
`F = κ·atan2(y, x)`, relatively (`kerM_close`). An operation is within `2^-52` of its result, twice the
bound of round-to-nearest (`Mathri.Atan2.Row.ker_spec`).
-/
module

public import Mathri.Atan2.Row.Arg
public import Mathri.F64.Mode
import Mathri.Atan2.F32.CR.Row.Ker
import Mathri.Atan2.F32.CR.Row.Quot
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `h = (a - c·b)/(c·a + b)`. -/
def quotM (m : Mode) (a b c : Binary64) : Binary64 := div64M m (fma64M m (-c) b a) (fma64M m c a b)

/-- `p(s)`. -/
def polyM (m : Mode) (K : Tab) (s : Binary64) : Binary64 :=
  fma64M m (mul64M m s s) (fma64M m s (f64w K.k3) (f64w K.k2)) (fma64M m s (f64w K.k1) (f64w K.k0))

/-- `v`. -/
def kerM (m : Mode) (K : Tab) (a b c t C g : Binary64) : Binary64 :=
  let h := quotM m a b c
  fma64M m (mul64M m g h) (polyM m K (mul64M m h h)) (fma64M m g t C)

variable (m : Mode)

private theorem two_u : 2 * u = 1 / 2 ^ 52 := by norm_num [u]

private theorem two_η : 2 * η ≤ 1 / 2 ^ 1060 := by
  have := η_neg
  have h : (2 : ℝ) * (1 / 2 ^ 1070) ≤ 1 / 2 ^ 1060 := by norm_num
  linarith only [this, h]

/-- `rm_fma`, `rm_mul` with numbers. -/
private theorem fma1 {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (h : A * B + C ≤ 2 ^ 64) :
    Fin64 (fma64M m a b c) ∧ |val (fma64M m a b c) - (val a * val b + val c)| ≤
      1 / 2 ^ 52 * |val a * val b + val c| + 1 / 2 ^ 1060 := by
  obtain ⟨f, e, -⟩ := rm_fma m ha hb hc hA hB hC h
  rw [two_u] at e
  exact ⟨f, e.trans (by linarith only [two_η])⟩

private theorem mul1 {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (h : A * B ≤ 2 ^ 64) : Fin64 (mul64M m a b) ∧
      |val (mul64M m a b) - val a * val b| ≤ 1 / 2 ^ 52 * |val a * val b| + 1 / 2 ^ 1060 := by
  obtain ⟨f, e, -⟩ := rm_mul m ha hb hA hB h
  rw [two_u] at e
  exact ⟨f, e.trans (by linarith only [two_η])⟩

/-! ## The quotient -/

/-- A quotient of approximations. -/
private theorem div_real {N D n d H h w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 100) (hD : 1 / 2 ^ 600 ≤ D)
    (hH : H = N / D) (hH1 : |H| ≤ 1) (hn : |n - N| ≤ w * |N| + 1 / 2 ^ 1060)
    (hd : |d - D| ≤ w * D + 1 / 2 ^ 1060) (hh : |h - n / d| ≤ w * |n / d| + 1 / 2 ^ 1060) :
    0 < d ∧ |h - H| ≤ 3.2 * w * |H| + 1 / 2 ^ 450 := by
  have hDp : 0 < D := lt_of_lt_of_le (by positivity) hD
  have e1 : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 ^ 455 * D :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left hD (by positivity))
  have e2 : (1 : ℝ) / 2 ^ 455 ≤ 1 / 1000 := by norm_num
  have e3 := mul_le_mul_of_nonneg_right hw1 hDp.le
  have e4 := mul_le_mul_of_nonneg_right e2 hDp.le
  have hdl : 0.98 * D ≤ d := by linarith only [(abs_le.1 hd).1, e1, e3, e4, hDp]
  have hdp : 0 < d := lt_of_lt_of_le (by linarith only [hDp]) hdl
  refine ⟨hdp, ?_⟩
  have hN : N = H * D := by rw [hH, div_mul_cancel₀ _ hDp.ne']
  have hNa : |N| = |H| * D := by rw [hN, abs_mul, abs_of_pos hDp]
  have h0 := abs_nonneg H
  -- `n/d - H`
  have k1 : |n / d - H| ≤ 2.05 * w * |H| + 3 / 2 ^ 455 := by
    have e : n / d - H = ((n - N) - H * (d - D)) / d := by rw [hN]; field_simp; ring
    rw [e, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    have t1 := abs_sub (n - N) (H * (d - D))
    have t2 : |H * (d - D)| ≤ |H| * (w * D + 1 / 2 ^ 1060) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd h0
    have t3 : |H| * (1 / 2 ^ 1060) ≤ 1 / 2 ^ 1060 := mul_le_of_le_one_left (by positivity) hH1
    have t4 : 0 ≤ w * |H| * D := mul_nonneg (mul_nonneg hw0 h0) hDp.le
    have t5 := mul_le_mul_of_nonneg_left hdl (by positivity : 0 ≤ 2.05 * w * |H| + 3 / 2 ^ 455)
    rw [hNa] at hn
    refine le_trans ?_ t5
    linarith only [t1, t2, t3, t4, hn, e1, mul_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 455) hDp]
  have k2 := abs_sub_abs_le_abs_sub (n / d) H
  have k3 := abs_sub_le h (n / d) H
  have k4 : w * |n / d| ≤ w * (|H| * 1.03 + 3 / 2 ^ 455) := mul_le_mul_of_nonneg_left (by
    have := mul_le_mul_of_nonneg_right hw1 h0
    linarith only [k1, k2, this, h0]) hw0
  have k5 : w * (3 / 2 ^ 455) ≤ 3 / 2 ^ 455 := mul_le_of_le_one_left (by positivity) (by linarith only [hw1])
  have k6 : (3 : ℝ) / 2 ^ 455 * 2 + 1 / 2 ^ 1060 ≤ 1 / 2 ^ 450 := by norm_num
  have k7 := mul_nonneg hw0 h0
  linarith only [hh, k1, k3, k4, k5, k6, k7]

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 700) : |z| ≤ 2 ^ (1023 : ℤ) := h.trans (by
  rw [show (2 : ℝ) ^ 700 = 2 ^ (700 : ℤ) by norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem quotM_err {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g) :
    Fin64 (quotM m a b c) ∧ |val (quotM m a b c) - H| ≤ 3.2 / 2 ^ 52 * |H| + 1 / 2 ^ 450 := by
  have hbp : 0 < val b := lt_of_lt_of_le (by positivity) A.b0
  have hcb0 := mul_nonneg A.c0 hbp.le
  have hcb1 := mul_le_of_le_one_left hbp.le A.c1
  have hca0 := mul_nonneg A.c0 A.a0
  have hca1 := mul_le_of_le_one_left A.a0 A.c1
  have hb7 : val b * 4 ≤ 2 ^ 700 := by
    have : (2 : ℝ) ^ 600 * 4 ≤ 2 ^ 700 := by norm_num
    linarith only [this, A.b1]
  have e1 : val (-c) * val b + val a = val a - val c * val b := by rw [val_neg A.fc]; ring
  have hab := A.ab
  have a0 := A.a0
  obtain ⟨fn, vn⟩ := fmaM_val m (neg_fin A.fc) A.fb A.fa (big (by
    rw [e1, abs_le]; constructor <;> linarith only [hcb0, hcb1, a0, hab, hb7, hbp]))
  obtain ⟨fd, vd⟩ := fmaM_val m A.fc A.fa A.fb (big (by
    rw [abs_le]; constructor <;> linarith only [hca0, hca1, hab, hb7, hbp]))
  have en := roundAtM_err m (val (-c) * val b + val a)
  have ed := roundAtM_err m (val c * val a + val b)
  rw [← vn, e1, two_u] at en
  rw [← vd, two_u] at ed
  rw [abs_of_pos (by linarith only [hca0, hbp] : 0 < val c * val a + val b)] at ed
  have t := two_η
  have hD : 1 / 2 ^ 600 ≤ val c * val a + val b := by linarith only [A.b0, hca0]
  have hH1 : |H| ≤ 1 := A.H0.trans (by norm_num)
  have key := fun h (hh : |h - val (fma64M m (-c) b a) / val (fma64M m c a b)| ≤ _) =>
    div_real (h := h) (w := 1 / 2 ^ 52) (by positivity) (by norm_num) hD A.eH hH1
      (en.trans (by linarith only [t])) (ed.trans (by linarith only [t])) hh
  have dp := (key _ (by rw [sub_self, abs_zero]; positivity)).1
  have k0 := (key _ (by rw [sub_self, abs_zero]; positivity)).2
  have hq : |val (fma64M m (-c) b a) / val (fma64M m c a b)| ≤ 2 := by
    have k2 := abs_sub_abs_le_abs_sub (val (fma64M m (-c) b a) / val (fma64M m c a b)) H
    have k3 : 3.2 * (1 / 2 ^ 52) * |H| ≤ 3.2 * (1 / 2 ^ 52) * 1 := mul_le_mul_of_nonneg_left hH1 (by positivity)
    have k4 : (3.2 : ℝ) * (1 / 2 ^ 52) * 1 + 1 / 2 ^ 450 ≤ 1 := by norm_num
    linarith only [k0, k2, k3, k4, hH1]
  obtain ⟨fh, eh⟩ := divM_err m fn fd dp.ne' (big (hq.trans (by norm_num)))
  rw [two_u] at eh
  refine ⟨fh, ?_⟩
  have := (key _ (eh.trans (by linarith only [t]))).2
  unfold quotM
  refine this.trans (le_of_eq ?_)
  ring

/-! ## The polynomial -/

/-- The rounding errors of `p`, absolutely. -/
private theorem poly_real {S s z n q p k0 k1 k2 k3 w e : ℝ} (hw : w = 1 / 2 ^ 52) (he : e = 1 / 2 ^ 1060)
    (hS0 : 0 ≤ S) (hS1 : S ≤ 0.0016) (b0 : |k0| ≤ 1.001) (b1 : |k1| ≤ 0.34) (b2 : |k2| ≤ 0.21)
    (b3 : |k3| ≤ 0.15) (hs : |s - S| ≤ w * |S| + e) (hz : |z - s * s| ≤ w * |s * s| + e)
    (hq : |q - (s * k3 + k2)| ≤ w * |s * k3 + k2| + e) (hn : |n - (s * k1 + k0)| ≤ w * |s * k1 + k0| + e)
    (hp : |p - (z * q + n)| ≤ w * |z * q + n| + e) :
    |p - (k0 + S * (k1 + S * (k2 + S * k3)))| ≤ 2.1 * w ∧ |p| ≤ 2 := by
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he1 : e ≤ 0.0001 * w := by rw [he, hw]; norm_num
  have hw0 : 0 < w := by rw [hw]; positivity
  have hw1 : w ≤ 0.000001 := by rw [hw]; norm_num
  rw [abs_of_nonneg hS0] at hs
  have hwS := mul_le_mul_of_nonneg_left hS1 hw0.le
  have s1 : |s - S| ≤ 0.0018 * w := by linarith only [hs, hwS, he1, hw0]
  have s2 : |s| ≤ 0.0017 := by
    have := abs_sub_abs_le_abs_sub s S
    rw [abs_of_nonneg hS0] at this; linarith only [this, s1, hS1, hw1, hw0]
  have ss : |s * s| ≤ 0.0017 * 0.0017 := by
    rw [abs_mul]; exact mul_le_mul s2 s2 (abs_nonneg _) (by norm_num)
  have SS : |S * S| ≤ 0.0016 * 0.0016 := by
    rw [abs_mul, abs_of_nonneg hS0]; exact mul_le_mul hS1 hS1 hS0 (by norm_num)
  have z1 : |z - S * S| ≤ 0.001 * w := by
    have e1 : z - S * S = (z - s * s) + (s - S) * (s + S) := by ring
    have e2 : |(s - S) * (s + S)| ≤ 0.0018 * w * 0.0034 := by
      rw [abs_mul]
      refine mul_le_mul s1 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg hS0]; linarith only [s2, hS1]
    have e3 := mul_le_mul_of_nonneg_left ss hw0.le
    rw [e1]; refine (abs_add_le _ _).trans ?_
    linarith only [hz, e2, e3, he1, hw0]
  have z2 : |z| ≤ 0.0001 := by
    have := abs_sub_abs_le_abs_sub z (S * S); linarith only [this, z1, SS, hw1, hw0]
  have p3 : |s * k3| ≤ 0.0017 * 0.15 := by
    rw [abs_mul]; exact mul_le_mul s2 b3 (abs_nonneg _) (by norm_num)
  have p1 : |s * k1| ≤ 0.0017 * 0.34 := by
    rw [abs_mul]; exact mul_le_mul s2 b1 (abs_nonneg _) (by norm_num)
  have q0 : |s * k3 + k2| ≤ 0.22 := (abs_add_le _ _).trans (by linarith only [p3, b2])
  have n0 : |s * k1 + k0| ≤ 1.002 := (abs_add_le _ _).trans (by linarith only [p1, b0])
  have q1 : |q - (k2 + S * k3)| ≤ 0.23 * w := by
    have e1 : q - (k2 + S * k3) = (q - (s * k3 + k2)) + (s - S) * k3 := by ring
    have e2 : |(s - S) * k3| ≤ 0.0018 * w * 0.15 := by
      rw [abs_mul]; exact mul_le_mul s1 b3 (abs_nonneg _) (by positivity)
    have e3 := mul_le_mul_of_nonneg_left q0 hw0.le
    rw [e1]; refine (abs_add_le _ _).trans ?_; linarith only [hq, e2, e3, he1, hw0]
  have n1 : |n - (k0 + S * k1)| ≤ 1.004 * w := by
    have e1 : n - (k0 + S * k1) = (n - (s * k1 + k0)) + (s - S) * k1 := by ring
    have e2 : |(s - S) * k1| ≤ 0.0018 * w * 0.34 := by
      rw [abs_mul]; exact mul_le_mul s1 b1 (abs_nonneg _) (by positivity)
    have e3 := mul_le_mul_of_nonneg_left n0 hw0.le
    rw [e1]; refine (abs_add_le _ _).trans ?_; linarith only [hn, e2, e3, he1, hw0]
  have q2 : |q| ≤ 0.23 := by
    have h := abs_sub_abs_le_abs_sub q (s * k3 + k2)
    have e3 := mul_le_mul_of_nonneg_left q0 hw0.le
    linarith only [h, hq, q0, e3, he1, hw1, hw0]
  have zq : |z * q| ≤ 0.0001 * 0.23 := by
    rw [abs_mul]; exact mul_le_mul z2 q2 (abs_nonneg _) (by norm_num)
  have n2 : |n| ≤ 1.003 := by
    have h := abs_sub_abs_le_abs_sub n (s * k1 + k0)
    have e3 := mul_le_mul_of_nonneg_left n0 hw0.le
    linarith only [h, hn, n0, e3, he1, hw1, hw0]
  have r0 : |z * q + n| ≤ 1.004 := (abs_add_le _ _).trans (by linarith only [zq, n2])
  have r1 : |z * q + n - (k0 + S * (k1 + S * (k2 + S * k3)))| ≤ 1.01 * w := by
    have e1 : z * q + n - (k0 + S * (k1 + S * (k2 + S * k3))) =
        (z - S * S) * q + S * S * (q - (k2 + S * k3)) + (n - (k0 + S * k1)) := by ring
    have e2 : |(z - S * S) * q| ≤ 0.001 * w * 0.23 := by
      rw [abs_mul]; exact mul_le_mul z1 q2 (abs_nonneg _) (by positivity)
    have e3 : |S * S * (q - (k2 + S * k3))| ≤ 0.0016 * 0.0016 * (0.23 * w) := by
      rw [abs_mul]; exact mul_le_mul SS q1 (abs_nonneg _) (by norm_num)
    rw [e1]; refine (abs_add_three _ _ _).trans ?_; linarith only [e2, e3, n1, hw0]
  have e3 := mul_le_mul_of_nonneg_left r0 hw0.le
  constructor
  · have := abs_sub_le p (z * q + n) (k0 + S * (k1 + S * (k2 + S * k3)))
    linarith only [this, hp, r1, e3, he1, hw0]
  · have := abs_sub_abs_le_abs_sub p (z * q + n)
    linarith only [this, hp, r0, e3, he1, hw1, hw0]

private theorem polyM_err {K : Tab} {κ : ℝ} (hK : PolyOK K κ) {h : Binary64} (fh : Fin64 h)
    (hh : |val h| ≤ 0.0387 + 1 / 2 ^ 40) : Fin64 (polyM m K (mul64M m h h)) ∧
      |val (polyM m K (mul64M m h h)) - polyR K (val h * val h)| ≤ 2.1 * (1 / 2 ^ 52) ∧
      |val (polyM m K (mul64M m h h))| ≤ 2 := by
  obtain ⟨f0, f1, f2, f3⟩ := hK.fin
  have g0 := hK.k0.trans (by linarith only [hK.le] : _ ≤ (1.001 : ℝ))
  have g1 := hK.k1.trans (by linarith only [hK.le] : _ ≤ (0.34 : ℝ))
  have g2 := hK.k2.trans (by linarith only [hK.le] : _ ≤ (0.21 : ℝ))
  have g3 := hK.k3.trans (by linarith only [hK.le] : _ ≤ (0.15 : ℝ))
  have hh1 := hh.trans (by norm_num : _ ≤ (1 : ℝ))
  have hs : val h * val h ≤ 0.0016 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hs0 := mul_self_nonneg (val h)
  have up : ∀ {x y B : ℝ}, |x - y| ≤ 1 / 2 ^ 52 * |y| + 1 / 2 ^ 1060 → |y| ≤ B → |x| ≤ 2 * B + 1 :=
    fun {x y B} h1 h2 => by
      have h3 := abs_sub_abs_le_abs_sub x y
      have h4 : 1 / 2 ^ 52 * |y| ≤ |y| := mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
      have h5 : (1 : ℝ) / 2 ^ 1060 ≤ 1 := by norm_num
      linarith only [h1, h2, h3, h4, h5]
  obtain ⟨fs, es⟩ := mul1 m fh fh hh1 hh1 (by norm_num)
  have bs := up (B := 0.0016) es (by rw [abs_of_nonneg hs0]; exact hs)
  obtain ⟨fz, ez⟩ := mul1 m fs fs bs bs (by norm_num)
  have bz := up (B := (2 * 0.0016 + 1) * (2 * 0.0016 + 1)) ez (by
    rw [abs_mul]; exact mul_le_mul bs bs (abs_nonneg _) (by norm_num))
  have mx : ∀ {x y c X Y Z : ℝ}, |x| ≤ X → |y| ≤ Y → |c| ≤ Z → |x * y + c| ≤ X * Y + Z :=
    fun {x y c X Y Z} h1 h2 h3 => (abs_add_le _ _).trans (add_le_add (by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) h3)
  obtain ⟨fq, eq⟩ := fma1 m fs f3 f2 bs g3 g2 (by norm_num)
  have bq := up eq (mx bs g3 g2)
  obtain ⟨fn, en⟩ := fma1 m fs f1 f0 bs g1 g0 (by norm_num)
  have bn := up en (mx bs g1 g0)
  obtain ⟨fp, ep⟩ := fma1 m fz fq fn bz bq bn (by norm_num)
  exact ⟨fp, poly_real rfl rfl hs0 hs g0 g1 g2 g3 es ez eq en ep⟩

/-! ## The sum -/

private theorem arctan_lip (x y : ℝ) : |arctan x - arctan y| ≤ |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := arctan) (C := 1) (s := Set.univ) (x := y)
    (y := x) (fun z _ => differentiableAt_arctan z) (fun z _ => by
      rw [_root_.Real.deriv_arctan, norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
      nlinarith only [sq_nonneg z]) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa using this

/-- `σ·h·p` against `σ·κ·arctan H`, `w = 2^-52`. -/
private theorem prod_real {κ σ h H p P x w : ℝ} (hw : w = 1 / 2 ^ 52) (hκ : 1 / 4 ≤ κ) (hκ1 : κ ≤ 1)
    (hσ : |σ| = 1) (hh : |h - H| ≤ 3.2 * w * |H| + 1 / 2 ^ 450) (hp : |p - P| ≤ 2.1 * w)
    (hP : |h * P - κ * arctan h| ≤ 25.1 * w * (κ * |h|)) (hx : |x - σ * h| ≤ w * |σ * h| + 1 / 2 ^ 1060)
    (hp2 : |p| ≤ 2) :
    |x * p - σ * (κ * arctan H)| ≤ 46 * w * (κ * |H|) + 1 / 2 ^ 440 := by
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hw0 : 0 < w := by rw [hw]; positivity
  have hw1 : w ≤ 0.000001 := by rw [hw]; norm_num
  have h0 := abs_nonneg H
  have hX : 0 ≤ κ * |H| := mul_nonneg hκ0.le h0
  have hwX : 0 ≤ w * (κ * |H|) := mul_nonneg hw0.le hX
  have hH4 : |H| ≤ 4 * (κ * |H|) := by
    have := mul_le_mul_of_nonneg_right hκ h0; linarith only [this]
  have t0 : κ * (1 / 2 ^ 450) ≤ 1 / 2 ^ 450 := mul_le_of_le_one_left (by positivity) hκ1
  have wH : w * |H| ≤ 0.000001 * |H| := mul_le_mul_of_nonneg_right hw1 h0
  have h1 : |h| ≤ 1.0001 * |H| + 1 / 2 ^ 450 := by
    have := abs_sub_abs_le_abs_sub h H; linarith only [this, hh, wH, h0]
  have hk : κ * |h| ≤ 1.0001 * (κ * |H|) + 1 / 2 ^ 450 := by
    have := mul_le_mul_of_nonneg_left h1 hκ0.le; linarith only [this, t0]
  have wk := mul_le_mul_of_nonneg_left hk hw0.le
  have wh := mul_le_mul_of_nonneg_left h1 hw0.le
  have wt : w * (1 / 2 ^ 450) ≤ 1 / 2 ^ 450 := mul_le_of_le_one_left (by positivity) (by linarith only [hw1])
  have wH4 := mul_le_mul_of_nonneg_left hH4 hw0.le
  have s1 : |σ * h| = |h| := by rw [abs_mul, hσ, one_mul]
  rw [s1] at hx
  have e : x * p - σ * (κ * arctan H) = (x - σ * h) * p + σ * (h * (p - P)) + σ * (h * P - κ * arctan h) +
      σ * (κ * (arctan h - arctan H)) := by ring
  have c1 : |(x - σ * h) * p| ≤ (w * |h| + 1 / 2 ^ 1060) * 2 := by
    rw [abs_mul]; exact mul_le_mul hx hp2 (abs_nonneg _) (by positivity)
  have c2 : |σ * (h * (p - P))| ≤ |h| * (2.1 * w) := by
    rw [abs_mul, hσ, one_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  have c3 : |σ * (h * P - κ * arctan h)| ≤ 25.1 * w * (κ * |h|) := by rw [abs_mul, hσ, one_mul]; exact hP
  have c4 : |σ * (κ * (arctan h - arctan H))| ≤ 3.2 * w * (κ * |H|) + 1 / 2 ^ 450 := by
    rw [abs_mul, hσ, one_mul, abs_mul, abs_of_pos hκ0]
    have := mul_le_mul_of_nonneg_left ((arctan_lip h H).trans hh) hκ0.le
    linarith only [this, t0]
  have n9 : (40 : ℝ) / 2 ^ 450 + 2 / 2 ^ 1060 ≤ 1 / 2 ^ 440 := by norm_num
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_three _ _ _) le_rfl).trans ?_)
  linarith only [c1, c2, c3, c4, wk, wh, wt, wH4, hwX, n9]

private theorem sum_real {κ F σ t C C₀ A₀ aH Hk q z v w : ℝ} (hw : w = 1 / 2 ^ 52) (hσ : |σ| = 1)
    (hF : F = C₀ + σ * (κ * (A₀ + aH))) (hF0 : 1 / 2 ^ 300 ≤ |F|) (h1 : Hk ≤ 1.001 * |F|)
    (h2 : 2 * t + |C₀| ≤ 4.02 * |F|) (ht0 : 0 ≤ t)
    (et : |t - κ * A₀| ≤ w * t) (eC : |C - C₀| ≤ w * |C₀|)
    (hq : |q - σ * (κ * aH)| ≤ 46 * w * Hk + 1 / 2 ^ 440)
    (hz : |z - (σ * t + C)| ≤ w * |σ * t + C| + 1 / 2 ^ 1060)
    (hv : |v - (q + z)| ≤ w * |q + z| + 1 / 2 ^ 1060) : |v - F| ≤ 64 * w * |F| := by
  have hw0 : 0 < w := by rw [hw]; positivity
  have hw1 : w ≤ 0.000001 := by rw [hw]; norm_num
  have f0 := abs_nonneg F
  have c0 := abs_nonneg C₀
  have wf : 0 ≤ w * |F| := mul_nonneg hw0.le f0
  have tiny : (1 : ℝ) / 2 ^ 440 + 3 / 2 ^ 1060 ≤ 0.001 * w * (1 / 2 ^ 300) := by rw [hw]; norm_num
  have tiny' := mul_le_mul_of_nonneg_left hF0 (by positivity : 0 ≤ 0.001 * w)
  have w1 := mul_le_mul_of_nonneg_left h1 hw0.le
  have w2 := mul_le_mul_of_nonneg_left h2 hw0.le
  have wc : w * |C₀| ≤ 0.000001 * |C₀| := mul_le_mul_of_nonneg_right hw1 c0
  have e1 : σ * t + C - (F - σ * (κ * aH)) = σ * (t - κ * A₀) + (C - C₀) := by rw [hF]; ring
  have d1 : |σ * t + C - (F - σ * (κ * aH))| ≤ w * (4.02 * |F|) := by
    rw [e1]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hσ, one_mul]
    linarith only [et, eC, w2, mul_nonneg hw0.le ht0]
  have d2 : |σ * t + C| ≤ 4.03 * |F| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hσ, one_mul, abs_of_nonneg ht0]
    have := abs_sub_abs_le_abs_sub C C₀
    linarith only [this, eC, wc, h2, c0, ht0, f0]
  have wd := mul_le_mul_of_nonneg_left d2 hw0.le
  have e2 : q + z - F = (q - σ * (κ * aH)) + (z - (σ * t + C)) + (σ * t + C - (F - σ * (κ * aH))) := by ring
  have d3 : |q + z - F| ≤ 54.3 * w * |F| := by
    rw [e2]; refine (abs_add_three _ _ _).trans ?_
    linarith only [hq, hz, d1, w1, wd, tiny, tiny', wf, (by positivity : (0 : ℝ) < 1 / 2 ^ 1060)]
  have d4 : |q + z| ≤ 2 * |F| := by
    have := abs_sub_abs_le_abs_sub (q + z) F
    have h3 : w * |F| ≤ 0.000001 * |F| := mul_le_mul_of_nonneg_right hw1 f0
    linarith only [this, d3, h3, f0]
  have we := mul_le_mul_of_nonneg_left d4 hw0.le
  have := abs_sub_le v (q + z) F
  linarith only [this, hv, d3, we, tiny, tiny', wf, (by positivity : (0 : ℝ) < 1 / 2 ^ 440), (by positivity : (0 : ℝ) < 1 / 2 ^ 1060)]

/-- **The kernel in any mode.** -/
theorem kerM_close {K : Tab} {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (hK : PolyOK K κ)
    (A : RowArg κ F H A₀ C₀ a b c t C g) :
    Fin64 (kerM m K a b c t C g) ∧ |val (kerM m K a b c t C g) - F| ≤ 1 / 2 ^ 46 * |F| := by
  obtain ⟨fh, eh⟩ := quotM_err m A
  have hh : |val (quotM m a b c)| ≤ 0.0387 + 1 / 2 ^ 40 := by
    have := abs_sub_abs_le_abs_sub (val (quotM m a b c)) H
    have h1 := mul_le_mul_of_nonneg_left A.H0 (by positivity : (0 : ℝ) ≤ 3.2 / 2 ^ 52)
    have h2 : (3.2 : ℝ) / 2 ^ 52 * 0.0387 + 1 / 2 ^ 450 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [this, eh, h1, h2, A.H0]
  have hh1 := hh.trans (by norm_num : _ ≤ (1 : ℝ))
  obtain ⟨fp, ep, bp⟩ := polyM_err m hK fh hh
  have pa := poly_atan hK hh
  have hg1 : |val g| ≤ 1 := A.g1.le
  obtain ⟨fx, ex⟩ := mul1 m A.fg fh hg1 hh1 (by norm_num)
  have n64 : (100 : ℝ) ≤ 2 ^ 64 := by norm_num
  have ht1 : |val t| ≤ 1 := by rw [abs_of_nonneg A.t0]; exact A.t1
  obtain ⟨fz, ez⟩ := fma1 m A.fg A.ft A.fC hg1 ht1 A.C4 (by linarith only [n64])
  have n52 : (1 : ℝ) / 2 ^ 52 ≤ 1 := by norm_num
  have n60 : (1 : ℝ) / 2 ^ 1060 ≤ 1 := by norm_num
  have bx : |val (mul64M m g (quotM m a b c))| ≤ 3 := by
    have h1 := abs_sub_abs_le_abs_sub (val (mul64M m g (quotM m a b c))) (val g * val (quotM m a b c))
    have h2 : |val g * val (quotM m a b c)| ≤ 1 := by rw [abs_mul, A.g1, one_mul]; exact hh1
    have h3 := mul_le_of_le_one_left (abs_nonneg (val g * val (quotM m a b c))) n52
    linarith only [h1, h2, h3, ex, n60]
  have bz : |val (fma64M m g t C)| ≤ 11 := by
    have h1 := abs_sub_abs_le_abs_sub (val (fma64M m g t C)) (val g * val t + val C)
    have h2 : |val g * val t + val C| ≤ 5 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, A.g1, one_mul]; linarith only [ht1, A.C4]
    have h3 := mul_le_of_le_one_left (abs_nonneg (val g * val t + val C)) n52
    linarith only [h1, h2, h3, ez, n60]
  obtain ⟨fv, ev⟩ := fma1 m fx fp fz bx bp bz (by linarith only [n64])
  refine ⟨fv, ?_⟩
  have hκ0 : 0 ≤ κ := by linarith only [A.κ0]
  have hκh := mul_nonneg hκ0 (abs_nonneg (val (quotM m a b c)))
  have hq := prod_real (H := H) rfl A.κ0 A.κ1 A.g1 (eh.trans (le_of_eq (by ring))) ep
    (pa.trans (by linarith only [hκh])) ex bp
  have c12 : κ * |H| ≤ 1.001 * |F| ∧ 2 * val t + |C₀| ≤ 4.02 * |F| := by
    have f0 := abs_nonneg F
    rcases A.cases with ⟨-, t0, c0, -, h⟩ | ⟨h1, h2⟩
    · exact ⟨h, by rw [t0, c0, abs_zero]; linarith only [f0]⟩
    · exact ⟨by linarith only [h1, f0], h2⟩
  have r := sum_real rfl A.g1 A.eF A.F0 c12.1 c12.2 A.t0 (by linarith only [A.et])
    (A.eC.trans (by
      have := abs_nonneg C₀
      have h : (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 52 := by norm_num
      exact mul_le_mul_of_nonneg_right h this)) hq ez ev
  have n : (64 : ℝ) * (1 / 2 ^ 52) = 1 / 2 ^ 46 := by norm_num
  rw [n] at r
  exact r

end Mathri.Atan2.Row
