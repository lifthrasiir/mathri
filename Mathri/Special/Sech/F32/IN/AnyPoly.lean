/-
`1/x + x·(c₁ + c₃x²)` in the caller's rounding mode, the kernel of `csch` and `coth` for `|x| < 2^-6`
(`Mathri.Special.Sech.F32.IN.AnyMode`): within `2^-42` down to `2^-126`.
-/
module

public import Mathri.Special.Sech.F32.IN.AnyKer
import Mathri.Special.Sech.F32.IN.AnyReal
import Mathri.Special.Sech.F32.Real
import Mathri.F64.ModeDiv
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F64.Cvt
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Special.Sech.Try

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Special.Sech FloatLib.Floats
open Mathri.F32 (NaNOr nanEnds nanEndsIR cutTryIR cutF cutFn)
open Mathri.Exp (expE expEIR)
open Mathri.Exp2.F64.AnyMode.Data (T512)

set_option exponentiation.threshold 2000

/-- `1/a + a·(c₁ + a²c₃)` in the mode `m`, `2^-126 ≤ |a| < 2^-6`, against the exact sum. -/
private theorem polyK_err (m : IR.Mode) {c1 c3 : ℕ} {C1 C3 : ℝ} (f1 : Fin64 (f64w c1))
    (v1 : val (f64w c1) = C1) (f3 : Fin64 (f64w c3)) (v3 : val (f64w c3) = C3) (h1 : |C1| ≤ 1 / 2)
    (h3 : |C3| ≤ 1 / 2) {x : Binary32} (hx : F32.Fin32 x) (lo : 1 / 2 ^ 126 ≤ |F32.val x|)
    (hi : |F32.val x| < 1 / 64) :
    Fin64 (polyK c1 c3 m x) ∧ |val (polyK c1 c3 m x) -
      (F32.val x)⁻¹ * (1 + C1 * F32.val x ^ 2 + C3 * F32.val x ^ 4)| ≤ 1 / 2 ^ 48 * |(F32.val x)⁻¹| := by
  obtain ⟨af, av⟩ := extM_spec m hx
  set X := F32.val x with hX
  set a := extM m x with ha
  have X0 : X ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) lo)
  have A0 : 0 < |X| := abs_pos.2 X0
  have i1 : 64 ≤ |X⁻¹| := by
    rw [abs_inv]
    have := inv_anti₀ A0 hi.le
    rwa [show (1 / 64 : ℝ)⁻¹ = 64 by norm_num] at this
  have i2 : |X⁻¹| ≤ 2 ^ 126 := by
    rw [abs_inv]
    have := inv_anti₀ (by positivity) lo
    rwa [one_div, inv_inv] at this
  have z2 : X ^ 2 ≤ 1 / 2 ^ 12 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ A0.le hi.le 2).trans (by norm_num)
  have z1 : 1 / 2 ^ 252 ≤ X ^ 2 := by
    rw [← sq_abs]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) lo 2)
  -- `q = 1/a`
  have eq1 : val (f64w wOne64) / val a = X⁻¹ := by rw [one_val.2, av, one_div]
  obtain ⟨qf, qe⟩ := divM_err m one_val.1 af (by rw [av]; exact X0)
    (big (by rw [eq1]; exact i2.trans (by norm_num)))
  rw [eq1] at qe
  have qr := rnd qe (le_trans (by norm_num) i1)
  set q := ExecFloat.Binary.div (f64w wOne64) a m
  -- `z = a²`
  have pz : val a * val a = X ^ 2 := by rw [av, sq]
  obtain ⟨zf, ze⟩ := mulM_err (m := m) af af (big (by
    rw [pz, abs_of_nonneg (sq_nonneg X)]
    exact z2.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num)))))
  rw [pz] at ze
  have zr := rnd ze (by rw [abs_of_nonneg (sq_nonneg X)]; exact le_trans (by norm_num) z1)
  rw [abs_of_nonneg (sq_nonneg X)] at zr
  set z := ExecFloat.Binary.mul a a m
  have zb : |val z| ≤ 1 / 2 ^ 11 := by
    obtain ⟨y1, y2⟩ := abs_le.1 zr
    have q0 := sq_nonneg X
    rw [abs_le]; constructor <;> linarith only [y1, y2, z2, q0]
  -- `w = z·c₃`
  have wb0 : |val z * val (f64w c3)| ≤ 1 / 2 ^ 11 * (1 / 2) := by
    rw [abs_mul, v3]; exact mul_le_mul zb h3 (abs_nonneg _) (by norm_num)
  obtain ⟨wf, we⟩ := mulM_err (m := m) zf f3 (big (wb0.trans (le_trans (by norm_num)
    (one_le_pow₀ (by norm_num)))))
  set w := ExecFloat.Binary.mul z (f64w c3) m
  have tiny : 2 * η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have we' : |val w - C3 * X ^ 2| ≤ 1 / 2 ^ 59 := by
    have h4 : |val w - val z * val (f64w c3)| ≤ 1 / 2 ^ 63 := by
      refine we.trans ?_
      rw [hu]
      have := mul_le_mul_of_nonneg_left wb0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 11 * (1 / 2)) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 63 := by norm_num
      generalize η = H at *
      linarith only [this, tiny, n]
    have h5 : |val z * val (f64w c3) - C3 * X ^ 2| ≤ 1 / 2 ^ 51 * (1 / 2 ^ 12) * (1 / 2) := by
      rw [v3, show val z * C3 - C3 * X ^ 2 = (val z - X ^ 2) * C3 by ring, abs_mul]
      exact mul_le_mul (zr.trans (mul_le_mul_of_nonneg_left z2 (by norm_num))) h3 (abs_nonneg _)
        (by norm_num)
    have t := abs_sub_le (val w) (val z * val (f64w c3)) (C3 * X ^ 2)
    refine t.trans ((add_le_add h4 h5).trans (by norm_num))
  have wb : |val w| ≤ 1 / 2 ^ 11 := by
    have := abs_sub_abs_le_abs_sub (val w) (C3 * X ^ 2)
    have h4 : |C3 * X ^ 2| ≤ 1 / 2 * (1 / 2 ^ 12) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg X)]
      exact mul_le_mul h3 z2 (sq_nonneg X) (by norm_num)
    have n : (1 : ℝ) / 2 * (1 / 2 ^ 12) + 1 / 2 ^ 59 ≤ 1 / 2 ^ 11 := by norm_num
    linarith only [this, h4, we', n]
  -- `s = c₁ + w`
  have sb0 : |val (f64w c1) + val w| ≤ 3 / 4 := by
    rw [v1]
    refine (abs_add_le _ _).trans ?_
    have n : (1 : ℝ) / 2 ^ 11 ≤ 1 / 4 := by norm_num
    linarith only [h1, wb, n]
  obtain ⟨sf, se⟩ := addM_err (m := m) f1 wf (big (sb0.trans (le_trans (by norm_num)
    (one_le_pow₀ (by norm_num)))))
  set s := ExecFloat.Binary.add (f64w c1) w m
  have se1 : |val s - (val (f64w c1) + val w)| ≤ 1 / 2 ^ 52 := by
    refine se.trans ?_
    rw [hu]
    have := mul_le_mul_of_nonneg_left sb0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have n : (1 : ℝ) / 2 ^ 52 * (3 / 4) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 52 := by norm_num
    generalize η = H at *
    linarith only [this, tiny, n]
  have se' : |val s - (C1 + C3 * X ^ 2)| ≤ 1 / 2 ^ 51 := by
    have h5 : |val (f64w c1) + val w - (C1 + C3 * X ^ 2)| ≤ 1 / 2 ^ 59 := by
      rw [v1, show C1 + val w - (C1 + C3 * X ^ 2) = val w - C3 * X ^ 2 by ring]; exact we'
    have t := abs_sub_le (val s) (val (f64w c1) + val w) (C1 + C3 * X ^ 2)
    exact t.trans ((add_le_add se1 h5).trans (by norm_num))
  have sb : |val s| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val s) (val (f64w c1) + val w)
    have n : (3 : ℝ) / 4 + 1 / 2 ^ 52 ≤ 1 := by norm_num
    linarith only [this, se1, sb0, n]
  -- `t = a·s`
  have tb0 : |val a * val s| ≤ |X| := by
    rw [abs_mul, av]
    exact (mul_le_mul_of_nonneg_left sb (abs_nonneg _)).trans_eq (mul_one _)
  have X1 : |X| ≤ 1 := hi.le.trans (by norm_num)
  obtain ⟨tf, te⟩ := mulM_err (m := m) af sf (big (tb0.trans (X1.trans (one_le_pow₀ (by norm_num)))))
  set t := ExecFloat.Binary.mul a s m
  have te' : |val t - X * (C1 + C3 * X ^ 2)| ≤ 1 / 2 ^ 49 * |X| := by
    have h4 : |val t - val a * val s| ≤ 1 / 2 ^ 51 * |X| := by
      refine te.trans ?_
      rw [hu]
      have := mul_le_mul_of_nonneg_left tb0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 * (1 / 2 ^ 126) := by norm_num
      have := mul_le_mul_of_nonneg_left lo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      generalize η = H at *
      linarith only [‹1 / 2 ^ 52 * |val a * val s| ≤ 1 / 2 ^ 52 * |X|›, this, tiny, n]
    have h5 : |val a * val s - X * (C1 + C3 * X ^ 2)| ≤ |X| * (1 / 2 ^ 51) := by
      rw [av, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left se' (abs_nonneg _)
    have t' := abs_sub_le (val t) (val a * val s) (X * (C1 + C3 * X ^ 2))
    have n : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 49 := by norm_num
    have := mul_le_mul_of_nonneg_right n (abs_nonneg X)
    linarith only [t', h4, h5, this]
  have hXi : |X| ≤ 1 / 2 ^ 12 * |X⁻¹| := by
    have e : |X| = X ^ 2 * |X⁻¹| := by
      rw [abs_inv, ← sq_abs]; field_simp
    exact e.le.trans (mul_le_mul_of_nonneg_right z2 (abs_nonneg _))
  have te'' : |val t - X * (C1 + C3 * X ^ 2)| ≤ 1 / 2 ^ 61 * |X⁻¹| := by
    refine te'.trans ((mul_le_mul_of_nonneg_left hXi (by norm_num)).trans_eq ?_)
    rw [← mul_assoc]; norm_num
  have tA : |val t| ≤ |X⁻¹| := by
    have := abs_sub_abs_le_abs_sub (val t) (X * (C1 + C3 * X ^ 2))
    have h4 : |X * (C1 + C3 * X ^ 2)| ≤ |X| * 1 := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      have h6 : |C3 * X ^ 2| ≤ 1 / 2 * 1 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg X)]
        exact mul_le_mul h3 (z2.trans (by norm_num)) (sq_nonneg X) (by norm_num)
      linarith only [h1, h6]
    have n := abs_nonneg X⁻¹
    linarith only [this, te'', h4, X1, i1, n,
      mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 61 ≤ 1 / 2) n]
  -- `q + t`
  have n := abs_nonneg X⁻¹
  have qA : |val q| ≤ 2 * |X⁻¹| ∧ |X⁻¹| / 2 ≤ |val q| := by
    have a1 := abs_sub_abs_le_abs_sub (val q) X⁻¹
    have a2 := abs_sub_abs_le_abs_sub X⁻¹ (val q)
    rw [abs_sub_comm] at a2
    have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 51 ≤ 1 / 2) n
    constructor <;> linarith only [a1, a2, qr, this, n]
  have tq : |val t| ≤ |X⁻¹| / 4 := by
    have := abs_sub_abs_le_abs_sub (val t) (X * (C1 + C3 * X ^ 2))
    have h4 : |X * (C1 + C3 * X ^ 2)| ≤ |X| * 1 := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      have h6 : |C3 * X ^ 2| ≤ 1 / 2 * 1 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg X)]
        exact mul_le_mul h3 (z2.trans (by norm_num)) (sq_nonneg X) (by norm_num)
      linarith only [h1, h6]
    have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 61 + 1 / 2 ^ 12 ≤ 1 / 4) n
    linarith only [‹|val t| - |X * (C1 + C3 * X ^ 2)| ≤ |val t - X * (C1 + C3 * X ^ 2)|›, te'', h4, hXi, this]
  have sumA : |val q + val t| ≤ 9 / 4 * |X⁻¹| ∧ |X⁻¹| / 4 ≤ |val q + val t| := by
    have a1 := abs_add_le (val q) (val t)
    have a2 := abs_sub_abs_le_abs_sub (val q) (-val t)
    rw [abs_neg, sub_neg_eq_add] at a2
    constructor <;> linarith only [a1, a2, qA.1, qA.2, tq]
  obtain ⟨yf, ye⟩ := addM_err (m := m) qf tf (big (sumA.1.trans
    ((mul_le_mul_of_nonneg_left i2 (by norm_num)).trans (by norm_num))))
  have yr := rnd ye (le_trans (le_trans (by norm_num)
    (div_le_div_of_nonneg_right i1 (by norm_num : (0 : ℝ) ≤ 4))) sumA.2)
  refine ⟨yf, ?_⟩
  have e : X⁻¹ * (1 + C1 * X ^ 2 + C3 * X ^ 4) = X⁻¹ + X * (C1 + C3 * X ^ 2) := by field_simp; ring
  have d : |val q + val t - (X⁻¹ + X * (C1 + C3 * X ^ 2))| ≤ (1 / 2 ^ 51 + 1 / 2 ^ 61) * |X⁻¹| := by
    rw [show val q + val t - (X⁻¹ + X * (C1 + C3 * X ^ 2)) =
      (val q - X⁻¹) + (val t - X * (C1 + C3 * X ^ 2)) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add qr te'')
  have h4 := yr.trans (mul_le_mul_of_nonneg_left sumA.1 (by norm_num))
  change |val (ExecFloat.Binary.add q t m) - _| ≤ _
  rw [e]
  refine (abs_sub_le _ (val q + val t) _).trans ((add_le_add h4 d).trans ?_)
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) n

/-- The polynomial kernel of an odd function with a pole. -/
theorem poly_near (m : IR.Mode) {c1 c3 : ℕ} {C1 C3 : ℝ} (f1 : Fin64 (f64w c1))
    (v1 : val (f64w c1) = C1) (f3 : Fin64 (f64w c3)) (v3 : val (f64w c3) = C3) (h1 : |C1| ≤ 1 / 2)
    (h3 : |C3| ≤ 1 / 2) {F : ℝ → ℝ} (ho : ∀ v, F (-v) = -F v) (hp : ∀ v, 0 < v → 0 < F v)
    (hs : ∀ a, 0 < a → a ≤ 1 / 64 → |a⁻¹ * (1 + C1 * a ^ 2 + C3 * a ^ 4) - F a| ≤ 1 / 2 ^ 43 * F a)
    {x : Binary32} (hx : F32.Fin32 x) (lo : 1 / 2 ^ 126 ≤ |F32.val x|) (hi : |F32.val x| < 1 / 64) :
    Near F x (polyK c1 c3 m x) := by
  obtain ⟨f, e⟩ := polyK_err m f1 v1 f3 v3 h1 h3 hx lo hi
  set X := F32.val x with hX
  have X0 : X ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) lo)
  have A0 : 0 < |X| := abs_pos.2 X0
  set P := X⁻¹ * (1 + C1 * X ^ 2 + C3 * X ^ 4) with hP
  -- both sides at `|X|`
  have hA := hs |X| A0 hi.le
  have hF : |F X| = F |X| := (odd_facts ho hp X0).1
  have hd : |P - F X| = |(|X|⁻¹ * (1 + C1 * |X| ^ 2 + C3 * |X| ^ 4)) - F (|X|)| := by
    rcases lt_or_gt_of_ne X0 with hn | hn
    · have e1 : |X| = -X := abs_of_neg hn
      have e2 : F |X| = -F X := by rw [e1, ho]
      rw [e2, e1, hP, inv_neg]
      rw [show -X⁻¹ * (1 + C1 * (-X) ^ 2 + C3 * (-X) ^ 4) - -F X =
        -(X⁻¹ * (1 + C1 * X ^ 2 + C3 * X ^ 4) - F X) by ring, abs_neg]
    · rw [abs_of_pos hn]
  have he : |P - F X| ≤ 1 / 2 ^ 43 * |F X| := by rw [hd, hF]; exact hA
  have z2 : X ^ 2 ≤ 1 / 2 ^ 12 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ A0.le hi.le 2).trans (by norm_num)
  have n := abs_nonneg X⁻¹
  have hPb : |X⁻¹| / 2 ≤ |P| ∧ |P| ≤ 3 / 2 * |X⁻¹| := by
    have hw : |C1 * X ^ 2 + C3 * X ^ 4| ≤ 1 / 4 := by
      have z4 : X ^ 4 ≤ 1 / 2 ^ 12 := by
        rw [show X ^ 4 = X ^ 2 * X ^ 2 by ring]
        exact (mul_le_mul z2 z2 (sq_nonneg X) (by norm_num)).trans (by norm_num)
      have a1 : |C1 * X ^ 2| ≤ 1 / 2 * (1 / 2 ^ 12) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg X)]; exact mul_le_mul h1 z2 (sq_nonneg X) (by norm_num)
      have a3 : |C3 * X ^ 4| ≤ 1 / 2 * (1 / 2 ^ 12) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ X ^ 4)]
        exact mul_le_mul h3 z4 (by positivity) (by norm_num)
      refine (abs_add_le _ _).trans ((add_le_add a1 a3).trans (by norm_num))
    obtain ⟨w1, w2⟩ := abs_le.1 hw
    have eP : |P| = |X⁻¹| * (1 + (C1 * X ^ 2 + C3 * X ^ 4)) := by
      rw [hP, abs_mul, add_assoc, abs_of_pos (a := 1 + (C1 * X ^ 2 + C3 * X ^ 4)) (by linarith only [w1])]
    rw [eP]
    have m1 := mul_le_mul_of_nonneg_left (show 3 / 4 ≤ 1 + (C1 * X ^ 2 + C3 * X ^ 4) by linarith only [w1]) n
    have m2 := mul_le_mul_of_nonneg_left (show 1 + (C1 * X ^ 2 + C3 * X ^ 4) ≤ 5 / 4 by linarith only [w2]) n
    constructor <;> linarith only [m1, m2, n]
  have a1 := abs_sub_abs_le_abs_sub P (F X)
  have a2 := abs_sub_abs_le_abs_sub (F X) P
  rw [abs_sub_comm] at a2
  have nF := abs_nonneg (F X)
  have s := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 43 ≤ 1 / 2 ^ 10) nF
  have Fl : |X⁻¹| / 3 ≤ |F X| := by linarith only [a1, he, s, hPb.1, n, nF]
  have Fu : |F X| ≤ 2 * |X⁻¹| := by linarith only [a2, he, s, hPb.2, n, nF]
  have i1 : 64 ≤ |X⁻¹| := by
    rw [abs_inv]
    have := inv_anti₀ A0 hi.le
    rwa [show (1 / 64 : ℝ)⁻¹ = 64 by norm_num] at this
  have i2 : |X⁻¹| ≤ 2 ^ 126 := by
    rw [abs_inv]
    have := inv_anti₀ (by positivity) lo
    rwa [one_div, inv_inv] at this
  refine ⟨?_, ?_, f, ?_⟩
  · refine le_trans (le_trans (b := 1) ?_ ?_) Fl
    · rw [zpow_neg]; exact inv_le_one_of_one_le₀ (one_le_zpow₀ (by norm_num) (by norm_num))
    · linarith only [i1]
  · refine Fu.trans ((mul_le_mul_of_nonneg_left i2 (by norm_num)).trans_eq ?_)
    rw [show (127 : ℤ) = ((127 : ℕ) : ℤ) by norm_num, zpow_natCast]; norm_num
  · have t := abs_sub_le (val (polyK c1 c3 m x)) P (F X)
    have h4 : 1 / 2 ^ 48 * |X⁻¹| ≤ 3 / 2 ^ 48 * |F X| := by
      have := mul_le_mul_of_nonneg_left (show |X⁻¹| ≤ 3 * |F X| by linarith only [Fl])
        (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48)
      linarith only [this]
    have n' := mul_le_mul_of_nonneg_right
      (by norm_num : (3 : ℝ) / 2 ^ 48 + 1 / 2 ^ 43 ≤ 1 / 2 ^ 42) nF
    linarith only [t, e, h4, he, n']

theorem words4 : Fin64 (f64w wS1) ∧ Fin64 (f64w wS3) ∧ Fin64 (f64w wT1) ∧ Fin64 (f64w wT3) ∧
    |val (f64w wS1) - -(1 / 6)| ≤ 1 / 2 ^ 55 ∧ |val (f64w wS3) - 7 / 360| ≤ 1 / 2 ^ 55 ∧
    |val (f64w wT1) - 1 / 3| ≤ 1 / 2 ^ 55 ∧ |val (f64w wT3) - -(1 / 45)| ≤ 1 / 2 ^ 55 ∧
    |val (f64w wS1)| ≤ 1 / 2 ∧ |val (f64w wS3)| ≤ 1 / 2 ∧ |val (f64w wT1)| ≤ 1 / 2 ∧
    |val (f64w wT3)| ≤ 1 / 2 := by
  obtain ⟨a1, a2⟩ := of_decodes (w := wS1) (q := -6004799503160661 / 36028797018963968) (by decide +kernel)
  obtain ⟨b1, b2⟩ := of_decodes (w := wS3) (q := 1401119884070821 / 72057594037927936) (by decide +kernel)
  obtain ⟨c1, c2⟩ := of_decodes (w := wT1) (q := 6004799503160661 / 18014398509481984) (by decide +kernel)
  obtain ⟨d1, d2⟩ := of_decodes (w := wT3) (q := -6405119470038039 / 288230376151711744) (by decide +kernel)
  change val (f64w wS1) = _ at a2
  change val (f64w wS3) = _ at b2
  change val (f64w wT1) = _ at c2
  change val (f64w wT3) = _ at d2
  push_cast at a2 b2 c2 d2
  refine ⟨a1, b1, c1, d1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [a2, b2, c2, d2]; rw [abs_le]; constructor <;> norm_num

end Mathri.Special.Sech.Try
