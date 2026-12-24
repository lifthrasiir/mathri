/-
The small arguments of `asinhf` and `atanhf`: `x + x³·(c1 + c2·z + c3·z² + c4·z³)`, `z = x²`, in binary64
with FMA, for `2^-12 ≤ |x| ≤ 2^-4`.

* `oddM_spec`: within `|x|/2^50` of its value on the real numbers, in any rounding mode;
* `arsinh_taylor`, `artanh_taylor`: Taylor's polynomials of degree 9, within `|x|·x^10` of the
  functions, by their derivatives.
-/
module

public import Mathri.F64.Mode
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathri.F64.Err
import Mathri.Log2.Table

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The functions -/

/-- `|g x| ≤ |x|·x^10` from `g 0 = 0` and `|g' y| ≤ y^10` for `|y| ≤ |x|`. -/
private theorem bound_of_deriv {g g' : ℝ → ℝ} {x : ℝ} (h0 : g 0 = 0)
    (hd : ∀ y, |y| ≤ |x| → HasDerivAt g (g' y) y) (hb : ∀ y, |y| ≤ |x| → |g' y| ≤ y ^ 10) :
    |g x| ≤ |x| * x ^ 10 := by
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (C := x ^ 10) (s := Set.Icc (-|x|) |x|) (x := 0) (y := x)
    (fun y hy => (hd y (abs_le.2 hy)).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      refine (hb y (abs_le.2 hy)).trans ?_
      have := pow_le_pow_left₀ (abs_nonneg y) (abs_le.2 hy) 10
      rwa [Even.pow_abs (by decide), Even.pow_abs (by decide)] at this)
    (convex_Icc _ _) (by simp) (by exact ⟨neg_abs_le x, le_abs_self x⟩)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm
  linarith only [hm]

private theorem poly_deriv (a b c d y : ℝ) :
    HasDerivAt (fun y : ℝ => y + y ^ 3 * (a + b * y ^ 2 + c * y ^ 4 + d * y ^ 6))
      (1 + 3 * a * y ^ 2 + 5 * b * y ^ 4 + 7 * c * y ^ 6 + 9 * d * y ^ 8) y := by
  have e : (fun y : ℝ => y + y ^ 3 * (a + b * y ^ 2 + c * y ^ 4 + d * y ^ 6)) =
      fun y => y + a * y ^ 3 + b * y ^ 5 + c * y ^ 7 + d * y ^ 9 := by funext y; ring
  rw [e]
  have h := ((((hasDerivAt_id y).add ((hasDerivAt_pow 3 y).const_mul a)).add
    ((hasDerivAt_pow 5 y).const_mul b)).add ((hasDerivAt_pow 7 y).const_mul c)).add
    ((hasDerivAt_pow 9 y).const_mul d)
  refine HasDerivAt.congr_deriv h ?_
  push_cast; ring

/-- **`arsinh` near `0`.** -/
theorem arsinh_taylor {x : ℝ} (hx : |x| ≤ 1 / 16) :
    |x + x ^ 3 * (-1 / 6 + 3 / 40 * x ^ 2 + -5 / 112 * x ^ 4 + 35 / 1152 * x ^ 6) - Real.arsinh x| ≤
      |x| * x ^ 10 := by
  refine bound_of_deriv
    (g := fun y => y + y ^ 3 * (-1 / 6 + 3 / 40 * y ^ 2 + -5 / 112 * y ^ 4 + 35 / 1152 * y ^ 6) -
      Real.arsinh y)
    (g' := fun y => 1 + 3 * (-1 / 6) * y ^ 2 + 5 * (3 / 40) * y ^ 4 + 7 * (-5 / 112) * y ^ 6 +
      9 * (35 / 1152) * y ^ 8 - (√(1 + y ^ 2))⁻¹) (by simp)
    (fun y _ => (poly_deriv _ _ _ _ y).sub (Real.hasDerivAt_arsinh y)) (fun y hy => ?_)
  have hy' := hy.trans hx
  have t0 : 0 ≤ y ^ 2 := sq_nonneg y
  have t1 : y ^ 2 ≤ 1 / 256 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg y) hy' 2).trans (by norm_num)
  set t := y ^ 2 with ht
  have e4 : y ^ 4 = t ^ 2 := by rw [ht]; ring
  have e6 : y ^ 6 = t ^ 3 := by rw [ht]; ring
  have e8 : y ^ 8 = t ^ 4 := by rw [ht]; ring
  have e10 : y ^ 10 = t ^ 5 := by rw [ht]; ring
  rw [e4, e6, e8, e10]
  set S := 1 + 3 * (-1 / 6) * t + 5 * (3 / 40) * t ^ 2 + 7 * (-5 / 112) * t ^ 3 +
    9 * (35 / 1152) * t ^ 4 with hS
  have hS1 : 0 < S := by
    have a1 : 0 ≤ t ^ 2 := sq_nonneg t
    have a2 : t ^ 3 ≤ 1 := pow_le_one₀ t0 (by linarith only [t1])
    have a3 : 0 ≤ t ^ 4 := by positivity
    rw [hS]; linarith only [t1, a1, a2, a3]
  set q := √(1 + t) with hq
  have q2 : q * q = 1 + t := Real.mul_self_sqrt (by linarith only [t0])
  have q1 : 1 ≤ q := Real.one_le_sqrt.2 (by linarith only [t0])
  have q0 : 0 < q := by linarith only [q1]
  -- `S²·(1 + t) - 1` is `t⁵` times something below `1`
  have hU : S * S * (1 + t) - 1 = t ^ 5 * (63 / 128 + -105 / 512 * t + 135 / 1024 * t ^ 2 +
      -1575 / 16384 * t ^ 3 + 1225 / 16384 * t ^ 4) := by rw [hS]; ring
  have hV : |63 / 128 + -105 / 512 * t + 135 / 1024 * t ^ 2 + -1575 / 16384 * t ^ 3 +
      1225 / 16384 * t ^ 4| ≤ 1 := by
    have b1 : t ≤ 1 := by linarith only [t1]
    have b2 : t ^ 2 ≤ 1 := pow_le_one₀ t0 b1
    have b3 : t ^ 3 ≤ 1 := pow_le_one₀ t0 b1
    have b4 : t ^ 4 ≤ 1 := pow_le_one₀ t0 b1
    have c2 : 0 ≤ t ^ 2 := by positivity
    have c3 : 0 ≤ t ^ 3 := by positivity
    have c4 : 0 ≤ t ^ 4 := by positivity
    rw [abs_le]; constructor <;> linarith only [t0, b1, b2, b3, b4, c2, c3, c4]
  have hU' : |S * S * (1 + t) - 1| ≤ t ^ 5 := by
    rw [hU, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 5)]
    exact mul_le_of_le_one_right (by positivity) hV
  have e : S * S * (1 + t) - 1 = (S - q⁻¹) * (q * (S * q + 1)) := by
    rw [← q2]; field_simp; ring
  have hk : 1 ≤ q * (S * q + 1) := by
    have := mul_pos hS1 q0
    nlinarith only [this, q1]
  rw [e, abs_mul, abs_of_pos (show 0 < q * (S * q + 1) by linarith only [hk])] at hU'
  exact (le_mul_of_one_le_right (abs_nonneg _) hk).trans hU'

/-- `artanh` as a difference of logarithms. -/
theorem artanh_eq_logs {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    Real.artanh x = 1 / 2 * (Real.log (1 + x) - Real.log (1 - x)) := by
  rw [Real.artanh_eq_half_log ⟨h1.le, h2.le⟩,
    Real.log_div (by linarith only [h1]) (by linarith only [h2])]

/-- **`artanh` near `0`.** -/
theorem artanh_taylor {x : ℝ} (hx : |x| ≤ 1 / 16) :
    |x + x ^ 3 * (1 / 3 + 1 / 5 * x ^ 2 + 1 / 7 * x ^ 4 + 1 / 9 * x ^ 6) - Real.artanh x| ≤
      2 * (|x| * x ^ 10) := by
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  rw [artanh_eq_logs (by linarith only [x1]) (by linarith only [x2])]
  have h := bound_of_deriv (x := x)
    (g := fun y => 1 / 2 * (y + y ^ 3 * (1 / 3 + 1 / 5 * y ^ 2 + 1 / 7 * y ^ 4 + 1 / 9 * y ^ 6) -
      1 / 2 * (Real.log (1 + y) - Real.log (1 - y))))
    (g' := fun y => 1 / 2 * (1 + 3 * (1 / 3) * y ^ 2 + 5 * (1 / 5) * y ^ 4 + 7 * (1 / 7) * y ^ 6 +
      9 * (1 / 9) * y ^ 8 - 1 / 2 * (1 / (1 + y) - -1 / (1 - y)))) (by simp) (fun y hy => ?_)
      (fun y hy => ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
    linarith only [h]
  · obtain ⟨y1, y2⟩ := abs_le.1 (hy.trans hx)
    have l1 := ((hasDerivAt_id y).const_add 1).log (by simp only [id]; linarith only [y1])
    have l2 := ((hasDerivAt_id y).const_sub 1).log (by simp only [id]; linarith only [y2])
    exact ((poly_deriv _ _ _ _ y).sub ((l1.sub l2).const_mul (1 / 2))).const_mul (1 / 2)
  · obtain ⟨y1, y2⟩ := abs_le.1 (hy.trans hx)
    have p1 : 0 < 1 + y := by linarith only [y1]
    have p2 : 0 < 1 - y := by linarith only [y2]
    have t1 : y ^ 2 ≤ 1 / 256 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg y) (hy.trans hx) 2).trans (by norm_num)
    have e : 1 / 2 * (1 + 3 * (1 / 3) * y ^ 2 + 5 * (1 / 5) * y ^ 4 + 7 * (1 / 7) * y ^ 6 +
        9 * (1 / 9) * y ^ 8 - 1 / 2 * (1 / (1 + y) - -1 / (1 - y))) =
        -(1 / 2 * y ^ 10 / ((1 + y) * (1 - y))) := by field_simp; ring
    have hq : 1 / 2 ≤ (1 + y) * (1 - y) := by linarith only [t1]
    have h10 : 0 ≤ y ^ 10 := Even.pow_nonneg (by decide) y
    rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hq h10]

/-! ## The kernel -/

/-- `x + x·z·((c1 + c2·z) + z²·(c3 + c4·z))`, `z = x²`. -/
def oddM (m : Mode) (c1 c2 c3 c4 : Nat) (X : Binary64) : Binary64 :=
  fma64M m (mul64M m X (mul64M m X X))
    (fma64M m (mul64M m (mul64M m X X) (mul64M m X X)) (fma64M m (mul64M m X X) (f64w c4) (f64w c3))
      (fma64M m (mul64M m X X) (f64w c2) (f64w c1))) X

/-- A coefficient: finite, within `2^-54` of `q`, at most `1/2`. -/
def cOK (w : Nat) (q : ℚ) : Bool :=
  match ExecFloat.Binary.toRat? (f64w w) with
  | some c => decide (|c - q| ≤ 1 / 2 ^ 54) && decide (|q| ≤ 3 / 8)
  | none => false

private theorem cOK_spec {w : Nat} {q : ℚ} (h : cOK w q = true) :
    Fin64 (f64w w) ∧ |val (f64w w) - q| ≤ 1 / 2 ^ 54 ∧ |(q : ℝ)| ≤ 3 / 8 ∧ |val (f64w w)| ≤ 1 / 2 := by
  unfold cOK at h
  cases hc : ExecFloat.Binary.toRat? (f64w w) with
  | none => rw [hc] at h; simp at h
  | some c =>
    rw [hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨f, v⟩ := Mathri.Log2.of_toRat? hc
    have h1 := (Rat.cast_le (K := ℝ)).2 h.1
    have h2 := (Rat.cast_le (K := ℝ)).2 h.2
    push_cast at h1 h2
    rw [← v] at h1
    exact ⟨f, h1, h2, (abs_le_of_sub h1).trans (by
      linarith only [h2, show (3 : ℝ) / 8 + 1 / 2 ^ 54 ≤ 1 / 2 by norm_num])⟩

private theorem rnd_le {r z B : ℝ} (h : |r - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B) :
    |r - z| ≤ B / 2 ^ 52 + 1 / 2 ^ 190 := by
  have hη := η_le
  have e : 2 * u * |z| = |z| / 2 ^ 52 := by rw [u_val]; ring
  have h1 : |z| / 2 ^ 52 ≤ B / 2 ^ 52 := div_le_div_of_nonneg_right hz (by norm_num)
  rw [e] at h
  linarith only [h, h1, hη, show 2 * ((1 : ℝ) / 2 ^ 200) ≤ 1 / 2 ^ 190 by norm_num]

/-- `fma(z, b, a)` near `a + b·z`. -/
private theorem lin (m : Mode) {Z a b : Binary64} {z p q : ℝ} (fZ : Fin64 Z) (fa : Fin64 a)
    (fb : Fin64 b) (hz : |z| ≤ 1 / 256) (eZ : |val Z - z| ≤ 1 / 2 ^ 59)
    (ha : |val a - p| ≤ 1 / 2 ^ 54) (hb : |val b - q| ≤ 1 / 2 ^ 54) (aa : |val a| ≤ 1 / 2)
    (ab : |val b| ≤ 1 / 2) :
    Fin64 (fma64M m Z b a) ∧ |val (fma64M m Z b a) - (p + q * z)| ≤ 1 / 2 ^ 52 ∧
      |val (fma64M m Z b a)| ≤ 1 := by
  have aZ : |val Z| ≤ 1 / 128 := (abs_le_of_sub eZ).trans (by
    linarith only [hz, show (1 : ℝ) / 256 + 1 / 2 ^ 59 ≤ 1 / 128 by norm_num])
  obtain ⟨f, e, -⟩ := rm_fma m fZ fb fa aZ ab aa (by norm_num)
  have hs : |val Z * val b + val a| ≤ 129 / 256 := (abs_add_le _ _).trans (by
    linarith only [pm aZ ab, aa])
  have e1 := rnd_le e hs
  have e2 : |val Z * val b + val a - (p + q * z)| ≤ 3 / 4 / 2 ^ 53 := by
    rw [show val Z * val b + val a - (p + q * z) =
      (val Z - z) * val b + z * (val b - q) + (val a - p) by ring]
    have t1 := pm eZ ab
    have t2 := pm hz hb
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le ((val Z - z) * val b) (z * (val b - q))
    linarith only [this, t1, t2, ha, show (1 : ℝ) / 2 ^ 59 * (1 / 2) + 1 / 256 * (1 / 2 ^ 54) +
      1 / 2 ^ 54 ≤ 3 / 4 / 2 ^ 53 by norm_num]
  refine ⟨f, ?_, (abs_le_of_sub e1).trans (by
    linarith only [hs, show (129 : ℝ) / 256 + (129 / 256 / 2 ^ 52 + 1 / 2 ^ 190) ≤ 1 by norm_num])⟩
  refine (abs_sub_le _ (val Z * val b + val a) _).trans ?_
  linarith only [e1, e2, show (129 : ℝ) / 256 / 2 ^ 52 + 1 / 2 ^ 190 + 3 / 4 / 2 ^ 53 ≤
    1 / 2 ^ 52 by norm_num]

/-- **The kernel in any mode**, for `2^-12 ≤ |x| ≤ 1/16`. -/
theorem oddM_spec (m : Mode) {c1 c2 c3 c4 : Nat} {q1 q2 q3 q4 : ℚ} (h1 : cOK c1 q1 = true)
    (h2 : cOK c2 q2 = true) (h3 : cOK c3 q3 = true) (h4 : cOK c4 q4 = true) {X : Binary64}
    (fX : Fin64 X) (lo : 1 / 2 ^ 12 ≤ |val X|) (hi : |val X| ≤ 1 / 16) :
    Fin64 (oddM m c1 c2 c3 c4 X) ∧
      |val (oddM m c1 c2 c3 c4 X) - (val X + val X ^ 3 * (q1 + q2 * val X ^ 2 + q3 * val X ^ 4 +
        q4 * val X ^ 6))| ≤ |val X| / 2 ^ 50 := by
  obtain ⟨f1, e1, b1, a1⟩ := cOK_spec h1
  obtain ⟨f2, e2, b2, a2⟩ := cOK_spec h2
  obtain ⟨f3, e3, b3, a3⟩ := cOK_spec h3
  obtain ⟨f4, e4, b4, a4⟩ := cOK_spec h4
  set x := val X with hx
  have hz0 : |x * x| ≤ 1 / 256 := (pm hi hi).trans (by norm_num)
  obtain ⟨fz, ez, -⟩ := rm_mul m fX fX hi hi (by norm_num)
  have ez' := rnd_le ez hz0
  have ez2 : |val (mul64M m X X) - x * x| ≤ 1 / 2 ^ 59 := ez'.trans (by norm_num)
  set Z := mul64M m X X with hZ
  obtain ⟨fL, eL, aL⟩ := lin m fz f1 f2 hz0 ez2 e1 e2 a1 a2
  obtain ⟨fH, eH, aH⟩ := lin m fz f3 f4 hz0 ez2 e3 e4 a3 a4
  set z := x * x with hzd
  have aZ : |val Z| ≤ 1 / 200 := (abs_le_of_sub ez2).trans (by
    linarith only [hz0, show (1 : ℝ) / 256 + 1 / 2 ^ 59 ≤ 1 / 200 by norm_num])
  -- `z²`
  obtain ⟨fw, ew, -⟩ := rm_mul m fz fz aZ aZ (by norm_num)
  have aw0 : |val Z * val Z| ≤ 1 / 40000 := (pm aZ aZ).trans (by norm_num)
  have ew' := rnd_le ew aw0
  have ew2 : |val (mul64M m Z Z) - z * z| ≤ 1 / 2 ^ 64 := by
    have t : |val Z * val Z - z * z| ≤ 1 / 2 ^ 59 * (1 / 200) + 1 / 256 * (1 / 2 ^ 59) := by
      rw [show val Z * val Z - z * z = (val Z - z) * val Z + z * (val Z - z) by ring]
      exact (abs_add_le _ _).trans (add_le_add (pm ez2 aZ) (pm hz0 ez2))
    refine (abs_sub_le _ (val Z * val Z) _).trans ?_
    linarith only [ew', t, show (1 : ℝ) / 40000 / 2 ^ 52 + 1 / 2 ^ 190 +
      (1 / 2 ^ 59 * (1 / 200) + 1 / 256 * (1 / 2 ^ 59)) ≤ 1 / 2 ^ 64 by norm_num]
  have hzz : |z * z| ≤ 1 / 65536 := (pm hz0 hz0).trans (by norm_num)
  have aw : |val (mul64M m Z Z)| ≤ 1 / 60000 := (abs_le_of_sub ew2).trans (by
    linarith only [hzz, show (1 : ℝ) / 65536 + 1 / 2 ^ 64 ≤ 1 / 60000 by norm_num])
  -- the polynomial in `z`
  obtain ⟨fq, eq, -⟩ := rm_fma m fw fH fL aw aH aL (by norm_num)
  set H := val (fma64M m Z (f64w c4) (f64w c3))
  set L := val (fma64M m Z (f64w c2) (f64w c1))
  have hq0 : |val (mul64M m Z Z) * H + L| ≤ 2 := (abs_add_le _ _).trans (by
    linarith only [pm aw aH, aL])
  have eq' := rnd_le eq hq0
  set Q := (q1 : ℝ) + q2 * z + z * z * (q3 + q4 * z) with hQ
  have aHs : |(q3 : ℝ) + q4 * z| ≤ 1 := (abs_add_le _ _).trans (by linarith only [pm b4 hz0, b3])
  have eq2 : |val (mul64M m Z Z) * H + L - Q| ≤ 1 / 2 ^ 51 := by
    rw [show val (mul64M m Z Z) * H + L - Q = (val (mul64M m Z Z) - z * z) * H +
      z * z * (H - (q3 + q4 * z)) + (L - (q1 + q2 * z)) by rw [hQ]; ring]
    have t1 := pm ew2 aH
    have t2 := pm hzz eH
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le ((val (mul64M m Z Z) - z * z) * H) (z * z * (H - (q3 + q4 * z)))
    linarith only [this, t1, t2, eL, show (1 : ℝ) / 2 ^ 64 * 1 + 1 / 65536 * (1 / 2 ^ 52) +
      1 / 2 ^ 52 ≤ 1 / 2 ^ 51 by norm_num]
  have aQ : |Q| ≤ 1 / 2 := by
    rw [hQ]
    refine (abs_add_le _ _).trans ?_
    have t1 := abs_add_le (q1 : ℝ) (q2 * z)
    linarith only [t1, pm b2 hz0, b1, pm hzz aHs]
  set R := fma64M m (mul64M m Z Z) (fma64M m Z (f64w c4) (f64w c3)) (fma64M m Z (f64w c2) (f64w c1))
  have eR : |val R - Q| ≤ 1 / 2 ^ 49 := (abs_sub_le _ (val (mul64M m Z Z) * H + L) _).trans (by
    linarith only [eq', eq2, show (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 190 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 49 by
      norm_num])
  have aR : |val R| ≤ 1 := (abs_le_of_sub eR).trans (by
    linarith only [aQ, show (1 : ℝ) / 2 + 1 / 2 ^ 49 ≤ 1 by norm_num])
  -- `x·z`, relative to `|x|`
  have x0 : 0 ≤ |x| := abs_nonneg x
  obtain ⟨fy, ey, -⟩ := rm_mul m fX fz hi aZ (by norm_num)
  have hy0 : |x * val Z| ≤ |x| * (1 / 200) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left aZ x0
  have ey' := rnd_le ey hy0
  have tiny : (1 : ℝ) / 2 ^ 190 ≤ |x| / 2 ^ 178 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right lo (show (0 : ℝ) ≤ 2 ^ 190 by norm_num),
      show (1 : ℝ) / 2 ^ 12 * 2 ^ 190 = 2 ^ 178 by norm_num]
  have ey2 : |val (mul64M m X Z) - x * z| ≤ |x| / 2 ^ 58 := by
    have t : |x * val Z - x * z| ≤ |x| * (1 / 2 ^ 59) := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left ez2 x0
    refine (abs_sub_le _ (x * val Z) _).trans ?_
    linarith only [ey', t, tiny, x0]
  have aY : |val (mul64M m X Z)| ≤ |x| * (1 / 128) := (abs_le_of_sub ey2).trans (by
    have : |x * z| ≤ |x| * (1 / 256) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz0 x0
    linarith only [this, x0])
  -- the last FMA
  obtain ⟨f, e, -⟩ := rm_fma m fy fq fX (aY.trans (show |x| * (1 / 128) ≤ 1 by
    linarith only [hi])) aR hi (by norm_num)
  have hp : |val (mul64M m X Z) * val R - x * z * Q| ≤ |x| / 2 ^ 55 := by
    rw [show val (mul64M m X Z) * val R - x * z * Q = (val (mul64M m X Z) - x * z) * val R +
      x * (z * (val R - Q)) by ring]
    have t1 := pm ey2 aR
    have t2 : |x * (z * (val R - Q))| ≤ |x| * (1 / 256 * (1 / 2 ^ 49)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (pm hz0 eR) x0
    refine (abs_add_le _ _).trans ?_
    linarith only [t1, t2, x0]
  have hs : |val (mul64M m X Z) * val R + x| ≤ |x| * 2 := by
    have t := pm aY aR
    refine (abs_add_le _ _).trans ?_
    linarith only [t, x0]
  have e' := rnd_le e hs
  refine ⟨f, ?_⟩
  have eT : x + x ^ 3 * ((q1 : ℝ) + q2 * x ^ 2 + q3 * x ^ 4 + q4 * x ^ 6) = x * z * Q + x := by
    rw [hQ, hzd]; ring
  rw [eT]
  refine (abs_sub_le _ (val (mul64M m X Z) * val R + x) _).trans ?_
  rw [show val (mul64M m X Z) * val R + x - (x * z * Q + x) =
    val (mul64M m X Z) * val R - x * z * Q by ring]
  refine (add_le_add e' hp).trans ?_
  linarith only [tiny, x0]

end Mathri.Asinh.Tab
