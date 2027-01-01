/-
Pairs of doubles in the binary64 modified Bessel functions in any rounding mode, with FMA: the product with `X + w`
(`Pr.mulXM`, `Pr.mulXWM`) and the quotient by a root (`rootPM_spec`). As `Pr.mulX`, `Pr.mulXW` and `rootP_spec` in
round-to-nearest, with twice their rounding errors.
-/
module

public import Mathri.Special.BesselI.F64.Root
public import Mathri.F64.Mode
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Special.BesselI.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {p q X w : Binary64} {Φ ε l : ℝ}

/-! ## The operations -/

private theorem two1000 : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem toM {x y : ℝ} (h : |x - y| ≤ 2 * u * |y| + 2 * η) : |x - y| ≤ |y| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  rw [hu] at h; linarith only [h, hη]

/-- A product in the mode `m`. -/
theorem opM_mul (m : Mode) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : |val x * val y| ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.mul x y m) ∧ |val (ExecFloat.Binary.mul x y m) - val x * val y| ≤ |val x * val y| / 2 ^ 52 + 1 / 2 ^ 1000 :=
  (mulM_err m fx fy (h.trans two1000)).imp id toM

/-- A sum. -/
theorem opM_add (m : Mode) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : |val x + val y| ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.add x y m) ∧ |val (ExecFloat.Binary.add x y m) - (val x + val y)| ≤ |val x + val y| / 2 ^ 52 + 1 / 2 ^ 1000 :=
  (addM_err m fx fy (h.trans two1000)).imp id toM

/-- An FMA. -/
theorem opM_fma (m : Mode) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (h : |val x * val y + val z| ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.fma x y z m) ∧
      |val (ExecFloat.Binary.fma x y z m) - (val x * val y + val z)| ≤ |val x * val y + val z| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  obtain ⟨f, v⟩ := fmaM_val m fx fy fz (h.trans two1000)
  exact ⟨f, toM (by rw [v]; exact roundAtM_err m _)⟩

/-- The error of a product, exactly, for factors that are not too small together. -/
theorem prodM_err (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {Ea Eb : ℤ} (ha : (2 : ℝ) ^ Ea ≤ |val a|)
    (hb : (2 : ℝ) ^ Eb ≤ |val b|) (hE : -968 ≤ Ea + Eb) (h : |val a * val b| ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.fma a b (-(ExecFloat.Binary.mul a b m)) m) ∧
      val (ExecFloat.Binary.fma a b (-(ExecFloat.Binary.mul a b m)) m) = val a * val b - val (ExecFloat.Binary.mul a b m) := by
  obtain ⟨f1, e1⟩ := opM_mul m fa fb h
  have v1 := (mulM_spec m fa fb (h.trans two1000)).2
  have g := onGrid_neg (mul_err_onGridM m (onGrid_val fa) (onGrid_val fb) ha hb hE)
  rw [neg_sub, ← v1] at g
  have hs : val a * val b + val (-(ExecFloat.Binary.mul a b m)) = val a * val b - val (ExecFloat.Binary.mul a b m) := by
    rw [val_neg f1]; ring
  obtain ⟨f2, v2⟩ := fmaM_val m fa fb (neg_fin f1) (by
    rw [hs, abs_sub_comm]
    have b1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have b2 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    have b3 : 2 * (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
      rw [← pow_succ', show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    generalize (2 : ℝ) ^ 1000 = T at *
    generalize (2 : ℝ) ^ (1023 : ℤ) = U at *
    linarith only [e1, h, b1, b2, b3])
  exact ⟨f2, by rw [v2, hs, roundAtM_of_onGrid m g]⟩

/-! ## The product -/

/-- `X·(p + q)` as a pair: its low part. -/
def pmXM (m : Mode) (X p q : Binary64) : Binary64 :=
  ExecFloat.Binary.fma X q (ExecFloat.Binary.fma X p (-(ExecFloat.Binary.mul X p m)) m) m

/-- `(X + w)·(p + q)`, `w·q` left out. -/
def pmXWM (m : Mode) (X w p q : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.fma X p (-(ExecFloat.Binary.mul X p m)) m) (ExecFloat.Binary.fma X q (ExecFloat.Binary.mul w p m) m) m

/-- The errors: `Y = x + w` up to `δ`, `A = Y·Φ`; `R + E` is `x·p`, `m1` and `m2` the small products, `t` and `r` the sums. -/
private theorem realP {x w p q Y R E m1 m2 t r Φ ε l : ℝ} (hY : 0 < Y) (hΦ : 0 < Φ) (h : |p + q - Φ| ≤ ε * Φ) (hq : |q| ≤ l * Φ)
    (e0 : ε ≤ 1 / 2 ^ 50) (l1 : l ≤ 1 / 2 ^ 8) (hx : |x + w - Y| ≤ Y / 2 ^ 100) (hw : |w| ≤ Y / 2 ^ 51)
    (hA : 1 / 2 ^ 100 ≤ Y * Φ) (k0 : |R - x * p| ≤ |x * p| / 2 ^ 52 + 1 / 2 ^ 200)
    (k1 : |E - (x * p - R)| ≤ |x * p| / 2 ^ 105 + 1 / 2 ^ 199)
    (k2 : |m1 - x * q| ≤ |x * q| / 2 ^ 52 + 1 / 2 ^ 200) (k3 : |m2 - w * p| ≤ |w * p| / 2 ^ 52 + 1 / 2 ^ 200)
    (k4 : |t - (m1 + m2)| ≤ |m1 + m2| / 2 ^ 52 + 1 / 2 ^ 200) (k5 : |r - (E + t)| ≤ |E + t| / 2 ^ 52 + 1 / 2 ^ 200) :
    |R + r - Y * Φ| ≤ (ε + 22 / 2 ^ 62) * (Y * Φ) ∧ |r| ≤ (l + 1 / 2 ^ 47) * (Y * Φ) := by
  have hA0 : 0 < Y * Φ := mul_pos hY hΦ
  have ux : |x| ≤ (1 + 1 / 2 ^ 50) * Y := by
    have := abs_sub_abs_le_abs_sub x (Y - w)
    rw [show x - (Y - w) = x + w - Y by ring] at this
    have t := abs_sub Y w
    rw [abs_of_pos hY] at t
    norm_num at *; linarith only [this, t, hx, hw, hY]
  have up : |p| ≤ (1 + 1 / 2 ^ 7) * Φ := by
    have := abs_sub_abs_le_abs_sub p (Φ - q)
    rw [show p - (Φ - q) = p + q - Φ by ring] at this
    have t := abs_sub Φ q
    rw [abs_of_pos hΦ] at t
    have a1 := mul_le_mul_of_nonneg_right e0 hΦ.le
    have a2 := mul_le_mul_of_nonneg_right l1 hΦ.le
    norm_num at *; linarith only [this, t, h, hq, hΦ, a1, a2]
  have hq8 : |q| ≤ 1 / 2 ^ 8 * Φ := hq.trans (mul_le_mul_of_nonneg_right l1 hΦ.le)
  have l0 : 0 ≤ l := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) hΦ; linarith only [this, hq, abs_nonneg q]
  have P1 : |x * p| ≤ (1 + 1 / 2 ^ 6) * (Y * Φ) := by
    rw [abs_mul]
    refine (mul_le_mul ux up (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1 + 1 / 2 ^ 50) * Y * ((1 + 1 / 2 ^ 7) * Φ) = (1 + 1 / 2 ^ 50) * (1 + 1 / 2 ^ 7) * (Y * Φ) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) hA0.le
  have P2 : |x * q| ≤ (1 + 1 / 2 ^ 50) * (l * (Y * Φ)) := by
    rw [abs_mul]
    exact (mul_le_mul ux hq (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have P2' : |x * q| ≤ 65 / 64 / 2 ^ 8 * (Y * Φ) := by
    refine P2.trans ?_
    have := mul_le_mul_of_nonneg_right l1 hA0.le
    norm_num at *; linarith only [this, hA0]
  have P3 : |w * p| ≤ 65 / 64 / 2 ^ 51 * (Y * Φ) := by
    rw [abs_mul]
    refine (mul_le_mul hw up (abs_nonneg _) (by positivity)).trans (le_trans (le_of_eq
      (show Y / 2 ^ 51 * ((1 + 1 / 2 ^ 7) * Φ) = (1 + 1 / 2 ^ 7) / 2 ^ 51 * (Y * Φ) by ring)) ?_)
    exact mul_le_mul_of_nonneg_right (by norm_num) hA0.le
  have P4 : |w * q| ≤ 1 / 2 ^ 59 * (Y * Φ) := by
    rw [abs_mul]
    refine (mul_le_mul hw hq8 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    norm_num; ring
  have P5 : |(x + w - Y) * (p + q)| ≤ 1 / 2 ^ 90 * (Y * Φ) := by
    have a1 : |p + q| ≤ 2 * Φ := by
      have a := abs_add_le p q
      norm_num at *; linarith only [a, up, hq8, hΦ]
    rw [abs_mul]
    refine (mul_le_mul hx a1 (abs_nonneg _) (by positivity)).trans ?_
    rw [show Y / 2 ^ 100 * (2 * Φ) = 2 / 2 ^ 100 * (Y * Φ) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) hA0.le
  have P6 : |Y * (p + q - Φ)| ≤ ε * (Y * Φ) := by
    rw [abs_mul, abs_of_pos hY]
    exact (mul_le_mul_of_nonneg_left h hY.le).trans (le_of_eq (by ring))
  have tiny : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 99 * (Y * Φ) := by
    have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 99)
    refine le_trans (le_of_eq (by norm_num)) this
  have M : |m1 + m2| ≤ 33 / 32 / 2 ^ 8 * (Y * Φ) := by
    have a1 := abs_add_le m1 m2
    have a2 := abs_le_of_sub k2
    have a3 := abs_le_of_sub k3
    norm_num at *; linarith only [a1, a2, a3, P2', P3, tiny, hA0]
  have HE : |E| ≤ 33 / 32 / 2 ^ 52 * (Y * Φ) := by
    have a1 := abs_le_of_sub k1
    rw [abs_sub_comm] at k0
    norm_num at *; linarith only [a1, k0, P1, tiny, hA0]
  have T : |t| ≤ 17 / 16 / 2 ^ 8 * (Y * Φ) := by
    have a1 := abs_le_of_sub k4
    norm_num at *; linarith only [a1, M, tiny, hA0]
  have S : |E + t| ≤ 9 / 8 / 2 ^ 8 * (Y * Φ) := by
    have a1 := abs_add_le E t
    norm_num at *; linarith only [a1, HE, T, hA0]
  have key : |r - (Y * Φ - R)| ≤ (ε + 22 / 2 ^ 62) * (Y * Φ) := by
    have e : r - (Y * Φ - R) = (r - (E + t)) + (t - (m1 + m2)) + (m1 - x * q) + (m2 - w * p) + (E - (x * p - R)) -
      w * q + (x + w - Y) * (p + q) + Y * (p + q - Φ) := by ring
    rw [e]
    have b1 := abs_add_le ((r - (E + t)) + (t - (m1 + m2)) + (m1 - x * q) + (m2 - w * p) + (E - (x * p - R)) -
      w * q + (x + w - Y) * (p + q)) (Y * (p + q - Φ))
    have b2 := abs_add_le ((r - (E + t)) + (t - (m1 + m2)) + (m1 - x * q) + (m2 - w * p) + (E - (x * p - R)) -
      w * q) ((x + w - Y) * (p + q))
    have b3 := abs_sub ((r - (E + t)) + (t - (m1 + m2)) + (m1 - x * q) + (m2 - w * p) + (E - (x * p - R))) (w * q)
    have b4 := abs_add_le ((r - (E + t)) + (t - (m1 + m2)) + (m1 - x * q) + (m2 - w * p)) (E - (x * p - R))
    have b5 := abs_add_le ((r - (E + t)) + (t - (m1 + m2)) + (m1 - x * q)) (m2 - w * p)
    have b6 := abs_add_le ((r - (E + t)) + (t - (m1 + m2))) (m1 - x * q)
    have b7 := abs_add_le (r - (E + t)) (t - (m1 + m2))
    clear k0 HE T e
    norm_num at *
    linarith only [b1, b2, b3, b4, b5, b6, b7, k1, k2, k3, k4, k5, P1, P2', P3, P4, P5, P6, M, S, tiny, hA0]
  refine ⟨by rwa [show R + r - Y * Φ = r - (Y * Φ - R) by ring], ?_⟩
  have c1 := abs_le_of_sub k5
  have c2 := abs_add_le E t
  have c3 := abs_le_of_sub k4
  have c4 := abs_add_le m1 m2
  have c5 := abs_le_of_sub k2
  have c6 := abs_le_of_sub k3
  have c7 := mul_le_mul_of_nonneg_right l1 hA0.le
  have c8 := mul_nonneg l0 hA0.le
  clear key k0 k1 k2 k3 k4 k5
  norm_num at *
  linarith only [c1, c2, c3, c4, c5, c6, c7, c8, HE, M, S, P2, P2', P3, tiny, hA0]

/-- The sizes of the leading part. -/
private theorem size {p q Φ ε l : ℝ} (h : |p + q - Φ| ≤ ε * Φ) (hq : |q| ≤ l * Φ) (h0 : 1 / 2 ^ 20 ≤ Φ) (h1 : Φ ≤ 2 ^ 20)
    (e0 : ε ≤ 1 / 2 ^ 50) (l1 : l ≤ 1 / 2 ^ 8) : 1 / 2 ^ 21 ≤ |p| ∧ |p| ≤ 2 ^ 21 ∧ |q| ≤ 2 ^ 12 := by
  have hΦ : 0 < Φ := lt_of_lt_of_le (by positivity) h0
  have a1 := mul_le_mul_of_nonneg_right e0 hΦ.le
  have a2 := mul_le_mul_of_nonneg_right l1 hΦ.le
  have b1 := abs_le.1 h
  have b2 := abs_le.1 hq
  refine ⟨le_trans ?_ (le_abs_self _), abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> norm_num at * <;>
    linarith only [a1, a2, b1.1, b1.2, b2.1, b2.2, h0, h1, hΦ]


private theorem to200 {x y : ℝ} (h : |x - y| ≤ |y| / 2 ^ 52 + 1 / 2 ^ 1000) : |x - y| ≤ |y| / 2 ^ 52 + 1 / 2 ^ 200 := by
  have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  linarith only [h, this]

private theorem up1000 {x : ℝ} (h : x ≤ 2 ^ 64) : x ≤ 2 ^ 1000 := h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- **The product with `X + w`, in any mode.** -/
theorem Pr.mulXWM (m : Mode) (h : Pr p q Φ ε l) (fX : Fin64 X) (fw : Fin64 w) {Y : ℝ} (hx : |val X + val w - Y| ≤ Y / 2 ^ 100)
    (hw : |val w| ≤ Y / 2 ^ 51) (Y0 : 1 / 2 ^ 70 ≤ Y) (Y1 : Y ≤ 2 ^ 20) (h0 : 1 / 2 ^ 20 ≤ Φ) (h1 : Φ ≤ 2 ^ 20)
    (e0 : ε ≤ 1 / 2 ^ 50) (l1 : l ≤ 1 / 2 ^ 8) :
    Pr (ExecFloat.Binary.mul X p m) (pmXWM m X w p q) (Y * Φ) (ε + 22 / 2 ^ 62) (l + 1 / 2 ^ 47) := by
  obtain ⟨p0, p1, q1⟩ := size h.err h.lo h0 h1 e0 l1
  have hΦ : 0 < Φ := lt_of_lt_of_le (by positivity) h0
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) Y0
  obtain ⟨X0, X1⟩ : 1 / 2 ^ 71 ≤ |val X| ∧ |val X| ≤ 2 ^ 21 := by
    have b1 := abs_le.1 hx
    have b2 := abs_le.1 hw
    refine ⟨le_trans ?_ (le_abs_self _), abs_le.2 ⟨?_, ?_⟩⟩ <;> norm_num at * <;>
      linarith only [b1.1, b1.2, b2.1, b2.2, Y0, Y1, hY]
  have w1 : |val w| ≤ 1 := hw.trans (by rw [div_le_one (by positivity)]; exact Y1.trans (by norm_num))
  have a1 : |val X * val p| ≤ 2 ^ 42 := by
    rw [abs_mul]; exact (mul_le_mul X1 p1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have a2 : |val X * val q| ≤ 2 ^ 33 := by
    rw [abs_mul]; exact (mul_le_mul X1 q1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have a3 : |val w * val p| ≤ 2 ^ 21 := by
    rw [abs_mul]; exact (mul_le_mul w1 p1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have a1' := up1000 (a1.trans (by norm_num))
  obtain ⟨g1, g3⟩ := opM_mul m fX h.fp a1'
  obtain ⟨g2, g4⟩ := prodM_err m fX h.fp (Ea := -71) (Eb := -21) (le_trans (by norm_num) X0) (le_trans (by norm_num) p0) (by norm_num) a1'
  have g3 := to200 g3
  obtain ⟨m2, k3⟩ := opM_mul m fw h.fp (up1000 (a3.trans (by norm_num)))
  have k3 := to200 k3
  have s3 : |val (ExecFloat.Binary.mul w p m)| ≤ 2 ^ 22 := by
    have c3 := abs_le_of_sub k3
    norm_num at *; linarith only [c3, a3]
  have s1 : |val X * val q + val (ExecFloat.Binary.mul w p m)| ≤ 2 ^ 34 := by
    have c1 := abs_add_le (val X * val q) (val (ExecFloat.Binary.mul w p m))
    norm_num at *; linarith only [c1, s3, a2]
  obtain ⟨m3, k4⟩ := opM_fma m fX h.fq m2 (up1000 (s1.trans (by norm_num)))
  have k4 := to200 k4
  have s2 : |val (ExecFloat.Binary.fma X p (-(ExecFloat.Binary.mul X p m)) m) +
      val (ExecFloat.Binary.fma X q (ExecFloat.Binary.mul w p m) m)| ≤ 2 ^ 60 := by
    have c1 := abs_add_le (val (ExecFloat.Binary.fma X p (-(ExecFloat.Binary.mul X p m)) m))
      (val (ExecFloat.Binary.fma X q (ExecFloat.Binary.mul w p m) m))
    have c2 := abs_le_of_sub k4
    rw [g4, abs_sub_comm (val X * val p)] at c1
    rw [g4]
    norm_num at *; linarith only [c1, c2, g3, s1, a1]
  obtain ⟨m4, k5⟩ := opM_add m g2 m3 (up1000 (s2.trans (by norm_num)))
  have k5 := to200 k5
  have hA : 1 / 2 ^ 100 ≤ Y * Φ := le_trans (by norm_num) (mul_le_mul Y0 h0 (by positivity) hY.le)
  obtain ⟨r1, r2⟩ := realP (m1 := val X * val q) hY hΦ h.err h.lo e0 l1 hx hw hA g3 (by rw [g4, sub_self, abs_zero]; positivity)
    (by rw [sub_self, abs_zero]; positivity) k3 k4 k5
  exact ⟨g1, m4, r1, r2⟩

/-- **The product with `X`, in any mode.** -/
theorem Pr.mulXM (m : Mode) (h : Pr p q Φ ε l) (fX : Fin64 X) (Y0 : 1 / 2 ^ 70 ≤ val X) (Y1 : val X ≤ 2 ^ 20)
    (h0 : 1 / 2 ^ 20 ≤ Φ) (h1 : Φ ≤ 2 ^ 20) (e0 : ε ≤ 1 / 2 ^ 50) (l1 : l ≤ 1 / 2 ^ 8) :
    Pr (ExecFloat.Binary.mul X p m) (pmXM m X p q) (val X * Φ) (ε + 22 / 2 ^ 62) (l + 1 / 2 ^ 47) := by
  obtain ⟨p0, p1, q1⟩ := size h.err h.lo h0 h1 e0 l1
  have hΦ : 0 < Φ := lt_of_lt_of_le (by positivity) h0
  have hY : 0 < val X := lt_of_lt_of_le (by positivity) Y0
  have X0 : 1 / 2 ^ 70 ≤ |val X| := by rwa [abs_of_pos hY]
  have X1 : |val X| ≤ 2 ^ 20 := by rwa [abs_of_pos hY]
  have a1 : |val X * val p| ≤ 2 ^ 42 := by
    rw [abs_mul]; exact (mul_le_mul X1 p1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have a2 : |val X * val q| ≤ 2 ^ 33 := by
    rw [abs_mul]; exact (mul_le_mul X1 q1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have a1' := up1000 (a1.trans (by norm_num))
  obtain ⟨g1, g3⟩ := opM_mul m fX h.fp a1'
  obtain ⟨g2, g4⟩ := prodM_err m fX h.fp (Ea := -71) (Eb := -21) (le_trans (by norm_num) X0) (le_trans (by norm_num) p0) (by norm_num) a1'
  have g3 := to200 g3
  obtain ⟨m4, k5⟩ := opM_fma m fX h.fq g2 (up1000 (by
    have c1 := abs_add_le (val X * val q) (val (ExecFloat.Binary.fma X p (-(ExecFloat.Binary.mul X p m)) m))
    refine c1.trans ?_
    rw [g4, abs_sub_comm (val X * val p)]
    norm_num at *; linarith only [g3, a1, a2]))
  have k5 := to200 k5
  rw [add_comm (val X * val q)] at k5
  have hA : 1 / 2 ^ 100 ≤ val X * Φ := le_trans (by norm_num) (mul_le_mul Y0 h0 (by positivity) hY.le)
  obtain ⟨r1, r2⟩ := realP (w := 0) (m2 := 0) (m1 := val X * val q) (t := val X * val q) hY hΦ h.err h.lo e0 l1
    (by rw [add_zero, sub_self, abs_zero]; positivity) (by rw [abs_zero]; positivity) hA g3 (by rw [g4, sub_self, abs_zero]; positivity)
    (by rw [sub_self, abs_zero]; positivity) (by rw [zero_mul, sub_self, abs_zero]; positivity)
    (by rw [add_zero, sub_self, abs_zero]; positivity) k5
  exact ⟨g1, m4, r1, r2⟩

/-! ## The root -/

/-- The errors. -/
private theorem realR {σ A V s r q p l d0 m d e0 w1 w3 c ε ν ρ : ℝ} (hσ : 1 ≤ σ) (hσ' : σ ≤ 2 ^ 270) (hA : A = σ * σ) (hV : 1 / 2 ^ 90 ≤ V)
    (h1 : |p + l - V| ≤ ε * V) (hl : |l| ≤ ν * V) (e1 : ε ≤ 1 / 2 ^ 50) (n0 : 0 ≤ ν) (n1 : ν ≤ 1 / 2 ^ 8) (r1 : ρ ≤ 1 / 2 ^ 48)
    (hs : |s - σ| ≤ σ / 2 ^ 51) (hr : |r - 1 / σ| ≤ ρ / σ) (kq : |q - p * r| ≤ |p * r| / 2 ^ 52 + 1 / 2 ^ 700)
    (k0 : |d0 - (A - s * s)| ≤ A / 2 ^ 96) (k1 : |m - d0 * r| ≤ |d0 * r| / 2 ^ 52 + 1 / 2 ^ 700)
    (k2 : |d - m * (1 / 2)| ≤ |m * (1 / 2)| / 2 ^ 52 + 1 / 2 ^ 700) (k3 : |e0 - (p - q * s)| ≤ p / 2 ^ 96)
    (k4 : |w1 - (e0 + l)| ≤ |e0 + l| / 2 ^ 52 + 1 / 2 ^ 700)
    (k5 : |w3 - (-q * d + w1)| ≤ |-q * d + w1| / 2 ^ 52 + |-q * d| * (1 / 2 ^ 52 + 1 / 2 ^ 100) + 1 / 2 ^ 700)
    (k6 : |c - w3 * r| ≤ |w3 * r| / 2 ^ 52 + 1 / 2 ^ 700) :
    |q + c - V / σ| ≤ (ε + ν * (ρ + 4 / 2 ^ 52) + 1 / 2 ^ 87) * (V / σ) ∧ |c| ≤ (ν + 1 / 2 ^ 43) * (V / σ) := by
  have σ0 : 0 < σ := by linarith only [hσ]
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have ρ0 : 0 ≤ ρ := by
    have := (abs_nonneg _).trans hr
    by_contra hc; have := div_neg_of_neg_of_pos (not_le.1 hc) σ0; linarith only [this, (abs_nonneg _).trans hr]
  -- the floor, times `σ`
  have τ1 : (1 : ℝ) / 2 ^ 700 ≤ V / 2 ^ 600 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hV (by positivity)); norm_num
  have τ2 : σ * (1 / 2 ^ 700) ≤ V / 2 ^ 300 := by
    refine (mul_le_mul_of_nonneg_right hσ' (by positivity)).trans (le_trans ?_ (div_le_div_of_nonneg_right hV (by positivity)))
    norm_num
  have τ3 : (1 : ℝ) / 2 ^ 700 ≤ σ / 2 ^ 700 := div_le_div_of_nonneg_right hσ (by positivity)
  have hp : |p| ≤ V * (65 / 64) := by
    have a := abs_sub_abs_le_abs_sub p (V - l)
    rw [show p - (V - l) = p + l - V by ring] at a
    have b := abs_sub V l
    rw [abs_of_pos V0] at b
    have c1 := mul_le_mul_of_nonneg_right e1 V0.le
    have c2 := mul_le_mul_of_nonneg_right n1 V0.le
    linarith only [a, b, c1, c2, h1, hl, V0]
  have p0 : 0 ≤ p := by
    have a := (abs_le.1 h1).1
    have b := (abs_le.1 hl).2
    have c1 := mul_le_mul_of_nonneg_right e1 V0.le
    have c2 := mul_le_mul_of_nonneg_right n1 V0.le
    linarith only [a, b, c1, c2, V0]
  rw [abs_of_nonneg p0] at hp
  -- `σ·r ≈ 1`
  have hr1 : |σ * r - 1| ≤ ρ := by
    have := mul_le_mul_of_nonneg_left hr σ0.le
    rw [← abs_of_pos σ0, ← abs_mul, abs_of_pos σ0, mul_sub, mul_one_div_cancel σ0.ne', mul_div_cancel₀ _ σ0.ne'] at this
    exact this
  have hr2 : |σ * r| ≤ 1 + 1 / 2 ^ 48 := by
    have := abs_le_of_sub hr1; rw [abs_one] at this; linarith only [this, r1]
  -- products with `r`
  have R : ∀ x : ℝ, σ * |x * r| ≤ |x| * (1 + 1 / 2 ^ 48) := fun x => by
    rw [show σ * |x * r| = |x| * |σ * r| by rw [abs_mul, abs_mul σ, abs_of_pos σ0]; ring]
    exact mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)
  have S : ∀ x : ℝ, σ * |x| = |σ * x| := fun x => by rw [abs_mul, abs_of_pos σ0]
  -- `σ·q ≈ p`
  have q1 : |σ * q - p| ≤ V / 2 ^ 47 := by
    have a := mul_le_mul_of_nonneg_left kq σ0.le
    rw [S, mul_add, mul_div_assoc'] at a
    have b := R p
    rw [abs_of_nonneg p0] at b
    have b2 : |p * (σ * r - 1)| ≤ V * (65 / 64) * (1 / 2 ^ 48) := by
      rw [abs_mul, abs_of_nonneg p0]; exact mul_le_mul hp (hr1.trans r1) (abs_nonneg _) (by positivity)
    have t := abs_add_le (σ * (q - p * r)) (p * (σ * r - 1))
    rw [show σ * (q - p * r) + p * (σ * r - 1) = σ * q - p by ring] at t
    linarith only [a, b, b2, t, τ2, hp, V0]
  have q2 : |σ * q| ≤ V * (33 / 32) := by have := abs_le_of_sub q1; rw [abs_of_nonneg p0] at this; linarith only [this, hp, V0]
  have Q : ∀ {x k : ℝ}, |x| ≤ σ * k → 0 ≤ k → |q * x| ≤ V * (33 / 32) * k := fun {x k} h k0 => by
    have : |q * x| ≤ |σ * q| * k := by
      rw [abs_mul, abs_mul, abs_of_pos σ0]
      refine (mul_le_mul_of_nonneg_left h (abs_nonneg q)).trans (le_of_eq (by ring))
    exact this.trans (mul_le_mul_of_nonneg_right q2 k0)
  -- `d ≈ σ - s`
  have s1 : |σ - s| ≤ σ * (1 / 2 ^ 51) := by rw [abs_sub_comm]; exact hs.trans (le_of_eq (by ring))
  have A1 : |A - s * s| ≤ σ * σ * (3 / 2 ^ 51) := by
    rw [hA, show σ * σ - s * s = (σ - s) * (2 * σ - (σ - s)) by ring, abs_mul]
    have a := abs_sub (2 * σ) (σ - s)
    rw [abs_of_pos (by linarith only [σ0] : 0 < 2 * σ)] at a
    refine (mul_le_mul s1 (show _ ≤ σ * 3 by linarith only [a, s1, σ0]) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hσσ : 0 < σ * σ := mul_pos σ0 σ0
  rw [hA] at k0
  have D0 : |d0| ≤ σ * σ * (4 / 2 ^ 51) := by have := abs_le_of_sub k0; rw [hA] at A1; linarith only [this, A1, hσσ]
  have D1 : |d0 * r| ≤ σ * (5 / 2 ^ 51) := by
    refine le_of_mul_le_mul_left ((R d0).trans ?_) σ0
    refine (mul_le_mul_of_nonneg_right D0 (by positivity)).trans ?_
    rw [show σ * (σ * (5 / 2 ^ 51)) = σ * σ * (5 / 2 ^ 51) by ring]; linarith only [hσσ]
  have D2 : |d0 * r - 2 * (σ - s)| ≤ σ * (1 / 2 ^ 92) := by
    refine le_of_mul_le_mul_left ?_ σ0
    rw [S, show σ * (d0 * r - 2 * (σ - s)) = (d0 - (σ * σ - s * s)) * (σ * r) + (σ * σ - s * s) * (σ * r - 1) - (σ - s) * (σ - s) by ring]
    have a1 := abs_sub ((d0 - (σ * σ - s * s)) * (σ * r) + (σ * σ - s * s) * (σ * r - 1)) ((σ - s) * (σ - s))
    have a2 := abs_add_le ((d0 - (σ * σ - s * s)) * (σ * r)) ((σ * σ - s * s) * (σ * r - 1))
    have b1 : |(d0 - (σ * σ - s * s)) * (σ * r)| ≤ σ * σ / 2 ^ 96 * (1 + 1 / 2 ^ 48) := by
      rw [abs_mul]; exact mul_le_mul k0 hr2 (abs_nonneg _) (by positivity)
    have b2 : |(σ * σ - s * s) * (σ * r - 1)| ≤ σ * σ * (3 / 2 ^ 51) * (1 / 2 ^ 48) := by
      rw [abs_mul]; rw [hA] at A1; exact mul_le_mul A1 (hr1.trans r1) (abs_nonneg _) (by positivity)
    have b3 : |(σ - s) * (σ - s)| ≤ σ * (1 / 2 ^ 51) * (σ * (1 / 2 ^ 51)) := by
      rw [abs_mul]; exact mul_le_mul s1 s1 (abs_nonneg _) (by positivity)
    rw [show σ * (1 / 2 ^ 51) * (σ * (1 / 2 ^ 51)) = σ * σ * (1 / 2 ^ 102) by ring] at b3
    rw [show σ * (σ * (1 / 2 ^ 92)) = σ * σ * (1 / 2 ^ 92) by ring]
    linarith only [a1, a2, b1, b2, b3, hσσ]
  have D3 : |d - (σ - s)| ≤ σ * (1 / 2 ^ 92) := by
    have a1 := abs_le_of_sub k1
    have a2 : |m * (1 / 2)| = |m| / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    rw [a2] at k2
    have a3 : |(m - d0 * r) * (1 / 2) + (d0 * r - 2 * (σ - s)) * (1 / 2)| ≤ |m - d0 * r| / 2 + |d0 * r - 2 * (σ - s)| / 2 := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    have a4 := abs_add_le (d - m * (1 / 2)) ((m - d0 * r) * (1 / 2) + (d0 * r - 2 * (σ - s)) * (1 / 2))
    rw [show d - m * (1 / 2) + ((m - d0 * r) * (1 / 2) + (d0 * r - 2 * (σ - s)) * (1 / 2)) = d - (σ - s) by ring] at a4
    linarith only [a1, a3, a4, k1, k2, D1, D2, τ3, σ0]
  have D4 : |d| ≤ σ * (2 / 2 ^ 51) := by have := abs_le_of_sub D3; linarith only [this, s1, σ0]
  -- the parts of the correction
  have E1 : |p - q * s| ≤ V / 2 ^ 46 := by
    have a := abs_sub (q * (σ - s)) (σ * q - p)
    rw [show q * (σ - s) - (σ * q - p) = p - q * s by ring] at a
    have := Q s1 (by positivity)
    linarith only [a, this, q1, V0]
  have E2 := abs_le_of_sub k3
  have E3 := abs_add_le e0 l
  have E4 := abs_le_of_sub k4
  have nV : 0 ≤ ν * V := by positivity
  have nV8 := mul_le_mul_of_nonneg_right n1 V0.le
  have w1b : |w1| ≤ ν * V + V / 2 ^ 45 := by linarith only [E1, E2, E3, E4, hl, hp, τ1, V0, nV8]
  have G1 : |-q * d| ≤ V * (33 / 32) * (2 / 2 ^ 51) := by rw [neg_mul, abs_neg]; exact Q D4 (by positivity)
  have G2 := abs_add_le (-q * d) w1
  have G3 : |q * (d - (σ - s))| ≤ V * (33 / 32) * (1 / 2 ^ 92) := Q D3 (by positivity)
  have X1 : |w3 - (p + l - σ * q)| ≤ 2 / 2 ^ 52 * (ν * V) + V / 2 ^ 89 := by
    have a1 := abs_sub ((w3 - (-q * d + w1)) + (w1 - (e0 + l)) + (e0 - (p - q * s))) (q * (d - (σ - s)))
    have a2 := abs_add_le ((w3 - (-q * d + w1)) + (w1 - (e0 + l))) (e0 - (p - q * s))
    have a3 := abs_add_le (w3 - (-q * d + w1)) (w1 - (e0 + l))
    rw [show w3 - (p + l - σ * q) = (w3 - (-q * d + w1)) + (w1 - (e0 + l)) + (e0 - (p - q * s)) - q * (d - (σ - s)) by ring]
    linarith only [a1, a2, a3, k3, k4, k5, E1, E2, E3, w1b, G1, G2, G3, hl, hp, τ1, V0, nV8]
  have W3 : |w3| ≤ ν * V + V / 2 ^ 44 := by
    have a := abs_le_of_sub k5
    linarith only [a, G1, G2, w1b, τ1, V0, nV8]
  -- together, times `σ`
  have C1 : |σ * c - w3 * (σ * r)| ≤ (1 + 1 / 2 ^ 47) / 2 ^ 52 * (ν * V + V / 2 ^ 44) + V / 2 ^ 300 := by
    have a := mul_le_mul_of_nonneg_left k6 σ0.le
    rw [S, mul_add, mul_div_assoc'] at a
    have b := R w3
    rw [show σ * (c - w3 * r) = σ * c - w3 * (σ * r) by ring] at a
    linarith only [a, b, W3, τ2, V0, nV]
  have C2 : |w3 * (σ * r - 1)| ≤ (ν * V + V / 2 ^ 44) * ρ := by
    rw [abs_mul]; exact mul_le_mul W3 hr1 (abs_nonneg _) (by positivity)
  have C3 : V / 2 ^ 44 * ρ ≤ V / 2 ^ 44 * (1 / 2 ^ 48) := mul_le_mul_of_nonneg_left r1 (by positivity)
  have C4 : ν * V * ρ ≤ ν * V * (1 / 2 ^ 48) := mul_le_mul_of_nonneg_left r1 nV
  have K : |σ * (q + c) - V| ≤ (ε + ν * (ρ + 4 / 2 ^ 52) + 1 / 2 ^ 87) * V := by
    have a1 := abs_add_le ((σ * c - w3 * (σ * r)) + w3 * (σ * r - 1) + (w3 - (p + l - σ * q))) (p + l - V)
    have a2 := abs_add_le ((σ * c - w3 * (σ * r)) + w3 * (σ * r - 1)) (w3 - (p + l - σ * q))
    have a3 := abs_add_le (σ * c - w3 * (σ * r)) (w3 * (σ * r - 1))
    rw [show σ * (q + c) - V = (σ * c - w3 * (σ * r)) + w3 * (σ * r - 1) + (w3 - (p + l - σ * q)) + (p + l - V) by ring]
    rw [show (ε + ν * (ρ + 4 / 2 ^ 52) + 1 / 2 ^ 87) * V = ε * V + ν * V * ρ + 4 / 2 ^ 52 * (ν * V) + 1 / 2 ^ 87 * V by ring]
    linarith only [a1, a2, a3, C1, C2, C3, X1, h1, V0, nV, nV8]
  have K2 : |σ * c| ≤ (ν + 1 / 2 ^ 43) * V := by
    have a1 := abs_add_le (σ * c - w3 * (σ * r)) (w3 * (σ * r - 1) + w3)
    rw [show σ * c - w3 * (σ * r) + (w3 * (σ * r - 1) + w3) = σ * c by ring] at a1
    have a2 := abs_add_le (w3 * (σ * r - 1)) w3
    rw [add_mul]
    linarith only [a1, a2, C1, C2, C3, C4, W3, V0, nV8]
  constructor
  · refine le_of_mul_le_mul_left ?_ σ0
    rw [S, show σ * (q + c - V / σ) = σ * (q + c) - V by field_simp,
      show σ * ((ε + ν * (ρ + 4 / 2 ^ 52) + 1 / 2 ^ 87) * (V / σ)) = (ε + ν * (ρ + 4 / 2 ^ 52) + 1 / 2 ^ 87) * V by field_simp]
    exact K
  · refine le_of_mul_le_mul_left ?_ σ0
    rw [S, show σ * ((ν + 1 / 2 ^ 43) * (V / σ)) = (ν + 1 / 2 ^ 43) * V by field_simp]
    exact K2

/-- The quotient as a residual sees it. -/
private theorem quo {σ s r q p : ℝ} (hσ : 1 ≤ σ) (hσ' : σ ≤ 2 ^ 270) (p0 : 1 / 2 ^ 92 ≤ p) (hs : |s - σ| ≤ σ / 2 ^ 51)
    (hr : |σ * r - 1| ≤ 1 / 2 ^ 48) (kq : |q - p * r| ≤ |p * r| / 2 ^ 52 + 1 / 2 ^ 700) :
    |p - q * s| ≤ p / 2 ^ 46 ∧ p / 2 ≤ σ * q ∧ σ * q ≤ 2 * p := by
  have σ0 : 0 < σ := by linarith only [hσ]
  have hp : 0 < p := lt_of_lt_of_le (by positivity) p0
  have τ : σ * (1 / 2 ^ 700) ≤ p / 2 ^ 300 := by
    refine (mul_le_mul_of_nonneg_right hσ' (by positivity)).trans (le_trans ?_ (div_le_div_of_nonneg_right p0 (by positivity)))
    norm_num
  have h2 : |σ * r| ≤ 1 + 1 / 2 ^ 48 := by have := abs_le_of_sub hr; rwa [abs_one] at this
  have a : |σ * q - p * (σ * r)| ≤ p * (1 + 1 / 2 ^ 48) / 2 ^ 52 + p / 2 ^ 300 := by
    have a := mul_le_mul_of_nonneg_left kq σ0.le
    rw [show σ * |q - p * r| = |σ * q - p * (σ * r)| by rw [← abs_of_pos σ0, ← abs_mul, abs_of_pos σ0]; congr 1; ring, mul_add,
      mul_div_assoc', show σ * |p * r| = p * |σ * r| by rw [abs_mul, abs_mul, abs_of_pos σ0, abs_of_pos hp]; ring] at a
    have := mul_le_mul_of_nonneg_left h2 hp.le
    linarith only [a, this, τ]
  have b : |p * (σ * r - 1)| ≤ p * (1 / 2 ^ 48) := by rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left hr hp.le
  have c : |σ * q - p| ≤ p * (3 / 2 ^ 49) := by
    have := abs_add_le (σ * q - p * (σ * r)) (p * (σ * r - 1))
    rw [show σ * q - p * (σ * r) + p * (σ * r - 1) = σ * q - p by ring] at this
    linarith only [this, a, b, hp]
  obtain ⟨c1, c2⟩ := abs_le.1 c
  refine ⟨?_, by linarith only [c1, hp], by linarith only [c2, hp]⟩
  have q0 : 0 < q := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos σ0.le (not_lt.1 h); linarith only [this, c1, hp]
  have d : |q * (σ - s)| ≤ p * (2 / 2 ^ 51) := by
    rw [abs_mul, abs_of_pos q0, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left hs q0.le
    rw [show q * (σ / 2 ^ 51) = σ * q / 2 ^ 51 by ring] at this
    linarith only [this, c2, hp]
  have := abs_sub (q * (σ - s)) (σ * q - p)
  rw [show q * (σ - s) - (σ * q - p) = p - q * s by ring] at this
  linarith only [this, c, d, hp]

/-- `c - x·y` in the mode, where that is small. -/
def rsEM (m : Mode) (x y c : Binary64) : Binary64 := ExecFloat.Binary.fma (-x) y c m

/-- `rootP` in the mode `m`, with FMA. -/
def rootPM (m : Mode) (A s r p l : Binary64) : Binary64 × Binary64 :=
  let q := ExecFloat.Binary.mul p r m
  let d := ExecFloat.Binary.mul (ExecFloat.Binary.mul (rsEM m s s A) r m) (d64 0x3fe0000000000000) m
  (q, ExecFloat.Binary.mul (ExecFloat.Binary.fma (-q) d (ExecFloat.Binary.add (rsEM m q s p) l m) m) r m)

private theorem half_ok : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel); exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem to700 {x y : ℝ} (h : |x - y| ≤ |y| / 2 ^ 52 + 1 / 2 ^ 1000) : |x - y| ≤ |y| / 2 ^ 52 + 1 / 2 ^ 700 := by
  have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  linarith only [h, this]

/-- The residual in the mode. -/
private theorem rsEM_spec (m : Mode) {x y c : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fc : Fin64 c)
    (hc0 : 1 / 2 ^ 500 ≤ val c) (hc1 : val c ≤ 2 ^ 600) (h : |val c - val x * val y| ≤ val c / 2 ^ 46) :
    Fin64 (rsEM m x y c) ∧ |val (rsEM m x y c) - (val c - val x * val y)| ≤ val c / 2 ^ 96 := by
  have c0 : 0 < val c := lt_of_lt_of_le (by positivity) hc0
  have t : (1 : ℝ) / 2 ^ 1000 ≤ val c / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hc0 (by positivity)); norm_num
  have e : val (-x) * val y + val c = val c - val x * val y := by rw [val_neg fx]; ring
  obtain ⟨f, k⟩ := opM_fma m (neg_fin fx) fy fc (by
    rw [e]
    have : (2 : ℝ) ^ 600 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [h, hc1, this, c0])
  rw [e] at k
  exact ⟨f, k.trans (by linarith only [h, t, c0])⟩

/-- **The pair over the root, in any mode.** -/
theorem rootPM_spec (m : Mode) {A s r p l : Binary64} {σ V ε ν ρ : ℝ} (hP : Pr p l V ε ν) (fA : Fin64 A) (fs : Fin64 s) (fr : Fin64 r)
    (hσ : 1 ≤ σ) (hσ' : σ ≤ 2 ^ 270) (hA : val A = σ * σ) (hV : 1 / 2 ^ 90 ≤ V) (hV' : V ≤ 33 / 32 * 2 ^ 20) (e1 : ε ≤ 1 / 2 ^ 50) (n0 : 0 ≤ ν)
    (n1 : ν ≤ 1 / 2 ^ 8) (r1 : ρ ≤ 1 / 2 ^ 48) (hs : |val s - σ| ≤ σ / 2 ^ 51) (hr : |val r - 1 / σ| ≤ ρ / σ) :
    Pr (rootPM m A s r p l).1 (rootPM m A s r p l).2 (V / σ) (ε + ν * (ρ + 4 / 2 ^ 52) + 1 / 2 ^ 87) (ν + 1 / 2 ^ 43) := by
  obtain ⟨f2, v2⟩ := half_ok
  have σ0 : 0 < σ := by linarith only [hσ]
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have c1 := mul_le_mul_of_nonneg_right e1 V0.le
  have c2 := mul_le_mul_of_nonneg_right n1 V0.le
  have hl2 := hP.lo.trans c2
  have hp0 : V * (31 / 32) ≤ val p := by
    linarith only [(abs_le.1 hP.err).1, (abs_le.1 hl2).2, c1, V0]
  have hp1 : val p ≤ V * (33 / 32) := by
    linarith only [(abs_le.1 hP.err).2, (abs_le.1 hl2).1, c1, V0]
  have p0 : 0 < val p := by linarith only [hp0, V0]
  have hr1 : |σ * val r - 1| ≤ 1 / 2 ^ 48 := by
    have := mul_le_mul_of_nonneg_left hr σ0.le
    rw [← abs_of_pos σ0, ← abs_mul, abs_of_pos σ0, mul_sub, mul_one_div_cancel σ0.ne', mul_div_cancel₀ _ σ0.ne'] at this
    exact this.trans r1
  have r2 : |val r| ≤ 2 := by
    have a : σ * |val r| ≤ σ * 2 := by
      rw [← abs_of_pos σ0, ← abs_mul, abs_of_pos σ0]
      have := abs_le_of_sub hr1; rw [abs_one] at this; linarith only [this, hσ]
    exact le_of_mul_le_mul_left a σ0
  have s0 : σ / 2 ≤ val s := by linarith only [(abs_le.1 hs).1, σ0]
  have s1 : val s ≤ 2 * σ := by linarith only [(abs_le.1 hs).2, σ0]
  have B : (2 : ℝ) ^ 541 * 64 ≤ 2 ^ 600 := by norm_num
  have B1 : (2 : ℝ) ^ 600 * 64 ≤ 2 ^ 1000 := by norm_num
  have σσ : σ * σ ≤ 2 ^ 540 := (mul_le_mul hσ' hσ' σ0.le (by positivity)).trans (by norm_num)
  have σσ1 : 1 ≤ σ * σ := by rw [← one_mul (1 : ℝ)]; exact mul_le_mul hσ hσ (by norm_num) σ0.le
  -- the quotient
  have pr : |val p * val r| ≤ 2 ^ 30 := by
    rw [abs_mul, abs_of_pos p0]; exact (mul_le_mul hp1 r2 (abs_nonneg _) (by positivity)).trans (by linarith only [hV', V0])
  obtain ⟨fq, kq⟩ := opM_mul m hP.fp fr (pr.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have kq := to700 kq
  obtain ⟨x1, x2, x3⟩ := quo hσ hσ' (by linarith only [hp0, hV]) hs hr1 kq
  set Q := ExecFloat.Binary.mul p r m with hQ
  have q0 : 0 < val Q := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos σ0.le (not_lt.1 h); linarith only [this, x2, p0]
  have q1 : val Q ≤ 2 ^ 22 := by
    have := mul_le_mul_of_nonneg_right hσ q0.le
    linarith only [this, x3, hp1, hV', V0]
  -- the root's residual
  have h0 : |val A - val s * val s| ≤ val A / 2 ^ 46 := by
    rw [hA, show σ * σ - val s * val s = (σ - val s) * (σ + val s) by ring, abs_mul, abs_sub_comm,
      abs_of_pos (by linarith only [s0, σ0] : 0 < σ + val s)]
    refine (mul_le_mul hs (show _ ≤ 3 * σ by linarith only [s1]) (by linarith only [s0, σ0]) (by positivity)).trans ?_
    linarith only [σσ1]
  obtain ⟨f3, k0⟩ := rsEM_spec m fs fs fA (by rw [hA]; exact le_trans (by norm_num) σσ1)
    (by rw [hA]; linarith only [σσ, B]) h0
  set D0 := rsEM m s s A
  have d0b : |val D0| ≤ σ * σ := by
    have := abs_le_of_sub k0; rw [hA] at this h0; linarith only [this, h0, σσ1]
  have mb : |val D0 * val r| ≤ 2 ^ 541 := by
    rw [abs_mul]; exact (mul_le_mul d0b r2 (abs_nonneg _) (by linarith only [σσ1])).trans (by linarith only [σσ])
  obtain ⟨f4, k1⟩ := opM_mul m f3 fr (mb.trans (by linarith only [B, B1]))
  have k1 := to700 k1
  have mb1 := abs_le_of_sub k1
  set D1 := ExecFloat.Binary.mul D0 r m
  have hb : |val D1 * val (d64 0x3fe0000000000000)| ≤ 2 ^ 542 := by
    rw [v2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (1 : ℝ) / 2 ^ 700 ≤ 2 ^ 541 := by norm_num
    linarith only [mb, mb1, this]
  obtain ⟨f5, k2⟩ := opM_mul m f4 f2 (hb.trans (by linarith only [B, B1]))
  have k2 := to700 k2
  have db := abs_le_of_sub k2
  rw [v2] at k2
  set D := ExecFloat.Binary.mul D1 (d64 0x3fe0000000000000) m
  -- the quotient's
  obtain ⟨f6, k3⟩ := rsEM_spec m fq fs hP.fp (le_trans (by norm_num) (show 1 / 2 ^ 91 ≤ val p by linarith only [hp0, hV]))
    (by linarith only [hp1, hV', V0, B]) x1
  set E0 := rsEM m Q s p
  have e0b : |val E0| ≤ 2 ^ 21 := by
    have := abs_le_of_sub k3; linarith only [this, x1, hp1, hV', p0]
  have s2 := abs_add_le (val E0) (val l)
  have B2 : (2 : ℝ) ^ 30 ≤ 2 ^ 600 := by norm_num
  obtain ⟨f7, k4⟩ := opM_add m f6 hP.fq (by linarith only [s2, e0b, hl2, hV', B1, B2])
  have k4 := to700 k4
  have w1b := abs_le_of_sub k4
  have t7 : (1 : ℝ) / 2 ^ 700 ≤ 1 := by norm_num
  set W1 := ExecFloat.Binary.add E0 l m
  have qd : |val (-Q) * val D| ≤ 2 ^ 565 := by
    rw [val_neg fq, abs_mul, abs_neg, abs_of_pos q0]
    refine (mul_le_mul q1 (show _ ≤ (2 : ℝ) ^ 543 by linarith only [db, hb, t7, (by norm_num : (1 : ℝ) ≤ 2 ^ 541)]) (abs_nonneg _) (by positivity)).trans
      (by norm_num)
  have B4 : (2 : ℝ) ^ 565 * 64 ≤ 2 ^ 600 := by norm_num
  have w1c : |val W1| ≤ 2 ^ 30 := by linarith only [w1b, s2, e0b, hl2, hV', t7]
  have s3 := abs_add_le (val (-Q) * val D) (val W1)
  obtain ⟨f8, k5⟩ := opM_fma m (neg_fin fq) f5 f7 (s3.trans (by linarith only [qd, w1c, B4, B2, B1]))
  have k5 := to700 k5
  have k5' := abs_le_of_sub k5
  set W3 := ExecFloat.Binary.fma (-Q) D W1 m
  have w3b : |val W3| ≤ 2 ^ 600 := by
    linarith only [k5', s3, qd, w1c, B4, t7, (by norm_num : (2 : ℝ) ^ 30 * 64 ≤ 2 ^ 600)]
  obtain ⟨f9, k6⟩ := opM_mul m f8 fr (by
    rw [abs_mul]; exact (mul_le_mul w3b r2 (abs_nonneg _) (by positivity)).trans (by norm_num))
  have k6 := to700 k6
  rw [val_neg fq] at k5
  obtain ⟨r3, r4⟩ := realR hσ hσ' hA hV hP.err hP.lo e1 n0 n1 r1 hs hr kq k0 k1 k2 k3 k4
    (k5.trans (by have := abs_nonneg (-val Q * val D); linarith only [this])) k6
  exact ⟨fq, f9, r3, r4⟩

end Mathri.Special.BesselI.F64
