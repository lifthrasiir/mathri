/-
The reduction of `Mathri.Atanpi.F64.AnyMode.QuickFn` in every rounding mode: `w` next to `a²` below `1/2` and
exactly `(1 - a)/2` from there (`qkW_lo`, `qkW_hi`), and the root `m0` of `2·(1 - a)` with its correction
`ml0`, whose sum is within `2^-90` of the root (`qk_sqrt`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.QuickFn
public import Mathri.Atanpi.F64.ArcKer
import Mathri.Atanpi.F64.ArcSpec
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.P0.SqRed
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.F64.ModeAbs
import Mathri.F64.ModeDD
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDiv
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem big4 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `w` below `1/2`. -/
theorem qkW_lo (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 55 ≤ val a) (h1 : val a < 1 / 2) :
    ArcNear (qkW m a) (val a) 1 ∧ 0 < val (qkW m a) := by
  have hlo := (arc_lo_iff fa).2 h1
  have e : qkW m a = ExecFloat.Binary.mul a a m := by unfold qkW; rw [hlo]; rfl
  have p0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have h2 : val a * val a ≤ 1 / 2 ^ 2 := by
    have := mul_le_mul h1.le h1.le p0.le (by norm_num); linarith only [this]
  have h3 : 1 / 2 ^ 110 ≤ val a * val a := by
    have := mul_le_mul h0 h0 (by positivity) p0.le; refine le_trans (le_of_eq ?_) this; norm_num
  obtain ⟨f, v⟩ := mulM_spec m fa fa (by
    rw [abs_of_pos (mul_pos p0 p0)]; linarith only [h2, big4])
  have g1 : OnGrid ((1 : ℝ) / 2 ^ 110) := by
    have := onGrid_of_int 1 (-110) (by norm_num) (by norm_num); convert this using 1; norm_num
  have g2 : OnGrid ((1 : ℝ) / 2 ^ 2) := by
    have := onGrid_of_int 1 (-2) (by norm_num) (by norm_num); convert this using 1; norm_num
  have b := roundAtM_between m g1 g2 h3 h2
  have r := roundAtM_abs m (j := 2) (by norm_num) (z := val a * val a)
    (by rw [abs_of_pos (mul_pos p0 p0)]; exact h2)
  rw [← v] at b r
  rw [e]
  have w0 : 0 < val (ExecFloat.Binary.mul a a m) := lt_of_lt_of_le (by positivity) b.1
  refine ⟨⟨f, p0, h1.le, by norm_num, le_rfl, r.trans ?_, w0.le, b.2.trans (by norm_num)⟩, w0⟩
  norm_num

/-- `1 - a` is exact from `1/2` up. -/
private theorem oma_ex (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    Fin64 (qkOma m a) ∧ val (qkOma m a) = 1 - val a := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have g := sterbenz (onGrid_val f1) (onGrid_val fa) (by rw [v1]; linarith only [h0])
    (by rw [v1]; linarith only [h1])
  have g' : OnGrid (val (d64 wOne64) - val a) := by rw [← g]; exact onGrid_roundAt _
  obtain ⟨f, v⟩ := subM_exact m f1 fa (by
    rw [v1, abs_of_pos (by linarith only [h1])]; linarith only [h0, big4]) g'
  rw [v1] at v
  exact ⟨f, v⟩

/-- `w` from `1/2` up: exact. -/
theorem qkW_hi (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    ArcNear (qkW m a) √((1 - val a) / 2) 0 ∧ 0 < val (qkW m a) := by
  have hlo : rkLo a = false := Bool.eq_false_iff.2 fun h => absurd ((arc_lo_iff fa).1 h) (not_lt.2 h0)
  have e : qkW m a = ExecFloat.Binary.mul (qkOma m a) (d64 wHalf64) m := by unfold qkW; rw [hlo]; rfl
  obtain ⟨fo, vo⟩ := oma_ex m fa h0 h1
  obtain ⟨fh, vh⟩ := sq_half
  have vh' : val (d64 wHalf64) = 1 / 2 := vh
  obtain ⟨fw, ew, -⟩ := sq_wB fa h0 h1
  have g : OnGrid (val (qkOma m a) * val (d64 wHalf64)) := by
    rw [vo, vh', show (1 - val a) * (1 / 2) = (1 - val a) / 2 by ring, ← ew]; exact onGrid_val fw
  obtain ⟨f, v⟩ := mulM_exact m fo fh (by
    rw [vo, show val (d64 Mathri.Atan.wHalf64) = 1 / 2 from vh, abs_of_pos (by linarith only [h1])]
    linarith only [h0, big4]) g
  have v' : val (ExecFloat.Binary.mul (qkOma m a) (d64 wHalf64) m) = (1 - val a) / 2 := by
    refine v.trans ?_; rw [vo, show val (d64 Mathri.Atan.wHalf64) = 1 / 2 from vh]; ring
  obtain ⟨z0, z1, zz, -⟩ := arc_hi_z h0 h1
  rw [e]
  refine ⟨⟨f, z0, z1, le_rfl, by norm_num, ?_, ?_, ?_⟩, ?_⟩
  · rw [v', zz]; norm_num [div_eq_mul_inv]
  · rw [v']; linarith only [h1]
  · rw [v']; linarith only [h0]
  · rw [v']; linarith only [h1]

/-! ## The square root -/

/-- **The correction on real numbers**, over the root `M`: `a = m0/M`, `d = (q - m0²)/q`, `g = (0.5/q)·q`. -/
private theorem root_real {a d g k l t : ℝ} (ht : t ≤ 1 / 2 ^ 200)
    (ea : |a - 1| ≤ 1 / 2 ^ 52 + t) (ed : |d - (1 - a * a)| ≤ |1 - a * a| / 2 ^ 52 + t)
    (eg : |g - 1 / 2| ≤ 1 / 2 ^ 53 + t) (ek : |k - a * g| ≤ |a * g| / 2 ^ 52 + t)
    (el : |l - d * k| ≤ |d * k| / 2 ^ 52 + t) :
    |a + l - 1| ≤ 1 / 2 ^ 92 ∧ |l| ≤ 1001 / 1000 / 2 ^ 52 := by
  obtain ⟨x, hx⟩ : ∃ x, x = a - 1 := ⟨_, rfl⟩
  have ha : a = 1 + x := by rw [hx]; ring
  rw [← hx] at ea
  have ea' : |x| ≤ 10001 / 10000 / 2 ^ 52 := by linarith only [ea, ht]
  have xx := pm ea' ea'
  have b0 : 1 - a * a = -(2 * x + x * x) := by rw [ha]; ring
  have b1 : |1 - a * a| ≤ 20003 / 10000 / 2 ^ 52 := by
    rw [b0, abs_neg]
    have := abs_add_le (2 * x) (x * x)
    rw [abs_mul 2 x, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    linarith only [this, ea', xx]
  have b2 : |d - (1 - a * a)| ≤ 3 / 2 ^ 104 := by linarith only [ed, b1, ht]
  have b3 : |d| ≤ 20004 / 10000 / 2 ^ 52 := by
    have := abs_le_of_sub b2; linarith only [this, b1]
  -- `k` next to `1/2`
  have g1 : |g| ≤ 51 / 100 := by
    have := abs_le_of_sub eg
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith only [this, ht]
  have g2 := pm ea' g1
  have g3 : |a * g - 1 / 2| ≤ 2 / 2 ^ 52 := by
    rw [show a * g - 1 / 2 = (g - 1 / 2) + x * g by rw [ha]; ring]
    have := abs_add_le (g - 1 / 2) (x * g)
    linarith only [this, eg, g2, ht]
  have g4 : |a * g| ≤ 51 / 100 := by
    have := abs_le_of_sub g3
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith only [this]
  have k1 : |k - 1 / 2| ≤ 3 / 2 ^ 52 := by
    have := abs_sub_le k (a * g) (1 / 2); linarith only [this, ek, g3, g4, ht]
  have k2 := pm b3 k1
  have k3 : |d * k| ≤ 10003 / 10000 / 2 ^ 52 := by
    rw [show d * k = d * (k - 1 / 2) + d * (1 / 2) by ring]
    have := abs_add_le (d * (k - 1 / 2)) (d * (1 / 2))
    rw [abs_mul d (1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith only [this, k2, b3]
  constructor
  · have e : a + l - 1 = (l - d * k) + d * (k - 1 / 2) + (d - (1 - a * a)) * (1 / 2) - x * x / 2 := by
      rw [ha]; ring
    rw [e]
    have c1 := abs_sub ((l - d * k) + d * (k - 1 / 2) + (d - (1 - a * a)) * (1 / 2)) (x * x / 2)
    have c2 := abs_add_three (l - d * k) (d * (k - 1 / 2)) ((d - (1 - a * a)) * (1 / 2))
    rw [abs_mul (d - (1 - a * a)) (1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at c2
    rw [abs_div (x * x) 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at c1
    linarith only [c1, c2, el, k2, k3, b2, xx, ht]
  · have := abs_le_of_sub el
    linarith only [this, k3, ht]

/-- `x/c` against `z/c`. -/
private theorem div_err {x z c : ℝ} (hc : 0 < c) (h : |x - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1000)
    (hl : 1 / 2 ^ 100 ≤ c) : |x / c - z / c| ≤ |z / c| / 2 ^ 52 + 1 / 2 ^ 900 := by
  rw [← sub_div, abs_div, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  have e : (|z| / c / 2 ^ 52 + 1 / 2 ^ 900) * c = |z| / 2 ^ 52 + 1 / 2 ^ 900 * c := by field_simp
  rw [e]
  have k := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 1 / 2 ^ 900 by positivity)
  have k' : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 900 * (1 / 2 ^ 100) := by norm_num
  linarith only [h, k, k']

/-- `x·c` against `z·c`. -/
private theorem mul_err' {x z c : ℝ} (hc : 0 < c) (h : |x - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1000)
    (hu : c ≤ 1) : |x * c - z * c| ≤ |z * c| / 2 ^ 52 + 1 / 2 ^ 900 := by
  rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hc]
  have k := mul_le_mul_of_nonneg_right h hc.le
  have k1 := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 1 / 2 ^ 1000 by positivity)
  have k2 : (1 : ℝ) / 2 ^ 1000 * 1 ≤ 1 / 2 ^ 900 := by norm_num
  have e : (|z| / 2 ^ 52 + 1 / 2 ^ 1000) * c = |z| * c / 2 ^ 52 + 1 / 2 ^ 1000 * c := by ring
  linarith only [k, k1, k2, e]

/-- **The square root** from `1/2` up, with its correction. -/
theorem qk_sqrt (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    Fin64 (qkM m a) ∧ Fin64 (qkMl m a) ∧
      |val (qkM m a) + val (qkMl m a) - √(2 * (1 - val a))| ≤ √(2 * (1 - val a)) / 2 ^ 92 ∧
      |val (qkMl m a)| ≤ √(2 * (1 - val a)) * (1001 / 1000 / 2 ^ 52) ∧
      1 / 2 ^ 27 ≤ √(2 * (1 - val a)) ∧ √(2 * (1 - val a)) ≤ 1 := by
  obtain ⟨fo, vo⟩ := oma_ex m fa h0 h1
  obtain ⟨-, -, h54⟩ := sq_wB fa h0 h1
  obtain ⟨fh, vh⟩ := sq_half
  have vh' : val (d64 wHalf64) = 1 / 2 := vh
  obtain ⟨fq, vq⟩ := addM_exact m fo fo (by
    rw [vo, abs_of_pos (by linarith only [h1])]; linarith only [h0, big4])
    (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fo))
  change Fin64 (qkQ m a) at fq
  change val (qkQ m a) = _ at vq
  rw [vo, ← two_mul] at vq
  have hml : qkMl m a = ExecFloat.Binary.mul (ExecFloat.Binary.fma (-qkM m a) (qkM m a) (qkQ m a) m)
    (ExecFloat.Binary.mul (qkM m a) (ExecFloat.Binary.div (d64 wHalf64) (qkQ m a) m) m) m := rfl
  have hQ0 : 1 / 2 ^ 53 ≤ 2 * (1 - val a) := by linarith only [h54]
  have hQ1 : 2 * (1 - val a) ≤ 1 := by linarith only [h0]
  generalize 2 * (1 - val a) = Q at *
  have hQp : 0 < Q := lt_of_lt_of_le (by positivity) hQ0
  have hmm : Fin64 (qkM m a) ∧ |val (qkM m a) - √(val (qkQ m a))| ≤ 2 * u * |√(val (qkQ m a))| + 2 * η :=
    sqrtM_err m fq (by rw [vq]; exact hQp.le)
  generalize qkM m a = r at *
  generalize qkQ m a = q at *
  obtain ⟨fr, er⟩ := hmm
  rw [vq] at er
  have hMM : √Q * √Q = Q := Real.mul_self_sqrt hQp.le
  have hM1 : √Q ≤ 1 := Real.sqrt_le_one.2 hQ1
  have hMl : 1 / 2 ^ 27 ≤ √Q := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hQ0)
  generalize √Q = M at *
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hMl
  replace er := am_weaken er
  rw [abs_of_pos hM0] at er
  have br : |val r| ≤ 2 := by
    have := abs_le_of_sub er
    rw [abs_of_pos hM0] at this
    linarith only [this, hM1, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 by norm_num]
  have bq : |val q| ≤ 1 := by rw [vq, abs_of_pos hQp]; exact hQ1
  obtain ⟨fd, ed, bd⟩ := rm_fma m (neg_fin fr) fr fq (A := 2) (by rw [val_neg fr, abs_neg]; exact br)
    br bq (by norm_num)
  rw [val_neg fr, vq, show -val r * val r + Q = Q - val r * val r by ring] at ed
  have bhq : 1 / 2 / Q ≤ 2 ^ 52 := by rw [div_le_iff₀ hQp]; linarith only [hQ0]
  have phq : 0 < 1 / 2 / Q := by positivity
  obtain ⟨fg, eg⟩ := divM_err m fh fq (by rw [vq]; exact hQp.ne') (by
    rw [vh, vq, abs_of_pos phq]
    refine bhq.trans ?_
    rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  rw [vh, vq] at eg
  change Fin64 (ExecFloat.Binary.div (d64 wHalf64) q m) at fg
  change |val (ExecFloat.Binary.div (d64 wHalf64) q m) - _| ≤ _ at eg
  rw [hml]
  clear hml
  generalize ExecFloat.Binary.fma (-r) r q m = d at *
  generalize ExecFloat.Binary.div (d64 wHalf64) q m = g at *
  have bg : |val g| ≤ 2 ^ 54 := by
    have := abs_le_of_sub (am_weaken eg)
    rw [abs_of_pos phq] at this
    linarith only [this, bhq, show (1 : ℝ) / 2 ^ 1000 ≤ 1 by norm_num]
  obtain ⟨fk, ek, bk⟩ := rm_mul m fr fg br bg (by norm_num)
  obtain ⟨fl, el, -⟩ := rm_mul m fd fk bd bk (by norm_num)
  generalize ExecFloat.Binary.mul r g m = k at *
  generalize ExecFloat.Binary.mul d k m = l at *
  have t100 : (1 : ℝ) / 2 ^ 100 ≤ M := le_trans (by norm_num) hMl
  have q100 : (1 : ℝ) / 2 ^ 100 ≤ Q := le_trans (by norm_num) hQ0
  have s1 := div_err hM0 (by rw [abs_of_pos hM0]; exact er) t100
  have s2 := div_err hQp (am_weaken ed) q100
  have s3 := mul_err' hQp (am_weaken eg) hQ1
  have s4 := mul_err' hM0 (am_weaken ek) hM1
  have s5 := div_err hM0 (am_weaken el) t100
  have m1 : M / M = 1 := div_self hM0.ne'
  have m2 : (Q - val r * val r) / Q = 1 - val r / M * (val r / M) := by
    rw [← hMM]; field_simp
  have m3 : 1 / 2 / Q * Q = 1 / 2 := by field_simp
  have m4 : val r * val g * M = val r / M * (val g * Q) := by rw [← hMM]; field_simp
  have m5 : val d * val k / M = val d / Q * (val k * M) := by rw [← hMM]; field_simp
  rw [m1] at s1
  rw [m2] at s2
  rw [m3] at s3
  rw [m4] at s4
  rw [m5] at s5
  rw [abs_one] at s1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at s3
  obtain ⟨r1, r2⟩ := root_real (t := 1 / 2 ^ 900) (by norm_num) s1 s2
    (by linarith only [s3]) s4 s5
  refine ⟨fr, fl, ?_, ?_, hMl, hM1⟩
  · rw [show val r + val l - M = (val r / M + val l / M - 1) * M by field_simp, abs_mul, abs_of_pos hM0]
    have := mul_le_mul_of_nonneg_right r1 hM0.le
    linarith only [this]
  · rw [show val l = val l / M * M by field_simp, abs_mul, abs_of_pos hM0]
    have := mul_le_mul_of_nonneg_right r2 hM0.le
    linarith only [this]

end Mathri.Atanpi.F64.AnyMode
