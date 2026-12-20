/-
`x²` as `Xh + Xl` in every rounding mode, without FMA (`Mathri.Erfc.c64Sq`): `xh` the top 26 bits
of `x`, `Xh = xh²` exactly (a multiple of `2^-54`), `Xl = (2xh)·xl + xl²` within `2^-72·x²` (`c64Sq_spec`).
-/
module

public import Mathri.Erfc.F64.Fn
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.NoFma (onGrid_mul_split)

set_option exponentiation.threshold 2000

/-- The error of `Xl`, on reals: `a ≈ 2h`, `p ≈ a·d`, `q ≈ d²`, `X ≈ p + q`. -/
private theorem sq_err {t h d a p q X uu e : ℝ} (ht : 1 / 4 ≤ t) (hh : |h| ≤ t) (hd : |d| ≤ t / 2 ^ 25)
    (hu : uu = 1 / 9007199254740992) (he : e ≤ 1 / 2 ^ 200)
    (ha : |a - (h + h)| ≤ 2 * uu * |h + h| + 2 * e) (hp : |p - a * d| ≤ 2 * uu * |a * d| + 2 * e)
    (hq : |q - d * d| ≤ 2 * uu * |d * d| + 2 * e) (hX : |X - (p + q)| ≤ 2 * uu * |p + q| + 2 * e) :
    |X - (2 * h * d + d * d)| ≤ t * t / 2 ^ 72 ∧ |X| ≤ t * t / 2 ^ 22 := by
  subst hu
  have t0 : 0 ≤ t := by linarith only [ht]
  have tt : 1 / 16 ≤ t * t := by nlinarith only [ht]
  have hd0 := abs_nonneg d
  have hhh : |h + h| ≤ 2 * t := by rw [← two_mul, abs_mul]; norm_num; exact hh
  have ea : |a - (h + h)| ≤ t / 2 ^ 50 := by linarith only [ha, hhh, he, ht]
  have aa : |a| ≤ 3 * t := by
    have := abs_sub_abs_le_abs_sub a (h + h); linarith only [this, ea, hhh, t0]
  -- `|a·d - 2h·d| ≤ t²/2^75`
  have e1 : |a * d - (h + h) * d| ≤ t * t / 2 ^ 75 := by
    rw [← sub_mul, abs_mul]
    calc _ ≤ t / 2 ^ 50 * (t / 2 ^ 25) := mul_le_mul ea hd hd0 (by positivity)
      _ = t * t / 2 ^ 75 := by ring
  have ad : |a * d| ≤ 3 * (t * t) / 2 ^ 25 := by
    rw [abs_mul]
    calc _ ≤ 3 * t * (t / 2 ^ 25) := mul_le_mul aa hd hd0 (by positivity)
      _ = 3 * (t * t) / 2 ^ 25 := by ring
  have dd : |d * d| ≤ t * t / 2 ^ 50 := by
    rw [abs_mul]
    calc _ ≤ t / 2 ^ 25 * (t / 2 ^ 25) := mul_le_mul hd hd hd0 (by positivity)
      _ = t * t / 2 ^ 50 := by ring
  have ep : |p - a * d| ≤ t * t / 2 ^ 75 := by
    have : 2 * (1 / 9007199254740992) * |a * d| ≤ 6 * (t * t) / 2 ^ 78 := by
      have := mul_le_mul_of_nonneg_left ad (by norm_num : (0 : ℝ) ≤ 2 * (1 / 9007199254740992)); linarith only [this]
    linarith only [hp, this, he, tt]
  have eq : |q - d * d| ≤ t * t / 2 ^ 100 := by
    have : 2 * (1 / 9007199254740992) * |d * d| ≤ t * t / 2 ^ 102 := by
      have := mul_le_mul_of_nonneg_left dd (by norm_num : (0 : ℝ) ≤ 2 * (1 / 9007199254740992)); linarith only [this]
    linarith only [hq, this, he, tt]
  have pq : |p + q| ≤ t * t / 2 ^ 23 := by
    have a1 := abs_add_le p q
    have a2 := abs_sub_abs_le_abs_sub p (a * d)
    have a3 := abs_sub_abs_le_abs_sub q (d * d)
    linarith only [a1, a2, a3, ep, eq, ad, dd, tt]
  have eX : |X - (p + q)| ≤ t * t / 2 ^ 74 := by
    have : 2 * (1 / 9007199254740992) * |p + q| ≤ t * t / 2 ^ 75 := by
      have := mul_le_mul_of_nonneg_left pq (by norm_num : (0 : ℝ) ≤ 2 * (1 / 9007199254740992)); linarith only [this]
    linarith only [hX, this, he, tt]
  have k : X - (2 * h * d + d * d) =
      (X - (p + q)) + (p - a * d) + (q - d * d) + (a * d - (h + h) * d) := by ring
  constructor
  · rw [k]
    have b1 := abs_add_le ((X - (p + q)) + (p - a * d) + (q - d * d)) (a * d - (h + h) * d)
    have b2 := abs_add_le ((X - (p + q)) + (p - a * d)) (q - d * d)
    have b3 := abs_add_le (X - (p + q)) (p - a * d)
    linarith only [b1, b2, b3, eX, ep, eq, e1, tt]
  · have := abs_sub_abs_le_abs_sub X (p + q)
    linarith only [this, eX, pq, tt]

/-- **`x²` as `Xh + Xl`**, for `7/16 ≤ |x| ≤ 28`. -/
theorem c64Sq_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h1 : 7 / 16 ≤ |val x|)
    (h2 : |val x| ≤ 28) :
    Fin64 (c64Sq m x).1 ∧ Fin64 (c64Sq m x).2 ∧ 3 / 16 ≤ val (c64Sq m x).1 ∧
      val (c64Sq m x).1 ≤ 784 ∧ NoFma.IsMul (-54) (val (c64Sq m x).1) ∧
      |val (c64Sq m x).1 + val (c64Sq m x).2 - val x ^ 2| ≤ val x ^ 2 / 2 ^ 72 ∧
      |val (c64Sq m x).2| ≤ val x ^ 2 / 2 ^ 22 := by
  have hx0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x| :=
    le_trans (by norm_num) h1
  obtain ⟨fh, ⟨M, e, hv, hM, he⟩, hg, hd, hle⟩ := NoFma.hi_spec fx (Or.inr hx0) 27 ⟨by norm_num, by norm_num⟩
  set xh := NoFma.hi x 27 with hxh
  norm_num at hd
  have hxh0 : 1 / 4 ≤ |val xh| := by
    have := abs_sub_abs_le_abs_sub (val x) (val xh)
    have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 33554432)
    linarith only [this, hd, h1, abs_sub_abs_le_abs_sub (val x) (val xh)]
  -- `xl = x - xh`, exactly
  obtain ⟨fl, vl⟩ := subM_exact (m := m) fx fh
    ((abs_sub _ _).trans (by
      have : (28 : ℝ) + 28 ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [h2, hle, this])) hg
  -- `Xh = xh²`, exactly
  have h500 : (2 : ℝ) ^ (-500 : ℤ) ≤ |val xh| := le_trans (by norm_num) hxh0
  obtain ⟨fX, vX⟩ := mulM_exact (m := m) fh fh
    (by rw [abs_mul]; nlinarith only [hle, h2, abs_nonneg (val xh),
      (by norm_num : (28 : ℝ) * 28 ≤ 2 ^ (1023 : ℤ))])
    (onGrid_mul_split hv hv (hM.trans (by norm_num)) hM h500 h500)
  unfold c64Sq
  dsimp only [add64M, sub64M, mul64M]
  rw [← hxh]
  set xl := ExecFloat.Binary.sub x xh m
  -- the rest, by rounding errors
  have hxl : |val xl| ≤ 1 := by
    rw [vl]; have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 33554432)
    linarith only [hd, this]
  obtain ⟨fa, ea, ba⟩ := rm_add (m := m) fh fh (le_trans hle h2) (le_trans hle h2) (by norm_num)
  set a := ExecFloat.Binary.add xh xh m
  obtain ⟨fp, ep, bp⟩ := rm_mul (m := m) fa fl ba hxl (by norm_num)
  set p := ExecFloat.Binary.mul a xl m
  obtain ⟨fq, eq, bq⟩ := rm_mul (m := m) fl fl hxl hxl (by norm_num)
  set q := ExecFloat.Binary.mul xl xl m
  obtain ⟨fXl, eXl, -⟩ := rm_add (m := m) fp fq bp bq (by norm_num)
  have hdt : |val x - val xh| ≤ |val x| / 2 ^ 25 := by
    have : (1 : ℝ) / 33554432 * |val x| = |val x| / 2 ^ 25 := by ring
    linarith only [hd, this]
  obtain ⟨E1, E2⟩ := sq_err (t := |val x|) (h := val xh) (d := val xl) (by linarith only [h1]) hle
    (by rw [vl]; exact hdt) u_eq η_le ea ep eq eXl
  have hsq : |val x| * |val x| = val x ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
  have hxx : val x ^ 2 = val xh * val xh + (2 * val xh * val xl + val xl * val xl) := by
    rw [vl]; ring
  have hxh2 : val xh * val xh ≤ 784 := by nlinarith only [hle, h2, abs_nonneg (val xh), abs_mul_abs_self (val xh)]
  have hm : NoFma.IsMul (-27) (val xh) :=
    NoFma.isMul_split (E := -2) hv hM (le_trans (by norm_num) hxh0) (by norm_num)
  refine ⟨fX, fXl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vX]
    have : (1 / 4 : ℝ) * (1 / 4) ≤ |val xh| * |val xh| :=
      mul_le_mul hxh0 hxh0 (by norm_num) (abs_nonneg _)
    rw [abs_mul_abs_self] at this
    -- `xh ≥ x(1 - 2^-25)`, `x² ≥ 49/256`
    have hb : 7 / 16 * (1 - 1 / 2 ^ 25) ≤ |val xh| := by
      have := abs_sub_abs_le_abs_sub (val x) (val xh)
      have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 33554432)
      linarith only [hdt, h1, abs_sub_abs_le_abs_sub (val x) (val xh), h2]
    have := mul_le_mul hb hb (by norm_num) (abs_nonneg _)
    rw [abs_mul_abs_self] at this
    linarith only [this]
  · rw [vX]; exact hxh2
  · rw [vX]; exact hm.mul hm
  · have k := abs_le.1 E1
    exact abs_le.2 ⟨by linarith only [k.1, hsq, hxx, vX], by linarith only [k.2, hsq, hxx, vX]⟩
  · rw [← hsq]; exact E2

end Mathri.Erfc
