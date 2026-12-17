/-
The small path of the binary32 `log1p` `p0` programs in any rounding mode (`smallM_spec`): for
`2^-25 ≤ |x| < 2^-13`, `X + (X·X)·(X·C3 - 1/2)` is within `2^-28·|log(1 + x)|` of `log(1 + x)`:
the series of `log(1 + x)` to `x³` is within `2·x⁴`, and each of the five roundings is within
`2^-52` of its value, relatively, plus `2^-1000`.
-/
module

public import Mathri.Log1p.F32.P0.Fn
import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.Log1p.Real

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

private theorem third_spec : Fin64 (f64w wThird) ∧ |val (f64w wThird) - 1 / 3| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f, v⟩ := of_decodes (w := wThird) (q := 6004799503160661 / 18014398509481984)
    (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [v]; norm_num [abs_le]

private theorem half_spec : Fin64 (f64w wHalf64) ∧ val (f64w wHalf64) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- **The small path in any mode.** -/
theorem smallM_spec (m : Mode) {X : Binary64} (hX : Fin64 X) (h0 : 1 / 2 ^ 25 ≤ |val X|)
    (h1 : |val X| < 1 / 2 ^ 13) :
    Fin64 (smallM m X) ∧
      |val (smallM m X) - Real.log (1 + val X)| ≤ |Real.log (1 + val X)| / 2 ^ 28 := by
  obtain ⟨fc, ec⟩ := third_spec
  obtain ⟨fh, vh⟩ := half_spec
  set x := val X with hxd
  set a := |x| with had
  have ha0 : 0 ≤ a := abs_nonneg x
  have hx2 : x * x = a * a := by rw [had, ← abs_mul, abs_mul_self]
  set c := val (f64w wThird) with hcd
  have hc : |c| ≤ 34 / 100 := by
    have := abs_le.1 ec; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  -- s = X·X
  obtain ⟨fs, es, bs⟩ := mulS m hX hX (S := a * a) (by rw [abs_mul, ← had]) (by nlinarith only [h1, ha0])
  set s := ExecFloat.Binary.mul X X m with hsd
  -- t = X·C3
  have ht0 : |x * c| ≤ a * (34 / 100) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc ha0
  obtain ⟨ft, et, bt⟩ := mulS m hX fc ht0 (by nlinarith only [h1, ha0])
  set t := ExecFloat.Binary.mul X (f64w wThird) m with htd
  -- p = t - 1/2
  have hp0 : |val t - val (f64w wHalf64)| ≤ 51 / 100 := by
    rw [vh]
    have := abs_sub (val t) (1 / 2)
    rw [abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] at this
    linarith only [this, bt, h1, ha0]
  obtain ⟨fp, ep, bp⟩ := subS m ft fh hp0 (by norm_num)
  set p := ExecFloat.Binary.sub t (f64w wHalf64) m with hpd
  have bp' : |val p| ≤ 52 / 100 := by linarith only [bp]
  -- q = s·p
  have hq0 : |val s * val p| ≤ (a * a + a * a / 2 ^ 52 + 1 / 2 ^ 1000) * (52 / 100) := by
    rw [abs_mul]; exact mul_le_mul bs bp' (abs_nonneg _) (by positivity)
  obtain ⟨fq, eq, bq⟩ := mulS m fs fp hq0 (by nlinarith only [h1, ha0])
  set q := ExecFloat.Binary.mul s p m with hqd
  -- y = X + q
  have hy0 : |x + val q| ≤ 2 * a := by
    have := abs_add_le x (val q)
    have : a * a ≤ a / 2 ^ 13 := by nlinarith only [h1, ha0]
    have hη : (1 : ℝ) / 2 ^ 1000 ≤ a / 2 ^ 900 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith only [h0]
    linarith only [this, bq, ‹|x + val q| ≤ |x| + |val q|›, had, hη]
  obtain ⟨fy, ey, -⟩ := addS m hX fq hy0 (by nlinarith only [h1, ha0])
  refine ⟨fy, ?_⟩
  have hdef : smallM m X = ExecFloat.Binary.add X q m := rfl
  rw [hdef]
  -- the error terms
  have hser := log1p_ser (x := x) (by linarith only [h1])
  set F := Real.log (1 + x)
  have ha4 : a ^ 4 ≤ a * (1 / 2 ^ 39) := by
    have : a ^ 3 ≤ (1 / 2 ^ 13) ^ 3 := pow_le_pow_left₀ ha0 h1.le 3
    nlinarith only [this, ha0]
  have hη : (1 : ℝ) / 2 ^ 1000 ≤ a / 2 ^ 900 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith only [h0]
  have hF : a / 2 ≤ |F| := by
    have h2 : x ^ 2 / 2 ≤ a / 2 ^ 14 := by
      rw [show x ^ 2 = a * a by rw [sq, hx2]]; nlinarith only [h1, ha0]
    have h3 : |x ^ 3 / 3| ≤ a / 2 ^ 26 := by
      rw [abs_div, abs_pow, ← had, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have : a ^ 2 ≤ (1 / 2 ^ 13) ^ 2 := pow_le_pow_left₀ ha0 h1.le 2
      nlinarith only [this, ha0]
    have := abs_le.1 hser
    have hh := abs_le.1 h3
    have hx2' : 0 ≤ x ^ 2 := sq_nonneg x
    rcases le_or_gt 0 x with hp | hn
    · rw [abs_of_nonneg hp] at had
      have : a / 2 ≤ F := by linarith only [this.1, hh.1, h2, ha4, had, hx2']
      exact this.trans (le_abs_self F)
    · rw [abs_of_neg hn] at had
      have : F ≤ -(a / 2) := by linarith only [this.2, hh.2, h2, ha4, had, hx2']
      rw [abs_of_neg (by linarith only [this, h0, had, ha0] : F < 0)]; linarith only [this]
  -- |s·p - (x·x)·p|, |p - (x·c - 1/2)|·x², |t - x·c|·x², x³·|c - 1/3|
  have T1 : |val s * val p - x * x * val p| ≤ (a * a / 2 ^ 52 + 1 / 2 ^ 1000) * (52 / 100) := by
    rw [← sub_mul, abs_mul]; exact mul_le_mul es bp' (abs_nonneg _) (by positivity)
  have T2 : |x * x * (val p - (val t - 1 / 2))| ≤ a * a * (51 / 100 / 2 ^ 52 + 1 / 2 ^ 1000) := by
    rw [abs_mul, abs_mul, ← had]
    rw [vh] at ep
    exact mul_le_mul_of_nonneg_left ep (by positivity)
  have T3 : |x * x * (val t - x * c)| ≤ a * a * (a * (34 / 100) / 2 ^ 52 + 1 / 2 ^ 1000) := by
    rw [abs_mul, abs_mul, ← had]
    exact mul_le_mul_of_nonneg_left et (by positivity)
  have T4 : |x * x * x * (c - 1 / 3)| ≤ a * a * a * (1 / 2 ^ 54) := by
    rw [abs_mul, abs_mul, abs_mul, ← had]
    exact mul_le_mul_of_nonneg_left ec (by positivity)
  have key : val (ExecFloat.Binary.add X q m) - F =
      (val (ExecFloat.Binary.add X q m) - (x + val q)) + (val q - val s * val p) +
      (val s * val p - x * x * val p) + x * x * (val p - (val t - 1 / 2)) +
      x * x * (val t - x * c) + x * x * x * (c - 1 / 3) - (F - (x - x ^ 2 / 2 + x ^ 3 / 3)) := by
    ring
  rw [key]
  have b1 : a * a ≤ a / 2 ^ 13 := by nlinarith only [h1, ha0]
  have b2 : a * a * a ≤ a / 2 ^ 26 := by
    have : a * a ≤ 1 / 2 ^ 26 := by nlinarith only [h1, ha0]
    nlinarith only [this, ha0]
  have b3 : a * a * (a * (34 / 100) / 2 ^ 52) ≤ a / 2 ^ 26 := by
    have : a * a * a ≤ a / 2 ^ 26 := b2
    nlinarith only [this, ha0]
  have hs := abs_le.1 ey
  have i1 := abs_le.1 eq
  have i2 := abs_le.1 T1
  have i3 := abs_le.1 T2
  have i4 := abs_le.1 T3
  have i5 := abs_le.1 T4
  have i6 := abs_le.1 hser
  have hb : ∀ z : ℝ, |z| ≤ |F| / 2 ^ 28 ↔ -(|F| / 2 ^ 28) ≤ z ∧ z ≤ |F| / 2 ^ 28 := fun z => abs_le
  rw [hb]
  have hα : (0 : ℝ) ≤ a * a := by positivity
  have hη2 : a * a * (1 / 2 ^ 1000) ≤ a / 2 ^ 900 := by nlinarith only [hη, b1, ha0, hα]
  constructor <;>
    linarith only [hs.1, hs.2, i1.1, i1.2, i2.1, i2.2, i3.1, i3.2, i4.1, i4.2, i5.1, i5.2, i6.1,
      i6.2, hF, ha4, hη, b1, b2, b3, hη2, ha0, hα]

end Mathri.Log1p
