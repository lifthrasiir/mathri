/-
The polynomial of the CellPoly kernel of `sinhf`, `coshf` and `tanhf` without FMA
(`Mathri.Sinh.hcpPolyNM`) in any rounding mode: with positive coefficients, `c1 ∈ [1/2, 1]`, the others at most `1/4`, and
`0 < r ≤ 1/63`, the result is within `2.25·2^-52` of the real polynomial, relatively
(`hcpPolyNM_err`). Every step `c + r·s` adds `2^-52` of its value and `2^-56` absolutely, and the
last product another `2^-52`.
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The real polynomial `r·(c1 + r·(c2 + … + r·c6))`. -/
def hcpPolyR (c1 c2 c3 c4 c5 c6 r : ℝ) : ℝ :=
  r * (c1 + r * (c2 + r * (c3 + r * (c4 + r * (c5 + r * c6)))))

private theorem two_eta : 2 * η = 1 / 2 ^ 1074 := by norm_num

private theorem two_u : 2 * u = 1 / 2 ^ 52 := by norm_num

/-- One step `c + r·s` of Horner's scheme, with `s` within `2^-52` of `S ∈ [0, 1]`. -/
private theorem hstep (m : Mode) {c r s : Binary64} (hc : Fin64 c) (hr : Fin64 r) (hs : Fin64 s)
    {S : ℝ} (hc0 : 0 ≤ val c) (hc1 : val c ≤ 1) (hr0 : 0 ≤ val r) (hr1 : val r ≤ 1 / 63)
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hsS : |val s - S| ≤ 1 / 2 ^ 52) :
    Fin64 (add64M m c (mul64M m r s)) ∧
      |val (add64M m c (mul64M m r s)) - (val c + val r * S)| ≤
        1 / 2 ^ 52 * (val c + val r * S) + 1 / 2 ^ 56 := by
  have hs2 : |val s| ≤ 2 := by
    have := abs_le.1 hsS; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hS0, hS1]
  have hr2 : |val r| ≤ 1 / 63 := by rw [abs_of_nonneg hr0]; exact hr1
  obtain ⟨fm, em, bm⟩ := rm_mul m hr hs hr2 hs2 (by norm_num)
  rw [two_eta, two_u] at em
  have hc2 : |val c| ≤ 1 := by rw [abs_of_nonneg hc0]; exact hc1
  obtain ⟨fa, ea, -⟩ := rm_add m hc fm hc2 bm (by norm_num)
  rw [two_eta, two_u] at ea
  refine ⟨fa, ?_⟩
  -- the product
  have hrs : |val r * val s - val r * S| ≤ val r * (1 / 2 ^ 52) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hr0]; exact mul_le_mul_of_nonneg_left hsS hr0
  have hrs2 : |val r * val s| ≤ 2 / 63 := by
    rw [abs_mul]
    calc |val r| * |val s| ≤ 1 / 63 * 2 := mul_le_mul hr2 hs2 (abs_nonneg _) (by norm_num)
      _ = 2 / 63 := by norm_num
  have hm : |val (mul64M m r s) - val r * S| ≤ 1 / 2 ^ 52 * (2 / 63) + 1 / 2 ^ 1074 +
      1 / 63 * (1 / 2 ^ 52) := by
    have h1 : |val (mul64M m r s) - val r * S| ≤
        |val (mul64M m r s) - val r * val s| + |val r * val s - val r * S| := by
      rw [show val (mul64M m r s) - val r * S =
        (val (mul64M m r s) - val r * val s) + (val r * val s - val r * S) by ring]
      exact abs_add_le _ _
    have h2 : 1 / 2 ^ 52 * |val r * val s| ≤ 1 / 2 ^ 52 * (2 / 63) :=
      mul_le_mul_of_nonneg_left hrs2 (by norm_num)
    have h3 : val r * (1 / 2 ^ 52) ≤ 1 / 63 * (1 / 2 ^ 52) :=
      mul_le_mul_of_nonneg_right hr1 (by norm_num)
    linarith only [h1, h2, h3, em, hrs]
  -- the sum
  have hT0 : 0 ≤ val c + val r * S := add_nonneg hc0 (mul_nonneg hr0 hS0)
  have hsum : |val c + val (mul64M m r s)| ≤ (val c + val r * S) + |val (mul64M m r s) - val r * S| := by
    rw [show val c + val (mul64M m r s) = (val c + val r * S) + (val (mul64M m r s) - val r * S)
      by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hT0]
  have h4 : |val (add64M m c (mul64M m r s)) - (val c + val r * S)| ≤
      |val (add64M m c (mul64M m r s)) - (val c + val (mul64M m r s))| +
        |val (mul64M m r s) - val r * S| := by
    rw [show val (add64M m c (mul64M m r s)) - (val c + val r * S) =
      (val (add64M m c (mul64M m r s)) - (val c + val (mul64M m r s))) +
        (val (mul64M m r s) - val r * S) by ring]
    exact abs_add_le _ _
  have h5 : 1 / 2 ^ 52 * |val c + val (mul64M m r s)| ≤
      1 / 2 ^ 52 * ((val c + val r * S) + |val (mul64M m r s) - val r * S|) :=
    mul_le_mul_of_nonneg_left hsum (by norm_num)
  have h6 : 0 ≤ |val (mul64M m r s) - val r * S| := abs_nonneg _
  linarith only [h4, h5, ea, hm, h6]

section
variable (m : Mode) (W : HCPWords)

/-- **The polynomial without FMA in the mode `m`**, within `2.25·2^-52` of the real one,
relatively. -/
theorem hcpPolyNM_err {r : Binary64} (hr : Fin64 r) (hr44 : 1 / 2 ^ 44 ≤ val r)
    (hr1 : val r ≤ 1 / 63)
    (f1 : Fin64 (f64w W.wC1)) (f2 : Fin64 (f64w W.wC2)) (f3 : Fin64 (f64w W.wC3))
    (f4 : Fin64 (f64w W.wC4)) (f5 : Fin64 (f64w W.wC5)) (f6 : Fin64 (f64w W.wC6))
    (h1 : 1 / 2 ≤ val (f64w W.wC1)) (h1' : val (f64w W.wC1) ≤ 1)
    (h2 : 0 ≤ val (f64w W.wC2)) (h2' : val (f64w W.wC2) ≤ 1 / 4)
    (h3 : 0 ≤ val (f64w W.wC3)) (h3' : val (f64w W.wC3) ≤ 1 / 4)
    (h4 : 0 ≤ val (f64w W.wC4)) (h4' : val (f64w W.wC4) ≤ 1 / 4)
    (h5 : 0 ≤ val (f64w W.wC5)) (h5' : val (f64w W.wC5) ≤ 1 / 4)
    (h6 : 0 < val (f64w W.wC6)) (h6' : val (f64w W.wC6) ≤ 1 / 4) :
    Fin64 (hcpPolyNM m W r) ∧
      |val (hcpPolyNM m W r) - hcpPolyR (val (f64w W.wC1)) (val (f64w W.wC2)) (val (f64w W.wC3))
          (val (f64w W.wC4)) (val (f64w W.wC5)) (val (f64w W.wC6)) (val r)| ≤
        9 / 4 / 2 ^ 52 * hcpPolyR (val (f64w W.wC1)) (val (f64w W.wC2)) (val (f64w W.wC3))
          (val (f64w W.wC4)) (val (f64w W.wC5)) (val (f64w W.wC6)) (val r) := by
  set R := val r
  set c1 := val (f64w W.wC1)
  set c2 := val (f64w W.wC2)
  set c3 := val (f64w W.wC3)
  set c4 := val (f64w W.wC4)
  set c5 := val (f64w W.wC5)
  set c6 := val (f64w W.wC6)
  have hr0 : 0 < R := lt_of_lt_of_le (by norm_num) hr44
  have hR0 := hr0.le
  -- the innermost value, `c6`, is exact
  have e6 : |val (f64w W.wC6) - c6| ≤ 1 / 2 ^ 52 := by
    rw [show val (f64w W.wC6) = c6 from rfl, sub_self, abs_zero]; norm_num
  set S5 := c5 + R * c6
  have hS5 : S5 ≤ 1 / 2 := by
    have : R * c6 ≤ 1 / 63 * (1 / 4) := mul_le_mul hr1 h6' h6.le (by norm_num)
    linarith only [this, h5']
  have hS5' : 0 ≤ S5 := add_nonneg h5 (mul_nonneg hR0 h6.le)
  obtain ⟨g5, e5⟩ := hstep m f5 hr f6 h5 (by linarith only [h5']) hR0 hr1 h6.le
    (by linarith only [h6']) e6
  have e5' : |val (add64M m (f64w W.wC5) (mul64M m r (f64w W.wC6))) - S5| ≤ 1 / 2 ^ 52 := by
    refine e5.trans ?_
    have : 1 / 2 ^ 52 * S5 ≤ 1 / 2 ^ 52 * (1 / 2) := mul_le_mul_of_nonneg_left hS5 (by norm_num)
    linarith only [this]
  set S4 := c4 + R * S5
  have hS4 : S4 ≤ 1 / 2 := by
    have : R * S5 ≤ 1 / 63 * (1 / 2) := mul_le_mul hr1 hS5 hS5' (by norm_num)
    linarith only [this, h4']
  have hS4' : 0 ≤ S4 := add_nonneg h4 (mul_nonneg hR0 hS5')
  obtain ⟨g4, e4⟩ := hstep m f4 hr g5 h4 (by linarith only [h4']) hR0 hr1 hS5'
    (by linarith only [hS5]) e5'
  have e4' : |val (add64M m (f64w W.wC4) (mul64M m r
      (add64M m (f64w W.wC5) (mul64M m r (f64w W.wC6))))) - S4| ≤ 1 / 2 ^ 52 := by
    refine e4.trans ?_
    have : 1 / 2 ^ 52 * S4 ≤ 1 / 2 ^ 52 * (1 / 2) := mul_le_mul_of_nonneg_left hS4 (by norm_num)
    linarith only [this]
  set S3 := c3 + R * S4
  have hS3 : S3 ≤ 1 / 2 := by
    have : R * S4 ≤ 1 / 63 * (1 / 2) := mul_le_mul hr1 hS4 hS4' (by norm_num)
    linarith only [this, h3']
  have hS3' : 0 ≤ S3 := add_nonneg h3 (mul_nonneg hR0 hS4')
  obtain ⟨g3, e3⟩ := hstep m f3 hr g4 h3 (by linarith only [h3']) hR0 hr1 hS4'
    (by linarith only [hS4]) e4'
  have e3' : |val (add64M m (f64w W.wC3) (mul64M m r (add64M m (f64w W.wC4) (mul64M m r
      (add64M m (f64w W.wC5) (mul64M m r (f64w W.wC6))))))) - S3| ≤ 1 / 2 ^ 52 := by
    refine e3.trans ?_
    have : 1 / 2 ^ 52 * S3 ≤ 1 / 2 ^ 52 * (1 / 2) := mul_le_mul_of_nonneg_left hS3 (by norm_num)
    linarith only [this]
  set S2 := c2 + R * S3
  have hS2 : S2 ≤ 1 / 2 := by
    have : R * S3 ≤ 1 / 63 * (1 / 2) := mul_le_mul hr1 hS3 hS3' (by norm_num)
    linarith only [this, h2']
  have hS2' : 0 ≤ S2 := add_nonneg h2 (mul_nonneg hR0 hS3')
  obtain ⟨g2, e2⟩ := hstep m f2 hr g3 h2 (by linarith only [h2']) hR0 hr1 hS3'
    (by linarith only [hS3]) e3'
  have e2' : |val (add64M m (f64w W.wC2) (mul64M m r (add64M m (f64w W.wC3) (mul64M m r
      (add64M m (f64w W.wC4) (mul64M m r (add64M m (f64w W.wC5) (mul64M m r
        (f64w W.wC6))))))))) - S2| ≤ 1 / 2 ^ 52 := by
    refine e2.trans ?_
    have : 1 / 2 ^ 52 * S2 ≤ 1 / 2 ^ 52 * (1 / 2) := mul_le_mul_of_nonneg_left hS2 (by norm_num)
    linarith only [this]
  set S1 := c1 + R * S2
  have hS1 : S1 ≤ 2 := by
    have : R * S2 ≤ 1 / 63 * (1 / 2) := mul_le_mul hr1 hS2 hS2' (by norm_num)
    linarith only [this, h1']
  have hS1' : 1 / 2 ≤ S1 := by have := mul_nonneg hR0 hS2'; linarith only [this, h1]
  obtain ⟨g1, e1⟩ := hstep m f1 hr g2 (by linarith only [h1]) h1' hR0 hr1 hS2'
    (by linarith only [hS2]) e2'
  set s1 := add64M m (f64w W.wC1) (mul64M m r (add64M m (f64w W.wC2) (mul64M m r
    (add64M m (f64w W.wC3) (mul64M m r (add64M m (f64w W.wC4) (mul64M m r
      (add64M m (f64w W.wC5) (mul64M m r (f64w W.wC6))))))))))
  -- `|s1 - S1| ≤ (9/8)·2^-52·S1`
  have e1' : |val s1 - S1| ≤ 9 / 8 / 2 ^ 52 * S1 := by
    refine e1.trans ?_
    linarith only [hS1']
  -- the last product
  have hs1 : |val s1| ≤ 3 := by
    have := abs_le.1 e1'; rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, hS1, hS1']
  have hr2 : |val r| ≤ 1 / 63 := by rw [abs_of_nonneg hR0]; exact hr1
  have hq : hcpPolyNM m W r = mul64M m r s1 := rfl
  obtain ⟨fq, eq, -⟩ := rm_mul m hr g1 hr2 hs1 (by norm_num)
  rw [two_eta, two_u] at eq
  rw [hq]
  refine ⟨fq, ?_⟩
  have hP : hcpPolyR c1 c2 c3 c4 c5 c6 R = R * S1 := rfl
  rw [hP]
  have hd : |R * val s1 - R * S1| ≤ R * (9 / 8 / 2 ^ 52 * S1) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hR0]; exact mul_le_mul_of_nonneg_left e1' hR0
  have hRs : |R * val s1| ≤ R * S1 + R * (9 / 8 / 2 ^ 52 * S1) := by
    have : |R * val s1| ≤ |R * S1| + |R * val s1 - R * S1| := by
      have := abs_sub_abs_le_abs_sub (R * val s1) (R * S1); linarith only [this]
    rw [abs_of_nonneg (show 0 ≤ R * S1 from mul_nonneg hR0 (by linarith only [hS1']))] at this
    linarith only [this, hd]
  have h7 : |val (mul64M m r s1) - R * S1| ≤
      |val (mul64M m r s1) - R * val s1| + |R * val s1 - R * S1| := by
    rw [show val (mul64M m r s1) - R * S1 =
      (val (mul64M m r s1) - R * val s1) + (R * val s1 - R * S1) by ring]
    exact abs_add_le _ _
  have hRS0 : 0 < R * S1 := mul_pos hr0 (by linarith only [hS1'])
  have h8 : 1 / 2 ^ 52 * |R * val s1| ≤ 1 / 2 ^ 52 * (R * S1 + R * (9 / 8 / 2 ^ 52 * S1)) :=
    mul_le_mul_of_nonneg_left hRs (by norm_num)
  -- the underflow term is far below the result: `R·S1 ≥ 2^-45`
  have h9 : 1 / 2 ^ 1074 ≤ 1 / 2 ^ 52 / 16 * (R * S1) := by
    have : 1 / 2 ^ 44 * (1 / 2) ≤ R * S1 := mul_le_mul hr44 hS1' (by norm_num) hR0
    linarith only [this]
  have h10 : R * (9 / 8 / 2 ^ 52 * S1) = 9 / 8 / 2 ^ 52 * (R * S1) := by ring
  have h11 : 1 / 2 ^ 52 * (R * (9 / 8 / 2 ^ 52 * S1)) ≤ 1 / 2 ^ 52 / 16 * (R * S1) := by
    rw [h10]; nlinarith only [hRS0]
  rw [h10] at h8 hd
  linarith only [h7, eq, h8, hd, h9, h11]

end

end Mathri.Sinh
