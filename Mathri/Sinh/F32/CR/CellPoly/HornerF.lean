/-
The polynomial of the CellPoly kernel of `sinhf`, `coshf` and `tanhf` with FMA
(`Mathri.Sinh.hcpPolyFM`) in any rounding mode, within `2.25·2^-52` of the real polynomial,
relatively (`hcpPolyFM_err`), as the one without FMA (`Mathri.Sinh.hcpPolyNM_err`); either
is the polynomial of `Mathri.Sinh.hcpPolyM` (`hcpPolyM_err`):

    r2 = r·r,  Q = fma(r2, fma(r2, c6, fma(r, c5, c4)), fma(r, c3, c2))
    q  = r·fma(r, Q, c1)

`Q` is within `0.55·2^-52` of `c2 + r·(c3 + r·(c4 + r·(c5 + r·c6)))` absolutely, so the last
FMA, `c1 + r·Q ≥ 1/2` with `r ≤ 1/63`, is within `(9/8)·2^-52` of its value relatively, and the
product by `r` adds `2^-52`.
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Horner
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem two_eta : 2 * η = 1 / 2 ^ 1074 := by norm_num

private theorem two_u : 2 * u = 1 / 2 ^ 52 := by norm_num

/-- One FMA `a·b + c` whose operands approximate `A`, `B`, `C`: within the rounding of the
computed value and the propagated errors. -/
private theorem fstep (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    {A B C Ma Mb Mc ea eb ec : ℝ} (hMa : |val a| ≤ Ma) (hMb : |val b| ≤ Mb) (hMc : |val c| ≤ Mc)
    (hM : Ma * Mb + Mc ≤ 1) (hB : |B| ≤ Mb)
    (hea : |val a - A| ≤ ea) (heb : |val b - B| ≤ eb) (hec : |val c - C| ≤ ec) :
    Fin64 (fma64M m a b c) ∧
      |val (fma64M m a b c) - (A * B + C)| ≤
        1 / 2 ^ 52 * (Ma * Mb + Mc) + 1 / 2 ^ 1074 + (Ma * eb + Mb * ea + ec) ∧
      |val (fma64M m a b c)| ≤ 2 * (Ma * Mb + Mc) + 1 := by
  obtain ⟨f, e, bd⟩ := rm_fma m ha hb hc hMa hMb hMc (by linarith only [hM])
  rw [two_eta, two_u] at e
  refine ⟨f, ?_, bd⟩
  have hp : |val a * val b + val c| ≤ Ma * Mb + Mc := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hMc)
    rw [abs_mul]; exact mul_le_mul hMa hMb (abs_nonneg _) ((abs_nonneg _).trans hMa)
  have h1 : 1 / 2 ^ 52 * |val a * val b + val c| ≤ 1 / 2 ^ 52 * (Ma * Mb + Mc) :=
    mul_le_mul_of_nonneg_left hp (by norm_num)
  -- `a·b - A·B = a·(b - B) + B·(a - A)`
  have hab : |val a * val b - A * B| ≤ Ma * eb + Mb * ea := by
    rw [show val a * val b - A * B = val a * (val b - B) + B * (val a - A) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hMa heb (abs_nonneg _) ((abs_nonneg _).trans hMa)
    · rw [abs_mul]; exact mul_le_mul hB hea (abs_nonneg _) ((abs_nonneg _).trans hB)
  have htri : |val (fma64M m a b c) - (A * B + C)| ≤
      |val (fma64M m a b c) - (val a * val b + val c)| + |val a * val b - A * B| +
        |val c - C| := by
    rw [show val (fma64M m a b c) - (A * B + C) =
      (val (fma64M m a b c) - (val a * val b + val c)) + (val a * val b - A * B) +
        (val c - C) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith only [htri, e, h1, hab, hec]

/-- `|x - x| ≤ 0` for an exact operand. -/
private theorem exact0 (x : ℝ) : |x - x| ≤ 0 := by rw [sub_self, abs_zero]

section
variable (m : Mode) (W : HCPWords)

/-- **The polynomial with FMA in the mode `m`**, within `2.25·2^-52` of the real one,
relatively. -/
theorem hcpPolyFM_err {r : Binary64} (hr : Fin64 r) (hr44 : 1 / 2 ^ 44 ≤ val r)
    (hr1 : val r ≤ 1 / 63)
    (f1 : Fin64 (f64w W.wC1)) (f2 : Fin64 (f64w W.wC2)) (f3 : Fin64 (f64w W.wC3))
    (f4 : Fin64 (f64w W.wC4)) (f5 : Fin64 (f64w W.wC5)) (f6 : Fin64 (f64w W.wC6))
    (h1 : 1 / 2 ≤ val (f64w W.wC1)) (h1' : val (f64w W.wC1) ≤ 1)
    (h2 : 0 ≤ val (f64w W.wC2)) (h2' : val (f64w W.wC2) ≤ 1 / 4)
    (h3 : 0 ≤ val (f64w W.wC3)) (h3' : val (f64w W.wC3) ≤ 1 / 4)
    (h4 : 0 ≤ val (f64w W.wC4)) (h4' : val (f64w W.wC4) ≤ 1 / 4)
    (h5 : 0 ≤ val (f64w W.wC5)) (h5' : val (f64w W.wC5) ≤ 1 / 4)
    (h6 : 0 < val (f64w W.wC6)) (h6' : val (f64w W.wC6) ≤ 1 / 4) :
    Fin64 (hcpPolyFM m W r) ∧
      |val (hcpPolyFM m W r) - hcpPolyR (val (f64w W.wC1)) (val (f64w W.wC2)) (val (f64w W.wC3))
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
  have aR : |R| ≤ 1 / 63 := by rw [abs_of_nonneg hR0]; exact hr1
  have a2 : |c2| ≤ 1 / 4 := by rw [abs_of_nonneg h2]; exact h2'
  have a3 : |c3| ≤ 1 / 4 := by rw [abs_of_nonneg h3]; exact h3'
  have a4 : |c4| ≤ 1 / 4 := by rw [abs_of_nonneg h4]; exact h4'
  have a5 : |c5| ≤ 1 / 4 := by rw [abs_of_nonneg h5]; exact h5'
  have a6 : |c6| ≤ 1 / 4 := by rw [abs_of_nonneg h6.le]; exact h6'
  have a1 : |c1| ≤ 1 := by rw [abs_of_nonneg (by linarith only [h1])]; exact h1'
  -- r2 = r·r
  obtain ⟨g2, e2, -⟩ := rm_mul m hr hr aR aR (by norm_num)
  rw [two_eta, two_u] at e2
  set r2 := mul64M m r r
  have hRR : |R * R| ≤ 1 / 3969 := by
    rw [abs_mul]
    calc |R| * |R| ≤ 1 / 63 * (1 / 63) := mul_le_mul aR aR (abs_nonneg _) (by norm_num)
      _ = 1 / 3969 := by norm_num
  have e2' : |val r2 - R * R| ≤ 1 / 2 ^ 52 / 3969 + 1 / 2 ^ 1074 := by
    have : 1 / 2 ^ 52 * |R * R| ≤ 1 / 2 ^ 52 * (1 / 3969) :=
      mul_le_mul_of_nonneg_left hRR (by norm_num)
    linarith only [e2, this]
  have m2 : |val r2| ≤ 1 / 3900 := by
    have := abs_sub_abs_le_abs_sub (val r2) (R * R)
    have h : (1 : ℝ) / 2 ^ 52 / 3969 + 1 / 2 ^ 1074 ≤ 1 / 3900 - 1 / 3969 := by norm_num
    linarith only [this, e2', hRR, h]
  -- a = fma(r, c5, c4)
  obtain ⟨ga, ea, -⟩ := fstep m hr f5 f4 aR a5 a4 (by norm_num) a5 (exact0 R) (exact0 c5)
    (exact0 c4)
  have ma : |val (fma64M m r (f64w W.wC5) (f64w W.wC4))| ≤ 3 / 10 := by
    have hA : |R * c5 + c4| ≤ 1 / 63 * (1 / 4) + 1 / 4 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ a4)
      rw [abs_mul]; exact mul_le_mul aR a5 (abs_nonneg _) (by norm_num)
    have hd := abs_sub_abs_le_abs_sub (val (fma64M m r (f64w W.wC5) (f64w W.wC4))) (R * c5 + c4)
    have h : (1 : ℝ) / 2 ^ 52 * (1 / 63 * (1 / 4) + 1 / 4) + 1 / 2 ^ 1074 +
        (1 / 63 * 0 + 1 / 4 * 0 + 0) ≤ 3 / 10 - (1 / 63 * (1 / 4) + 1 / 4) := by norm_num
    linarith only [hA, hd, ea, h]
  -- b = fma(r2, c6, a)
  have hB6 : |c6| ≤ 1 / 4 := a6
  obtain ⟨gb, eb, -⟩ := fstep m g2 f6 ga m2 a6 ma (by norm_num) hB6 e2' (exact0 c6) ea
  set b := fma64M m r2 (f64w W.wC6) (fma64M m r (f64w W.wC5) (f64w W.wC4))
  set B := R * R * c6 + (R * c5 + c4)
  have hBb : |B| ≤ 3 / 10 := by
    have h1 : |R * R * c6| ≤ 1 / 3969 * (1 / 4) := by
      rw [abs_mul]; exact mul_le_mul hRR a6 (abs_nonneg _) (by norm_num)
    have h2 : |R * c5| ≤ 1 / 63 * (1 / 4) := by
      rw [abs_mul]; exact mul_le_mul aR a5 (abs_nonneg _) (by norm_num)
    have := (abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 a4)))
    exact this.trans (by norm_num)
  have eb' : |val b - B| ≤ 6 / 10 / 2 ^ 52 := by
    have h : (1 : ℝ) / 2 ^ 52 * (1 / 3900 * (1 / 4) + 3 / 10) + 1 / 2 ^ 1074 +
        (1 / 3900 * 0 + 1 / 4 * (1 / 2 ^ 52 / 3969 + 1 / 2 ^ 1074) +
          (1 / 2 ^ 52 * (1 / 63 * (1 / 4) + 1 / 4) + 1 / 2 ^ 1074 +
            (1 / 63 * 0 + 1 / 4 * 0 + 0))) ≤ 6 / 10 / 2 ^ 52 := by norm_num
    exact eb.trans h
  have mb : |val b| ≤ 31 / 100 := by
    have := abs_sub_abs_le_abs_sub (val b) B
    have h : (6 : ℝ) / 10 / 2 ^ 52 ≤ 31 / 100 - 3 / 10 := by norm_num
    linarith only [this, eb', hBb, h]
  -- c = fma(r, c3, c2)
  obtain ⟨gc, ec, -⟩ := fstep m hr f3 f2 aR a3 a2 (by norm_num) a3 (exact0 R) (exact0 c3)
    (exact0 c2)
  set c := fma64M m r (f64w W.wC3) (f64w W.wC2)
  have mc : |val c| ≤ 3 / 10 := by
    have hA : |R * c3 + c2| ≤ 1 / 63 * (1 / 4) + 1 / 4 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ a2)
      rw [abs_mul]; exact mul_le_mul aR a3 (abs_nonneg _) (by norm_num)
    have hd := abs_sub_abs_le_abs_sub (val c) (R * c3 + c2)
    have h : (1 : ℝ) / 2 ^ 52 * (1 / 63 * (1 / 4) + 1 / 4) + 1 / 2 ^ 1074 +
        (1 / 63 * 0 + 1 / 4 * 0 + 0) ≤ 3 / 10 - (1 / 63 * (1 / 4) + 1 / 4) := by norm_num
    linarith only [hA, hd, ec, h]
  -- Q = fma(r2, b, c)
  obtain ⟨gQ, eQ, -⟩ := fstep m g2 gb gc m2 mb mc (by norm_num)
    (hBb.trans (by norm_num)) e2' eb' ec
  set Q := fma64M m r2 b c
  set S2 := R * R * B + (R * c3 + c2)
  have eQ' : |val Q - S2| ≤ 6 / 10 / 2 ^ 52 := by
    have h : (1 : ℝ) / 2 ^ 52 * (1 / 3900 * (31 / 100) + 3 / 10) + 1 / 2 ^ 1074 +
        (1 / 3900 * (6 / 10 / 2 ^ 52) + 31 / 100 * (1 / 2 ^ 52 / 3969 + 1 / 2 ^ 1074) +
          (1 / 2 ^ 52 * (1 / 63 * (1 / 4) + 1 / 4) + 1 / 2 ^ 1074 +
            (1 / 63 * 0 + 1 / 4 * 0 + 0))) ≤ 6 / 10 / 2 ^ 52 := by norm_num
    exact eQ.trans h
  have hS2 : 0 ≤ S2 := by
    have : 0 ≤ B := by positivity
    positivity
  have hS2' : S2 ≤ 3 / 10 := by
    have hB' : B ≤ 3 / 10 := (le_abs_self _).trans hBb
    have hB0 : 0 ≤ B := by positivity
    have hRR' : R * R ≤ 1 / 3969 := (le_abs_self _).trans hRR
    have : R * R * B ≤ 1 / 3969 * (3 / 10) := mul_le_mul hRR' hB' hB0 (by norm_num)
    have hc3 : R * c3 ≤ 1 / 63 * (1 / 4) := mul_le_mul hr1 h3' h3 (by norm_num)
    show R * R * B + (R * c3 + c2) ≤ 3 / 10
    linarith only [this, hc3, h2']
  have mQ : |val Q| ≤ 31 / 100 := by
    have := abs_sub_abs_le_abs_sub (val Q) S2
    rw [abs_of_nonneg hS2] at this
    have h : (6 : ℝ) / 10 / 2 ^ 52 ≤ 31 / 100 - 3 / 10 := by norm_num
    linarith only [this, eQ', hS2', h]
  -- p = fma(r, Q, c1): within `(9/8)·2^-52·S1`
  set S1 := R * S2 + c1
  have hS1' : 1 / 2 ≤ S1 := by have := mul_nonneg hR0 hS2; linarith only [this, h1]
  have hS1 : S1 ≤ 2 := by
    have : R * S2 ≤ 1 / 63 * (3 / 10) := mul_le_mul hr1 hS2' hS2 (by norm_num)
    linarith only [this, h1']
  obtain ⟨fp, ep, -⟩ := rm_fma m hr gQ f1 aR mQ a1 (by norm_num)
  rw [two_eta, two_u] at ep
  set p := fma64M m r Q (f64w W.wC1)
  have e1' : |val p - S1| ≤ 9 / 8 / 2 ^ 52 * S1 := by
    have hd : |R * val Q + c1 - S1| ≤ 1 / 63 * (6 / 10 / 2 ^ 52) := by
      rw [show R * val Q + c1 - S1 = R * (val Q - S2) by ring, abs_mul]
      exact mul_le_mul aR eQ' (abs_nonneg _) (by norm_num)
    have hv : |R * val Q + c1| ≤ S1 + 1 / 63 * (6 / 10 / 2 ^ 52) := by
      have := abs_sub_abs_le_abs_sub (R * val Q + c1) S1
      rw [abs_of_nonneg (show 0 ≤ S1 by linarith only [hS1'])] at this
      linarith only [this, hd]
    have hv' : 1 / 2 ^ 52 * |R * val Q + c1| ≤
        1 / 2 ^ 52 * (S1 + 1 / 63 * (6 / 10 / 2 ^ 52)) :=
      mul_le_mul_of_nonneg_left hv (by norm_num)
    have htri : |val p - S1| ≤ |val p - (R * val Q + c1)| + |R * val Q + c1 - S1| := by
      rw [show val p - S1 = (val p - (R * val Q + c1)) + (R * val Q + c1 - S1) by ring]
      exact abs_add_le _ _
    have h : (1 : ℝ) / 2 ^ 52 * (1 / 63 * (6 / 10 / 2 ^ 52)) + 1 / 2 ^ 1074 +
        1 / 63 * (6 / 10 / 2 ^ 52) ≤ 1 / 8 / 2 ^ 52 * (1 / 2) := by norm_num
    have h' : 1 / 8 / 2 ^ 52 * (1 / 2) ≤ 1 / 8 / 2 ^ 52 * S1 :=
      mul_le_mul_of_nonneg_left hS1' (by norm_num)
    have h9 : 9 / 8 / 2 ^ 52 * S1 = 1 / 2 ^ 52 * S1 + 1 / 8 / 2 ^ 52 * S1 := by ring
    rw [h9]
    have hu : 1 / 2 ^ 52 * (S1 + 1 / 63 * (6 / 10 / 2 ^ 52)) =
        1 / 2 ^ 52 * S1 + 1 / 2 ^ 52 * (1 / 63 * (6 / 10 / 2 ^ 52)) := by ring
    linarith only [htri, ep, hv', hd, h, h', hu]
  -- the last product, as without FMA
  have hs1 : |val p| ≤ 3 := by
    have := abs_le.1 e1'; rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, hS1, hS1']
  have hq : hcpPolyFM m W r = mul64M m r p := rfl
  obtain ⟨fq, eq, -⟩ := rm_mul m hr fp aR hs1 (by norm_num)
  rw [two_eta, two_u] at eq
  rw [hq]
  refine ⟨fq, ?_⟩
  have hP : hcpPolyR c1 c2 c3 c4 c5 c6 R = R * S1 := by
    simp only [hcpPolyR, S1, S2, B]; ring
  rw [hP]
  have hd : |R * val p - R * S1| ≤ R * (9 / 8 / 2 ^ 52 * S1) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hR0]; exact mul_le_mul_of_nonneg_left e1' hR0
  have hRs : |R * val p| ≤ R * S1 + R * (9 / 8 / 2 ^ 52 * S1) := by
    have : |R * val p| ≤ |R * S1| + |R * val p - R * S1| := by
      have := abs_sub_abs_le_abs_sub (R * val p) (R * S1); linarith only [this]
    rw [abs_of_nonneg (show 0 ≤ R * S1 from mul_nonneg hR0 (by linarith only [hS1']))] at this
    linarith only [this, hd]
  have h7 : |val (mul64M m r p) - R * S1| ≤
      |val (mul64M m r p) - R * val p| + |R * val p - R * S1| := by
    rw [show val (mul64M m r p) - R * S1 =
      (val (mul64M m r p) - R * val p) + (R * val p - R * S1) by ring]
    exact abs_add_le _ _
  have hRS0 : 0 < R * S1 := mul_pos hr0 (by linarith only [hS1'])
  have h8 : 1 / 2 ^ 52 * |R * val p| ≤ 1 / 2 ^ 52 * (R * S1 + R * (9 / 8 / 2 ^ 52 * S1)) :=
    mul_le_mul_of_nonneg_left hRs (by norm_num)
  have h9 : 1 / 2 ^ 1074 ≤ 1 / 2 ^ 52 / 16 * (R * S1) := by
    have : 1 / 2 ^ 44 * (1 / 2) ≤ R * S1 := mul_le_mul hr44 hS1' (by norm_num) hR0
    linarith only [this]
  have h10 : R * (9 / 8 / 2 ^ 52 * S1) = 9 / 8 / 2 ^ 52 * (R * S1) := by ring
  have h11 : 1 / 2 ^ 52 * (R * (9 / 8 / 2 ^ 52 * S1)) ≤ 1 / 2 ^ 52 / 16 * (R * S1) := by
    rw [h10]; nlinarith only [hRS0]
  rw [h10] at h8 hd
  linarith only [h7, eq, h8, hd, h9, h11]

/-- **The polynomial in the mode `m`**, with FMA or without, within `2.25·2^-52` of the real one,
relatively. -/
theorem hcpPolyM_err {r : Binary64} (hr : Fin64 r) (hr44 : 1 / 2 ^ 44 ≤ val r)
    (hr1 : val r ≤ 1 / 63)
    (f1 : Fin64 (f64w W.wC1)) (f2 : Fin64 (f64w W.wC2)) (f3 : Fin64 (f64w W.wC3))
    (f4 : Fin64 (f64w W.wC4)) (f5 : Fin64 (f64w W.wC5)) (f6 : Fin64 (f64w W.wC6))
    (h1 : 1 / 2 ≤ val (f64w W.wC1)) (h1' : val (f64w W.wC1) ≤ 1)
    (h2 : 0 ≤ val (f64w W.wC2)) (h2' : val (f64w W.wC2) ≤ 1 / 4)
    (h3 : 0 ≤ val (f64w W.wC3)) (h3' : val (f64w W.wC3) ≤ 1 / 4)
    (h4 : 0 ≤ val (f64w W.wC4)) (h4' : val (f64w W.wC4) ≤ 1 / 4)
    (h5 : 0 ≤ val (f64w W.wC5)) (h5' : val (f64w W.wC5) ≤ 1 / 4)
    (h6 : 0 < val (f64w W.wC6)) (h6' : val (f64w W.wC6) ≤ 1 / 4) :
    Fin64 (hcpPolyM m W r) ∧
      |val (hcpPolyM m W r) - hcpPolyR (val (f64w W.wC1)) (val (f64w W.wC2)) (val (f64w W.wC3))
          (val (f64w W.wC4)) (val (f64w W.wC5)) (val (f64w W.wC6)) (val r)| ≤
        9 / 4 / 2 ^ 52 * hcpPolyR (val (f64w W.wC1)) (val (f64w W.wC2)) (val (f64w W.wC3))
          (val (f64w W.wC4)) (val (f64w W.wC5)) (val (f64w W.wC6)) (val r) := by
  unfold hcpPolyM
  split
  · exact hcpPolyFM_err m W hr hr44 hr1 f1 f2 f3 f4 f5 f6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  · exact hcpPolyNM_err m W hr hr44 hr1 f1 f2 f3 f4 f5 f6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'

end

end Mathri.Sinh
