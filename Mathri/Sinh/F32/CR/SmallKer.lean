/-
The kernel of `mathri_sinhf_cr` and `mathri_coshf_cr` for `|x| < 2^-7` (docs/sinhf.md), in any rounding
mode: the polynomials of the addition theorem at `k = 0`, without its table and reduction,

    z = x·x
    sinhf:  y = fma(x, fma(z, fma(z, g1, g0), -2^-53), x)      |x| < 2^-12:  y = x·(1 + 2^-28)
    coshf:  y = fma(z, fma(z, h1, h0), 1)                  0 < |x| < 2^-12:  y = 1 + 2^-28

within `2·2^-52·|f(x)|` from `2^-12` up (`smallF_spec`), where the axioms of `_cr` begin; below, `y` lies in
the cell of `f(x)` (`Mathri.Sinh.F32.CR.CellPoly.Tiny`). `sinh 0x1.250bfep-11` is so near the middle of two
binary32 that its nearest binary64 is that middle: the `-2^-53` takes `y` to the right side of it.
-/
module

public import Mathri.Sinh.F32.CR.HypKer
public import Mathri.Sinh.F32.CR.HypSpec
public import Mathri.Sinh.F32.CR.CellPoly.Fn
import Mathri.F64.Err
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Sinh.Tab

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `-2^-53`. -/
def wBias : ℕ := 0xbca0000000000000
def wOneS : ℕ := 0x3ff0000000000000

/-- The polynomials. -/
noncomputable def smallF (cosh : Bool) (m : Mode) (x : Binary32) : Binary64 :=
  let r := extM m x
  let z := mul64M m r r
  if cosh then fma64M m z (fma64M m z (f64w wH1) (f64w wH0)) (f64w wOneS)
  else fma64M m r (fma64M m z (fma64M m z (f64w wG1) (f64w wG0)) (f64w wBias)) r

private theorem bias_val : Fin64 (f64w wBias) ∧ val (f64w wBias) = -(1 / 2 ^ 53) := by
  obtain ⟨h1, h2⟩ := of_decodes (w := wBias) (q := -(1 / 2 ^ 53)) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

private theorem one_val : Fin64 (f64w wOneS) ∧ val (f64w wOneS) = 1 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := wOneS) (q := 1) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

/-- `z·q` for `z ≈ Z = x²`, `q ≈ Q`. -/
private theorem zq_real {z Z q Q : ℝ} (hz : |z - Z| ≤ 1 / 2 ^ 52 * (1 / 1000)) (hZ : |Z| ≤ 1 / 16384)
    (eq : |q - Q| ≤ 51 / 100 / 2 ^ 52) (hq : |q| ≤ 51 / 100) :
    |z * q - Z * Q| ≤ 1 / 1000 / 2 ^ 52 ∧ |z * q| ≤ 1 / 20000 := by
  have h1 := pm hz hq
  have h2 := pm hZ eq
  have e : z * q - Z * Q = (z - Z) * q + Z * (q - Q) := by ring
  have hz' : |z| ≤ 1 / 16000 := by
    have := abs_le_of_sub hz
    norm_num at this ⊢; linarith only [this, hZ]
  refine ⟨?_, (pm hz' hq).trans (by norm_num)⟩
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  norm_num

private theorem sinh_real {X w y S P H : ℝ} (hX : 1 / 4096 ≤ |X|) (hP : |P| ≤ 1 / 10000)
    (hH : H ≤ 1 / 2 ^ 1000) (ew : |w - P| ≤ 51 / 100 / 2 ^ 52)
    (ey : |y - (X * w + X)| ≤ 1 / 2 ^ 52 * |X * w + X| + H)
    (hS : |X + X * P - S| ≤ |X| * (1 / 8 / 2 ^ 52)) (hXS : |X| ≤ |S|) :
    |y - S| ≤ 2 / 2 ^ 52 * |S| := by
  have hX0 := abs_nonneg X
  have h1 : |X * (w - P)| ≤ |X| * (51 / 100 / 2 ^ 52) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ew hX0
  have h2 : |X * w + X| ≤ |X| * (1001 / 1000) := by
    have hw := abs_le_of_sub ew
    have : |w + 1| ≤ 1001 / 1000 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]; norm_num at hw ⊢; linarith only [hw, hP]
    rw [show X * w + X = X * (w + 1) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left this hX0
  have e : y - S = (y - (X * w + X)) + X * (w - P) + (X + X * P - S) := by ring
  have t1 := abs_add_le ((y - (X * w + X)) + X * (w - P)) (X + X * P - S)
  have t2 := abs_add_le (y - (X * w + X)) (X * (w - P))
  have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4096 * (1 / 100 / 2 ^ 52) := by norm_num
  have n' := mul_le_mul_of_nonneg_right hX (by positivity : (0 : ℝ) ≤ 1 / 100 / 2 ^ 52)
  rw [e]
  linarith only [t1, t2, h1, h2, ey, hS, hXS, hH, n, n']

/-- **`coshf` for `|x| < 2^-7`**: within `2·2^-52·cosh x`. -/
theorem smallC_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 1 / 128) :
    Fin64 (smallF true m x) ∧ |val (smallF true m x) - Real.cosh (F32.val x)| ≤
      2 / 2 ^ 52 * |Real.cosh (F32.val x)| := by
  obtain ⟨hrf, hrv⟩ := extM_spec m hx
  obtain ⟨-, -, ⟨h0f, h0v⟩, ⟨h1f, h1v⟩⟩ := consts
  obtain ⟨onf, ov⟩ := one_val
  have hη := two_η
  have hr : |val (extM m x)| ≤ 1 / 128 := by rw [hrv]; exact hhi.le
  obtain ⟨pc, -⟩ := polys (r := F32.val x) hhi.le
  obtain ⟨r2f, r2e, r2b⟩ := rm_mul m hrf hrf hr hr (by norm_num)
  rw [two_u] at r2e
  have hz : |F32.val x ^ 2| ≤ 1 / 16384 := by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hhi.le 2).trans (by norm_num)
  have r2e' : |val (mul64M m (extM m x) (extM m x)) - F32.val x ^ 2| ≤ 1 / 2 ^ 52 * (1 / 1000) := by
    rw [hrv, ← sq] at r2e
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 * (1 / 10000) := by norm_num
    exact r2e.trans (by linarith only [hz, hη, n])
  have bh0 : |val (f64w wH0)| ≤ 1 / 2 := by rw [h0v, abs_of_pos (by norm_num)]; norm_num
  have bh1 : |val (f64w wH1)| ≤ 1 / 20 := by rw [h1v, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨cf, ce, -⟩ := rm_fma m r2f h1f h0f r2b bh1 bh0 (by norm_num)
  rw [two_u] at ce
  obtain ⟨ce', cb⟩ := lin_real r2e' hz bh0 bh1 hη ce
  obtain ⟨yf, ye, -⟩ := rm_fma m r2f cf onf r2b cb (C := 1) (by rw [ov, abs_one]) (by norm_num)
  rw [two_u] at ye
  obtain ⟨zq, zb⟩ := zq_real r2e' hz ce' cb
  unfold smallF
  simp only [ite_true]
  refine ⟨yf, ?_⟩
  rw [h0v, h1v] at zq
  rw [ov] at ye
  have hc := Real.one_le_cosh (F32.val x)
  rw [abs_of_pos (Real.cosh_pos _)]
  set Z := val (mul64M m (extM m x) (extM m x)) *
    val (fma64M m (mul64M m (extM m x) (extM m x)) (f64w wH1) (f64w wH0))
  have a1 := abs_add_le Z 1
  rw [abs_one] at a1
  have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 * (1 / 10000) := by norm_num
  have a2 : 1 / 2 ^ 52 * |Z + 1| ≤ 1 / 2 ^ 52 * (1001 / 1000) :=
    mul_le_mul_of_nonneg_left (by linarith only [a1, zb]) (by positivity)
  have y1 := abs_le.1 ye
  have z1 := abs_le.1 zq
  have p1 := abs_le.1 pc
  have c1 := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 52)
  rw [abs_le]
  constructor <;> linarith only [y1.1, y1.2, z1.1, z1.2, p1.1, p1.2, a2, hη, n, c1]


/-- **`2^-12 ≤ |x| < 2^-7`**: within `2·2^-52·|f(x)|`. -/
theorem smallF_spec (cosh : Bool) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 4096 ≤ |F32.val x|) (hhi : |F32.val x| < 1 / 128) :
    Fin64 (smallF cosh m x) ∧ |val (smallF cosh m x) - hypR cosh (F32.val x)| ≤
      2 / 2 ^ 52 * |hypR cosh (F32.val x)| := by
  cases cosh
  swap
  · exact smallC_spec m hx hhi
  obtain ⟨hrf, hrv⟩ := extM_spec m hx
  obtain ⟨⟨g0f, g0v⟩, ⟨g1f, g1v⟩, -, -⟩ := consts
  obtain ⟨bf, bv⟩ := bias_val
  have hη := two_η
  have hr : |val (extM m x)| ≤ 1 / 128 := by rw [hrv]; exact hhi.le
  obtain ⟨-, ps⟩ := polys (r := F32.val x) hhi.le
  obtain ⟨r2f, r2e, r2b⟩ := rm_mul m hrf hrf hr hr (by norm_num)
  rw [two_u] at r2e
  have hz : |F32.val x ^ 2| ≤ 1 / 16384 := by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hhi.le 2).trans (by norm_num)
  have r2e' : |val (mul64M m (extM m x) (extM m x)) - F32.val x ^ 2| ≤ 1 / 2 ^ 52 * (1 / 1000) := by
    rw [hrv, ← sq] at r2e
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 * (1 / 10000) := by norm_num
    exact r2e.trans (by linarith only [hz, hη, n])
  have bg0 : |val (f64w wG0)| ≤ 1 / 2 := by rw [g0v, abs_of_pos (by norm_num)]; norm_num
  have bg1 : |val (f64w wG1)| ≤ 1 / 20 := by rw [g1v, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨qf, qe, -⟩ := rm_fma m r2f g1f g0f r2b bg1 bg0 (by norm_num)
  rw [two_u] at qe
  obtain ⟨qe', qb⟩ := lin_real r2e' hz bg0 bg1 hη qe
  obtain ⟨wf, we, wb⟩ := rm_fma m r2f qf bf r2b qb (C := 1)
    (by rw [bv, abs_neg, abs_of_pos (by norm_num)]; norm_num) (by norm_num)
  obtain ⟨yf, ye, -⟩ := rm_fma m hrf wf hrf hr wb hr (by norm_num)
  rw [two_u] at we ye
  obtain ⟨zq, zb⟩ := zq_real r2e' hz qe' qb
  unfold smallF hypR
  simp only [Bool.false_eq_true, ite_false]
  refine ⟨yf, ?_⟩
  rw [hrv] at ye
  rw [g0v, g1v] at zq
  refine sinh_real hlo ?_ hη ?_ ye (P := F32.val x ^ 2 * (6004799503157333 / 36028797018963968 +
    4803846583559915 / 576460752303423488 * F32.val x ^ 2)) (le_of_eq_of_le (by congr 1; ring) ps)
    (by rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg _))
  · have := abs_sub_abs_le_abs_sub (F32.val x ^ 2 * (6004799503157333 / 36028797018963968 +
      4803846583559915 / 576460752303423488 * F32.val x ^ 2))
      (val (mul64M m (extM m x) (extM m x)) *
        val (fma64M m (mul64M m (extM m x) (extM m x)) (f64w wG1) (f64w wG0)))
    rw [abs_sub_comm] at this
    have n : (1 : ℝ) / 1000 / 2 ^ 52 ≤ 1 / 1000000 := by norm_num
    linarith only [this, zq, zb, n]
  · rw [bv] at we
    have a1 := abs_add_le (val (mul64M m (extM m x) (extM m x)) *
        val (fma64M m (mul64M m (extM m x) (extM m x)) (f64w wG1) (f64w wG0))) (-(1 / 2 ^ 53))
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 53)] at a1
    have w1 := abs_le.1 we
    have w2 := abs_le.1 zq
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 * (1 / 10000) := by norm_num
    have a2 : 1 / 2 ^ 52 * |val (mul64M m (extM m x) (extM m x)) *
        val (fma64M m (mul64M m (extM m x) (extM m x)) (f64w wG1) (f64w wG0)) + -(1 / 2 ^ 53)| ≤
        1 / 2 ^ 52 * (1 / 10000) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      norm_num at a1 zb ⊢; linarith only [a1, zb]
    rw [abs_le]
    norm_num [-one_div] at w1 w2 a2 hη n ⊢
    constructor <;> linarith only [w1.1, w1.2, w2.1, w2.2, a2, hη, n]

end Mathri.Sinh.Tab
