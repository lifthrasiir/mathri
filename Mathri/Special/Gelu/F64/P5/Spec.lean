/-
`mathri_gelu_p5` keeps its promise (`geluD_spec`): within `2^5` ulp of `gelu x`. Relative errors in
units of `2^-54`, an ulp being at least 2 of them (`mul_step`: a product adds its factors' errors and
less than 4.5):

* `7/8 ≤ a < 38.5` (`bigV_spec`): `erfcx(a/√2)` 12 (its cells less than 1, their sum 4, the rounded
  argument 7), `F` 6, `E` 5 twice, four products: 46;
* `2^-55 ≤ a < 7/8` (`smallK_spec`): `e^(-a²/2)` 10, `erfcx` 25, two products: 44;
* then `1 - v` for `x > 0` and the product with `x`: below 62, and the underflow of the last product
  at most an ulp, so below 32 ulp.
-/
module

public import Mathri.Special.Gelu.F64.P5.Fn
public import Mathri.Special.Gelu.F32.Data
public import Mathri.Erfc.F64.Data
public import Mathri.Special.Gelu.Spec
public import Mathri.Exp2.F64.AnyMode.Data
import Mathri.Special.Gelu.F32.Kernel
import Mathri.Special.Gelu.Real
import Mathri.Erfc.F64.Cell
import Mathri.Erfc.F64.Sq
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Abs
import FloatLib.Tactic.FloatDecide
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Gelu.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.Erfc (c64Sq c64CellM c64Sq_spec c64Cell_spec)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-! ## Products -/

/-- A product of `a ≈ A` and `b ≈ B` with one rounding, on reals. -/
theorem mul_real {a b y A B k1 k2 : ℝ} (hk1 : 0 ≤ k1) (hk1' : k1 ≤ 100) (hk2 : 0 ≤ k2)
    (hk2' : k2 ≤ 100) (h1 : |a - A| ≤ k1 / 2 ^ 54 * |A|) (h2 : |b - B| ≤ k2 / 2 ^ 54 * |B|)
    (hy : |y - a * b| ≤ 2 * u * |a * b| + 2 * η) :
    |y - A * B| ≤ (k1 + k2 + 17 / 4) / 2 ^ 54 * |A * B| + 2 * η := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  rw [hu] at hy
  generalize 2 * η = e at hy ⊢
  have hP : 0 ≤ |A| * |B| := by positivity
  have hb : |b| ≤ (1 + k2 / 2 ^ 54) * |B| := by
    have := abs_sub_abs_le_abs_sub b B; linarith only [this, h2]
  have e1 : |(a - A) * b| ≤ k1 / 2 ^ 54 * |A| * ((1 + k2 / 2 ^ 54) * |B|) := by
    rw [abs_mul]; exact mul_le_mul h1 hb (abs_nonneg _) (by positivity)
  have e2 : |A * (b - B)| ≤ |A| * (k2 / 2 ^ 54 * |B|) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hk : k1 * k2 ≤ 10000 := by
    have := mul_le_mul hk1' hk2' hk2 (by norm_num); linarith only [this]
  have e3 : k1 / 2 ^ 54 * |A| * ((1 + k2 / 2 ^ 54) * |B|) =
      k1 / 2 ^ 54 * (|A| * |B|) + k1 * k2 / 2 ^ 108 * (|A| * |B|) := by ring
  have e4 : k1 * k2 / 2 ^ 108 * (|A| * |B|) ≤ 10000 / 2 ^ 108 * (|A| * |B|) :=
    mul_le_mul_of_nonneg_right (by linarith only [hk]) hP
  have e5 : |A| * (k2 / 2 ^ 54 * |B|) = k2 / 2 ^ 54 * (|A| * |B|) := by ring
  have t1 := abs_add_le ((a - A) * b) (A * (b - B))
  rw [show (a - A) * b + A * (b - B) = a * b - A * B by ring] at t1
  have t2 := abs_add_le (a * b - A * B) (A * B)
  rw [sub_add_cancel] at t2
  have t3 := abs_add_le (y - a * b) (a * b - A * B)
  rw [sub_add_sub_cancel] at t3
  have k1P : k1 * (|A| * |B|) ≤ 100 * (|A| * |B|) := mul_le_mul_of_nonneg_right hk1' hP
  have k2P : k2 * (|A| * |B|) ≤ 100 * (|A| * |B|) := mul_le_mul_of_nonneg_right hk2' hP
  rw [abs_mul A B] at t2 ⊢
  rw [e3] at e1; rw [e5] at e2
  have g : |a * b - A * B| ≤ (k1 + k2) / 2 ^ 54 * (|A| * |B|) + 1 / 2 ^ 90 * (|A| * |B|) := by
    linarith only [t1, e1, e2, e4, hP]
  have g' : |a * b - A * B| ≤ 1 / 2 ^ 40 * (|A| * |B|) := by
    linarith only [g, k1P, k2P, hP]
  linarith only [t2, t3, hy, g, g', hP]

private theorem rel_abs {a A k : ℝ} (hk : k ≤ 100) (h : |a - A| ≤ k / 2 ^ 54 * |A|) :
    |a| ≤ 2 * |A| := by
  have h1 := abs_sub_abs_le_abs_sub a A
  have h2 : k * |A| ≤ 100 * |A| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  linarith only [h, h1, h2, abs_nonneg A]

/-- **A product** in the mode `m`, with the underflow of its rounding. -/
private theorem mul_last (m : Mode) {a b : Binary64} {A B k1 k2 : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (hk1 : 0 ≤ k1) (hk1' : k1 ≤ 100) (hk2 : 0 ≤ k2) (hk2' : k2 ≤ 100)
    (h1 : |val a - A| ≤ k1 / 2 ^ 54 * |A|) (h2 : |val b - B| ≤ k2 / 2 ^ 54 * |B|)
    (hA : |A| ≤ 100) (hB : |B| ≤ 2) :
    Fin64 (mul64M m a b) ∧
      |val (mul64M m a b) - A * B| ≤ (k1 + k2 + 17 / 4) / 2 ^ 54 * |A * B| + 2 * η := by
  have ha := rel_abs hk1' h1
  have hb := rel_abs hk2' h2
  obtain ⟨yf, ye⟩ := mulM_err (m := m) fa fb (le_big (by
    rw [abs_mul]
    have := mul_le_mul (ha.trans (by linarith only [hA] : 2 * |A| ≤ 200))
      (hb.trans (by linarith only [hB] : 2 * |B| ≤ 4)) (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num)))
  exact ⟨yf, mul_real hk1 hk1' hk2 hk2' h1 h2 ye⟩

/-- **A product** far from the underflow. -/
private theorem mul_step (m : Mode) {a b : Binary64} {A B k1 k2 : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (hk1 : 0 ≤ k1) (hk1' : k1 ≤ 100) (hk2 : 0 ≤ k2) (hk2' : k2 ≤ 100)
    (h1 : |val a - A| ≤ k1 / 2 ^ 54 * |A|) (h2 : |val b - B| ≤ k2 / 2 ^ 54 * |B|)
    (hA : |A| ≤ 100) (hB : |B| ≤ 2) (hlo : 1 / 2 ^ 900 ≤ |A * B|) :
    Fin64 (mul64M m a b) ∧
      |val (mul64M m a b) - A * B| ≤ (k1 + k2 + 9 / 2) / 2 ^ 54 * |A * B| := by
  obtain ⟨yf, ye⟩ := mul_last m fa fb hk1 hk1' hk2 hk2' h1 h2 hA hB
  refine ⟨yf, ye.trans ?_⟩
  have hη : 2 * η ≤ 1 / 2 ^ 60 * (1 / 2 ^ 900) := by norm_num [η]
  linarith only [hη, hlo]

/-! ## Reals -/

private theorem exp_near {q r e : ℝ} (he1 : e ≤ 1) (h : |q - r| ≤ e) :
    |Real.exp (-q) - Real.exp (-r)| ≤ 2 * e * Real.exp (-r) := by
  have e1 : Real.exp (-q) - Real.exp (-r) = Real.exp (-r) * (Real.exp (r - q) - 1) := by
    rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; ring
  have h' : |r - q| ≤ e := by rwa [abs_sub_comm]
  have h1 := Real.abs_exp_sub_one_le (h'.trans he1)
  rw [e1, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left (h1.trans (by linarith only [h'] : 2 * |r - q| ≤ 2 * e))
    (Real.exp_pos (-r)).le
  linarith only [this]

private theorem exp_low {t : ℝ} (h : t ≤ 372) : (1 : ℝ) / 2 ^ 600 ≤ Real.exp (-t) := by
  have h1 := Real.exp_one_lt_d9
  have e : Real.exp 372 = Real.exp 1 ^ 372 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 372 ≤ (3 : ℝ) ^ 372 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1]) 372
  have h3 : Real.exp (-372) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith only [h])
  refine le_trans ?_ h3
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
  rw [e]
  exact h2.trans (by norm_num)

/-- `|Φ(x) - 1/2| ≤ |x|/2`. -/
private theorem ncdf_near (x : ℝ) : |ncdf x - 1 / 2| ≤ |x| / 2 := by
  have hs := sqrt2_pos
  have e : ncdf x - 1 / 2 = erf (x / √2) / 2 := by
    unfold ncdf erfc; rw [neg_div, erf_neg]; ring
  have h3 := abs_erf_sub_erf_le (x / √2) 0
  rw [erf_zero, sub_zero, sub_zero] at h3
  have hpi : (177 / 100 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; have := Real.pi_gt_d2; linarith only [this]
  have hs2 : (14 / 10 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hk : 2 / √Real.pi ≤ 2 / (177 / 100) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
  have ht : |x / √2| ≤ |x| / (14 / 10) := by
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hs2.le
  have h4 := mul_le_mul hk ht (abs_nonneg _) (by norm_num)
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h3, h4, abs_nonneg x]

/-- From a relative error and an underflow term to ulps. -/
theorem to_ulp {y v : ℝ} (h : |y - v| ≤ 62 / 2 ^ 54 * |v| + 2 * η) :
    |y - v| ≤ 2 ^ (5 : ℤ) * ulp v := by
  have h1 := ulp_ge v
  have h2 := ulp64_ge_min v
  have hη : 2 * η = 2 ^ (-1074 : ℤ) := by norm_num [η]
  have h3 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  have h4 : (2 : ℝ) ^ (5 : ℤ) = 32 := by norm_num
  rw [h3] at h1
  rw [hη] at h
  rw [h4]
  clear hη
  generalize (2 : ℝ) ^ (-1074 : ℤ) = t at h h2
  linarith only [h, h1, h2]

/-- `1 - K` for `K ≈ k ≤ 1/2`, with the underflow term of `K`. -/
private theorem one_sub_real {K k y : ℝ} (hk : k ≤ 1 / 2)
    (hK : |K - k| ≤ 46 / 2 ^ 54 * k + 2 * η) (hy : |y - (1 - K)| ≤ 2 * u * |1 - K| + 2 * η) :
    |y - (1 - k)| ≤ 51 / 2 ^ 54 * |1 - k| := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  rw [hu] at hy
  obtain ⟨k1, k2⟩ := abs_le.1 hK
  rw [abs_of_pos (by linarith only [k2, hk, hη] : 0 < 1 - K)] at hy
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  rw [abs_of_pos (by linarith only [hk] : 0 < 1 - k), abs_le]
  constructor <;> linarith only [y1, y2, k1, k2, hk, hη]

/-! ## The big path -/

/-- `erfcx(a/√2)` from the cells of `erfc_p0` at the rounded argument. -/
private theorem cell_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (h1 : 7 / 8 ≤ val a)
    (h2 : val a < 77 / 2) {P : Binary64 × Binary64}
    (hP : P = c64CellM m Mathri.Erfc.F64.Data.words (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (mul64M m a (f64w wRS2))) &&& 0x7fffffffffffffff#64)) :
    Fin64 (add64M m P.1 P.2) ∧
      |val (add64M m P.1 P.2) - erfcx (val a / √2)| ≤ 12 / 2 ^ 54 * |erfcx (val a / √2)| ∧
      1 / 2 ^ 10 ≤ erfcx (val a / √2) := by
  obtain ⟨-, -, -, ⟨rf, rv⟩⟩ := consts
  have ha0 : 0 < val a := by linarith only [h1]
  obtain ⟨tf, te⟩ := mulM_err (m := m) fa rf (le_big (by
    rw [rv, abs_of_pos (by positivity)]; linarith only [h2, ha0]))
  rw [rv] at te
  have ht := arg_real (le_trans (by norm_num) h1) te
  have hs := sqrt2_pos
  have hT0 : 0 < val a / √2 := div_pos ha0 hs
  have hs14 : (141421 / 100000 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs15 : √2 ≤ (3 / 2 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hT1 : val a / √2 ≤ val a / (141421 / 100000) :=
    div_le_div_of_nonneg_left ha0.le (by norm_num) hs14.le
  have hT2 : val a / (3 / 2) ≤ val a / √2 := div_le_div_of_nonneg_left ha0.le hs hs15
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have hrel := erfcx_rel hT0 (by norm_num) (by norm_num) ht
  set t := ExecFloat.Binary.mul a (f64w wRS2) m with htd
  have ht0 : 7 / 16 < val t := by linarith only [t1, hT2, h1]
  have htu : val t < 109 / 4 := by linarith only [t2, hT1, h2]
  have hta : |val t| = val t := abs_of_pos (by linarith only [ht0])
  -- the word of `t`
  have w1 : wordAbs 0x3fdc000000000000 = 7 / 16 := by unfold wordAbs; norm_num
  have w2 : wordAbs 0x403b400000000000 = 109 / 4 := by unfold wordAbs; norm_num
  have c1 := word_cmp tf (c := 0x3fdc000000000000) (by norm_num)
  have c2 := word_cmp tf (c := 0x403b400000000000) (by norm_num)
  rw [w1, hta] at c1; rw [w2, hta] at c2
  have b1 : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits t % 2 ^ 63 := by
    by_contra h; exact absurd (c1.1 (not_le.1 h)) (not_lt.2 ht0.le)
  have b2 : ExecFloat.Binary.toNatBits t % 2 ^ 63 < 0x403b400000000000 := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h' | h'
    · exact absurd (c2.2.2 h') (not_lt.2 htu.le)
    · exact absurd (c2.2.1 h'.symm) htu.ne
  have hbv : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t % 2 ^ 63) := by
    apply BitVec.eq_of_toNat_eq
    have e := sp64_absW t
    refine e.trans ?_
    rw [BitVec.toNat_ofNat]
    omega
  obtain ⟨pf, qf, pe, pq, p8, p1⟩ := c64Cell_spec m tf rfl b1 b2
  have hP' : P = c64CellM m Mathri.Erfc.F64.Data.words
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t % 2 ^ 63)) := by rw [hP]; exact congrArg _ hbv
  rw [← hP'] at pf qf pe pq p8 p1
  rw [hta] at pe
  have hxB : (Mathri.Erfc.xB : ℝ) = 1 / 2 ^ 57 := by unfold Mathri.Erfc.xB; push_cast; ring
  rw [hxB] at pe
  set X := erfcx (val a / √2) with hX
  have hX0 : 0 < X := erfcx_pos _
  have hrel' := hrel.trans
    (mul_le_mul_of_nonneg_right (by norm_num :
      (13 / 2 ^ 55 * (1 + 2 * (13 / 2 ^ 55)) : ℝ) ≤ 7 / 2 ^ 54) hX0.le)
  obtain ⟨r1, r2⟩ := abs_le.1 hrel'
  obtain ⟨q1, q2⟩ := abs_le.1 pq
  obtain ⟨e1, e2⟩ := abs_le.1 pe
  have hsum : |val P.1 + val P.2| ≤ 1024 := by
    rw [abs_le]; constructor <;> linarith only [q1, q2, p8, p1]
  obtain ⟨sf, se⟩ := addM_err (m := m) pf qf (le_big hsum)
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  rw [hu, abs_of_pos (by linarith only [q1, p8] : 0 < val P.1 + val P.2)] at se
  obtain ⟨s1, s2⟩ := abs_le.1 se
  have hXl : 1 / 2 ^ 10 ≤ X := by linarith only [q1, p8, e2, r2, hX0]
  refine ⟨sf, ?_, hXl⟩
  rw [abs_of_pos hX0, abs_le]
  constructor <;> linarith only [s1, s2, e1, e2, r1, r2, hXl, hη]

set_option maxHeartbeats 1000000 in
/-- **The big path**: `bigV ≈ 2s·Φ(-a)`, for `7/8 ≤ a < 38.5`. -/
private theorem bigV_spec (m : Mode) {s a : Binary64} (fs : Fin64 s) (fa : Fin64 a)
    (h1 : 7 / 8 ≤ val a) (h2 : val a < 77 / 2) (hs1 : 1 / 4 ≤ |val s|) (hs2 : |val s| ≤ 20) :
    Fin64 (bigV T512 Mathri.Erfc.F64.Data.words m s a) ∧
      |val (bigV T512 Mathri.Erfc.F64.Data.words m s a) - 2 * val s * ncdf (-val a)| ≤
        46 / 2 ^ 54 * |2 * val s * ncdf (-val a)| + 2 * η := by
  obtain ⟨-, ⟨hf, hv⟩, -, -⟩ := consts
  have ha0 : 0 < val a := by linarith only [h1]
  -- `y = a/2`
  have hgr : OnGrid (val a * (1 / 2)) := by
    have := onGrid_half (onGrid_val fa) (by
      rw [abs_of_pos ha0]
      refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -1)) ?_
      norm_num; linarith only [h1])
    convert this using 1; ring
  obtain ⟨yf, yv⟩ := mulM_exact (m := m) fa hf (le_big (by
    rw [hv, abs_of_pos (by positivity)]; linarith only [h2])) (by rw [hv]; exact hgr)
  rw [hv] at yv
  have hya : |val (ExecFloat.Binary.mul a (f64w wHalf) m)| = val a * (1 / 2) := by
    rw [yv, abs_of_pos (by positivity)]
  obtain ⟨hhf, hlf, hh0, hh1, -, hsum, hl⟩ := c64Sq_spec m yf (by rw [hya]; linarith only [h1])
    (by rw [hya]; linarith only [h2])
  rw [yv] at hsum hl
  have hy2 : (val a * (1 / 2)) ^ 2 ≤ 371 := by
    have := mul_self_le_mul_self ha0.le h2.le; linarith only [this]
  have hy0 : 0 ≤ (val a * (1 / 2)) ^ 2 := sq_nonneg _
  set XX := c64Sq m (ExecFloat.Binary.mul a (f64w wHalf) m) with hXX
  set Y := (val a * (1 / 2)) ^ 2 with hY
  obtain ⟨u1, u2⟩ := abs_le.1 hsum
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  -- `E`
  have hXhu : val XX.1 ≤ 372 := by linarith only [u2, l1, hy2, hy0]
  obtain ⟨Ef, Ee, -⟩ := Exp.expE_spec tab512OK m (neg_fin hhf) (by
    rw [val_neg hhf, abs_neg, abs_of_pos (by linarith only [hh0])]; linarith only [hXhu])
  rw [val_neg hhf] at Ee
  have hE0 := Real.exp_pos (-val XX.1)
  have hE1 : Real.exp (-val XX.1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hh0])
  have hEl := exp_low hXhu
  -- `F`
  have hl1 : |val XX.2 + val XX.2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [l1, l2, hy2]
  obtain ⟨qf, qe⟩ := addM_err (m := m) hlf hlf (le_big (hl1.trans (by norm_num)))
  rw [hu] at qe
  set q := ExecFloat.Binary.add XX.2 XX.2 m with hq
  have hqa : |val q| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val q) (val XX.2 + val XX.2)
    linarith only [this, qe, hl1, hη]
  obtain ⟨Ff, Fe, -⟩ := Exp.expE_spec tab512OK m (neg_fin qf) (by
    rw [val_neg qf, abs_neg]; linarith only [hqa])
  rw [val_neg qf] at Fe
  set r := 2 * Y - 2 * val XX.1 with hr
  have hl2 : |val XX.2 + val XX.2| ≤ 742 / 2 ^ 22 := by
    rw [abs_le]; constructor <;> linarith only [l1, l2, hy2]
  have hqr : |val q - r| ≤ 1 / 2 ^ 60 := by
    obtain ⟨q1, q2⟩ := abs_le.1 qe
    rw [hr, abs_le]
    constructor <;> linarith only [q1, q2, u1, u2, hl2, hy2, hη]
  have hEF := exp_near (by norm_num) hqr
  set R := Real.exp (-r) with hR
  have hR0 : 0 < R := Real.exp_pos _
  obtain ⟨q1, q2⟩ := abs_le.1 hqr
  have hrs : |r| ≤ 1 / 2 ^ 10 := by
    rw [hr, abs_le]
    constructor <;> linarith only [u1, u2, l1, l2, hy2]
  obtain ⟨rs1, rs2⟩ := abs_le.1 hrs
  have hR2 : R ≤ 2 := by
    have := Real.abs_exp_sub_one_le (x := -r) (by rw [abs_neg]; exact hrs.trans (by norm_num))
    rw [abs_neg] at this
    linarith only [(abs_le.1 this).2, hrs]
  have hRl : 1 / 2 ≤ R := by
    have := Real.add_one_le_exp (-r); linarith only [this, rs2]
  have Fe' : |val (Exp.expE T512 m (-q)) - R| ≤ 6 / 2 ^ 54 * |R| := by
    rw [abs_of_pos hR0]
    have h3 := abs_sub_le (val (Exp.expE T512 m (-q))) (Real.exp (-val q)) R
    have h4 := (abs_le.1 hEF).2
    linarith only [h3, h4, hEF, Fe, hR0]
  -- the cells
  obtain ⟨Pf, Pe, Pl⟩ := cell_spec m fa h1 h2 rfl
  set X := erfcx (val a / √2) with hX
  have hX1 : X ≤ 1 := erfcx_le_one (div_pos ha0 sqrt2_pos).le
  have hXa : |X| = X := abs_of_pos (erfcx_pos _)
  have hRa : |R| = R := abs_of_pos hR0
  set V := Real.exp (-val XX.1) with hV
  have hVa : |V| = V := abs_of_pos hE0
  have hs0 : 0 < |val s| := by linarith only [hs1]
  -- the products
  have z1 : 1 / 2 ^ 12 ≤ |val s| * X := by
    have := mul_le_mul hs1 Pl (by positivity) hs0.le; linarith only [this]
  have z1' : |val s| * X ≤ 20 := by
    have := mul_le_mul hs2 hX1 (erfcx_pos _).le (by norm_num); linarith only [this]
  have z2 : 1 / 2 ^ 13 ≤ |val s| * X * R := by
    have := mul_le_mul z1 hRl (by norm_num) (by linarith only [z1]); linarith only [this]
  have z2' : |val s| * X * R ≤ 40 := by
    have := mul_le_mul z1' hR2 hR0.le (by norm_num); linarith only [this]
  have z3 : 1 / 2 ^ 700 ≤ |val s| * X * R * V := by
    have := mul_le_mul z2 hEl (by positivity) (by linarith only [z2])
    refine le_trans ?_ this; norm_num
  have z3' : |val s| * X * R * V ≤ 40 := by
    have := mul_le_mul z2' hE1 hE0.le (by norm_num); linarith only [this]
  obtain ⟨f1, e1⟩ := mul_step m fs Pf (k1 := 0) (k2 := 12) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by rw [sub_self, abs_zero]; positivity) Pe (hs2.trans (by norm_num))
    (by rw [hXa]; linarith only [hX1]) (by
      rw [abs_mul, hXa]; exact le_trans (by norm_num) z1)
  obtain ⟨f2, e2⟩ := mul_step m f1 Ff (by norm_num) (by norm_num) (by norm_num) (by norm_num) e1 Fe'
    (by rw [abs_mul, hXa]; linarith only [z1']) (by rw [hRa]; exact hR2) (by
      rw [abs_mul, abs_mul, hXa, hRa]; exact le_trans (by norm_num) z2)
  have Ee' : |val (Exp.expE T512 m (-XX.1)) - V| ≤ 5 / 2 ^ 54 * |V| := by rw [hVa]; exact Ee
  obtain ⟨f3, e3⟩ := mul_step m f2 Ef (by norm_num) (by norm_num) (by norm_num) (by norm_num) e2 Ee'
    (by rw [abs_mul, abs_mul, hXa, hRa]; linarith only [z2'])
    (by rw [hVa]; linarith only [hE1]) (by
      rw [abs_mul, abs_mul, abs_mul, hXa, hRa, hVa]; exact le_trans (by norm_num) z3)
  obtain ⟨f4, e4⟩ := mul_last m f3 Ef (by norm_num) (by norm_num) (by norm_num) (by norm_num) e3 Ee'
    (by rw [abs_mul, abs_mul, abs_mul, hXa, hRa, hVa]; linarith only [z3'])
    (by rw [hVa]; linarith only [hE1])
  -- the value
  have hval : val s * X * R * V * V = 2 * val s * ncdf (-val a) := by
    have e5 : R * V * V = Real.exp (-(val a * val a / 2)) := by
      rw [hR, hV, ← Real.exp_add, ← Real.exp_add, hr, hY]; congr 1; ring
    rw [ncdf_neg_eq, ← e5]; ring
  rw [hval] at e4
  refine ⟨f4, e4.trans ?_⟩
  have := mul_le_mul_of_nonneg_right (by norm_num :
    ((0 + 12 + 9 / 2 + 6 + 9 / 2 + 5 + 9 / 2 + 5 + 17 / 4) / 2 ^ 54 : ℝ) ≤ 46 / 2 ^ 54)
    (abs_nonneg (2 * val s * ncdf (-val a)))
  linarith only [this]

/-! ## The small path -/

set_option maxHeartbeats 1000000 in
/-- **`geluf`'s kernel on a binary64** `2^-55 ≤ a < 7/8`. -/
private theorem smallK_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 55 ≤ val a)
    (h1 : val a < 7 / 8) :
    Fin64 (geluK T512 F32.Data.words m a) ∧
      |val (geluK T512 F32.Data.words m a) - ncdf (-val a)| ≤ 44 / 2 ^ 54 * |ncdf (-val a)| := by
  obtain ⟨-, ⟨hf, hv⟩, -, ⟨rf, rv⟩⟩ := consts
  have ha0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  have hgr : OnGrid (val a * (1 / 2)) := by
    have := onGrid_half (onGrid_val fa) (by
      rw [abs_of_pos ha0]
      refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -55)) ?_
      rw [show (2 : ℝ) ^ (-55 : ℤ) = 1 / 2 ^ 55 by norm_num]; exact h0)
    convert this using 1; ring
  obtain ⟨yf, yv⟩ := mulM_exact (m := m) fa hf (le_big (by
    rw [hv, abs_of_pos (by positivity)]; linarith only [h1])) (by rw [hv]; exact hgr)
  rw [hv] at yv
  have haa : val a * (1 / 2) * val a ≤ 49 / 128 := by
    have := mul_self_le_mul_self ha0.le h1.le; linarith only [this]
  have haa0 : 0 ≤ val a * (1 / 2) * val a := by positivity
  obtain ⟨qf, qe⟩ := mulM_err (m := m) yf fa (le_big (by
    rw [yv, abs_of_nonneg haa0]; linarith only [haa]))
  rw [yv, hu, abs_of_nonneg haa0] at qe
  set q := ExecFloat.Binary.mul (ExecFloat.Binary.mul a (f64w wHalf) m) a m with hq
  have hqr : |val q - val a * (1 / 2) * val a| ≤ 2 / 2 ^ 54 := by linarith only [qe, haa, hη]
  obtain ⟨q1, q2⟩ := abs_le.1 hqr
  obtain ⟨Ef, Ee, -⟩ := Exp.expE_spec tab512OK m (neg_fin qf) (by
    rw [val_neg qf, abs_neg, abs_lt]; constructor <;> linarith only [q1, q2, haa, haa0])
  rw [val_neg qf] at Ee
  have hEF := exp_near (by norm_num) hqr
  set V := Real.exp (-(val a * (1 / 2) * val a)) with hV
  have hV0 : 0 < V := Real.exp_pos _
  have hV1 : V ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [haa0])
  have hVl : 1 / 2 ≤ V := by
    have := Real.add_one_le_exp (-(val a * (1 / 2) * val a)); linarith only [this, haa]
  have hVa : |V| = V := abs_of_pos hV0
  have Ee' : |val (Exp.expE T512 m (-q)) - V| ≤ 10 / 2 ^ 54 * |V| := by
    rw [hVa]
    have h3 := abs_sub_le (val (Exp.expE T512 m (-q))) (Real.exp (-val q)) V
    linarith only [h3, (abs_le.1 hEF).2, hEF, Ee, hV0]
  -- the polynomial
  obtain ⟨tf, te⟩ := mulM_err (m := m) fa rf (le_big (by
    rw [rv, abs_of_pos (by positivity)]; linarith only [h1, ha0]))
  rw [rv] at te
  have ht := arg_real (le_trans (by norm_num) h0) te
  have hs := sqrt2_pos
  have hT0 : 0 < val a / √2 := div_pos ha0 hs
  have hs1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hT1 : val a / √2 ≤ val a := div_le_self ha0.le hs1.le
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨Pf, Pe, -⟩ := poly_spec m tf (by linarith only [t1, hT0])
    (by linarith only [t2, hT1, h1])
  have hrel := erfcx_rel hT0 (by norm_num) (by norm_num) ht
  set X := erfcx (val a / √2) with hX
  have hX0 : 0 < X := erfcx_pos _
  have hX1 : X ≤ 1 := erfcx_le_one hT0.le
  have hXa : |X| = X := abs_of_pos hX0
  have hXl : 1 / 1000 ≤ X := by
    have := (abs_le.1 (erfcx_lip hT0.le (le_refl (0 : ℝ)))).1
    have h5 := erfcx_anti (Set.mem_Ici.2 hT0.le) (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1))
      (by linarith only [hT1, h1])
    have h6 := erfcx_lower (by norm_num : (0 : ℝ) ≤ 1)
    have h7 : (1 / 2 : ℝ) ≤ 2 / √Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.2 Real.pi_pos)]
      have : √Real.pi ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; have := Real.pi_lt_four; linarith only [this]
      linarith only [this]
    linarith only [h5, h6, h7]
  have hrel' := hrel.trans
    (mul_le_mul_of_nonneg_right (by norm_num :
      (13 / 2 ^ 55 * (1 + 2 * (13 / 2 ^ 55)) : ℝ) ≤ 7 / 2 ^ 54) hX0.le)
  set t := ExecFloat.Binary.mul a (f64w wRS2) m with htd
  have Pe' : |val (geluP m F32.Data.words t (cellIdx m t)) - X| ≤ 25 / 2 ^ 54 * |X| := by
    rw [hXa]
    have h3 := abs_sub_le (val (geluP m F32.Data.words t (cellIdx m t))) (erfcx (val t)) X
    linarith only [h3, Pe, hrel', (abs_le.1 hrel').2, hX0]
  have z1 : 1 / 2000 ≤ V * X := by
    have := mul_le_mul hVl hXl (by norm_num) hV0.le; linarith only [this]
  obtain ⟨f1, e1⟩ := mul_step m Ef Pf (by norm_num) (by norm_num) (by norm_num) (by norm_num) Ee' Pe'
    (by rw [hVa]; linarith only [hV1]) (by rw [hXa]; linarith only [hX1]) (by
      rw [abs_mul, hVa, hXa]; exact le_trans (by norm_num) z1)
  have hVX : V * X ≤ 1 := by
    have := mul_le_mul hV1 hX1 hX0.le (by norm_num); linarith only [this]
  obtain ⟨f2, e2⟩ := mul_step m f1 hf (k2 := 0) (B := 1 / 2) (by norm_num) (by norm_num) le_rfl
    (by norm_num) e1 (by rw [hv, sub_self, abs_zero]; positivity)
    (by rw [abs_mul, hVa, hXa]; linarith only [hVX]) (by norm_num) (by
      rw [abs_mul, abs_mul, hVa, hXa, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right z1 (by norm_num)); norm_num)
  have hval : V * X * (1 / 2) = ncdf (-val a) := by
    rw [ncdf_neg_eq, hV, hX, show val a * (1 / 2) * val a = val a * val a / 2 by ring]; ring
  rw [hval] at e2
  exact ⟨f2, e2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

/-! ## The shell -/

/-- `x·(1 - k)`, `k = Φ(-x)`, for `x > 0`: from `K ≈ k` within `46·2^-54` and an underflow. -/
private theorem pos_spec (m : Mode) {x K : Binary64} (hx : Fin64 x) (h0 : 0 < val x)
    (h1 : val x < 77 / 2) (fK : Fin64 K)
    (hK : |val K - ncdf (-val x)| ≤ 46 / 2 ^ 54 * |ncdf (-val x)| + 2 * η) :
    Fin64 (mul64M m x (sub64M m (f64w wOne) K)) ∧
      |val (mul64M m x (sub64M m (f64w wOne) K)) - gelu (val x)| ≤
        2 ^ (5 : ℤ) * ulp (gelu (val x)) := by
  obtain ⟨⟨onf, onv⟩, -⟩ := consts
  have hk0 := ncdf_pos (-val x)
  rw [abs_of_pos hk0] at hK
  have hk2 : ncdf (-val x) ≤ 1 / 2 := by
    have : ncdf (-val x) = 1 / 2 - erf (val x / √2) / 2 := by
      unfold ncdf erfc; rw [neg_neg]; ring
    have h2 := erf_pos (div_pos h0 sqrt2_pos)
    linarith only [this, h2]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  obtain ⟨k1, k2⟩ := abs_le.1 hK
  obtain ⟨sf, se⟩ := subM_err (m := m) onf fK (le_big (by
    rw [onv, abs_le]; constructor <;> linarith only [k1, k2, hk0, hk2, hη]))
  rw [onv] at se
  have hS := one_sub_real hk2 hK se
  have hS1 : |1 - ncdf (-val x)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hk0, hk2]
  obtain ⟨yf, ye⟩ := mul_last m hx sf (k1 := 0) (k2 := 51) (A := val x) (B := 1 - ncdf (-val x))
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by rw [sub_self, abs_zero]; positivity) hS
    (by rw [abs_of_pos h0]; linarith only [h1]) (hS1.trans (by norm_num))
  have hg : val x * (1 - ncdf (-val x)) = gelu (val x) := by rw [ncdf_neg]; unfold gelu; ring
  rw [hg] at ye
  refine ⟨yf, to_ulp (ye.trans ?_)⟩
  have := mul_le_mul_of_nonneg_right (by norm_num : ((0 + 51 + 17 / 4) / 2 ^ 54 : ℝ) ≤ 62 / 2 ^ 54)
    (abs_nonneg (gelu (val x)))
  linarith only [this]

/-- `x/2`, for `|x| < 2^-55`. -/
private theorem tiny_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h : |val x| < 1 / 2 ^ 55) :
    Fin64 (mul64M m x (f64w wHalf)) ∧
      |val (mul64M m x (f64w wHalf)) - gelu (val x)| ≤ 2 ^ (5 : ℤ) * ulp (gelu (val x)) := by
  obtain ⟨-, ⟨hf, hv⟩, -, -⟩ := consts
  obtain ⟨yf, ye⟩ := mul_last m hx hf (k1 := 0) (k2 := 0) (A := val x) (B := 1 / 2) le_rfl
    (by norm_num) le_rfl (by norm_num) (by rw [sub_self, abs_zero]; positivity)
    (by rw [hv, sub_self, abs_zero]; positivity) (h.le.trans (by norm_num)) (by norm_num)
  refine ⟨yf, to_ulp ?_⟩
  have hn := ncdf_near (val x)
  have hx0 := abs_nonneg (val x)
  have hd : |val x * (1 / 2) - gelu (val x)| ≤ |val x| * (1 / 2 ^ 56) := by
    unfold gelu
    rw [← mul_sub, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hn, h]) hx0
  have hl : |val x| * (1 / 4) ≤ |gelu (val x)| := by
    unfold gelu
    rw [abs_mul, abs_of_pos (ncdf_pos _)]
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 hn).1, h]) hx0
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ye
  have h3 := abs_sub_le (val (mul64M m x (f64w wHalf))) (val x * (1 / 2)) (gelu (val x))
  refine h3.trans ((add_le_add ye hd).trans ?_)
  linarith only [hl, hx0]

private theorem exp741 {t : ℝ} (h : 741 ≤ t) : Real.exp (-t) ≤ 1 / 2 ^ 1068 := by
  have e2 := exp_nat_ge 741
  have h3 : Real.exp (-t) ≤ Real.exp (-((741 : ℕ) : ℝ)) :=
    Real.exp_le_exp.2 (by push_cast; linarith only [h])
  refine h3.trans ?_
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ e2)
  norm_num

/-- `a·Φ(-a) ≤ 2^-1069` for `a ≥ 38.5`. -/
private theorem far {a : ℝ} (h : 77 / 2 ≤ a) : a * ncdf (-a) ≤ 1 / 2 ^ 1069 := by
  have h1 := tail_le (by linarith only [h] : 0 < a)
  have h2 := exp741 (t := a * a / 2) (by
    have := mul_self_le_mul_self (by norm_num) h; linarith only [this])
  have e : (1 : ℝ) / 2 ^ 1069 = 1 / 2 ^ 1068 / 2 := by rw [pow_succ]; ring
  rw [e]
  generalize (1 : ℝ) / 2 ^ 1068 = t at h2 ⊢
  linarith only [h1, h2]

/-- `|x|` as the program reads it. -/
private theorem abs_bits {x : Binary64} (hx : Fin64 x) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat : Binary64) = |val x| := by
  have e : (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat : Binary64) = ExecFloat.Binary.abs x := by
    have h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
    rw [h, ← toNatBits_abs64 x, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [e]
  exact ⟨abs_fin hx, val_abs hx⟩

set_option maxHeartbeats 1000000 in
/-- **Every finite input**: within `2^5` ulp of `gelu x`, in the mode `m`. -/
theorem geluD_fin (m : Mode) {x : Binary64} (hx : Fin64 x) :
    Fin64 (geluD T512 F32.Data.words Mathri.Erfc.F64.Data.words m x) ∧
      |val (geluD T512 F32.Data.words Mathri.Erfc.F64.Data.words m x) - gelu (val x)| ≤
        2 ^ (5 : ℤ) * ulp (gelu (val x)) := by
  obtain ⟨-, ⟨hf, hv⟩, -, -⟩ := consts
  obtain ⟨af, av⟩ := abs_bits hx
  have hw := toNatBits_lt64 x
  have hlt := sp64_fin_lt hx
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    sp64_bits x
  obtain ⟨s1, s2, s3, s4⟩ := val_word_sign x hx
  have w1 : wordAbs wLo = 1 / 2 ^ 55 := by unfold wordAbs wLo; norm_num
  have w2 : wordAbs wMid = 7 / 8 := by unfold wordAbs wMid; norm_num
  have w3 : wordAbs wEnd = 77 / 2 := by unfold wordAbs wEnd; norm_num
  have c1 := word_cmp hx (c := wLo) (by unfold wLo; norm_num)
  have c2 := word_cmp hx (c := wMid) (by unfold wMid; norm_num)
  have c3 := word_cmp hx (c := wEnd) (by unfold wEnd; norm_num)
  rw [w1] at c1; rw [w2] at c2; rw [w3] at c3
  have ge_of : ∀ {c : ℕ} {v : ℝ}, (ExecFloat.Binary.toNatBits x % 2 ^ 63 = c → |val x| = v) →
      (c < ExecFloat.Binary.toNatBits x % 2 ^ 63 → v < |val x|) →
      c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → v ≤ |val x| := by
    intro c v h1 h2 h
    rcases h.lt_or_eq with h | h
    · exact (h2 h).le
    · exact (h1 h.symm).ge
  have k1 : (BitVec.ofNat 64 wLo).toNat = wLo := by decide
  have k2 : (BitVec.ofNat 64 wMid).toNat = wMid := by decide
  have k3 : (BitVec.ofNat 64 wEnd).toNat = wEnd := by decide
  have k4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have k5 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  set a : Binary64 := ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat with had
  unfold geluD
  dsimp only
  rw [← had, hax, hux, k1, k2, k3, k4, k5]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wLo
  · rw [ite_eq_left h1]; exact tiny_spec m hx (c1.1 h1)
  rw [ite_eq_right h1]
  have g1 := ge_of c1.2.1 c1.2.2 (not_lt.1 h1)
  have hx0 : val x ≠ 0 := by
    intro h; rw [h, abs_zero] at g1; exact absurd g1 (not_le.2 (by positivity))
  have hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63 → 0 < val x := fun h =>
    lt_of_le_of_ne (s1 h) (Ne.symm hx0)
  have hneg : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 → val x < 0 := fun h =>
    lt_of_le_of_ne (s2 (not_lt.1 h)) hx0
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wMid
  · rw [ite_eq_left h2]
    have g2 := c2.1 h2
    obtain ⟨kf, ke⟩ := smallK_spec m af (by rw [av]; exact g1) (by rw [av]; exact g2)
    rw [av] at ke
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [ite_eq_left hs]
      have hp := hpos hs
      rw [abs_of_pos hp] at ke g2
      refine pos_spec m hx hp (by linarith only [g2]) kf (ke.trans ?_)
      have hη : 0 ≤ 2 * η := by norm_num [η]
      have := mul_le_mul_of_nonneg_right (by norm_num : (44 / 2 ^ 54 : ℝ) ≤ 46 / 2 ^ 54)
        (abs_nonneg (ncdf (-val x)))
      linarith only [this, hη]
    · rw [ite_eq_right hs]
      have hn := hneg hs
      rw [abs_of_neg hn, neg_neg] at ke
      obtain ⟨yf, ye⟩ := mul_last m hx kf (k1 := 0) (k2 := 44) (A := val x) (B := ncdf (val x))
        le_rfl (by norm_num) (by norm_num) (by norm_num) (by rw [sub_self, abs_zero]; positivity) ke
        (by linarith only [g2])
        (by rw [abs_of_pos (ncdf_pos _)]; linarith only [ncdf_lt_one (val x)])
      refine ⟨yf, to_ulp (ye.trans ?_)⟩
      have := mul_le_mul_of_nonneg_right
        (by norm_num : ((0 + 44 + 17 / 4) / 2 ^ 54 : ℝ) ≤ 62 / 2 ^ 54)
        (abs_nonneg (val x * ncdf (val x)))
      unfold gelu
      linarith only [this]
  rw [ite_eq_right h2]
  have g2 := ge_of c2.2.1 c2.2.2 (not_lt.1 h2)
  by_cases h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wEnd
  · rw [ite_eq_left h3]
    have g3 := c3.1 h3
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [ite_eq_left hs]
      have hp := hpos hs
      obtain ⟨vf, ve⟩ := bigV_spec m hf af (by rw [av]; exact g2) (by rw [av]; exact g3)
        (by rw [hv]; norm_num) (by rw [hv]; norm_num)
      rw [av, hv, abs_of_pos hp, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] at ve
      rw [abs_of_pos hp] at g3
      exact pos_spec m hx hp g3 vf ve
    · rw [ite_eq_right hs]
      have hn := hneg hs
      -- `x/2`, exactly
      have hgr : OnGrid (val x * (1 / 2)) := by
        have := onGrid_half (onGrid_val hx) (le_trans (by
          refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -1)) ?_
          norm_num) g2)
        convert this using 1; ring
      obtain ⟨yf, yv⟩ := mulM_exact (m := m) hx hf (le_big (by
        rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [g3]))
        (by rw [hv]; exact hgr)
      rw [hv] at yv
      have hya : |val (ExecFloat.Binary.mul x (f64w wHalf) m)| = |val x| * (1 / 2) := by
        rw [yv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      obtain ⟨vf, ve⟩ := bigV_spec m yf af (by rw [av]; exact g2) (by rw [av]; exact g3)
        (by rw [hya]; linarith only [g2]) (by rw [hya]; linarith only [g3])
      rw [av, yv, abs_of_neg hn, neg_neg, show 2 * (val x * (1 / 2)) = val x by ring] at ve
      refine ⟨vf, to_ulp (ve.trans ?_)⟩
      have := mul_le_mul_of_nonneg_right (by norm_num : (46 / 2 ^ 54 : ℝ) ≤ 62 / 2 ^ 54)
        (abs_nonneg (val x * ncdf (val x)))
      unfold gelu
      linarith only [this]
  rw [ite_eq_right h3, ite_eq_right (by omega)]
  have g3 := ge_of c3.2.1 c3.2.2 (not_lt.1 h3)
  have hfar := far g3
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left hs]
    have hp := hpos hs
    rw [abs_of_pos hp] at hfar g3
    refine ⟨hx, to_ulp ?_⟩
    have hg : val x - gelu (val x) = val x * ncdf (-val x) := by
      rw [ncdf_neg]; unfold gelu; ring
    have hg2 : gelu (val x) = val x - val x * ncdf (-val x) := by linarith only [hg]
    have hsm : (1 : ℝ) / 2 ^ 1069 ≤ 1 / 2 ^ 60 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hfar' := hfar.trans hsm
    have hη : 0 ≤ 2 * η := by norm_num [η]
    have hnn : 0 ≤ val x * ncdf (-val x) := mul_nonneg hp.le (ncdf_pos _).le
    rw [hg, abs_of_nonneg hnn, hg2, abs_of_pos (by linarith only [hfar', g3])]
    linarith only [hfar', g3, hη]
  · rw [ite_eq_right hs]
    have hn := hneg hs
    obtain ⟨f, v⟩ := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
    refine ⟨f, ?_⟩
    have v' : val (ExecFloat.Binary.ofNatBits (2 ^ 63) : Binary64) = 0 := by
      refine Eq.trans ?_ (v.trans (by norm_num))
      rw [show 2 ^ 63 = 0x8000000000000000 by norm_num]
    rw [v', zero_sub, abs_neg]
    unfold gelu
    rw [abs_mul, abs_of_pos (ncdf_pos _)]
    rw [abs_of_neg hn, neg_neg] at hfar
    rw [abs_of_neg hn]
    refine hfar.trans ?_
    have h9 := ulp64_ge_min (val x * ncdf (val x))
    have e : (1 : ℝ) / 2 ^ 1069 = 2 ^ (5 : ℤ) * 2 ^ (-1074 : ℤ) := by
      rw [← zpow_add₀ (by norm_num), one_div, ← zpow_natCast, ← zpow_neg]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left h9 (by positivity)

set_option maxRecDepth 100000 in
/-- `±0·(1/2) = ±0`. -/
private theorem zero_half :
    mul64M .nearest (ExecFloat.Binary.ofNatBits 0) (f64w wHalf) = ExecFloat.Binary.ofNatBits 0 ∧
    mul64M .nearest (ExecFloat.Binary.ofNatBits 0x8000000000000000) (f64w wHalf) =
      ExecFloat.Binary.ofNatBits 0x8000000000000000 := by
  constructor <;> float_decide [mul64M, f64w, wHalf]

/-- **`mathri_gelu_p5` keeps its promise.** -/
theorem geluD_spec :
    GeluSpec64 (geluD T512 F32.Data.words Mathri.Erfc.F64.Data.words .nearest) 5 := by
  have k1 : (BitVec.ofNat 64 wLo).toNat = 0x3c80000000000000 := by decide
  have k2 : (BitVec.ofNat 64 wMid).toNat = 0x3fec000000000000 := by decide
  have k3 : (BitVec.ofNat 64 wEnd).toNat = 0x4043400000000000 := by decide
  have k5 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
  refine ⟨fun x hx => geluD_fin .nearest hx, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
    have hw := sp64_nan_word hx
    unfold geluD
    dsimp only
    rw [hax, k1, k2, k3, k5, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    decide
  · unfold geluD; simp +decide only
  · unfold geluD; simp +decide only
  · have hz := sp64_zero hx h0
    have hw := toNatBits_lt64 x
    have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
    unfold geluD
    dsimp only
    rw [hax, k1, ite_eq_left (by omega)]
    have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by
      omega
    rcases this with h | h
    · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; exact zero_half.1
    · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; exact zero_half.2

end Mathri.Special.Gelu.F64
