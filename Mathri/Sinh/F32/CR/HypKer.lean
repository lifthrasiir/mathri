/-
The kernel of `mathri_sinhf_cr` and `mathri_coshf_cr` for `2^-7 ≤ |x| < 255/128` (docs/sinhf.md), in any
rounding mode: the addition theorem on the exact grid `k/128`,

    s = x + 1.5·2^16;  r = x - (s - 1.5·2^16)            in binary32, exact: x = k/128 + r
    A, B = sinh, cosh of k/128 (`cosh`: exchanged)      from the table
    r2 = r·r;  c = fma(r2, h1, h0);  q = fma(r2, g1, g0);  sr = fma(r·r2, q, r)
    y = fma(B, sr, fma(A·r2, c, A))                       A·cosh r + B·sinh r

is within `2^-52·(1.01·|Y| + 1.8·|A| + 1.7·|B·r|)` of `Y` (`hyp_real`), so within `7·2^-52·|Y|` for both
functions (`hypF_sinh`, `hypF_cosh`): at the smallest `k` the terms of `sinh` cancel by less than half.
-/
module

public import Mathri.Sinh.F32.CR.HypTab
public import Mathri.Exp2.F32.CR.TabM
import Mathri.Exp2.F32.CR.Tail8
import Mathri.F64.Err
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh.Tab

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `(sinh r/r - 1)/r²` and `(cosh r - 1)/r²`, linear in `r²`. -/
def wG0 : ℕ := 0x3fc5555555554855
def wG1 : ℕ := 0x3f811112b12b26eb
def wH0 : ℕ := 0x3fdfffffffffd27d
def wH1 : ℕ := 0x3fa555582d8305b0

/-- The kernel, from the pair `A`, `B` and the reduced argument. -/
noncomputable def addF (m : Mode) (A B r : Binary64) : Binary64 :=
  let r2 := mul64M m r r
  fma64M m B
    (fma64M m (mul64M m r r2) (fma64M m r2 (f64w wG1) (f64w wG0)) r)
    (fma64M m (mul64M m A r2) (fma64M m r2 (f64w wH1) (f64w wH0)) A)

/-- The MathriIR of `addF`, `A`, `B` and `r` in `v# 1`, `v# 0` and `v# 2`. -/
def addIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "\nAddition theorem: A*cosh r + B*sinh r, with sinh r ~ r + r^3*(G0 + G1*r^2) and \
      cosh r - 1 ~ r^2*(H0 + H1*r^2).") <|
    .let_ "r2" (.mul64 (v# 2) (v# 2))
    (.fma64 (v# 1)
      (.fma64 (.mul64 (v# 3) (v# 0)) (.fma64 (v# 0) (.f64 wG1) (.f64 wG0)) (v# 3))
      (.fma64 (.mul64 (v# 2) (v# 0)) (.fma64 (v# 0) (.f64 wH1) (.f64 wH0)) (v# 2)))

/-- The entry of the table that `s` reads, `o = 1` for `cosh`. -/
noncomputable def scRd (T : List (BitVec 64)) (o : BitVec 32) (s : Binary32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD ((bits32 s <<< 1 + o).toNat % T.length) 0).toNat

def scIR {Γ : List Ty} (T : List (BitVec 64)) (o : BitVec 32) (s : Exp Γ .f32) : Exp Γ .f64 :=
  .ofBits64 (.table "" T (.iadd (.shl (.bits s) 1) (.word o)))

/-- The kernel in the mode `m`, `cosh` or `sinh`. -/
noncomputable def hypF (T : List (BitVec 64)) (cosh : Bool) (m : Mode) (x : Binary32) : Binary64 :=
  let s := redS m 7 x
  addF m (scRd T (if cosh then 1 else 0) s) (scRd T (if cosh then 0 else 1) s) (extM m (redR m 7 x))

/-- The MathriIR of the kernel, in the context `[ux, x]`. -/
def hypIR (T : List (BitVec 64)) (cosh : Bool) : Exp [.u32, .f32] .f64 :=
  .note (.rem "x = k/128 + r: adding 1.5*2^16 rounds x to a multiple of 1/128, and r is exact.") <|
    .let_ "s" (.add (v# 1) (.f32 (FastM.wBig 7)))
  (.let_ "r" (.ext (.sub (v# 2) (.sub (v# 0) (.f32 (FastM.wBig 7)))))
  (.note (.rem "A and B are sinh and cosh of k/128 from the table (exchanged for cosh), indexed \
      by the bits of s.") <|
    .let_ "A" (scIR T (if cosh then 1 else 0) (v# 1))
  (.let_ "B" (scIR T (if cosh then 0 else 1) (v# 2)) addIR)))

theorem hypIR_evalM (T : List (BitVec 64)) (cosh : Bool) (m : Mode) (ux : BitVec 32)
    (x : Binary32) :
    (hypIR T cosh).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      hypF T cosh m x := (rfl)

/-! ## The two polynomials -/

/-- The polynomials against the Taylor polynomials, in `z = r²`. -/
private theorem poly_c {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 16384)) :
    |(9007199254729341 / 18014398509481984 - 1 / 2) * z +
      (375300732498011 / 9007199254740992 - 1 / 24) * z ^ 2 - 1 / 720 * z ^ 3 - 1 / 40320 * z ^ 4| ≤
      1 / 5 / 2 ^ 52 := by
  interval (depth := 14) (precision := 128)

private theorem poly_s {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 16384)) :
    |(6004799503157333 / 36028797018963968 - 1 / 6) +
      (4803846583559915 / 576460752303423488 - 1 / 120) * z - 1 / 5040 * z ^ 2 -
        1 / 362880 * z ^ 3| ≤ 1 / 2 ^ 43 := by
  interval (depth := 14) (precision := 128)

/-- `cosh r` and `sinh r` against the polynomials, on `|r| ≤ 1/128`. -/
private theorem polys {r : ℝ} (hr : |r| ≤ 1 / 128) :
    |1 + r ^ 2 * (9007199254729341 / 18014398509481984 + 375300732498011 / 9007199254740992 * r ^ 2) -
        Real.cosh r| ≤ 1 / 4 / 2 ^ 52 ∧
      |r + r ^ 3 * (6004799503157333 / 36028797018963968 +
          4803846583559915 / 576460752303423488 * r ^ 2) - Real.sinh r| ≤ |r| * (1 / 8 / 2 ^ 52) := by
  have b1 := Real.exp_bound (x := r) (hr.trans (by norm_num)) (n := 10) (by norm_num)
  have b2 := Real.exp_bound (x := -r) (by rw [abs_neg]; exact hr.trans (by norm_num)) (n := 10)
    (by norm_num)
  rw [abs_neg] at b2
  have es : ∑ i ∈ Finset.range 10, r ^ i / (i.factorial : ℝ) +
      ∑ i ∈ Finset.range 10, (-r) ^ i / (i.factorial : ℝ) =
      2 * (1 + 1 / 2 * r ^ 2 + 1 / 24 * r ^ 4 + 1 / 720 * r ^ 6 + 1 / 40320 * r ^ 8) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  have ed : ∑ i ∈ Finset.range 10, r ^ i / (i.factorial : ℝ) -
      ∑ i ∈ Finset.range 10, (-r) ^ i / (i.factorial : ℝ) =
      2 * (r + 1 / 6 * r ^ 3 + 1 / 120 * r ^ 5 + 1 / 5040 * r ^ 7 + 1 / 362880 * r ^ 9) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  set S1 := ∑ i ∈ Finset.range 10, r ^ i / (i.factorial : ℝ)
  set S2 := ∑ i ∈ Finset.range 10, (-r) ^ i / (i.factorial : ℝ)
  have hra := abs_nonneg r
  have hz : r ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 16384) := by
    refine ⟨sq_nonneg r, ?_⟩
    rw [← sq_abs]; exact (pow_le_pow_left₀ hra hr 2).trans (by norm_num)
  -- the remainder
  have hrem : |r| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤
      |r| * (1 / 2 ^ 70) := by
    have h1 : |r| ^ 9 ≤ 1 / 2 ^ 63 := (pow_le_pow_left₀ hra hr 9).trans (by norm_num)
    have hf : ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤ 1 / 2 ^ 7 := by
      simp [Nat.factorial]; norm_num
    have hf0 : 0 ≤ ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) := by positivity
    rw [show |r| ^ 10 = |r| * |r| ^ 9 by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hra
    exact (mul_le_mul h1 hf hf0 (by norm_num)).trans (by norm_num)
  have c1 := abs_le.1 (b1.trans hrem)
  have c2 := abs_le.1 (b2.trans hrem)
  have hr1 : |r| * (1 / 2 ^ 70) ≤ 1 / 2 ^ 77 := by
    have := mul_le_mul_of_nonneg_right hr (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 70)
    exact this.trans (by norm_num)
  constructor
  · rw [Real.cosh_eq]
    have hq := abs_le.1 (poly_c hz)
    have e : 1 + r ^ 2 * (9007199254729341 / 18014398509481984 +
        375300732498011 / 9007199254740992 * r ^ 2) - (S1 + S2) / 2 =
        (9007199254729341 / 18014398509481984 - 1 / 2) * r ^ 2 +
      (375300732498011 / 9007199254740992 - 1 / 24) * (r ^ 2) ^ 2 - 1 / 720 * (r ^ 2) ^ 3 -
        1 / 40320 * (r ^ 2) ^ 4 := by rw [es]; ring
    rw [← e] at hq
    have n : (1 : ℝ) / 2 ^ 77 + 1 / 5 / 2 ^ 52 ≤ 1 / 4 / 2 ^ 52 := by norm_num
    rw [abs_le]
    constructor <;> linarith only [hq.1, hq.2, c1.1, c1.2, c2.1, c2.2, hr1, n]
  · rw [Real.sinh_eq]
    have hq := poly_s hz
    have e : r + r ^ 3 * (6004799503157333 / 36028797018963968 +
        4803846583559915 / 576460752303423488 * r ^ 2) - (S1 - S2) / 2 =
        r * r ^ 2 * ((6004799503157333 / 36028797018963968 - 1 / 6) +
      (4803846583559915 / 576460752303423488 - 1 / 120) * r ^ 2 - 1 / 5040 * (r ^ 2) ^ 2 -
        1 / 362880 * (r ^ 2) ^ 3) := by rw [ed]; ring
    have h2 : |r * r ^ 2 * ((6004799503157333 / 36028797018963968 - 1 / 6) +
      (4803846583559915 / 576460752303423488 - 1 / 120) * r ^ 2 - 1 / 5040 * (r ^ 2) ^ 2 -
        1 / 362880 * (r ^ 2) ^ 3)| ≤ |r| * (1 / 16384 * (1 / 2 ^ 43)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hz.1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hz.2 hq (abs_nonneg _) (by norm_num)) hra
    rw [← e] at h2
    have h2 := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith only [h2.1, h2.2, c1.1, c1.2, c2.1, c2.2, hra]

/-! ## The error -/

/-- One rounded linear polynomial `c1·z + c0`, `z` within `e` of `Z`. -/
private theorem lin_real {z Z c0 c1 y H : ℝ} (hz : |z - Z| ≤ 1 / 2 ^ 52 * (1 / 1000))
    (hZ : |Z| ≤ 1 / 16384) (h0 : |c0| ≤ 1 / 2) (h1 : |c1| ≤ 1 / 20) (hH : H ≤ 1 / 2 ^ 1000)
    (hy : |y - (z * c1 + c0)| ≤ 1 / 2 ^ 52 * |z * c1 + c0| + H) :
    |y - (c0 + c1 * Z)| ≤ 51 / 100 / 2 ^ 52 ∧ |y| ≤ 51 / 100 := by
  have hd : |(z * c1 + c0) - (c0 + c1 * Z)| ≤ 1 / 2 ^ 52 * (1 / 1000) * (1 / 20) := by
    rw [show (z * c1 + c0) - (c0 + c1 * Z) = (z - Z) * c1 by ring]
    exact pm hz h1
  have hb : |c0 + c1 * Z| ≤ 501 / 1000 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [h0, pm h1 hZ]
  have hb' := abs_le_of_sub hd
  have hH' : H ≤ 1 / 10 ^ 9 / 2 ^ 52 := hH.trans (by norm_num)
  have h : |y - (c0 + c1 * Z)| ≤ 51 / 100 / 2 ^ 52 := by
    rw [show y - (c0 + c1 * Z) = (y - (z * c1 + c0)) + ((z * c1 + c0) - (c0 + c1 * Z)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hy, hd, hb, hb', hH']
  refine ⟨h, ?_⟩
  have := abs_le_of_sub h
  have n : (51 : ℝ) / 100 / 2 ^ 52 ≤ 1 / 1000 := by norm_num
  linarith only [this, hb, n]

/-- `fma(A·r2, c, A)` against `A·(1 + z·c')`. -/
private theorem in_real {A r2 z c c' t y H : ℝ} (hz0 : |z| ≤ 1 / 16384)
    (er2 : |r2 - z| ≤ 1 / 2 ^ 52 * (1 / 1000)) (hc : |c| ≤ 51 / 100)
    (ec : |c - c'| ≤ 51 / 100 / 2 ^ 52) (hH0 : 0 ≤ H)
    (et : |t - A * r2| ≤ 1 / 2 ^ 52 * |A * r2| + H)
    (ey : |y - (t * c + A)| ≤ 1 / 2 ^ 52 * |t * c + A| + H) :
    |y - A * (1 + z * c')| ≤ 1 / 2 ^ 52 * (102 / 100 * |A|) + 4 * H := by
  have hA0 := abs_nonneg A
  have hr2 : |r2| ≤ 1 / 16000 := by
    have := abs_le_of_sub er2
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 1000) + 1 / 16384 ≤ 1 / 16000 := by norm_num
    linarith only [this, hz0, n]
  have hAr : |A * r2| ≤ |A| * (1 / 16000) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr2 hA0
  have ht : |t - A * z| ≤ |A| * (2 / 1000 / 2 ^ 52) + H := by
    have e : t - A * z = (t - A * r2) + A * (r2 - z) := by ring
    rw [e]
    have h1 : |A * (r2 - z)| ≤ |A| * (1 / 2 ^ 52 * (1 / 1000)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left er2 hA0
    refine (abs_add_le _ _).trans ?_
    linarith only [et, hAr, h1, hA0]
  have hAz : |A * z| ≤ |A| * (1 / 16384) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz0 hA0
  have hc' : |c'| ≤ 52 / 100 := by
    have h := abs_sub_abs_le_abs_sub c' c
    rw [abs_sub_comm] at h
    have n : (51 : ℝ) / 100 / 2 ^ 52 ≤ 1 / 100 := by norm_num
    linarith only [h, ec, hc, n]
  have h2 : |t * c - A * (z * c')| ≤ |A| * (2 / 1000 / 2 ^ 52) + H := by
    have e : t * c - A * (z * c') = (t - A * z) * c + A * z * (c - c') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [pm ht hc, pm hAz ec, hA0, hH0]
  have h3 : |A * (z * c')| ≤ |A| * (1 / 10000) := by
    have := pm hAz hc'
    rw [show A * (z * c') = A * z * c' by ring]
    linarith only [this, hA0]
  have h4 : |t * c + A| ≤ |A| * (1001 / 1000) + H := by
    have := abs_le_of_sub h2
    refine (abs_add_le _ _).trans ?_
    linarith only [this, h3, hA0]
  have e : y - A * (1 + z * c') = (y - (t * c + A)) + (t * c - A * (z * c')) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [ey, h2, h4, hA0, hH0]

/-- **The kernel's error**, `Y = As·cosh r + Bs·sinh r`: `κ` stands for underflow. -/
private theorem hyp_total {A B As Bs r sr I y ch sh ch' sh' κ : ℝ}
    (hA : |A - As| ≤ 505 / 1000 / 2 ^ 52 * |A|) (hB : |B - Bs| ≤ 505 / 1000 / 2 ^ 52 * |B|)
    (hB4 : |B| ≤ 4) (hκ : 0 ≤ κ)
    (hch : |ch' - ch| ≤ 1 / 4 / 2 ^ 52) (hsh : |sh' - sh| ≤ |r| * (1 / 8 / 2 ^ 52))
    (hch1 : |ch' - 1| ≤ 1 / 10000) (hsh1 : |sh'| ≤ |r| * (1001 / 1000))
    (eI : |I - A * ch'| ≤ 1 / 2 ^ 52 * (102 / 100 * |A|) + κ)
    (es : |sr - sh'| ≤ 1 / 2 ^ 52 * (102 / 100 * |r|) + κ)
    (ey : |y - (B * sr + I)| ≤ 1 / 2 ^ 52 * |B * sr + I| + κ) :
    |y - (As * ch + Bs * sh)| ≤ 1 / 2 ^ 52 *
      (|As * ch + Bs * sh| + 18 / 10 * |A| + 17 / 10 * |B * r|) + 12 * κ := by
  have hA0 := abs_nonneg A
  have hr0 := abs_nonneg r
  have hBr : |B * r| = |B| * |r| := abs_mul B r
  have hBr0 : 0 ≤ |B * r| := abs_nonneg _
  have hcb : |ch| ≤ 1001 / 1000 := by
    have h1 := abs_sub_abs_le_abs_sub ch ch'
    have h2 := abs_le_of_sub hch1
    rw [abs_sub_comm] at h1
    rw [abs_one] at h2
    have n : (1 : ℝ) / 4 / 2 ^ 52 ≤ 1 / 10000 := by norm_num
    linarith only [h1, h2, hch, n]
  have hsb : |sh| ≤ |r| * (1002 / 1000) := by
    have h1 := abs_sub_abs_le_abs_sub sh sh'
    rw [abs_sub_comm] at h1
    linarith only [h1, hsh, hsh1, hr0]
  set Y := As * ch + Bs * sh with hY
  have hd : |(B * sr + I) - Y| ≤ 1 / 2 ^ 52 * (178 / 100 * |A| + 166 / 100 * |B * r|) + 5 * κ := by
    have e : (B * sr + I) - Y = B * (sr - sh') + (I - A * ch') + A * (ch' - ch) + (A - As) * ch +
        (B * (sh' - sh) + (B - Bs) * sh) := by rw [hY]; ring
    rw [e]
    have g1 : |B * (sr - sh')| ≤ 1 / 2 ^ 52 * (102 / 100 * |B * r|) + 4 * κ := by
      rw [abs_mul, hBr]
      have h1 := mul_le_mul_of_nonneg_left es (abs_nonneg B)
      have h2 := mul_le_mul_of_nonneg_right hB4 hκ
      linarith only [h1, h2]
    have g2 : |A * (ch' - ch)| ≤ |A| * (1 / 4 / 2 ^ 52) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hch hA0
    have g3 := pm hA hcb
    have g4 : |B * (sh' - sh)| ≤ |B * r| * (1 / 8 / 2 ^ 52) := by
      rw [abs_mul, hBr, mul_assoc]; exact mul_le_mul_of_nonneg_left hsh (abs_nonneg B)
    have g5 : |(B - Bs) * sh| ≤ 505 / 1000 / 2 ^ 52 * (1002 / 1000) * |B * r| := by
      have := pm hB hsb
      rw [hBr]; linarith only [this]
    have t1 := abs_add_le (B * (sr - sh') + (I - A * ch') + A * (ch' - ch) + (A - As) * ch)
      (B * (sh' - sh) + (B - Bs) * sh)
    have t2 := abs_add_le (B * (sr - sh') + (I - A * ch') + A * (ch' - ch)) ((A - As) * ch)
    have t3 := abs_add_le (B * (sr - sh') + (I - A * ch')) (A * (ch' - ch))
    have t4 := abs_add_le (B * (sr - sh')) (I - A * ch')
    have t5 := abs_add_le (B * (sh' - sh)) ((B - Bs) * sh)
    linarith only [t1, t2, t3, t4, t5, g1, g2, g3, g4, g5, eI, hA0, hBr0]
  have hs := abs_le_of_sub hd
  have e : y - Y = (y - (B * sr + I)) + ((B * sr + I) - Y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [ey, hd, hs, hA0, hBr0, hκ]

private theorem consts : (Fin64 (f64w wG0) ∧ val (f64w wG0) = 6004799503157333 / 36028797018963968) ∧
    (Fin64 (f64w wG1) ∧ val (f64w wG1) = 4803846583559915 / 576460752303423488) ∧
    (Fin64 (f64w wH0) ∧ val (f64w wH0) = 9007199254729341 / 18014398509481984) ∧
    (Fin64 (f64w wH1) ∧ val (f64w wH1) = 375300732498011 / 9007199254740992) := by
  obtain ⟨a1, a2⟩ := of_decodes (w := wG0) (q := 6004799503157333 / 36028797018963968) (by decide +kernel)
  obtain ⟨b1, b2⟩ := of_decodes (w := wG1) (q := 4803846583559915 / 576460752303423488) (by decide +kernel)
  obtain ⟨c1, c2⟩ := of_decodes (w := wH0) (q := 9007199254729341 / 18014398509481984) (by decide +kernel)
  obtain ⟨d1, d2⟩ := of_decodes (w := wH1) (q := 375300732498011 / 9007199254740992) (by decide +kernel)
  exact ⟨⟨a1, a2.trans (by push_cast; norm_num)⟩, ⟨b1, b2.trans (by push_cast; norm_num)⟩,
    ⟨c1, c2.trans (by push_cast; norm_num)⟩, ⟨d1, d2.trans (by push_cast; norm_num)⟩⟩

/-- **The addition theorem in binary64**, in any mode. -/
theorem addF_spec (m : Mode) {A B r : Binary64} (hAf : Fin64 A) (hBf : Fin64 B) (hrf : Fin64 r)
    (hA4 : |val A| ≤ 4) (hB4 : |val B| ≤ 4) (hr : |val r| ≤ 1 / 128) {As Bs : ℝ}
    (hA : |val A - As| ≤ 505 / 1000 / 2 ^ 52 * |val A|)
    (hB : |val B - Bs| ≤ 505 / 1000 / 2 ^ 52 * |val B|) :
    Fin64 (addF m A B r) ∧
      |val (addF m A B r) - (As * Real.cosh (val r) + Bs * Real.sinh (val r))| ≤ 1 / 2 ^ 52 *
        (|As * Real.cosh (val r) + Bs * Real.sinh (val r)| + 18 / 10 * |val A| +
          17 / 10 * |val B * val r|) + 1 / 2 ^ 900 := by
  obtain ⟨⟨g0f, g0v⟩, ⟨g1f, g1v⟩, ⟨h0f, h0v⟩, ⟨h1f, h1v⟩⟩ := consts
  have hη := two_η
  have hη0 := η_nonneg
  obtain ⟨r2f, r2e, r2b⟩ := rm_mul m hrf hrf hr hr (by norm_num)
  rw [two_u] at r2e
  have hz : |val r ^ 2| ≤ 1 / 16384 := by
    rw [show val r ^ 2 = val r * val r by ring]; exact (pm hr hr).trans (by norm_num)
  have r2e' : |val (mul64M m r r) - val r ^ 2| ≤ 1 / 2 ^ 52 * (1 / 1000) := by
    rw [← show val r * val r = val r ^ 2 by ring] at hz ⊢
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 * (1 / 10000) := by norm_num
    exact r2e.trans (by linarith only [hz, hη, n])
  have bg0 : |val (f64w wG0)| ≤ 1 / 2 := by rw [g0v, abs_of_pos (by norm_num)]; norm_num
  have bg1 : |val (f64w wG1)| ≤ 1 / 20 := by rw [g1v, abs_of_pos (by norm_num)]; norm_num
  have bh0 : |val (f64w wH0)| ≤ 1 / 2 := by rw [h0v, abs_of_pos (by norm_num)]; norm_num
  have bh1 : |val (f64w wH1)| ≤ 1 / 20 := by rw [h1v, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨qf, qe, -⟩ := rm_fma m r2f g1f g0f r2b bg1 bg0 (by norm_num)
  obtain ⟨cf, ce, -⟩ := rm_fma m r2f h1f h0f r2b bh1 bh0 (by norm_num)
  rw [two_u] at qe ce
  obtain ⟨qe', qb⟩ := lin_real r2e' hz bg0 bg1 hη qe
  obtain ⟨ce', cb⟩ := lin_real r2e' hz bh0 bh1 hη ce
  obtain ⟨t3f, t3e, t3b⟩ := rm_mul m hrf r2f hr r2b (by norm_num)
  obtain ⟨taf, tae, tab⟩ := rm_mul m hAf r2f hA4 r2b (by norm_num)
  obtain ⟨sf, se, sb⟩ := rm_fma m t3f qf hrf t3b qb hr (by norm_num)
  obtain ⟨If, Ie, Ib⟩ := rm_fma m taf cf hAf tab cb hA4 (by norm_num)
  obtain ⟨yf, ye, -⟩ := rm_fma m hBf sf If hB4 sb Ib (by norm_num)
  rw [two_u] at t3e tae se Ie ye
  refine ⟨yf, ?_⟩
  have es := in_real hz r2e' qb qe' hη0 t3e se
  have eI := in_real hz r2e' cb ce' hη0 tae Ie
  obtain ⟨pc, ps⟩ := polys hr
  rw [g0v, g1v] at es
  rw [h0v, h1v] at eI
  set R := val r
  have hR0 := abs_nonneg R
  have e1 : R * (1 + R ^ 2 * (6004799503157333 / 36028797018963968 +
      4803846583559915 / 576460752303423488 * R ^ 2)) =
      R + R ^ 3 * (6004799503157333 / 36028797018963968 +
        4803846583559915 / 576460752303423488 * R ^ 2) := by ring
  rw [e1] at es
  have b1 : |R ^ 2 * (9007199254729341 / 18014398509481984 +
      375300732498011 / 9007199254740992 * R ^ 2)| ≤ 1 / 16384 * (51 / 100) := by
    refine pm hz ((abs_add_le _ _).trans ?_)
    have := pm (show |(375300732498011 / 9007199254740992 : ℝ)| ≤ 1 / 20 by
      rw [abs_of_pos (by norm_num)]; norm_num) hz
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 9007199254729341 / 18014398509481984)]
    linarith only [this]
  have b2 : |R ^ 2 * (6004799503157333 / 36028797018963968 +
      4803846583559915 / 576460752303423488 * R ^ 2)| ≤ 1 / 16384 * (51 / 100) := by
    refine pm hz ((abs_add_le _ _).trans ?_)
    have := pm (show |(4803846583559915 / 576460752303423488 : ℝ)| ≤ 1 / 20 by
      rw [abs_of_pos (by norm_num)]; norm_num) hz
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6004799503157333 / 36028797018963968)]
    linarith only [this]
  have h := hyp_total hA hB hB4 (κ := 4 * (2 * η)) (by linarith only [hη0]) pc ps
    (by rw [add_sub_cancel_left]; exact b1.trans (by norm_num))
    (by
      rw [← e1, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hR0
      rw [abs_one]; linarith only [b2]) eI es (ye.trans (by linarith only [hη0]))
  refine h.trans ?_
  have n : 12 * (4 * (1 / 2 ^ 1000)) ≤ (1 : ℝ) / 2 ^ 900 := by norm_num
  linarith only [hη, n]

end Mathri.Sinh.Tab
