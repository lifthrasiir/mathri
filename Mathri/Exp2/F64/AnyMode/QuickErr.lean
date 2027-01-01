/-
The first stage of the directed roundings of `exp_cr`, `exp2_cr` and `exp10_cr` (`Mathri.Exp2.DirQuick`), for
any base `e^λ` and in every rounding mode `m`:

* `q5`: `q` is within `1.45·10^-18` of `e^(λr) - 1 + tr`, for a linear term within `1.06·10^-18`;
* `quickT_wide`: the lookup of the table for every `k ≥ -1022` and `k ≤ 1021`;
* `test5`: `t + t·(q ∓ E)`, `E = 9·2^-62`, are on the two sides of the value, so that the value rounds as both
  do when they round alike;
* `all5`: the three together.
-/
module

public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.F64.Directed
public import Mathri.F64.Mode
public import Mathri.F64.Sign
import Mathri.Exp.F64.CR.AnySpec
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.DirQuick

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `q` from `z` and the linear term `l` in the mode `m`. -/
noncomputable def qM5 (m : Mode) (c2 c3 c4 c5 : Nat) (z l : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul z z m)
    (ExecFloat.Binary.fma (ExecFloat.Binary.mul z z m) (ExecFloat.Binary.fma z (d64 c5) (d64 c4) m)
      (ExecFloat.Binary.fma z (d64 c3) (d64 c2) m) m) l m

/-- The coefficients against `λ^i/i!`. -/
structure Coef5 (w2 w3 w4 w5 : Nat) (lam : ℝ) : Prop where
  f2 : Fin64 (d64 w2)
  f3 : Fin64 (d64 w3)
  f4 : Fin64 (d64 w4)
  f5 : Fin64 (d64 w5)
  e2 : |val (d64 w2) - lam ^ 2 / 2| ≤ lam ^ 2 * (1 / 10 ^ 15)
  e3 : |val (d64 w3) - lam ^ 3 / 6| ≤ lam ^ 3 * (1 / 10 ^ 12)
  e4 : |val (d64 w4) - lam ^ 4 / 24| ≤ lam ^ 4 * (1 / 10 ^ 9)
  e5 : |val (d64 w5) - lam ^ 5 / 120| ≤ lam ^ 5 * (1 / 10 ^ 7)
  lo : 69 / 100 ≤ lam
  hi : lam ≤ 24 / 10

/-- `e^s - 1 - s` by its terms up to degree 5. -/
private theorem exp5 {s : ℝ} (hs : |s| ≤ 1371 / 1000000) :
    |Real.exp s - 1 - s - (s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120)| ≤ 12 / 10 ^ 21 := by
  have h := Real.exp_bound (x := s) (hs.trans (by norm_num)) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  have h5 : |s| ^ 6 ≤ (1371 / 1000000) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hs 6
  rw [show Real.exp s - 1 - s - (s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120) = Real.exp s -
    (0 + s ^ 0 / ((1 : ℕ) : ℝ) + s ^ 1 / (((0 + 1) * 1 : ℕ) : ℝ) + s ^ 2 / (((1 + 1) * ((0 + 1) * 1) : ℕ) : ℝ) +
      s ^ 3 / (((2 + 1) * ((1 + 1) * ((0 + 1) * 1)) : ℕ) : ℝ) +
      s ^ 4 / (((3 + 1) * ((2 + 1) * ((1 + 1) * ((0 + 1) * 1))) : ℕ) : ℝ) +
      s ^ 5 / (((4 + 1) * ((3 + 1) * ((2 + 1) * ((1 + 1) * ((0 + 1) * 1)))) : ℕ) : ℝ)) by push_cast; ring]
  refine h.trans ?_
  norm_num [-abs_mul] at h5 ⊢
  linarith only [h5]

/-- The size of a coefficient. -/
private theorem coef_le {c L K : ℝ} (h : |c - L| ≤ K) (h1 : |L| + K ≤ 4) : |c| ≤ 4 := by
  have := abs_le_of_sub h; linarith only [this, h1]

/-- `a·z + b` rounded, for coefficients at most 4. -/
private theorem pair5 (m : Mode) {z : Binary64} {a b : Nat} (fz : Fin64 z) (fa : Fin64 (d64 a)) (fb : Fin64 (d64 b))
    (hz : |val z| ≤ 1 / 499) (ha : |val (d64 a)| ≤ 4) (hb : |val (d64 b)| ≤ 4) :
    Fin64 (ExecFloat.Binary.fma z (d64 a) (d64 b) m) ∧ |val z * val (d64 a) + val (d64 b)| ≤ 5 ∧
      |val (ExecFloat.Binary.fma z (d64 a) (d64 b) m) - (val z * val (d64 a) + val (d64 b))| ≤ 2 / 10 ^ 15 ∧
      |val (ExecFloat.Binary.fma z (d64 a) (d64 b) m)| ≤ 6 := by
  obtain ⟨f, e, -⟩ := rm_fma m fz fa fb hz ha hb (by norm_num)
  have h5 : |val z * val (d64 a) + val (d64 b)| ≤ 5 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hz ha (abs_nonneg _) (by norm_num)
    linarith only [this, hb]
  have e' := weakM e
  have e2 : |val (ExecFloat.Binary.fma z (d64 a) (d64 b) m) - (val z * val (d64 a) + val (d64 b))| ≤ 2 / 10 ^ 15 := by
    norm_num [-abs_mul] at e' ⊢; linarith only [e', h5]
  exact ⟨f, h5, e2, by have := abs_le_of_sub e2; norm_num [-abs_mul] at this; linarith only [this, h5]⟩

/-- The polynomial part of `q`, rounded, against the exact polynomial. -/
private theorem poly5 (m : Mode) {w2 w3 w4 w5 : Nat} {z : Binary64} (fz : Fin64 z) (f2 : Fin64 (d64 w2))
    (f3 : Fin64 (d64 w3)) (f4 : Fin64 (d64 w4)) (f5 : Fin64 (d64 w5)) (hz : |val z| ≤ 1 / 499)
    (a2 : |val (d64 w2)| ≤ 4) (a3 : |val (d64 w3)| ≤ 4) (a4 : |val (d64 w4)| ≤ 4) (a5 : |val (d64 w5)| ≤ 4)
    {w b : Binary64} (hw : w = ExecFloat.Binary.mul z z m)
    (hb : b = ExecFloat.Binary.fma w (ExecFloat.Binary.fma z (d64 w5) (d64 w4) m)
      (ExecFloat.Binary.fma z (d64 w3) (d64 w2) m) m) :
    Fin64 w ∧ Fin64 b ∧ |val w| ≤ 5 / 10 ^ 6 ∧ |val b| ≤ 8 ∧
      |val w * val b - val z * val z * (val z * val z * (val z * val (d64 w5) + val (d64 w4)) +
        (val z * val (d64 w3) + val (d64 w2)))| ≤ 4 / 10 ^ 20 := by
  obtain ⟨fw, ew, -⟩ := rm_mul m fz fz hz hz (by norm_num)
  obtain ⟨fA, A5, eA, hA⟩ := pair5 m fz f5 f4 hz a5 a4
  obtain ⟨fB, B5, eB, hB⟩ := pair5 m fz f3 f2 hz a3 a2
  rw [← hw] at fw ew
  set a := ExecFloat.Binary.fma z (d64 w5) (d64 w4) m
  set c := ExecFloat.Binary.fma z (d64 w3) (d64 w2) m
  set A := val z * val (d64 w5) + val (d64 w4)
  set C := val z * val (d64 w3) + val (d64 w2)
  have hzz : |val z * val z| ≤ 1 / 249001 := by
    rw [abs_mul]; exact (mul_le_mul hz hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ew' := weakM ew
  have hwd : |val w - val z * val z| ≤ 1 / 10 ^ 21 := by
    norm_num [-abs_mul] at ew' hzz ⊢; linarith only [ew', hzz]
  have hwa : |val w| ≤ 5 / 10 ^ 6 := by
    have := abs_le_of_sub hwd; norm_num [-abs_mul] at this hzz ⊢; linarith only [this, hzz]
  obtain ⟨fb, eb, -⟩ := rm_fma m fw fA fB hwa hA hB (by norm_num)
  rw [← hb] at fb eb
  have hwA : |val w * val a + val c| ≤ 7 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hwa hA (abs_nonneg _) (by norm_num)
    norm_num [-abs_mul] at this; linarith only [this, hB]
  have eb' := weakM eb
  set P := val z * val z * A + C with hP
  have hbd : |val b - P| ≤ 6 / 10 ^ 15 := by
    have e : val b - P = (val b - (val w * val a + val c)) + val w * (val a - A) +
      ((val w - val z * val z) * A + (val c - C)) := by rw [hP]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    rw [abs_mul (val w), abs_mul (val w - _)]
    have i := mul_le_mul hwa eA (abs_nonneg _) (by norm_num)
    have j := mul_le_mul hwd A5 (abs_nonneg _) (by norm_num)
    norm_num [-abs_mul] at eb' i j eB ⊢; linarith only [eb', hwA, i, j, eB]
  have hba : |val b| ≤ 8 := by
    have := abs_le_of_sub eb'; norm_num [-abs_mul] at this; linarith only [this, hwA]
  have hPa : |P| ≤ 6 := by
    rw [hP]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (val z * val z)]
    have := mul_le_mul hzz A5 (abs_nonneg _) (by norm_num)
    norm_num [-abs_mul] at this; linarith only [this, B5]
  refine ⟨fw, fb, hwa, hba, ?_⟩
  have e : val w * val b - val z * val z * P = val w * (val b - P) + (val w - val z * val z) * P := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have i := mul_le_mul hwa hbd (abs_nonneg _) (by norm_num)
  have j := mul_le_mul hwd hPa (abs_nonneg _) (by norm_num)
  norm_num [-abs_mul] at i j ⊢; linarith only [i, j]

/-- `e^s - s` against `e^v - v` for `s` next to `v`. -/
private theorem expSub_near {s v : ℝ} (hv : |v| ≤ 137 / 100000) (hs : |s - v| ≤ 24 / 10 ^ 19) :
    |(Real.exp s - s) - (Real.exp v - v)| ≤ 1 / 10 ^ 20 := by
  have e : (Real.exp s - s) - (Real.exp v - v) = (Real.exp v - 1) * (s - v) +
      Real.exp v * (Real.exp (s - v) - 1 - (s - v)) := by
    have : Real.exp s = Real.exp v * Real.exp (s - v) := by rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  have g1 := Real.abs_exp_sub_one_le (x := v) (hv.trans (by norm_num))
  have g2 := Real.abs_exp_sub_one_sub_id_le (x := s - v) (hs.trans (by norm_num))
  have g3 : |Real.exp v| ≤ 2 := by
    have := abs_le_of_sub g1; rw [abs_one] at this; linarith only [this, hv]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have i := mul_le_mul (g1.trans (mul_le_mul_of_nonneg_left hv (by norm_num))) hs (abs_nonneg _) (by norm_num)
  have g4 : (s - v) ^ 2 ≤ (24 / 10 ^ 19) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have j := mul_le_mul g3 (g2.trans g4) (abs_nonneg _) (by norm_num)
  norm_num [-abs_mul] at i j ⊢; linarith only [i, j]

/-- The polynomial with the rounded coefficients against the Taylor one. -/
private theorem taylor5 {lam z c2 c3 c4 c5 : ℝ} (hl0 : 0 < lam) (hsa : |z * lam| ≤ 1371 / 1000000)
    (e2 : |c2 - lam ^ 2 / 2| ≤ lam ^ 2 * (1 / 10 ^ 15)) (e3 : |c3 - lam ^ 3 / 6| ≤ lam ^ 3 * (1 / 10 ^ 12))
    (e4 : |c4 - lam ^ 4 / 24| ≤ lam ^ 4 * (1 / 10 ^ 9)) (e5 : |c5 - lam ^ 5 / 120| ≤ lam ^ 5 * (1 / 10 ^ 7)) :
    |z * z * (z * z * (z * c5 + c4) + (z * c3 + c2)) - ((z * lam) ^ 2 / 2 + (z * lam) ^ 3 / 6 +
      (z * lam) ^ 4 / 24 + (z * lam) ^ 5 / 120)| ≤ 1 / 10 ^ 20 := by
  have e : z * z * (z * z * (z * c5 + c4) + (z * c3 + c2)) - ((z * lam) ^ 2 / 2 + (z * lam) ^ 3 / 6 +
      (z * lam) ^ 4 / 24 + (z * lam) ^ 5 / 120) =
      (z ^ 2 * (c2 - lam ^ 2 / 2) + z ^ 3 * (c3 - lam ^ 3 / 6)) +
        (z ^ 4 * (c4 - lam ^ 4 / 24) + z ^ 5 * (c5 - lam ^ 5 / 120)) := by ring
  have bd : ∀ (n : ℕ) (d K : ℝ), 0 ≤ K → |d| ≤ lam ^ n * K → |z ^ n * d| ≤ (1371 / 1000000) ^ n * K := by
    intro n d K hK hd
    rw [abs_mul, abs_pow]
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
    have : |z| ^ n * (lam ^ n * K) = |z * lam| ^ n * K := by
      rw [abs_mul, abs_of_pos hl0, mul_pow]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hsa n) hK
  have i2 := bd 2 _ _ (by norm_num) e2
  have i3 := bd 3 _ _ (by norm_num) e3
  have i4 := bd 4 _ _ (by norm_num) e4
  have i5 := bd 5 _ _ (by norm_num) e5
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  norm_num [-abs_mul] at i2 i3 i4 i5 ⊢; linarith only [i2, i3, i4, i5]

/-- **`q`**, for `z` next to the reduced argument `r` and `l` next to `λr + tr`. -/
theorem q5 (m : Mode) {w2 w3 w4 w5 : Nat} {lam r tr : ℝ} (hW : Coef5 w2 w3 w4 w5 lam) {z l : Binary64}
    (fz : Fin64 z) (fl : Fin64 l) (hr : |r * lam| ≤ 137 / 100000) (ez : |val z - r| ≤ 1 / 10 ^ 18)
    (htr : |tr| ≤ 1 / 2 ^ 53) (el : |val l - (r * lam + tr)| ≤ 106 / 10 ^ 20) :
    Fin64 (qM5 m w2 w3 w4 w5 z l) ∧
      |val (qM5 m w2 w3 w4 w5 z l) - (Real.exp (r * lam) - 1 + tr)| ≤ 145 / 10 ^ 20 := by
  obtain ⟨f2, f3, f4, f5, e2, e3, e4, e5, lo, hi⟩ := hW
  have hl0 : 0 < lam := by linarith only [lo]
  have pw : ∀ n : ℕ, 0 ≤ lam ^ n ∧ lam ^ n ≤ (24 / 10) ^ n := fun n =>
    ⟨by positivity, pow_le_pow_left₀ hl0.le hi n⟩
  have a2 : |val (d64 w2)| ≤ 4 := coef_le e2 (by
    obtain ⟨p, q⟩ := pw 2; rw [abs_of_nonneg (by positivity)]; norm_num [-abs_mul] at q ⊢; linarith only [p, q])
  have a3 : |val (d64 w3)| ≤ 4 := coef_le e3 (by
    obtain ⟨p, q⟩ := pw 3; rw [abs_of_nonneg (by positivity)]; norm_num [-abs_mul] at q ⊢; linarith only [p, q])
  have a4 : |val (d64 w4)| ≤ 4 := coef_le e4 (by
    obtain ⟨p, q⟩ := pw 4; rw [abs_of_nonneg (by positivity)]; norm_num [-abs_mul] at q ⊢; linarith only [p, q])
  have a5 : |val (d64 w5)| ≤ 4 := coef_le e5 (by
    obtain ⟨p, q⟩ := pw 5; rw [abs_of_nonneg (by positivity)]; norm_num [-abs_mul] at q ⊢; linarith only [p, q])
  have hra : |r| ≤ 2 / 1000 := by
    have h : |r| * lam ≤ 137 / 100000 := by rwa [abs_mul, abs_of_pos hl0] at hr
    have := mul_le_mul_of_nonneg_left lo (abs_nonneg r)
    linarith only [h, this]
  have hza : |val z| ≤ 1 / 499 := by
    have := abs_le_of_sub ez; norm_num [-abs_mul] at this ⊢; linarith only [this, hra]
  have hs : |val z * lam - r * lam| ≤ 24 / 10 ^ 19 := by
    rw [← sub_mul, abs_mul, abs_of_pos hl0]
    have := mul_le_mul ez hi hl0.le (by norm_num)
    norm_num [-abs_mul] at this ⊢; linarith only [this]
  have hsa : |val z * lam| ≤ 1371 / 1000000 := by
    have := abs_le_of_sub hs; norm_num [-abs_mul] at this ⊢; linarith only [this, hr]
  have hla : |val l| ≤ 1371 / 1000000 := by
    have h1 := abs_le_of_sub el
    have h2 := abs_add_le (r * lam) tr
    norm_num [-abs_mul] at h1 htr ⊢; linarith only [h1, h2, htr, hr]
  obtain ⟨fw, fb, hwa, hba, t1⟩ := poly5 m fz f2 f3 f4 f5 hza a2 a3 a4 a5 rfl rfl
  have t2 := taylor5 hl0 hsa e2 e3 e4 e5
  have t3 := exp5 hsa
  have t4 := expSub_near hr hs
  unfold qM5
  set w := ExecFloat.Binary.mul z z m
  set b := ExecFloat.Binary.fma w (ExecFloat.Binary.fma z (d64 w5) (d64 w4) m)
    (ExecFloat.Binary.fma z (d64 w3) (d64 w2) m) m
  obtain ⟨fq, eq, -⟩ := rm_fma m fw fb fl hwa hba hla (by norm_num)
  refine ⟨fq, ?_⟩
  have eq' := weakM eq
  have hwb : |val w * val b + val l| ≤ 1412 / 1000000 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hwa hba (abs_nonneg _) (by norm_num)
    norm_num [-abs_mul] at this hla ⊢; linarith only [this, hla]
  generalize val z * val z * (val z * val z * (val z * val (d64 w5) + val (d64 w4)) +
    (val z * val (d64 w3) + val (d64 w2))) = P at t1 t2
  generalize (val z * lam) ^ 2 / 2 + (val z * lam) ^ 3 / 6 + (val z * lam) ^ 4 / 24 + (val z * lam) ^ 5 / 120 = Q
    at t2 t3
  obtain ⟨u1, u2⟩ := abs_le.1 eq'
  obtain ⟨v1, v2⟩ := abs_le.1 t1
  obtain ⟨w1, w2⟩ := abs_le.1 t2
  obtain ⟨x1, x2⟩ := abs_le.1 t3
  obtain ⟨y1, y2⟩ := abs_le.1 t4
  obtain ⟨z1, z2⟩ := abs_le.1 el
  clear eq eq' t1 t2 t3 t4 el e2 e3 e4 e5
  rw [abs_le]
  constructor <;> norm_num [-abs_mul] at hwb u1 u2 v1 v2 w1 w2 x1 x2 y1 y2 z1 z2 ⊢ <;>
    linarith only [u1, u2, v1, v2, w1, w2, x1, x2, y1, y2, z1, z2, hwb]

/-- The errors of the linear term, without its own rounding. -/
private theorem lin_real {z r c lam tr : ℝ} (hr : |r * lam| ≤ 1354 / 1000000)
    (ez : |z - r| * lam ≤ 605 / 10 ^ 21) (hz : |z - r| ≤ 1 / 10 ^ 18) (hcl : |c - lam| ≤ 1 / 10 ^ 10)
    (h0 : 0 < lam) (hrc : |r| * |c - lam| ≤ 14 / 10 ^ 20) (htr : |tr| ≤ 1 / 2 ^ 53) :
    |z * c + tr - (r * lam + tr)| ≤ 746 / 10 ^ 21 ∧ |z * c + tr| ≤ 1355 / 1000000 := by
  have a : |z * c + tr - (r * lam + tr)| ≤ 746 / 10 ^ 21 := by
    have e : z * c + tr - (r * lam + tr) = (z - r) * lam + (z - r) * (c - lam) + r * (c - lam) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul (z - r), abs_mul (z - r), abs_mul r, abs_of_pos h0]
    have i := mul_le_mul hz hcl (abs_nonneg _) (by norm_num)
    norm_num [-abs_mul] at i ez hrc ⊢; linarith only [i, ez, hrc]
  refine ⟨a, ?_⟩
  have b := abs_le_of_sub a
  have c := abs_add_le (r * lam) tr
  norm_num [-abs_mul] at b htr ⊢; linarith only [b, c, hr, htr]

/-- **The linear term** `fma(z, c, tr)`, `c ≈ λ`. -/
theorem lin5 (m : Mode) {z c tr : Binary64} {r lam : ℝ} (fz : Fin64 z) (fc : Fin64 c) (ft : Fin64 tr)
    (hc : |val c| ≤ 3) (hr : |r * lam| ≤ 1354 / 1000000) (ez : |val z - r| * lam ≤ 605 / 10 ^ 21)
    (hz : |val z - r| ≤ 1 / 10 ^ 18) (hcl : |val c - lam| ≤ 1 / 10 ^ 10) (h0 : 0 < lam)
    (hra : |r| ≤ 1 / 100) (hrc : |r| * |val c - lam| ≤ 14 / 10 ^ 20) (htr : |val tr| ≤ 1 / 2 ^ 53) :
    Fin64 (ExecFloat.Binary.fma z c tr m) ∧
      |val (ExecFloat.Binary.fma z c tr m) - (r * lam + val tr)| ≤ 106 / 10 ^ 20 := by
  obtain ⟨a, b⟩ := lin_real hr ez hz hcl h0 hrc htr
  have hza : |val z| ≤ 1 := by
    have := abs_le_of_sub hz; norm_num [-abs_mul] at this; linarith only [this, hra]
  obtain ⟨f, e, -⟩ := rm_fma m fz fc ft hza hc (htr.trans (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1)) (by norm_num)
  have e' := weakM e
  refine ⟨f, (abs_sub_le _ (val z * val c + val tr) _).trans ?_⟩
  norm_num [-abs_mul] at e' a b ⊢; linarith only [e', a, b]

/-- **The linear term** `z + tr`, for `λ = 1`. -/
theorem lin5_one (m : Mode) {z tr : Binary64} {r : ℝ} (fz : Fin64 z) (ft : Fin64 tr)
    (hr : |r| ≤ 1354 / 1000000) (ez : |val z - r| ≤ 605 / 10 ^ 21) (htr : |val tr| ≤ 1 / 2 ^ 53) :
    Fin64 (ExecFloat.Binary.add z tr m) ∧
      |val (ExecFloat.Binary.add z tr m) - (r * 1 + val tr)| ≤ 106 / 10 ^ 20 := by
  obtain ⟨a, b⟩ := lin_real (z := val z) (r := r) (c := 1) (lam := 1) (tr := val tr) (by rwa [mul_one])
    (by rwa [mul_one]) (ez.trans (by norm_num)) (by norm_num) one_pos (by norm_num) htr
  have hza : |val z| ≤ 1 := by
    have := abs_le_of_sub ez; norm_num [-abs_mul] at this; linarith only [this, hr]
  obtain ⟨f, e, -⟩ := rm_add m fz ft hza (htr.trans (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1)) (by norm_num)
  have e' := weakM e
  rw [mul_one] at a b
  refine ⟨f, (abs_sub_le _ (val z + val tr) _).trans ?_⟩
  norm_num [-abs_mul] at e' a b ⊢; linarith only [e', a, b]

/-! ## The table near the ends of the range -/

/-- The lookup of `w` from that of `w'`, `10` binades nearer to the middle. -/
private theorem shiftT {T : List (BitVec 64)} {w w' : ℕ} {e : ℤ} (h : (w : ℤ) = w' + 512 * e) :
    quickTF T (BitVec.ofNat 64 w) = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits (quickTF T (BitVec.ofNat 64 w'))) + BitVec.ofInt 64 (e * 2 ^ 52)).toNat ∧
      quickTrF T (BitVec.ofNat 64 w) = quickTrF T (BitVec.ofNat 64 w') := by
  have ha : BitVec.ofNat 64 w &&& 511#64 = BitVec.ofNat 64 w' &&& 511#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat w, BitVec.toNat_ofNat w']
    have : (511#64).toNat = 2 ^ 9 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hs : BitVec.ofNat 64 w <<< 43 = BitVec.ofNat 64 w' <<< 43 + BitVec.ofInt 64 (e * 2 ^ 52) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofInt, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    push_cast
    omega
  constructor
  · unfold quickTF
    simp only [ha, hs]
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
  · unfold quickTrF
    simp only [ha]

/-- `Mathri.Exp2.quickT_specW` for every `k` in `[-1022, 1021]`. -/
theorem quickT_wide {T : List (BitVec 64)} (htab : quickTabOK (1 / 2 ^ 53) T = true) (w : ℕ) (n : ℤ)
    (hn1 : -523264 ≤ n) (hn2 : n ≤ 523263)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    ∃ k : ℤ, ∃ j : ℕ, ∃ h r : ℝ, n = 512 * k + j ∧ -1022 ≤ k ∧ k ≤ 1021 ∧
      Fin64 (quickTF T (BitVec.ofNat 64 w)) ∧ Fin64 (quickTrF T (BitVec.ofNat 64 w)) ∧
      val (quickTF T (BitVec.ofNat 64 w)) = h * 2 ^ k ∧
      val (quickTrF T (BitVec.ofNat 64 w)) = r ∧
      1 ≤ h ∧ h ≤ 1998 / 1000 ∧ |r| ≤ 1 / 2 ^ 53 ∧
      |h * (1 + r) - (2 : ℝ) ^ ((j : ℝ) / 512)| ≤ h * (1 + r) / 2 ^ 74 := by
  obtain ⟨e, w', he, hww, hb1, hb2, he1, he2⟩ : ∃ e : ℤ, ∃ w' : ℕ, |e| ≤ 10 ∧ (w : ℤ) = w' + 512 * e ∧
      -518400 ≤ n - 512 * e ∧ n - 512 * e ≤ 518400 ∧ (0 ≤ e → 0 ≤ n) ∧ (e ≤ 0 → n ≤ 0) := by
    rcases le_total n 0 with h | h
    · rcases eq_or_lt_of_le h with h | h
      · exact ⟨0, w, by norm_num, by ring, by omega, by omega, by omega, by omega⟩
      · exact ⟨-10, w + 5120, by norm_num, by push_cast; ring, by omega, by omega, by omega, by omega⟩
    · rcases eq_or_lt_of_le h with h | h
      · exact ⟨0, w, by norm_num, by ring, by omega, by omega, by omega, by omega⟩
      · exact ⟨10, w - 5120, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨e1, e2⟩ := abs_le.1 he
  obtain ⟨k, j, h, r, hj, hn, hk1, hk2, ft, fr, vt, vr, h1, h2, h3, h4⟩ :=
    quickT_specW htab w' (n - 512 * e) hb1 hb2 (by omega)
  obtain ⟨s1, s2⟩ := shiftT (T := T) hww
  have hkp := two_zpow_pos k
  have hkp' := two_zpow_pos (k + e)
  have hv : h * 2 ^ k * 2 ^ e = h * 2 ^ (k + e) := by rw [zpow_add₀ (by norm_num)]; ring
  have l1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have l2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (k + e) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have l3 : (2 : ℝ) * 2 ^ (k + e) < 2 ^ (1024 : ℤ) := by
    have : (2 : ℝ) ^ (k + e + 1) < 2 ^ (1024 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    rwa [zpow_add₀ (by norm_num), zpow_one, mul_comm] at this
  obtain ⟨g1, g2⟩ := scale_word ft e (by rw [vt]; exact l1.trans (le_mul_of_one_le_left hkp.le h1))
    (by rw [vt, hv]; exact l2.trans (le_mul_of_one_le_left hkp'.le h1))
    (by rw [vt, hv]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [h2]) hkp'.le) l3)
  rw [← s1] at g1 g2
  rw [vt, hv] at g2
  exact ⟨k + e, j, h, r, by omega, by omega, by omega, g1, s2 ▸ fr, g2, by rw [s2]; exact vr, h1, h2, h3, h4⟩

/-! ## The rounding test -/

/-- The word of `9·2^-62`, the bound of the error. -/
def wE : Nat := 0x3c42000000000000

private theorem wE_spec : Fin64 (d64 wE) ∧ val (d64 wE) = 9 / 2 ^ 62 := by
  have := of_decodes (w := wE) (q := 9 / 2 ^ 62) (by decide +kernel)
  push_cast at this; exact this

/-- `t + t·(q - E)` and `t + t·(q + E)` in the mode `m`. -/
noncomputable def lbM (m : Mode) (t q : Binary64) : Binary64 :=
  ExecFloat.Binary.fma t (ExecFloat.Binary.sub q (d64 wE) m) t m

@[inherit_doc lbM]
noncomputable def ubM (m : Mode) (t q : Binary64) : Binary64 :=
  ExecFloat.Binary.fma t (ExecFloat.Binary.add q (d64 wE) m) t m

/-- `t + t·p` is the rounding of `h·(1 + p)·2^k`. -/
private theorem fmaT (m : Mode) {t p : Binary64} (ft : Fin64 t) (fp : Fin64 p) {h : ℝ} {k : ℤ}
    (vt : val t = h * 2 ^ k) (hk2 : k ≤ 1021) (h1 : 1 ≤ h) (h2 : h ≤ 1998 / 1000) (hp : |val p| ≤ 1 / 100) :
    Fin64 (ExecFloat.Binary.fma t p t m) ∧
      val (ExecFloat.Binary.fma t p t m) = Model.roundAt fmt (h * (1 + val p) * 2 ^ k) m ∧
      h * (1 + val p) * 2 ^ k ≤ 2 ^ (1023 : ℤ) := by
  have hk := two_zpow_pos k
  have ed : val t * val p + val t = h * (1 + val p) * 2 ^ k := by rw [vt]; ring
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have hm : h * (1 + val p) ≤ 4 := by
    have := mul_le_mul h2 (by linarith only [p2] : 1 + val p ≤ 101 / 100) (by linarith only [p1]) (by norm_num)
    linarith only [this]
  have h0 : 0 ≤ h * (1 + val p) := mul_nonneg (by linarith only [h1]) (by linarith only [p1])
  have hb : h * (1 + val p) * 2 ^ k ≤ 2 ^ (1023 : ℤ) := by
    have hku : (2 : ℝ) ^ k ≤ 2 ^ (1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    calc h * (1 + val p) * 2 ^ k ≤ 4 * 2 ^ (1021 : ℤ) := mul_le_mul hm hku hk.le (by norm_num)
      _ = 2 ^ (1023 : ℤ) := by rw [show (1023 : ℤ) = 2 + 1021 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have big : |val t * val p + val t| ≤ 2 ^ (1023 : ℤ) := by
    rw [ed, abs_of_nonneg (mul_nonneg h0 hk.le)]; exact hb
  have g : Fin64 (ExecFloat.Binary.fma t p t m) ∧
      val (ExecFloat.Binary.fma t p t m) = Model.roundAt fmt (val t * val p + val t) m := by
    unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
    rw [ExecFloat.Binary.toModel_fma]
    exact Model.fma_finite_roundAt fmt_ieee ft fp ft (big.trans big_le_posMax)
  rw [ed] at g
  exact ⟨g.1, g.2, hb⟩

/-- `q ∓ E`, rounded, are on the two sides of `p` within `1.604·10^-18` of `q`. -/
private theorem sides (m : Mode) {q : Binary64} (fq : Fin64 q) {p : ℝ} (hp : |p| ≤ 139 / 100000)
    (hq : |val q - p| ≤ 1604 / 10 ^ 21) :
    Fin64 (ExecFloat.Binary.sub q (d64 wE) m) ∧ Fin64 (ExecFloat.Binary.add q (d64 wE) m) ∧
      |val (ExecFloat.Binary.sub q (d64 wE) m)| ≤ 1 / 100 ∧ |val (ExecFloat.Binary.add q (d64 wE) m)| ≤ 1 / 100 ∧
      val (ExecFloat.Binary.sub q (d64 wE) m) ≤ p ∧ p ≤ val (ExecFloat.Binary.add q (d64 wE) m) := by
  obtain ⟨fE, vE⟩ := wE_spec
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have big : ∀ a : ℝ, |a| ≤ 14 / 10000 → |a| ≤ 2 ^ (1023 : ℤ) := fun a h => h.trans
    ((by norm_num : (14 / 10000 : ℝ) ≤ 2 ^ (0 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have b1 : |val q - val (d64 wE)| ≤ 1391 / 1000000 := by
    rw [vE, abs_le]; constructor <;> norm_num [-abs_mul] at q1 q2 ⊢ <;> linarith only [q1, q2, p1, p2]
  have b2 : |val q + val (d64 wE)| ≤ 1391 / 1000000 := by
    rw [vE, abs_le]; constructor <;> norm_num [-abs_mul] at q1 q2 ⊢ <;> linarith only [q1, q2, p1, p2]
  obtain ⟨f1, e1⟩ := subM_err m fq fE (big _ (b1.trans (by norm_num)))
  obtain ⟨f2, e2⟩ := addM_err m fq fE (big _ (b2.trans (by norm_num)))
  have e1' := weakM e1
  have e2' := weakM e2
  rw [vE] at e1' e2' b1 b2
  obtain ⟨x1, x2⟩ := abs_le.1 e1'
  obtain ⟨y1, y2⟩ := abs_le.1 e2'
  obtain ⟨b3, b4⟩ := abs_le.1 b1
  obtain ⟨b5, b6⟩ := abs_le.1 b2
  refine ⟨f1, f2, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> norm_num [-abs_mul] at x1 x2 b1 b3 b4 ⊢ <;> linarith only [x1, x2, b1, b3, b4]
  · rw [abs_le]; constructor <;> norm_num [-abs_mul] at y1 y2 b2 b5 b6 ⊢ <;> linarith only [y1, y2, b2, b5, b6]
  · norm_num [-abs_mul] at x2 b1 q2 ⊢; linarith only [x2, b1, q2]
  · norm_num [-abs_mul] at y1 b2 q1 ⊢; linarith only [y1, b2, q1]

/-- **The test**: when the two sums have the same word, they are `F = T·2^k·X` rounded in the mode `m`. -/
theorem test5 (m : Mode) {t q : Binary64} (ft : Fin64 t) (fq : Fin64 q) {h r T X F : ℝ} {k : ℤ}
    (vt : val t = h * 2 ^ k) (hk2 : k ≤ 1021) (h1 : 1 ≤ h) (h2 : h ≤ 1998 / 1000)
    (hr : |r| ≤ 1 / 2 ^ 53) (hT : |h * (1 + r) - T| ≤ h * (1 + r) / 2 ^ 74)
    (hX : |X - 1| ≤ 1373 / 1000000) (hq : |val q - (X - 1 + r)| ≤ 145 / 10 ^ 20) (hF : T * 2 ^ k * X = F)
    (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ F)
    (heq : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (lbM m t q)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ubM m t q))) : Mathri.F64.IsRound m F (lbM m t q) := by
  have hkp := two_zpow_pos k
  have h0 : 0 < h := by linarith only [h1]
  obtain ⟨X1, X2⟩ := abs_le.1 hX
  obtain ⟨T1, T2⟩ := abs_le.1 hT
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  -- `T·X = h·(1 + p)`
  set p := T * X / h - 1 with hp
  have hTX : T * X = h * (1 + p) := by rw [hp]; field_simp; ring
  have hpd : |p - (X - 1 + r)| ≤ 1535 / 10 ^ 22 := by
    have e : p - (X - 1 + r) = r * (X - 1) + (T / h - (1 + r)) * X := by rw [hp]; field_simp; ring
    have i := mul_le_mul hr hX (abs_nonneg _) (by norm_num)
    have j : |T / h - (1 + r)| ≤ 2 / 2 ^ 74 := by
      rw [show T / h - (1 + r) = -((h * (1 + r) - T) / h) by field_simp; ring, abs_neg, abs_div, abs_of_pos h0,
        div_le_iff₀ h0]
      refine hT.trans ?_
      have : h * (1 + r) ≤ h * 2 := mul_le_mul_of_nonneg_left
        (by have := (abs_le.1 hr).2; norm_num [-abs_mul] at this; linarith only [this]) h0.le
      linarith only [this]
    have hXa : |X| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [X1, X2]
    have l := mul_le_mul j hXa (abs_nonneg _) (by norm_num)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    norm_num [-abs_mul] at i l ⊢; linarith only [i, l]
  have hpa : |p| ≤ 139 / 100000 := by
    have a := abs_le_of_sub hpd
    have b := abs_add_le (X - 1) r
    norm_num [-abs_mul] at a hr ⊢; linarith only [a, b, hX, hr]
  have hqp : |val q - p| ≤ 1604 / 10 ^ 21 := by
    have := abs_sub_le (val q) (X - 1 + r) p
    rw [abs_sub_comm (X - 1 + r) p] at this
    norm_num [-abs_mul] at this hq hpd ⊢; linarith only [this, hq, hpd]
  obtain ⟨f1, f2, a1, a2, s1, s2⟩ := sides m fq hpa hqp
  obtain ⟨g1, v1, c1⟩ := fmaT m ft f1 vt hk2 h1 h2 a1
  obtain ⟨g2, v2, -⟩ := fmaT m ft f2 vt hk2 h1 h2 a2
  change Fin64 (lbM m t q) at g1
  change val (lbM m t q) = _ at v1
  change val (ubM m t q) = _ at v2
  have hF' : F = h * (1 + p) * 2 ^ k := by rw [← hF, ← hTX]; ring
  have mono : ∀ {a b : ℝ}, a ≤ b → h * (1 + a) * 2 ^ k ≤ h * (1 + b) * 2 ^ k := fun hab =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hab]) h0.le) hkp.le
  have hn : ExecFloat.Binary.toNatBits (lbM m t q) = ExecFloat.Binary.toNatBits (ubM m t q) := by
    have := congrArg BitVec.toNat heq
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
      Nat.mod_eq_of_lt (toNatBits_lt64 _)] at this
  have hlu : lbM m t q = ubM m t q := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (lbM m t q), hn, ExecFloat.Binary.ofNatBits_toNatBits]
  have hv : val (lbM m t q) = Model.roundAt fmt F m := by
    rw [v1, hF']
    exact (roundAtM_squeeze m (mono s1) (mono s2) (by rw [← v1, ← v2, hlu])).symm
  have gl : OnGrid ((2 : ℝ) ^ (-1022 : ℤ)) := by
    have := onGrid_of_int 1 (-1022) (by norm_num) (by norm_num); simpa using this
  have gh : OnGrid ((2 : ℝ) ^ (1023 : ℤ)) := by
    have := onGrid_of_int 1 1023 (by norm_num) (by norm_num); simpa using this
  refine Mathri.Exp.isRound_of_normal g1 hv ?_ ?_
  · rw [hv, ← roundAtM_of_onGrid m gl]; exact Model.roundAt_mono fmt hlo m
  · rw [v1, ← roundAtM_of_onGrid m gh]; exact Model.roundAt_mono fmt c1 m

/-- **The first stage** for the base `e^λ` at `X`, from its reduced argument `z` and its linear term `l`. -/
theorem all5 (m : Mode) {w2 w3 w4 w5 : Nat} {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    {lam Lam X : ℝ} (hW : Coef5 w2 w3 w4 w5 lam) (hL : Lam * lam = Real.log 2 / 512) {w : ℕ} {n : ℤ}
    (hn1 : -523264 ≤ n) (hn2 : n ≤ 523263) (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n)
    {z l : Binary64} (fz : Fin64 z) (fl : Fin64 l) (ez : |val z - (X - n * Lam)| ≤ 1 / 10 ^ 18)
    (el : |val l - ((X - n * Lam) * lam + val (quickTrF T (BitVec.ofNat 64 w)))| ≤ 106 / 10 ^ 20)
    (hr : |(X - n * Lam) * lam| ≤ 137 / 100000) (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.exp (X * lam))
    {t q : Binary64} (ht : t = quickTF T (BitVec.ofNat 64 w)) (hq : q = qM5 m w2 w3 w4 w5 z l)
    (heq : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (lbM m t q)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ubM m t q))) :
    Mathri.F64.IsRound m (Real.exp (X * lam)) (lbM m t q) := by
  subst ht hq
  obtain ⟨k, j, h, r, hn, -, hk2, ft, -, vt, vr, h1, h2, h3, h4⟩ := quickT_wide hT w n hn1 hn2 hmod
  rw [vr] at el
  obtain ⟨fq, eq⟩ := q5 m hW fz fl hr ez h3 el
  have hE : |Real.exp ((X - n * Lam) * lam) - 1| ≤ 1373 / 1000000 := by
    have a := Real.abs_exp_sub_one_sub_id_le (x := (X - n * Lam) * lam) (hr.trans (by norm_num))
    have b := abs_le_of_sub a
    have c : ((X - n * Lam) * lam) ^ 2 ≤ (137 / 100000) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    norm_num [-abs_mul] at c ⊢; linarith only [b, c, hr]
  refine test5 m ft fq vt hk2 h1 h2 h3 h4 hE eq ?_ hlo heq
  rw [← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_eq, ← Real.exp_add]
  congr 1
  have hnr : (n : ℝ) = 512 * k + j := by rw [hn]; push_cast; ring
  have : (X - n * Lam) * lam = X * lam - n * (Lam * lam) := by ring
  rw [this, hL, hnr]; ring

/-- `tr` is small. -/
theorem tr_le {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {w : ℕ} {n : ℤ}
    (hn1 : -523264 ≤ n) (hn2 : n ≤ 523263) (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    Fin64 (quickTrF T (BitVec.ofNat 64 w)) ∧ |val (quickTrF T (BitVec.ofNat 64 w))| ≤ 1 / 2 ^ 53 := by
  obtain ⟨k, j, h, r, -, -, -, -, fr, -, vr, -, -, h3, -⟩ := quickT_wide hT w n hn1 hn2 hmod
  exact ⟨fr, by rw [vr]; exact h3⟩

end Mathri.Exp2.DirQuick
