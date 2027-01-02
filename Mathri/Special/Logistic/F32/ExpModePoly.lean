/-
The model of `Mathri.Special.Logistic.F32.expFn` in the rounding mode `m` (`expM`, `expFn_runM`) and
the error of its polynomial `q`, with FMA and without (`qF_ok`, `qN_ok`), for
`Mathri.Special.Logistic.F32.ExpMode`.
-/
module

public import Mathri.Special.Logistic.F32.Exp
public import Mathri.Special.Logistic.F64.Err
public import Mathri.Exp2.F64.AnyMode.Deg4
import Mathri.Exp.F64.AnyMode.NoFma.KerRed
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.Exp2.F64.CR.QuickTable
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.Real.Exp2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic.F32

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.Exp2.Deg4 Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

noncomputable abbrev expT512 : List (BitVec 64) := Mathri.Exp2.F64.CR.QuickData.T512

/-- `s` without FMA. -/
noncomputable def expSn (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul x (d64 wQInv) m) (d64 wSH52) m

/-- `k` without FMA. -/
noncomputable def expKn (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (expSn m x) (d64 wSH52) m

/-- The reduced argument without FMA. -/
noncomputable def expZn (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (ExecFloat.Binary.sub x (ExecFloat.Binary.mul (expKn m x) (d64 wPnL2H) m) m)
    (ExecFloat.Binary.mul (expKn m x) (d64 wPnL2L) m) m

/-- `q` without FMA. -/
noncomputable def expQn (m : Mode) (z l : Binary64) : Binary64 :=
  ExecFloat.Binary.add l (ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m)
    (ExecFloat.Binary.add (d64 wQC2) (ExecFloat.Binary.mul z
      (ExecFloat.Binary.add (d64 wQC3) (ExecFloat.Binary.mul z (d64 wQC4) m) m) m) m) m) m

/-- The program in the mode `m`. -/
noncomputable def expM (f : Bool) (m : Mode) (x : Binary64) : Binary64 :=
  let s := if f then sM m wQInv x else expSn m x
  let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t := quickTF Mathri.Exp2.F64.CR.QuickData.T512 v
  let tr := quickTrF Mathri.Exp2.F64.CR.QuickData.T512 v
  if f then
    ExecFloat.Binary.fma t (qM m Mathri.Exp.F64.PnInst.W (zM m wQInv wQL2H x)
      (ExecFloat.Binary.add (ExecFloat.Binary.fma (-(kM m wQInv x)) (d64 wQL2L)
        (zM m wQInv wQL2H x) m) tr m)) t m
  else
    ExecFloat.Binary.add t
      (ExecFloat.Binary.mul t (expQn m (expZn m x) (ExecFloat.Binary.add (expZn m x) tr m)) m) m

theorem expFn_runM (f : Bool) (m : Mode) (x : Binary64) : (expFn f).runM m x = expM f m x := by
  have hT := (quickTab_spec Mathri.Exp2.F64.CR.QuickData.tabOK).1
  cases f
  · unfold expFn pnEIR pnTailIR pnLIR pnTrIR pnEndIR pnYIR Fn1D.runM
    simp only [Exp.evalM, Env.get]
    rw [pn_idx hT]
    rw [pn_idx1 hT]
    rfl
  · unfold expFn pnEIR pnTailIR pnLIR pnTrIR pnEndIR pnYIR Fn1D.runM
    simp only [Exp.evalM, Env.get]
    rw [pn_idx hT]
    rw [pn_idx1 hT]
    rfl

/-- A rounding in the mode `m` of a value at most `1/100`. -/
theorem small_err {y z : ℝ} (h : |y - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ 1 / 100) :
    |y - z| ≤ 1 / 10 ^ 17 * (23 / 100) ∧ |y| ≤ |z| + 1 / 10 ^ 17 := by
  have h1 := weakM h
  have h2 : |y - z| ≤ 1 / 10 ^ 17 * (23 / 100) := by
    refine h1.trans ?_
    have e : (1 : ℝ) / 4503599627370496 * (1 / 100) + 1 / 2 ^ 199 ≤ 1 / 10 ^ 17 * (23 / 100) := by
      norm_num
    have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, e]
  refine ⟨h2, ?_⟩
  have := abs_sub_abs_le_abs_sub y z
  linarith only [this, h2]

/-- `e^v - 1 - v` by its terms up to degree 4. -/
private theorem exp4 {v : ℝ} (hv : |v| ≤ 137 / 100000) :
    |Real.exp v - 1 - v - (v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24)| ≤ 5 / 10 ^ 17 := by
  have h := Real.exp_bound (x := v) (hv.trans (by norm_num)) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  have h5 : |v| ^ 5 ≤ (137 / 100000) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hv 5
  rw [show Real.exp v - 1 - v - (v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24) = Real.exp v -
    (0 + v ^ 0 / ((1 : ℕ) : ℝ) + v ^ 1 / (((0 + 1) * 1 : ℕ) : ℝ) +
      v ^ 2 / (((1 + 1) * ((0 + 1) * 1) : ℕ) : ℝ) +
      v ^ 3 / (((2 + 1) * ((1 + 1) * ((0 + 1) * 1)) : ℕ) : ℝ) +
      v ^ 4 / (((3 + 1) * ((2 + 1) * ((1 + 1) * ((0 + 1) * 1))) : ℕ) : ℝ)) by push_cast; ring]
  refine h.trans ?_
  norm_num at h5 ⊢
  linarith only [h5]

/-- `q`, computed as `l + z²·(C2 + C3 z + C4 z²)`, against `e^v - 1 + r`. -/
theorem poly_real {q l z v r c3 c4 : ℝ} (hv : |v| ≤ 137 / 100000) (hz : |z - v| ≤ 3 / 10 ^ 14)
    (h3 : |c3 - 1 / 6| ≤ 4 / 10 ^ 9) (h4 : |c4 - 1 / 24| ≤ 1 / 10 ^ 16)
    (hq : |q - (l + z ^ 2 * (1 / 2 + c3 * z + c4 * z ^ 2))| ≤ 1 / 10 ^ 17)
    (hl : |l - (v + r)| ≤ 1 / 10 ^ 17) :
    |q - (Real.exp v - 1 + r)| ≤ 13 / 10 ^ 17 := by
  have hza : |z| ≤ 138 / 100000 := by
    have := abs_sub_abs_le_abs_sub z v
    linarith only [this, hz, hv, (by norm_num : (3 : ℝ) / 10 ^ 14 ≤ 1 / 100000)]
  have bd : ∀ (n : ℕ) (d K : ℝ), |d| ≤ K → |z ^ n * d| ≤ (138 / 100000) ^ n * K := by
    intro n d K hd
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hza n) hd (abs_nonneg _) (by positivity)
  have c3e := bd 3 _ _ h3
  have c4e := bd 4 _ _ h4
  -- the polynomial at `z` against that at `v`
  set D : ℝ := (z + v) / 2 + (z ^ 2 + z * v + v ^ 2) / 6 + (z + v) * (z ^ 2 + v ^ 2) / 24 with hD
  have hDa : |D| ≤ 14 / 10000 := by
    obtain ⟨z1, z2⟩ := abs_le.1 hza
    obtain ⟨v1, v2⟩ := abs_le.1 hv
    have zz : z ^ 2 ≤ (138 / 100000) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hza 2
    have vv : v ^ 2 ≤ (137 / 100000) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
    have zv : |z * v| ≤ 138 / 100000 * (137 / 100000) := by
      rw [abs_mul]; exact mul_le_mul hza hv (abs_nonneg _) (by norm_num)
    have a : |z + v| ≤ 275 / 100000 := by rw [abs_le]; constructor <;> linarith only [z1, z2, v1, v2]
    have b : |z ^ 2 + v ^ 2| ≤ 4 / 10 ^ 6 := by
      rw [abs_of_nonneg (by positivity)]
      norm_num at zz vv ⊢; linarith only [zz, vv]
    have c : |(z + v) * (z ^ 2 + v ^ 2)| ≤ 275 / 100000 * (4 / 10 ^ 6) := by
      rw [abs_mul]; exact mul_le_mul a b (abs_nonneg _) (by norm_num)
    obtain ⟨c1, c2⟩ := abs_le.1 c
    obtain ⟨y1, y2⟩ := abs_le.1 zv
    obtain ⟨a1, a2⟩ := abs_le.1 a
    have z0 := sq_nonneg z
    have v0 := sq_nonneg v
    rw [hD, abs_le]
    norm_num at zz vv y1 y2 c1 c2 ⊢
    constructor <;> linarith only [a1, a2, zz, vv, y1, y2, c1, c2, z0, v0]
  have hzv : |(z - v) * D| ≤ 3 / 10 ^ 14 * (14 / 10000) := by
    rw [abs_mul]; exact mul_le_mul hz hDa (abs_nonneg _) (by norm_num)
  have t := exp4 hv
  have e : q - (Real.exp v - 1 + r) = (q - (l + z ^ 2 * (1 / 2 + c3 * z + c4 * z ^ 2))) +
      (l - (v + r)) + (z ^ 3 * (c3 - 1 / 6) + z ^ 4 * (c4 - 1 / 24)) + (z - v) * D -
      (Real.exp v - 1 - v - (v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24)) := by rw [hD]; ring
  rw [e]
  obtain ⟨u1, u2⟩ := abs_le.1 hq
  obtain ⟨v1, v2⟩ := abs_le.1 hl
  obtain ⟨w1, w2⟩ := abs_le.1 c3e
  obtain ⟨x1, x2⟩ := abs_le.1 c4e
  obtain ⟨y1, y2⟩ := abs_le.1 hzv
  obtain ⟨z1, z2⟩ := abs_le.1 t
  rw [abs_le]
  clear hq hl c3e c4e hzv t e hD
  norm_num at u1 u2 v1 v2 w1 w2 x1 x2 y1 y2 z1 z2 ⊢
  constructor <;> linarith only [u1, u2, v1, v2, w1, w2, x1, x2, y1, y2, z1, z2]

theorem coefs : Fin64 (d64 wQC2) ∧ val (d64 wQC2) = 1 / 2 ∧ Fin64 (d64 wQC3) ∧
    |val (d64 wQC3) - 1 / 6| ≤ 4 / 10 ^ 9 ∧ Fin64 (d64 wQC4) ∧
    |val (d64 wQC4) - 1 / 24| ≤ 1 / 10 ^ 16 := by
  have h2 := of_decodes (w := wQC2) (q := 1 / 2) (by decide +kernel)
  have h3 := of_decodes (w := wQC3) (q := 750599952838479 / 4503599627370496) (by decide +kernel)
  have h4 := of_decodes (w := wQC4) (q := 6004799503160661 / 144115188075855872) (by decide +kernel)
  refine ⟨h2.1, ?_, h3.1, ?_, h4.1, ?_⟩
  · rw [show val (d64 wQC2) = _ from h2.2]; norm_num
  · rw [show val (d64 wQC3) = _ from h3.2]; norm_num [abs_le]
  · rw [show val (d64 wQC4) = _ from h4.2]; norm_num [abs_le]

/-- `q` with FMA against `l + z²·P(z)`. -/
theorem qF_ok (m : Mode) {z l : Binary64} (fz : Fin64 z) (fl : Fin64 l) (hz : |val z| ≤ 1 / 500)
    (hl : |val l| ≤ 1 / 500) :
    Fin64 (qM m Mathri.Exp.F64.PnInst.W z l) ∧ |val (qM m Mathri.Exp.F64.PnInst.W z l) -
      (val l + val z ^ 2 * (1 / 2 + val (d64 wQC3) * val z + val (d64 wQC4) * val z ^ 2))| ≤
        1 / 10 ^ 17 := by
  obtain ⟨f2, v2, f3, e3, f4, e4⟩ := coefs
  have c3 : |val (d64 wQC3)| ≤ 1 / 4 := by
    have := abs_le_of_sub e3; norm_num at this ⊢; linarith only [this]
  have c4 : |val (d64 wQC4)| ≤ 1 / 4 := by
    have := abs_le_of_sub e4; norm_num at this ⊢; linarith only [this]
  unfold qM
  change Fin64 (ExecFloat.Binary.fma (ExecFloat.Binary.mul z z m) (ExecFloat.Binary.fma z
    (ExecFloat.Binary.fma z (d64 wQC4) (d64 wQC3) m) (d64 wQC2) m) l m) ∧ |val (ExecFloat.Binary.fma
    (ExecFloat.Binary.mul z z m) (ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 wQC4) (d64 wQC3) m)
      (d64 wQC2) m) l m) - _| ≤ _
  obtain ⟨fw, ew, -⟩ := rm_mul m fz fz hz hz (by norm_num)
  obtain ⟨fa, ea, -⟩ := rm_fma m fz f4 f3 hz c4 c3 (by norm_num)
  set w := ExecFloat.Binary.mul z z m
  set a := ExecFloat.Binary.fma z (d64 wQC4) (d64 wQC3) m
  have zc4 : |val z * val (d64 wQC4) + val (d64 wQC3)| ≤ 26 / 100 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hz c4 (abs_nonneg _) (by norm_num)
    have c3' : |val (d64 wQC3)| ≤ 17 / 100 := by
      have := abs_le_of_sub e3; norm_num at this ⊢; linarith only [this]
    linarith only [this, c3']
  have ea' := weakM ea
  have had : |val a - (val z * val (d64 wQC4) + val (d64 wQC3))| ≤ 6 / 10 ^ 17 := by
    refine ea'.trans ?_
    have := mul_le_mul_of_nonneg_left zc4 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have e : (1 : ℝ) / 4503599627370496 * (26 / 100) + 1 / 2 ^ 199 ≤ 6 / 10 ^ 17 := by norm_num
    linarith only [this, e]
  have haa : |val a| ≤ 27 / 100 := by
    have := abs_le_of_sub had; linarith only [this, zc4, (by norm_num : (6 : ℝ) / 10 ^ 17 ≤ 1 / 100)]
  have c2a : |val (d64 wQC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  obtain ⟨fb, eb, -⟩ := rm_fma m fz fa f2 hz haa c2a (by norm_num)
  set b := ExecFloat.Binary.fma z a (d64 wQC2) m
  have za : |val z * val a + val (d64 wQC2)| ≤ 51 / 100 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hz haa (abs_nonneg _) (by norm_num)
    linarith only [this, c2a]
  have eb' := weakM eb
  have hbb : |val b - (val z * val a + val (d64 wQC2))| ≤ 13 / 10 ^ 17 := by
    refine eb'.trans ?_
    have := mul_le_mul_of_nonneg_left za (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have e : (1 : ℝ) / 4503599627370496 * (51 / 100) + 1 / 2 ^ 199 ≤ 13 / 10 ^ 17 := by norm_num
    linarith only [this, e]
  have hba : |val b| ≤ 52 / 100 := by
    have := abs_le_of_sub hbb; linarith only [this, za, (by norm_num : (12 : ℝ) / 10 ^ 17 ≤ 1 / 100)]
  have hwa : |val w| ≤ 5 / 10 ^ 6 := by
    have h0 : |val z * val z| ≤ 4 / 10 ^ 6 := by
      rw [abs_mul]; exact (mul_le_mul hz hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have := abs_le_of_sub (weakM ew)
    have h1 := mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have e : 4 / 10 ^ 6 + 1 / 4503599627370496 * (4 / 10 ^ 6) + 1 / 2 ^ 199 ≤ (5 : ℝ) / 10 ^ 6 := by
      norm_num
    linarith only [this, h0, h1, e]
  have hwd : |val w - val z * val z| ≤ 1 / 10 ^ 20 := by
    have h0 : |val z * val z| ≤ 4 / 10 ^ 6 := by
      rw [abs_mul]; exact (mul_le_mul hz hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
    refine (weakM ew).trans ?_
    have h1 := mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have e : 1 / 4503599627370496 * (4 / 10 ^ 6) + 1 / 2 ^ 199 ≤ (1 : ℝ) / 10 ^ 20 := by norm_num
    linarith only [h1, e]
  obtain ⟨fq, eq, -⟩ := rm_fma m fw fb fl hwa hba hl (by norm_num)
  refine ⟨fq, ?_⟩
  have wb : |val w * val b + val l| ≤ 1 / 100 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hwa hba (abs_nonneg _) (by norm_num)
    linarith only [this, hl]
  have t0 := (small_err eq wb).1
  set B := val z * (val z * val (d64 wQC4) + val (d64 wQC3)) + val (d64 wQC2) with hB
  have hbd : |val b - B| ≤ 2 / 10 ^ 16 := by
    have e : val b - B = (val b - (val z * val a + val (d64 wQC2))) +
        val z * (val a - (val z * val (d64 wQC4) + val (d64 wQC3))) := by rw [hB]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (val z)]
    have := mul_le_mul hz had (abs_nonneg _) (by norm_num)
    linarith only [this, hbb, (by norm_num : (12 : ℝ) / 10 ^ 17 + 1 / 500 * (6 / 10 ^ 17) ≤ 2 / 10 ^ 16)]
  have hBa : |B| ≤ 53 / 100 := by
    have := abs_le_of_sub (show |B - val b| ≤ 2 / 10 ^ 16 by rwa [abs_sub_comm])
    linarith only [this, hba, (by norm_num : (2 : ℝ) / 10 ^ 16 ≤ 1 / 100)]
  have t1 : |val w * val b - val z * val z * B| ≤ 1 / 10 ^ 20 := by
    have e : val w * val b - val z * val z * B = val w * (val b - B) + (val w - val z * val z) * B := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have i := mul_le_mul hwa hbd (abs_nonneg _) (by norm_num)
    have j := mul_le_mul hwd hBa (abs_nonneg _) (by norm_num)
    norm_num at i j ⊢; linarith only [i, j]
  have e : val l + val z ^ 2 * (1 / 2 + val (d64 wQC3) * val z + val (d64 wQC4) * val z ^ 2) =
      val z * val z * B + val l := by rw [hB, v2]; ring
  rw [e]
  have tr := abs_sub_le (val (ExecFloat.Binary.fma w b l m)) (val w * val b + val l)
    (val z * val z * B + val l)
  rw [add_sub_add_right_eq_sub] at tr
  linarith only [tr, t0, t1, (by norm_num : (1 : ℝ) / 10 ^ 17 * (23 / 100) + 1 / 10 ^ 20 ≤ 1 / 10 ^ 17)]

/-- `q` without FMA against `l + z²·P(z)`. -/
theorem qN_ok (m : Mode) {z l : Binary64} (fz : Fin64 z) (fl : Fin64 l) (hz : |val z| ≤ 1 / 500)
    (hl : |val l| ≤ 1 / 500) :
    Fin64 (expQn m z l) ∧ |val (expQn m z l) -
      (val l + val z ^ 2 * (1 / 2 + val (d64 wQC3) * val z + val (d64 wQC4) * val z ^ 2))| ≤
        1 / 10 ^ 17 := by
  obtain ⟨f2, v2, f3, e3, f4, e4⟩ := coefs
  have c3 : |val (d64 wQC3)| ≤ 17 / 100 := by
    have := abs_le_of_sub e3; norm_num at this ⊢; linarith only [this]
  have c4 : |val (d64 wQC4)| ≤ 1 / 20 := by
    have := abs_le_of_sub e4; norm_num at this ⊢; linarith only [this]
  have c2 : |val (d64 wQC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  unfold expQn
  obtain ⟨fw, ew, -⟩ := rm_mul m fz fz hz hz (by norm_num)
  obtain ⟨fd, ed, -⟩ := rm_mul m fz f4 hz c4 (by norm_num)
  set w := ExecFloat.Binary.mul z z m
  set d := ExecFloat.Binary.mul z (d64 wQC4) m
  have zc4 : |val z * val (d64 wQC4)| ≤ 1 / 100 := by
    rw [abs_mul]; exact (mul_le_mul hz c4 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have sd := small_err ed zc4
  have hd : |val d| ≤ 2 / 10000 := by
    have h0 : |val z * val (d64 wQC4)| ≤ 1 / 10000 := by
      rw [abs_mul]; exact (mul_le_mul hz c4 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith only [sd.2, h0, (by norm_num : (1 : ℝ) / 10 ^ 17 ≤ 1 / 10000)]
  obtain ⟨fa, ea, -⟩ := rm_add m f3 fd c3 hd (by norm_num)
  set a := ExecFloat.Binary.add (d64 wQC3) d m
  have cd : |val (d64 wQC3) + val d| ≤ 18 / 100 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [c3, hd]
  have had : |val a - (val (d64 wQC3) + val d)| ≤ 5 / 10 ^ 17 := by
    refine (weakM ea).trans ?_
    have := mul_le_mul_of_nonneg_left cd (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have e : (1 : ℝ) / 4503599627370496 * (18 / 100) + 1 / 2 ^ 199 ≤ 5 / 10 ^ 17 := by norm_num
    linarith only [this, e]
  have haa : |val a| ≤ 19 / 100 := by
    have := abs_le_of_sub had; linarith only [this, cd, (by norm_num : (5 : ℝ) / 10 ^ 17 ≤ 1 / 100)]
  obtain ⟨fg, eg, -⟩ := rm_mul m fz fa hz haa (by norm_num)
  set g := ExecFloat.Binary.mul z a m
  have za : |val z * val a| ≤ 1 / 100 := by
    rw [abs_mul]; exact (mul_le_mul hz haa (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have sg := small_err eg za
  have hg : |val g| ≤ 5 / 10000 := by
    have h0 : |val z * val a| ≤ 4 / 10000 := by
      rw [abs_mul]; exact (mul_le_mul hz haa (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith only [sg.2, h0, (by norm_num : (1 : ℝ) / 10 ^ 17 ≤ 1 / 10000)]
  obtain ⟨fb, eb, -⟩ := rm_add m f2 fg c2 hg (by norm_num)
  set b := ExecFloat.Binary.add (d64 wQC2) g m
  have cg : |val (d64 wQC2) + val g| ≤ 51 / 100 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [c2, hg]
  have hbb : |val b - (val (d64 wQC2) + val g)| ≤ 13 / 10 ^ 17 := by
    refine (weakM eb).trans ?_
    have := mul_le_mul_of_nonneg_left cg (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have e : (1 : ℝ) / 4503599627370496 * (51 / 100) + 1 / 2 ^ 199 ≤ 13 / 10 ^ 17 := by norm_num
    linarith only [this, e]
  have hba : |val b| ≤ 52 / 100 := by
    have := abs_le_of_sub hbb; linarith only [this, cg, (by norm_num : (12 : ℝ) / 10 ^ 17 ≤ 1 / 100)]
  have h0 : |val z * val z| ≤ 4 / 10 ^ 6 := by
    rw [abs_mul]; exact (mul_le_mul hz hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hwd : |val w - val z * val z| ≤ 1 / 10 ^ 20 := by
    refine (weakM ew).trans ?_
    have h1 := mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have e : 1 / 4503599627370496 * (4 / 10 ^ 6) + 1 / 2 ^ 199 ≤ (1 : ℝ) / 10 ^ 20 := by norm_num
    linarith only [h1, e]
  have hwa : |val w| ≤ 5 / 10 ^ 6 := by
    have := abs_le_of_sub hwd
    linarith only [this, h0, (by norm_num : 4 / 10 ^ 6 + 1 / 10 ^ 20 ≤ (5 : ℝ) / 10 ^ 6)]
  obtain ⟨fh, eh, -⟩ := rm_mul m fw fb hwa hba (by norm_num)
  set h := ExecFloat.Binary.mul w b m
  have wb : |val w * val b| ≤ 3 / 10 ^ 6 := by
    rw [abs_mul]; exact (mul_le_mul hwa hba (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hhd : |val h - val w * val b| ≤ 1 / 10 ^ 20 := by
    refine (weakM eh).trans ?_
    have h1 := mul_le_mul_of_nonneg_left wb (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have e : 1 / 4503599627370496 * (3 / 10 ^ 6) + 1 / 2 ^ 199 ≤ (1 : ℝ) / 10 ^ 20 := by norm_num
    linarith only [h1, e]
  have hha : |val h| ≤ 4 / 10 ^ 6 := by
    have := abs_le_of_sub hhd
    linarith only [this, wb, (by norm_num : 3 / 10 ^ 6 + 1 / 10 ^ 20 ≤ (4 : ℝ) / 10 ^ 6)]
  obtain ⟨fq, eq, -⟩ := rm_add m fl fh hl hha (by norm_num)
  refine ⟨fq, ?_⟩
  have lh : |val l + val h| ≤ 1 / 100 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [hl, hha]
  have t0 := (small_err eq lh).1
  set B := val (d64 wQC2) + val z * (val (d64 wQC3) + val z * val (d64 wQC4)) with hB
  have hbd : |val b - B| ≤ 2 / 10 ^ 16 := by
    have e : val b - B = (val b - (val (d64 wQC2) + val g)) + (val g - val z * val a) +
        val z * (val a - (val (d64 wQC3) + val d)) + val z * (val d - val z * val (d64 wQC4)) := by
      rw [hB]; ring
    rw [e]
    have i := mul_le_mul hz had (abs_nonneg _) (by norm_num)
    have j := mul_le_mul hz sd.1 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at i j
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_three _ _ _) le_rfl).trans ?_
    linarith only [i, j, hbb, sg.1, (by norm_num : (12 : ℝ) / 10 ^ 17 + 1 / 10 ^ 17 * (23 / 100) +
      1 / 500 * (5 / 10 ^ 17) + 1 / 500 * (1 / 10 ^ 17 * (23 / 100)) ≤ 2 / 10 ^ 16)]
  have t1 : |val w * val b - val z * val z * B| ≤ 1 / 10 ^ 20 := by
    have hBa : |B| ≤ 53 / 100 := by
      have := abs_le_of_sub (show |B - val b| ≤ 2 / 10 ^ 16 by rwa [abs_sub_comm])
      linarith only [this, hba, (by norm_num : (2 : ℝ) / 10 ^ 16 ≤ 1 / 100)]
    have e : val w * val b - val z * val z * B = val w * (val b - B) + (val w - val z * val z) * B := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have i := mul_le_mul hwa hbd (abs_nonneg _) (by norm_num)
    have j := mul_le_mul hwd hBa (abs_nonneg _) (by norm_num)
    norm_num at i j ⊢; linarith only [i, j]
  have e : val l + val z ^ 2 * (1 / 2 + val (d64 wQC3) * val z + val (d64 wQC4) * val z ^ 2) =
      val z * val z * B + val l := by rw [hB, v2]; ring
  rw [e]
  have e2 : val (ExecFloat.Binary.add l h m) - (val z * val z * B + val l) =
      (val (ExecFloat.Binary.add l h m) - (val l + val h)) + (val h - val w * val b) +
      (val w * val b - val z * val z * B) := by ring
  rw [e2]
  refine (abs_add_three _ _ _).trans ?_
  linarith only [t0, t1, hhd, (by norm_num : (1 : ℝ) / 10 ^ 17 * (23 / 100) + 1 / 10 ^ 20 +
    1 / 10 ^ 20 ≤ 1 / 10 ^ 17)]

end Mathri.Special.Logistic.F32
