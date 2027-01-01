/-
The kernel of `p1` of the binary64 `exp2`, `exp` and `exp10` with FMA in every rounding mode: from a reduced
argument up to a whole step long (`|λz| ≤ 1.4·10^-3`, twice that of round-to-nearest)

    w = z·z;  p = fma(z, fma(z, C4, C3), C2);  q = fma(w, p, l);  y = fma(t, q, t)

`q` is within `2^-51` of `b^z - 1` (`deg4_q`) and `y` within 16 ulp of the value (`deg4_y`): what `p4` promises.
-/
module

public import Mathri.Exp2.F64.PnFn
public import Mathri.Exp.F64.CR.AnyFn
public import Mathri.IR.Mode64
import Mathri.Exp.F64.CR.AnyRed
import Mathri.Exp.F64.Inst
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.ModeZiv
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.Deg4

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `q` from `z` and the linear term `l` in the mode `m`. -/
noncomputable def qM (m : Mode) (W : QuickWords) (z l : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul z z m)
    (ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 W.wC4) (d64 W.wC3) m) (d64 W.wC2) m) l m

/-- The coefficients against `λ^i/i!`. -/
structure Coef (W : QuickWords) (lam : ℝ) : Prop where
  f2 : Fin64 (d64 W.wC2)
  f3 : Fin64 (d64 W.wC3)
  f4 : Fin64 (d64 W.wC4)
  e2 : |val (d64 W.wC2) - lam ^ 2 / 2| ≤ lam ^ 2 / 10 ^ 12
  e3 : |val (d64 W.wC3) - lam ^ 3 / 6| ≤ lam ^ 3 / 10 ^ 8
  e4 : |val (d64 W.wC4) - lam ^ 4 / 24| ≤ lam ^ 4 / 10 ^ 8
  lo : 1 / 2 ≤ lam
  hi : lam ≤ 24 / 10

/-- A value within a relative `K` of the power of an enclosed `λ`. -/
theorem near_pow {c lam lo hi K d : ℝ} {n : ℕ} (h0 : 0 ≤ lo) (hd : 0 < d) (h1 : lo ≤ lam) (h2 : lam ≤ hi)
    (a : c - lo ^ n / d ≤ lo ^ n * K) (b : hi ^ n / d - c ≤ lo ^ n * K) (hK : 0 ≤ K) :
    |c - lam ^ n / d| ≤ lam ^ n * K := by
  have p1 := pow_le_pow_left₀ h0 h1 n
  have p2 := pow_le_pow_left₀ (h0.trans h1) h2 n
  have q1 := div_le_div_of_nonneg_right p1 hd.le
  have q2 := div_le_div_of_nonneg_right p2 hd.le
  have r := mul_le_mul_of_nonneg_right p1 hK
  rw [abs_le]; constructor <;> linarith only [q1, q2, r, a, b]

/-- `e^s - 1 - s` by its terms up to degree 4. -/
private theorem exp4 {s : ℝ} (hs : |s| ≤ 14 / 10000) :
    |Real.exp s - 1 - s - (s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24)| ≤ 1 / 2 ^ 53 := by
  have h := Real.exp_bound (x := s) (hs.trans (by norm_num)) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  have h5 : |s| ^ 5 ≤ (14 / 10000) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hs 5
  rw [show Real.exp s - 1 - s - (s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24) = Real.exp s -
    (0 + s ^ 0 / ((1 : ℕ) : ℝ) + s ^ 1 / (((0 + 1) * 1 : ℕ) : ℝ) + s ^ 2 / (((1 + 1) * ((0 + 1) * 1) : ℕ) : ℝ) +
      s ^ 3 / (((2 + 1) * ((1 + 1) * ((0 + 1) * 1)) : ℕ) : ℝ) +
      s ^ 4 / (((3 + 1) * ((2 + 1) * ((1 + 1) * ((0 + 1) * 1))) : ℕ) : ℝ)) by push_cast; ring]
  refine h.trans ?_
  norm_num at h5 ⊢
  linarith only [h5]

set_option maxHeartbeats 1000000 in
/-- **`q`**: for `z` and `l` near the reduced argument `r` and `λr`. -/
theorem deg4_q (m : Mode) {W : QuickWords} {lam r : ℝ} (hW : Coef W lam) {z l : Binary64} (fz : Fin64 z)
    (fl : Fin64 l) (hr : |r * lam| ≤ 137 / 100000) (ez : |val z - r| ≤ 3 / 10 ^ 14)
    (el : |val l - r * lam| ≤ 1 / 10 ^ 17) :
    Fin64 (qM m W z l) ∧ |val (qM m W z l) - (Real.exp (r * lam) - 1)| ≤ 1 / 2 ^ 51 := by
  obtain ⟨f2, f3, f4, e2, e3, e4, lo, hi⟩ := hW
  have hl0 : 0 < lam := by linarith only [lo]
  have h2 : lam ^ 2 ≤ 6 := (pow_le_pow_left₀ hl0.le hi 2).trans (by norm_num)
  have h3 : lam ^ 3 ≤ 14 := (pow_le_pow_left₀ hl0.le hi 3).trans (by norm_num)
  have h4 : lam ^ 4 ≤ 34 := (pow_le_pow_left₀ hl0.le hi 4).trans (by norm_num)
  have p2 : 0 ≤ lam ^ 2 := by positivity
  have p3 : 0 ≤ lam ^ 3 := by positivity
  have p4 : 0 ≤ lam ^ 4 := by positivity
  set c2 := val (d64 W.wC2)
  set c3 := val (d64 W.wC3)
  set c4 := val (d64 W.wC4)
  have a2 : |c2| ≤ 4 := by
    have := abs_le.1 e2; rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith only [this.1, this.2, h2, p2]
  have a3 : |c3| ≤ 4 := by
    have := abs_le.1 e3; rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith only [this.1, this.2, h3, p3]
  have a4 : |c4| ≤ 4 := by
    have := abs_le.1 e4; rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith only [this.1, this.2, h4, p4]
  -- `r`, `z`
  have hra : |r| ≤ 274 / 100000 := by
    have h : |r| * lam ≤ 137 / 100000 := by rwa [abs_mul, abs_of_pos hl0] at hr
    have := mul_le_mul_of_nonneg_left lo (abs_nonneg r)
    linarith only [h, this]
  have hza : |val z| ≤ 1 / 300 := by
    have := abs_le_of_sub ez; linarith only [this, hra, (by norm_num : (3 : ℝ) / 10 ^ 14 ≤ 1 / 10 ^ 6)]
  have hs : |val z * lam - r * lam| ≤ 8 / 10 ^ 14 := by
    rw [← sub_mul, abs_mul, abs_of_pos hl0]
    have := mul_le_mul ez hi hl0.le (by norm_num)
    linarith only [this]
  have hsa : |val z * lam| ≤ 14 / 10000 := by
    have := abs_le_of_sub hs; linarith only [this, hr, (by norm_num : (8 : ℝ) / 10 ^ 14 ≤ 1 / 10 ^ 6)]
  have hla : |val l| ≤ 1 / 300 := by
    have := abs_le_of_sub el; linarith only [this, hr, (by norm_num : (1 : ℝ) / 10 ^ 17 ≤ 1 / 10 ^ 6)]
  -- the operations
  obtain ⟨fw, ew, -⟩ := rm_mul m fz fz hza hza (by norm_num)
  obtain ⟨fa, ea, -⟩ := rm_fma m fz f4 f3 hza a4 a3 (by norm_num)
  set w := ExecFloat.Binary.mul z z m with hw
  set a := ExecFloat.Binary.fma z (d64 W.wC4) (d64 W.wC3) m with ha
  have hzz : |val z * val z| ≤ 1 / 90000 := by
    rw [abs_mul]; exact (mul_le_mul hza hza (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ew' := weakM ew
  have hwa : |val w| ≤ 1 / 80000 := by
    have := abs_le_of_sub ew'; norm_num at this hzz ⊢; linarith only [this, hzz]
  have hwd : |val w - val z * val z| ≤ 1 / 2 ^ 68 := by
    norm_num at ew' hzz ⊢; linarith only [ew', hzz]
  have hz4 : |val z * c4 + c3| ≤ 5 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hza a4 (abs_nonneg _) (by norm_num)
    linarith only [this, a3]
  have ea' := weakM ea
  have had : |val a - (val z * c4 + c3)| ≤ 1 / 2 ^ 49 := by
    norm_num at ea' ⊢; linarith only [ea', hz4]
  have haa : |val a| ≤ 6 := by
    have := abs_le_of_sub had; norm_num at this; linarith only [this, hz4]
  obtain ⟨fb, eb, -⟩ := rm_fma m fz fa f2 hza haa a2 (by norm_num)
  set b := ExecFloat.Binary.fma z a (d64 W.wC2) m with hb
  have hza' : |val z * val a + c2| ≤ 5 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hza haa (abs_nonneg _) (by norm_num)
    linarith only [this, a2]
  have eb' := weakM eb
  have hbd : |val b - (val z * (val z * c4 + c3) + c2)| ≤ 1 / 2 ^ 48 := by
    have e : val b - (val z * (val z * c4 + c3) + c2) = (val b - (val z * val a + c2)) +
      val z * (val a - (val z * c4 + c3)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (val z)]
    have := mul_le_mul hza had (abs_nonneg _) (by norm_num)
    norm_num at eb' this ⊢; linarith only [eb', hza', this]
  have hba : |val b| ≤ 6 := by
    have := abs_le_of_sub eb'; norm_num at this; linarith only [this, hza']
  obtain ⟨fq, eq, -⟩ := rm_fma m fw fb fl hwa hba hla (by norm_num)
  refine ⟨fq, ?_⟩
  change |val (ExecFloat.Binary.fma w b l m) - _| ≤ _
  have hwb : |val w * val b + val l| ≤ 1 / 200 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hwa hba (abs_nonneg _) (by norm_num)
    linarith only [this, hla]
  have eq' := weakM eq
  -- the exact polynomial
  set B := val z * (val z * c4 + c3) + c2 with hB
  have hBa : |B| ≤ 7 := by
    have := abs_le_of_sub (show |B - val b| ≤ 1 / 2 ^ 48 by rwa [abs_sub_comm])
    norm_num at this; linarith only [this, hba]
  have t1 : |val w * val b - val z * val z * B| ≤ 1 / 2 ^ 63 := by
    have e : val w * val b - val z * val z * B = val w * (val b - B) + (val w - val z * val z) * B := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have i := mul_le_mul hwa hbd (abs_nonneg _) (by norm_num)
    have j := mul_le_mul hwd hBa (abs_nonneg _) (by norm_num)
    norm_num at i j ⊢; linarith only [i, j]
  set s := val z * lam with hsd
  have t2 : |val z * val z * B - (s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24)| ≤ 4 / 10 ^ 17 := by
    have e : val z * val z * B - (s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24) =
        val z ^ 2 * (c2 - lam ^ 2 / 2) + val z ^ 3 * (c3 - lam ^ 3 / 6) + val z ^ 4 * (c4 - lam ^ 4 / 24) := by
      rw [hB, hsd]; ring
    have bd : ∀ (n : ℕ) (d K : ℝ), 0 ≤ K → |d| ≤ lam ^ n * K → |val z ^ n * d| ≤ (14 / 10000) ^ n * K := by
      intro n d K hK hd
      rw [abs_mul, abs_pow]
      refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
      have : |val z| ^ n * (lam ^ n * K) = (|s|) ^ n * K := by
        rw [hsd, abs_mul, abs_of_pos hl0, mul_pow]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hsa n) hK
    have i2 := bd 2 _ (1 / 10 ^ 12) (by norm_num) (e2.trans (le_of_eq (by ring)))
    have i3 := bd 3 _ (1 / 10 ^ 8) (by norm_num) (e3.trans (le_of_eq (by ring)))
    have i4 := bd 4 _ (1 / 10 ^ 8) (by norm_num) (e4.trans (le_of_eq (by ring)))
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    norm_num at i2 i3 i4 ⊢; linarith only [i2, i3, i4]
  have t3 := exp4 hsa
  -- `e^s - s` against `e^(rλ) - rλ`
  have t4 : |(Real.exp s - s) - (Real.exp (r * lam) - r * lam)| ≤ 23 / 10 ^ 17 := by
    set v := r * lam with hv
    have e : (Real.exp s - s) - (Real.exp v - v) = (Real.exp v - 1) * (s - v) +
        Real.exp v * (Real.exp (s - v) - 1 - (s - v)) := by
      have : Real.exp s = Real.exp v * Real.exp (s - v) := by rw [← Real.exp_add]; ring_nf
      rw [this]; ring
    have g1 := Real.abs_exp_sub_one_le (x := v) (hr.trans (by norm_num))
    have g2 := Real.abs_exp_sub_one_sub_id_le (x := s - v) (hs.trans (by norm_num))
    have g3 : |Real.exp v| ≤ 2 := by
      have := abs_le_of_sub g1; rw [abs_one] at this; linarith only [this, hr]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have i := mul_le_mul (g1.trans (mul_le_mul_of_nonneg_left hr (by norm_num))) hs (abs_nonneg _) (by norm_num)
    have g4 : (s - v) ^ 2 ≤ (8 / 10 ^ 14) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    have j := mul_le_mul g3 (g2.trans g4) (abs_nonneg _) (by norm_num)
    norm_num at i j ⊢; linarith only [i, j]
  have e : val (ExecFloat.Binary.fma w b l m) - (Real.exp (r * lam) - 1) =
      (val (ExecFloat.Binary.fma w b l m) - (val w * val b + val l)) + (val w * val b - val z * val z * B) +
      (val z * val z * B - (s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24)) -
      (Real.exp s - 1 - s - (s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24)) +
      ((Real.exp s - s) - (Real.exp (r * lam) - r * lam)) + (val l - r * lam) := by ring
  rw [e]
  obtain ⟨u1, u2⟩ := abs_le.1 eq'
  obtain ⟨v1, v2⟩ := abs_le.1 t1
  obtain ⟨w1, w2⟩ := abs_le.1 t2
  obtain ⟨x1, x2⟩ := abs_le.1 t3
  obtain ⟨y1, y2⟩ := abs_le.1 t4
  obtain ⟨z1, z2⟩ := abs_le.1 el
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith only [u1, u2, v1, v2, w1, w2, x1, x2, y1, y2, z1, z2, hwb]

set_option maxHeartbeats 1000000 in
/-- **The result**: `t·(1 + r) ≈ 2^k·T` from the table and `q` within `2^-51` of `E - 1` give `T·2^k·E` within 16 ulp. -/
theorem deg4_y (m : Mode) {t q : Binary64} (ft : Fin64 t) (fq : Fin64 q) {h r T E : ℝ} {k : ℤ}
    (vt : val t = h * 2 ^ k) (hk1 : -1013 ≤ k) (hk2 : k ≤ 1012) (h1 : 1 ≤ h) (h2 : h ≤ 1998 / 1000)
    (hr : |r| ≤ 1 / 2 ^ 53) (hT : |h * (1 + r) - T| ≤ h * (1 + r) / 2 ^ 74)
    (hE : |E - 1| ≤ 28 / 10000) (hq : |val q - (E - 1)| ≤ 1 / 2 ^ 51) :
    Fin64 (ExecFloat.Binary.fma t q t m) ∧
      |val (ExecFloat.Binary.fma t q t m) - T * 2 ^ k * E| ≤ 2 ^ (4 : ℤ) * ulp (T * 2 ^ k * E) := by
  have hp : (0 : ℝ) < 2 ^ k := two_zpow_pos k
  have hkl : (2 : ℝ) ^ (-1013 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk1
  have hku : (2 : ℝ) ^ k ≤ 2 ^ (1012 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
  obtain ⟨E1, E2⟩ := abs_le.1 hE
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  obtain ⟨T1, T2⟩ := abs_le.1 hT
  have ed : val t * val q + val t = h * (1 + val q) * 2 ^ k := by rw [vt]; ring
  have hqa : |1 + val q| ≤ 101 / 100 := by
    rw [abs_le]; constructor <;> norm_num at q1 q2 ⊢ <;> linarith only [q1, q2, E1, E2]
  have hVa : |val t * val q + val t| ≤ 21 / 10 * 2 ^ k := by
    rw [ed, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (by linarith only [h1] : 0 < h)]
    have := mul_le_mul h2 hqa (abs_nonneg _) (by norm_num)
    exact mul_le_mul_of_nonneg_right (this.trans (by norm_num)) hp.le
  have big : |val t * val q + val t| ≤ 2 ^ (1023 : ℤ) := by
    refine hVa.trans ((mul_le_mul_of_nonneg_left hku (by norm_num)).trans ?_)
    rw [show (1023 : ℤ) = 1012 + 11 by norm_num, zpow_add₀ (by norm_num)]
    have h0 := two_zpow_pos 1012
    generalize (2 : ℝ) ^ (1012 : ℤ) = P at h0
    rw [show (2 : ℝ) ^ (11 : ℤ) = 2048 by norm_num]
    linarith only [h0]
  obtain ⟨fy, vy⟩ : Fin64 (ExecFloat.Binary.fma t q t m) ∧
      val (ExecFloat.Binary.fma t q t m) = Model.roundAt fmt (val t * val q + val t) m := by
    unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
    rw [ExecFloat.Binary.toModel_fma]
    exact Model.fma_finite_roundAt fmt_ieee ft fq ft (big.trans big_le_posMax)
  refine ⟨fy, ?_⟩
  have ey := roundAtM_err m (val t * val q + val t)
  rw [← vy] at ey
  have hη : 2 * (η : ℝ) ≤ 2 ^ k / 2 ^ 55 := by
    have a : 2 * (η : ℝ) ≤ 2 ^ (-1013 : ℤ) / 2 ^ 55 := by
      rw [show (η : ℝ) = 1 / 2 ^ 1075 by norm_num [η]]; norm_num
    exact a.trans (div_le_div_of_nonneg_right hkl (by norm_num))
  have hu : 2 * (u : ℝ) = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  -- the value
  have hT1 : 99 / 100 ≤ T := by nlinarith only [T2, h1, h2, r1]
  have hTE : |h * (1 + val q) - T * E| ≤ 103 / 10 / 2 ^ 53 := by
    have e : h * (1 + val q) - T * E = h * (val q - (E - 1)) - h * r * E + (h * (1 + r) - T) * E := by ring
    rw [e]
    have hha : |h| ≤ 2 := by rw [abs_of_pos (by linarith only [h1])]; linarith only [h2]
    have hEa : |E| ≤ 101 / 100 := by rw [abs_le]; constructor <;> linarith only [E1, E2]
    have i := mul_le_mul hha hq (abs_nonneg _) (by norm_num)
    have j := mul_le_mul (mul_le_mul hha hr (abs_nonneg _) (by norm_num)) hEa (abs_nonneg _) (by norm_num)
    have hT' : |h * (1 + r) - T| ≤ 1 / 2 ^ 72 := by
      refine hT.trans ?_
      have : h * (1 + r) ≤ 4 := by nlinarith only [h1, h2, r2]
      norm_num; linarith only [this]
    have l := mul_le_mul hT' hEa (abs_nonneg _) (by norm_num)
    have n1 := abs_add_le (h * (val q - (E - 1)) - h * r * E) ((h * (1 + r) - T) * E)
    have n2 := abs_sub (h * (val q - (E - 1))) (h * r * E)
    rw [abs_mul h, abs_mul (h * r), abs_mul h r] at n2
    rw [abs_mul (h * (1 + r) - T)] at n1
    norm_num at i j l ⊢; linarith only [i, j, l, n1, n2]
  have hF : 98 / 100 * 2 ^ k ≤ T * 2 ^ k * E := by
    have : 98 / 100 ≤ T * E := by nlinarith only [hT1, E1]
    calc 98 / 100 * 2 ^ k ≤ T * E * 2 ^ k := mul_le_mul_of_nonneg_right this hp.le
      _ = T * 2 ^ k * E := by ring
  have hFp : 0 < T * 2 ^ k * E := lt_of_lt_of_le (by positivity) hF
  have hul := ulp_ge (T * 2 ^ k * E)
  rw [abs_of_pos hFp] at hul
  have d : |val t * val q + val t - T * 2 ^ k * E| ≤ 103 / 10 / 2 ^ 53 * 2 ^ k := by
    rw [ed, show h * (1 + val q) * 2 ^ k - T * 2 ^ k * E = (h * (1 + val q) - T * E) * 2 ^ k by ring, abs_mul,
      abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hTE hp.le
  have tr := abs_sub_le (val (ExecFloat.Binary.fma t q t m)) (val t * val q + val t) (T * 2 ^ k * E)
  have e16 : (2 : ℝ) ^ (4 : ℤ) = 16 := by norm_num
  have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [e16]
  rw [e53] at hul
  rw [hu] at ey
  norm_num at ey hη d hVa hF hul ⊢
  linarith only [ey, hη, d, tr, hVa, hF, hul]

/-- `s = fma(x, INV, SH)` in the mode `m`. -/
noncomputable def sM (m : Mode) (inv : Nat) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma x (d64 inv) (d64 Mathri.Exp.wSH52) m

/-- `k = s - SH`. -/
noncomputable def kM (m : Mode) (inv : Nat) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (sM m inv x) (d64 Mathri.Exp.wSH52) m

/-- `z = fma(-k, H, x)`. -/
noncomputable def zM (m : Mode) (inv wH : Nat) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-(kM m inv x)) (d64 wH) x m

set_option maxHeartbeats 1000000 in
/-- **The reduction** by multiples of a step `Λ ≈ H`, for a multiplier `C ≈ 1/Λ`. -/
theorem deg4_red (m : Mode) {inv wH : Nat} {x : Binary64} {C H Lam : ℝ} (hx : Fin64 x) (fc : Fin64 (d64 inv))
    (vc : val (d64 inv) = C) (fh : Fin64 (d64 wH)) (vh : val (d64 wH) = H) (hXC : |val x * C| ≤ 518000)
    (hL0 : 0 < Lam) (hL1 : Lam ≤ 136 / 100000) (hCL : |val x * C * Lam - val x| ≤ 1 / 10 ^ 8)
    (hHL : |H - Lam| ≤ 5 / 10 ^ 20) :
    ∃ n : ℤ, -518400 ≤ n ∧ n ≤ 518400 ∧ |(n : ℝ)| ≤ 518400 ∧ Fin64 (kM m inv x) ∧ val (kM m inv x) = n ∧
      (ExecFloat.Binary.toNatBits (sM m inv x) : ℤ) % 4503599627370496 = 2251799813685248 + n ∧
      Fin64 (zM m inv wH x) ∧ |val (zM m inv wH x) - (val x - n * H)| ≤ 1 / 10 ^ 18 ∧
      |val (zM m inv wH x) - (val x - n * Lam)| ≤ 3 / 10 ^ 14 ∧ |val x - n * Lam| ≤ Lam + 1 / 10 ^ 8 := by
  obtain ⟨n, -, hnp, fk, vk, hmod⟩ := Mathri.Exp.ac_s m
    (E := { Mathri.Exp.F64.Inst.E with wInv := inv }) hx fc vc (hXC.trans (by norm_num))
  change Fin64 (kM m inv x) at fk
  change val (kM m inv x) = n at vk
  change (ExecFloat.Binary.toNatBits (sM m inv x) : ℤ) % 4503599627370496 = _ at hmod
  have hna : |(n : ℝ)| ≤ 518001 := by
    have := abs_le_of_sub hnp; linarith only [this, hXC]
  obtain ⟨n1, n2⟩ := abs_le.1 hna
  have hz0 : |val x - n * Lam| ≤ Lam + 1 / 10 ^ 8 := by
    have e : val x - n * Lam = -((n - val x * C) * Lam) - (val x * C * Lam - val x) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hL0]
    have := mul_le_mul_of_nonneg_right hnp hL0.le
    linarith only [this, hCL]
  have hd : |(val x - n * H) - (val x - n * Lam)| ≤ 26 / 10 ^ 15 := by
    rw [show (val x - n * H) - (val x - n * Lam) = -(n * (H - Lam)) by ring, abs_neg, abs_mul]
    refine (mul_le_mul hna hHL (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hzH : |val x - n * H| ≤ 2 / 1000 := by
    have := abs_le_of_sub hd; norm_num at this hz0 ⊢; linarith only [this, hz0, hL1]
  have vnk : val (-(kM m inv x)) = -n := by rw [val_neg fk, vk]
  have fnk : Fin64 (-(kM m inv x)) := neg_fin fk
  have hHa : |val (d64 wH)| ≤ 1 := by
    rw [vh]; have := abs_le_of_sub hHL; rw [abs_of_pos hL0] at this; norm_num at this ⊢
    linarith only [this, hL1]
  have hxa : |val x| ≤ 2000 := by
    have e : val x = (val x - n * Lam) + n * Lam := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hL0]
    have := mul_le_mul hna hL1 hL0.le (by norm_num)
    norm_num at hz0 this ⊢; linarith only [hz0, this, hL1]
  obtain ⟨fz, ez, -⟩ := rm_fma m fnk fh hx (A := 518001) (by rw [vnk, abs_neg]; exact hna) hHa hxa (by norm_num)
  rw [vnk, vh, show -(n : ℝ) * H + val x = val x - n * H by ring] at ez
  have ez' := weakM ez
  have e1 : |val (zM m inv wH x) - (val x - n * H)| ≤ 1 / 10 ^ 18 := by
    change |val (ExecFloat.Binary.fma (-(kM m inv x)) (d64 wH) x m) - _| ≤ _
    norm_num at ez' ⊢; linarith only [ez', hzH]
  refine ⟨n, ?_, ?_, hna.trans (by norm_num), fk, vk, hmod, fz, e1, ?_, hz0⟩
  · have : (-518400 : ℝ) ≤ n := by linarith only [n1]
    exact_mod_cast this
  · have : (n : ℝ) ≤ 518400 := by linarith only [n2]
    exact_mod_cast this
  · refine (abs_sub_le _ (val x - n * H) _).trans ?_
    norm_num at e1 hd ⊢; linarith only [e1, hd]

/-- **The kernel** on the base `e^λ`, with its table: 16 ulp. -/
theorem deg4_all (m : Mode) {W : QuickWords} {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    {lam Lam X : ℝ} (hW : Coef W lam) (hL : Lam * lam = Real.log 2 / 512) {w : ℕ} {n : ℤ}
    (hn1 : -518400 ≤ n) (hn2 : n ≤ 518400) (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n)
    {z l : Binary64} (fz : Fin64 z) (fl : Fin64 l) (ez : |val z - (X - n * Lam)| ≤ 3 / 10 ^ 14)
    (el : |val l - (X - n * Lam) * lam| ≤ 1 / 10 ^ 17) (hr : |(X - n * Lam) * lam| ≤ 137 / 100000) :
    Fin64 (ExecFloat.Binary.fma (quickTF T (BitVec.ofNat 64 w)) (qM m W z l) (quickTF T (BitVec.ofNat 64 w)) m) ∧
      |val (ExecFloat.Binary.fma (quickTF T (BitVec.ofNat 64 w)) (qM m W z l)
        (quickTF T (BitVec.ofNat 64 w)) m) - Real.exp (X * lam)| ≤ 2 ^ (4 : ℤ) * ulp (Real.exp (X * lam)) := by
  obtain ⟨k, j, h, r, hj, hn, hk1, hk2, ft, -, vt, -, h1, h2, h3, h4⟩ := quickT_specW hT w n hn1 hn2 hmod
  obtain ⟨fq, eq⟩ := deg4_q m hW fz fl hr ez el
  have hE : |Real.exp ((X - n * Lam) * lam) - 1| ≤ 28 / 10000 := by
    have := Real.abs_exp_sub_one_le (x := (X - n * Lam) * lam) (hr.trans (by norm_num))
    linarith only [this, hr]
  have key := deg4_y m ft fq vt hk1 hk2 h1 h2 h3 h4 hE eq
  have e : (2 : ℝ) ^ ((j : ℝ) / 512) * 2 ^ k * Real.exp ((X - n * Lam) * lam) = Real.exp (X * lam) := by
    rw [← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_eq, ← Real.exp_add]
    congr 1
    have hnr : (n : ℝ) = 512 * k + j := by rw [hn]; push_cast; ring
    have : (X - n * Lam) * lam = X * lam - n * (Lam * lam) := by ring
    rw [this, hL, hnr]; ring
  rwa [e] at key

end Mathri.Exp2.Deg4
