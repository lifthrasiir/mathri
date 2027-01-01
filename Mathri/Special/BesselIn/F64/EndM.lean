/-
The last step of the binary64 modified Bessel functions outside round-to-nearest: a pair times `c·e^x`, `c` a power of two, in the
caller's mode, with FMA, within an ulp (`endM_spec`). `e^x ≈ t + t·q` comes from the program of `exp` of every mode
(`Mathri.Exp.expTQ`), here with the error its parts have, `6·2^-60` (`expTQ_tight`); then

    t' = c·t,  h = p·t',  g = l·t' + (p·t' - h),  (h + g)·q + g   low part,   and `fixDD`
-/
module

public import Mathri.Special.BesselI.F64.PairM
public import Mathri.Special.BesselIn.F64.Scaled
public import Mathri.Exp.F64.AnyMode.Fn
public import Mathri.Exp2.F64.AnyMode.Table
public import Mathri.F64.ModeOut
import Mathri.Exp.F64.AnyMode.Kernel
import Mathri.Exp.F64.AnyMode.Red
import Mathri.Exp.F64.AnyMode.Poly
import Mathri.Exp2.F64.AnyMode.Red
import Mathri.F64.ModeDD
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselIn.F64

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Special.F64 Mathri.Special.BesselI.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## `e^x` -/

private theorem near1 {z y : ℝ} (hy : |y| ≤ 1 / 700) (h : |z - y| ≤ 2 / 2 ^ 60) : |Real.exp z - Real.exp y| ≤ 201 / 100 / 2 ^ 60 := by
  have e : Real.exp z - Real.exp y = Real.exp y * (Real.exp (z - y) - 1) := by rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; ring
  have a := Real.abs_exp_sub_one_sub_id_le (x := z - y) (h.trans (by norm_num))
  have b : (z - y) ^ 2 ≤ 2 / 2 ^ 60 * (2 / 2 ^ 60) := by
    rw [← sq_abs, sq]; exact mul_le_mul h h (abs_nonneg _) (by positivity)
  have c := abs_add_le (Real.exp (z - y) - 1 - (z - y)) (z - y)
  rw [sub_add_cancel] at c
  have d : Real.exp y ≤ 1002 / 1000 := by
    have a := Real.abs_exp_sub_one_sub_id_le (x := y) (hy.trans (by norm_num))
    have b : y ^ 2 ≤ 1 / 700 * (1 / 700) := by rw [← sq_abs, sq]; exact mul_le_mul hy hy (abs_nonneg _) (by positivity)
    linarith only [(abs_le.1 a).2, b, (abs_le.1 hy).2]
  rw [e, abs_mul, abs_of_pos (Real.exp_pos y)]
  refine (mul_le_mul d (show _ ≤ 2001 / 1000 / 2 ^ 60 by norm_num at a b c h ⊢; linarith only [a, b, c, h]) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

/-- The errors of `t·(1 + q)`, without the power of two. -/
private theorem tight_real {h r q z y J : ℝ} (hz : |z| ≤ 1 / 736) (hzd : |z - y| ≤ 2 / 2 ^ 60) (h1 : 1 ≤ h) (h2 : h ≤ 1998 / 1000) (htr : |r| ≤ 1 / 2 ^ 53)
    (hTj : |h * (1 + r) - J| ≤ h * (1 + r) / 2 ^ 64) (eq : |q - (Real.exp z - 1 + r)| ≤ 2 / 2 ^ 60) :
    |h * (1 + q) - J * Real.exp y| ≤ 6 / 2 ^ 60 * (J * Real.exp y) := by
  have hy1 : |y| ≤ 1 / 700 := by
    have a := abs_le_of_sub (show |y - z| ≤ 2 / 2 ^ 60 by rwa [abs_sub_comm])
    norm_num at a hz ⊢; linarith only [a, hz]
  have e1 := near1 hy1 hzd
  have Ey : 998 / 1000 ≤ Real.exp y := by
    have := Real.add_one_le_exp y; linarith only [this, (abs_le.1 hy1).1]
  have Ey2 : |Real.exp y - 1| ≤ 2 / 1000 := by
    have a := Real.abs_exp_sub_one_sub_id_le (x := y) (hy1.trans (by norm_num))
    have b : y ^ 2 ≤ 1 / 700 * (1 / 700) := by rw [← sq_abs, sq]; exact mul_le_mul hy1 hy1 (abs_nonneg _) (by positivity)
    have c := abs_add_le (Real.exp y - 1 - y) y
    rw [sub_add_cancel] at c
    linarith only [a, b, c, hy1]
  have r1 : |1 + r| ≤ 1001 / 1000 := (abs_add_le _ _).trans (by rw [abs_one]; norm_num at htr ⊢; linarith only [htr])
  have r0 : 999 / 1000 ≤ 1 + r := by norm_num at htr ⊢; linarith only [(abs_le.1 htr).1]
  have hJ : |h * (1 + r) - J| ≤ 1 / 2 ^ 62 := by
    refine hTj.trans ?_
    have := mul_le_mul h2 (le_of_abs_le r1) (by linarith only [r0]) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  have J1 : 99 / 100 * h ≤ J := by
    have := mul_le_mul_of_nonneg_left r0 (by linarith only [h1] : 0 ≤ h)
    norm_num at hJ; linarith only [this, (abs_le.1 hJ).1, (abs_le.1 hJ).2, h1]
  have J2 : 99 / 100 ≤ J := by linarith only [J1, h1]
  have dq : |q - (Real.exp y - 1) - r| ≤ 402 / 100 / 2 ^ 60 := by
    have a := abs_add_le (q - (Real.exp (z) - 1 + r)) (Real.exp (z) - Real.exp y)
    rw [show q - (Real.exp (z) - 1 + r) + (Real.exp (z) - Real.exp y) =
      q - (Real.exp y - 1) - r by ring] at a
    norm_num at a eq e1 ⊢; linarith only [a, eq, e1]
  · skip
    have e : h * (1 + q) - J * Real.exp y = h * (q - (Real.exp y - 1) - r) + (h * (1 + r) - J) * Real.exp y - h * (r * (Real.exp y - 1)) := by ring
    have a1 := abs_sub (h * (q - (Real.exp y - 1) - r) + (h * (1 + r) - J) * Real.exp y) (h * (r * (Real.exp y - 1)))
    have a2 := abs_add_le (h * (q - (Real.exp y - 1) - r)) ((h * (1 + r) - J) * Real.exp y)
    have h0 : 0 < h := by linarith only [h1]
    have b1 : |h * (q - (Real.exp y - 1) - r)| ≤ h * (402 / 100 / 2 ^ 60) := by
      rw [abs_mul, abs_of_pos h0]; exact mul_le_mul_of_nonneg_left dq h0.le
    have b2 : |(h * (1 + r) - J) * Real.exp y| ≤ 1 / 2 ^ 62 * Real.exp y := by
      rw [abs_mul, abs_of_pos (Real.exp_pos y)]; exact mul_le_mul_of_nonneg_right hJ (Real.exp_pos y).le
    have b3 : |h * (r * (Real.exp y - 1))| ≤ h * (1 / 2 ^ 53 * (2 / 1000)) := by
      rw [abs_mul, abs_of_pos h0, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul htr Ey2 (abs_nonneg _) (by positivity)) h0.le
    have c1 : h ≤ 1013 / 1000 * (J * Real.exp y) := by
      have := mul_le_mul_of_nonneg_left Ey (by linarith only [J2] : 0 ≤ J)
      linarith only [this, J1, h0]
    have c2 : Real.exp y ≤ 102 / 100 * (J * Real.exp y) := by
      have := mul_le_mul_of_nonneg_right J2 (Real.exp_pos y).le
      linarith only [this, Real.exp_pos y]
    rw [e]
    norm_num at a1 a2 b1 b2 b3 ⊢
    linarith only [a1, a2, b1, b2, b3, c1, c2, h0, Real.exp_pos y]

private theorem exp_split (X : ℝ) {n k : ℤ} {j : ℕ} (hn : n = 512 * k + j) :
    Real.exp X = 2 ^ k * (2 : ℝ) ^ ((j : ℝ) / 512) * Real.exp (X - n / 512 * Real.log 2) := by
  have h : (n : ℝ) = 512 * k + j := by rw [hn]; push_cast; ring
  rw [Mathri.Real.two_rpow_eq, ← Mathri.Real.two_rpow_int, Mathri.Real.two_rpow_eq, ← Real.exp_add, ← Real.exp_add]
  refine congrArg Real.exp ?_
  rw [h]; ring

/-- `Mathri.Exp.expTQ_spec` with the error its parts have. -/
theorem expTQ_tight {T : List (BitVec 64)} (htab : anyTabOK T = true) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 690) :
    |val (expTQ false T m x).1 * (1 + val (expTQ false T m x).2) - Real.exp (val x)| ≤ 6 / 2 ^ 60 * Real.exp (val x) := by
  obtain ⟨n, hn1, hn2, hbits, hρ, fz, hz, hzd⟩ := expRed_spec false m hx hxa
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, ftr, vt, vtr, h1, h2, htr, hTj⟩ :=
    anyT_spec htab _ (toNatBits_lt64 (expS false m x)) n hn1 hn2 hbits
  have hsb : expSB false m x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (expS false m x)) := rfl
  have htr' : |val (Exp2.anyTrF T (expSB false m x))| ≤ 1 / 2 ^ 53 := by rw [hsb, vtr]; exact htr
  obtain ⟨-, eq⟩ := expQ_spec false m fz hz (hsb ▸ ftr) htr'
  have ht1 : (expTQ false T m x).1 = Exp2.anyTF T (expSB false m x) := rfl
  have hq2 : (expTQ false T m x).2 = if false then expnQF m (expZ false m x) (Exp2.anyTrF T (expSB false m x))
      else expQF m (expZ false m x) (Exp2.anyTrF T (expSB false m x)) := rfl
  have h3 : val (Exp2.anyTrF T (expSB false m x)) = val (tabW T (2 * j + 1)) := by rw [hsb, vtr]
  rw [← hq2, h3] at eq
  have vt' : val (expTQ false T m x).1 = val (tabW T (2 * j)) * 2 ^ k := by rw [ht1, hsb]; exact vt
  have eX := exp_split (val x) hn
  have key := tight_real hz hzd h1 h2 htr hTj eq
  have K := two_zpow_pos k
  generalize val (expTQ false T m x).2 = q at *
  generalize val (tabW T (2 * j)) = h at *
  generalize (2 : ℝ) ^ ((j : ℝ) / 512) = J at *
  generalize Real.exp (val x - n / 512 * Real.log 2) = Ey at *
  rw [vt', eX, show h * 2 ^ k * (1 + q) - 2 ^ k * J * Ey = 2 ^ k * (h * (1 + q) - J * Ey) by ring, abs_mul, abs_of_pos K,
    show 6 / 2 ^ 60 * (2 ^ k * J * Ey) = 2 ^ k * (6 / 2 ^ 60 * (J * Ey)) by ring]
  exact mul_le_mul_of_nonneg_left key K.le

/-! ## The product -/

/-- `(p + l)·e^x·c` in the mode `m`. -/
noncomputable def expEndM (T : List (BitVec 64)) (m : Mode) (c p l x : Binary64) : Binary64 :=
  let t := ExecFloat.Binary.mul (expTQ false T m x).1 c m
  let h := ExecFloat.Binary.mul p t m
  let g := ExecFloat.Binary.fma l t (ExecFloat.Binary.fma p t (-h) m) m
  fixDD m h (ExecFloat.Binary.fma (ExecFloat.Binary.add h g m) (expTQ false T m x).2 g m)

/-- The errors, `V = Φ·Y`. -/
private theorem real {p l τ q Φ Y H g w L ε ν η0 : ℝ} (hΦ : 0 < Φ) (hY : 0 < Y) (h1 : |p + l - Φ| ≤ ε * Φ) (h2 : |l| ≤ ν * Φ)
    (e0 : ε ≤ 206 / 2 ^ 62) (n1 : ν ≤ 5 / 4 / 2 ^ 8) (hq : |q| ≤ 1 / 499) (ht : |τ * (1 + q) - Y| ≤ 6 / 2 ^ 60 * Y)
    (n0 : 0 ≤ η0) (n2 : η0 ≤ 1 / 2 ^ 70 * (Φ * Y)) (k1 : |H - p * τ| ≤ |p * τ| / 2 ^ 52 + η0)
    (k2 : |g - (l * τ + (p * τ - H))| ≤ |l * τ + (p * τ - H)| / 2 ^ 52 + η0) (k3 : |w - (H + g)| ≤ |H + g| / 2 ^ 52 + η0)
    (k4 : |L - (w * q + g)| ≤ |w * q + g| / 2 ^ 52 + η0) :
    |H + L - Φ * Y| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * (Φ * Y) ∧ |L| ≤ |H| / 4 ∧ 98 / 100 * (Φ * Y) ≤ |H| ∧ |H| ≤ 102 / 100 * (Φ * Y) := by
  have V0 := mul_pos hΦ hY
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have τ1 : |τ| ≤ 1003 / 1000 * Y := by
    have a := abs_le_of_sub ht
    rw [abs_mul, abs_of_pos hY, abs_of_pos (by linarith only [q1] : 0 < 1 + q)] at a
    have b := mul_le_mul_of_nonneg_left (by linarith only [q1] : 498 / 499 ≤ 1 + q) (abs_nonneg τ)
    linarith only [a, b, hY]
  have lb := h2.trans (mul_le_mul_of_nonneg_right n1 hΦ.le)
  have pd : |p - Φ| ≤ 51 / 10000 * Φ := by
    have a := abs_sub (p + l - Φ) l
    rw [show p + l - Φ - l = p - Φ by ring] at a
    have b := mul_le_mul_of_nonneg_right e0 hΦ.le
    linarith only [a, b, h1, lb, hΦ]
  have Mp : |p * τ - Φ * Y| ≤ 9 / 1000 * (Φ * Y) := by
    have e : p * τ - Φ * Y = (p - Φ) * τ + Φ * (τ * (1 + q) - Y) - Φ * (τ * q) := by ring
    have a1 := abs_sub ((p - Φ) * τ + Φ * (τ * (1 + q) - Y)) (Φ * (τ * q))
    have a2 := abs_add_le ((p - Φ) * τ) (Φ * (τ * (1 + q) - Y))
    have b1 : |(p - Φ) * τ| ≤ 51 / 10000 * Φ * (1003 / 1000 * Y) := by rw [abs_mul]; exact mul_le_mul pd τ1 (abs_nonneg _) (by positivity)
    have b2 : |Φ * (τ * (1 + q) - Y)| ≤ Φ * (6 / 2 ^ 60 * Y) := by rw [abs_mul, abs_of_pos hΦ]; exact mul_le_mul_of_nonneg_left ht hΦ.le
    have b3 : |Φ * (τ * q)| ≤ Φ * (1003 / 1000 * Y * (1 / 499)) := by
      rw [abs_mul, abs_of_pos hΦ, abs_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul τ1 hq (abs_nonneg _) (by positivity)) hΦ.le
    rw [e]; linarith only [a1, a2, b1, b2, b3, V0]
  have Ml : |l * τ| ≤ 4901 / 1000000 * (Φ * Y) := by
    rw [abs_mul]
    refine (mul_le_mul lb τ1 (abs_nonneg _) (by positivity)).trans ?_
    linarith only [V0]
  have Mp1 := abs_le_of_sub Mp
  rw [abs_of_pos V0] at Mp1
  have k1' : |p * τ - H| ≤ 1 / 2 ^ 51 * (Φ * Y) := by rw [abs_sub_comm]; linarith only [k1, Mp1, n2, V0]
  have G1 := abs_add_le (l * τ) (p * τ - H)
  have G2 := abs_le_of_sub k2
  have Hd : |H - Φ * Y| ≤ 91 / 10000 * (Φ * Y) := by
    have a := abs_add_le (H - p * τ) (p * τ - Φ * Y)
    rw [sub_add_sub_cancel, abs_sub_comm H (p * τ)] at a
    linarith only [a, k1', Mp, V0]
  obtain ⟨H1, H2⟩ := abs_le.1 Hd
  have H0 : 0 < H := by linarith only [H1, V0]
  have W1 := abs_add_le H g
  have W2 := abs_le_of_sub k3
  rw [abs_of_pos H0] at W1
  have wb : |w| ≤ 102 / 100 * (Φ * Y) := by
    linarith only [k1', n2, G1, G2, W1, W2, Ml, H2, V0]
  have wq : |w * q| ≤ 102 / 100 * (Φ * Y) * (1 / 499) := by rw [abs_mul]; exact mul_le_mul wb hq (abs_nonneg _) (by positivity)
  have L1 := abs_add_le (w * q) g
  have L2 := abs_le_of_sub k4
  refine ⟨?_, ?_, by rw [abs_of_pos H0]; linarith only [H1, V0], by rw [abs_of_pos H0]; linarith only [H2, V0]⟩
  · have e : H + L - Φ * Y = (L - (w * q + g)) + (w - (H + g)) * q + (g - (l * τ + (p * τ - H))) * (1 + q) + (p + l - Φ) * (τ * (1 + q)) +
        Φ * (τ * (1 + q) - Y) := by ring
    have a1 := abs_add_le ((L - (w * q + g)) + (w - (H + g)) * q + (g - (l * τ + (p * τ - H))) * (1 + q) + (p + l - Φ) * (τ * (1 + q)))
      (Φ * (τ * (1 + q) - Y))
    have a2 := abs_add_le ((L - (w * q + g)) + (w - (H + g)) * q + (g - (l * τ + (p * τ - H))) * (1 + q)) ((p + l - Φ) * (τ * (1 + q)))
    have a3 := abs_add_le ((L - (w * q + g)) + (w - (H + g)) * q) ((g - (l * τ + (p * τ - H))) * (1 + q))
    have a4 := abs_add_le (L - (w * q + g)) ((w - (H + g)) * q)
    have b1 : |Φ * (τ * (1 + q) - Y)| ≤ Φ * (6 / 2 ^ 60 * Y) := by rw [abs_mul, abs_of_pos hΦ]; exact mul_le_mul_of_nonneg_left ht hΦ.le
    have b2 : |(p + l - Φ) * (τ * (1 + q))| ≤ 206 / 2 ^ 62 * Φ * (Y * (1 + 6 / 2 ^ 60)) := by
      rw [abs_mul]
      refine mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right e0 hΦ.le)) ?_ (abs_nonneg _) (by positivity)
      have := abs_le_of_sub ht; rw [abs_of_pos hY] at this; linarith only [this]
    have gk : |g - (l * τ + (p * τ - H))| ≤ 1 / 2 ^ 59 * (Φ * Y) := by
      linarith only [k2, k1', n2, G1, Ml, V0]
    have b3 : |(g - (l * τ + (p * τ - H))) * (1 + q)| ≤ |g - (l * τ + (p * τ - H))| * (500 / 499) := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith only [q1, q2]
    have b4 : |(w - (H + g)) * q| ≤ |w - (H + g)| * (1 / 499) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    rw [e]
    linarith only [a1, a2, a3, a4, b1, b2, b3, b4, k1', k2, k3, k4, n2, G1, G2, W1, L1, Ml, H2, wq, V0]
  · rw [abs_of_pos H0]
    linarith only [k1', n2, G1, G2, L1, L2, Ml, wq, H1, V0]

private theorem p1000 : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 := by norm_cast

/-- **The product**, within an ulp in round-down, round-up and round-toward-zero. -/
theorem endM_spec {T : List (BitVec 64)} (htab : anyTabOK T = true) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {c p l x : Binary64} {Φ ε ν : ℝ} (hP : Pr p l Φ ε ν) (e0 : ε ≤ 206 / 2 ^ 62) (n1 : ν ≤ 5 / 4 / 2 ^ 8) (fc : Fin64 c) {k : ℤ} (vc : val c = 2 ^ k)
    (hk : k ≤ -1) (fx : Fin64 x) (hxa : |val x| < 690) {Ea Eb : ℤ} (hEa : (2 : ℝ) ^ Ea ≤ 1 / 2 * Φ)
    (hEb : (2 : ℝ) ^ Eb ≤ 1 / 2 * (Real.exp (val x) * 2 ^ k)) (hE : -900 ≤ Ea + Eb) (hEb' : -1000 ≤ Eb)
    (hV : Φ * (Real.exp (val x) * 2 ^ k) ≤ 2 ^ 990) :
    Fin64 (expEndM T m c p l x) ∧ |val (expEndM T m c p l x) - Φ * (Real.exp (val x) * 2 ^ k)| ≤ ulp (Φ * (Real.exp (val x) * 2 ^ k)) := by
  obtain ⟨ft, fq, t1, -, hq, -, -⟩ := expTQ_spec htab false m fx hxa
  have ht := expTQ_tight htab m fx hxa
  unfold expEndM
  dsimp only
  set t := (expTQ false T m x).1
  set q := (expTQ false T m x).2
  have hk0 := two_zpow_pos k
  have hΦ : 0 < Φ := by linarith only [hEa, two_zpow_pos Ea]
  set Y := Real.exp (val x) * 2 ^ k with hYd
  have hY : 0 < Y := mul_pos (Real.exp_pos _) hk0
  have t0 : 0 < val t := (two_zpow_pos _).trans_le t1
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have ht' : |val t * 2 ^ k * (1 + val q) - Y| ≤ 6 / 2 ^ 60 * Y := by
    have := mul_le_mul_of_nonneg_right ht hk0.le
    rw [← abs_of_pos hk0, ← abs_mul, abs_of_pos hk0] at this
    rw [show val t * 2 ^ k * (1 + val q) - Y = (val t * (1 + val q) - Real.exp (val x)) * 2 ^ k by rw [hYd]; ring]
    exact this.trans (le_of_eq (by rw [hYd]; ring))
  have τ0 : 0 < val t * 2 ^ k := mul_pos t0 hk0
  have τ1 : 99 / 100 * Y ≤ val t * 2 ^ k := by
    have a := (abs_le.1 ht').1
    have b := mul_le_mul_of_nonneg_left (by linarith only [q2] : 1 + val q ≤ 500 / 499) τ0.le
    norm_num at a; linarith only [a, b, hY]
  have τ2 : val t * 2 ^ k ≤ 101 / 100 * Y := by
    have a := (abs_le.1 ht').2
    have b := mul_le_mul_of_nonneg_left (by linarith only [q1] : 498 / 499 ≤ 1 + val q) τ0.le
    norm_num at a; linarith only [a, b, hY]
  have lo : (2 : ℝ) ^ Eb ≤ val t * 2 ^ k := hEb.trans (by linarith only [τ1, hY])
  have lo' : (2 : ℝ) ^ (-1022 : ℤ) ≤ val t * 2 ^ k := (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans lo
  -- `t'`, exactly
  obtain ⟨fτ, vτ⟩ : Fin64 (ExecFloat.Binary.mul t c m) ∧ val (ExecFloat.Binary.mul t c m) = val t * 2 ^ k := by
    obtain ⟨f, v⟩ := mul_two ft fc vc (by rw [abs_of_pos t0]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans t1)
      (by rw [abs_of_pos τ0]; exact lo') hk
    have := mulM_exact m ft fc (by
      rw [vc, abs_of_pos τ0, show (1023 : ℤ) = 1024 + -1 by norm_num, zpow_add₀ (by norm_num)]
      have h := val_lt_top ft
      rw [abs_of_pos t0] at h
      exact mul_le_mul h.le (zpow_le_zpow_right₀ (by norm_num) hk) hk0.le (two_zpow_pos _).le) (by rw [vc, ← v]; exact onGrid_val f)
    rwa [vc] at this
  set τ := ExecFloat.Binary.mul t c m
  -- the sizes
  have V0 := mul_pos hΦ hY
  have Vlo : 4 * (2 : ℝ) ^ (-900 : ℤ) ≤ Φ * Y := by
    have a := mul_le_mul hEa hEb (two_zpow_pos _).le (by positivity)
    rw [← zpow_add₀ (by norm_num)] at a
    have b : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (Ea + Eb) := zpow_le_zpow_right₀ (by norm_num) hE
    linarith only [a, b]
  have η1 : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 70 * (Φ * Y) := by
    have a := mul_le_mul_of_nonneg_left Vlo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 70)
    have b : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 70 * 2 ^ (-900 : ℤ) := by norm_num
    linarith only [a, b, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 70) (two_zpow_pos (-900)).le]
  have lb := hP.lo.trans (mul_le_mul_of_nonneg_right n1 hΦ.le)
  have pd : |val p - Φ| ≤ 1 / 100 * Φ := by
    have a := abs_sub (val p + val l - Φ) (val l)
    rw [show val p + val l - Φ - val l = val p - Φ by ring] at a
    have b := mul_le_mul_of_nonneg_right e0 hΦ.le
    norm_num at a b lb ⊢; linarith only [a, b, hP.err, lb, hΦ]
  obtain ⟨p1, p2⟩ := abs_le.1 pd
  have p0 : 0 < val p := by linarith only [p1, hΦ]
  have big : (2 : ℝ) ^ 990 * 4 ≤ 2 ^ 1000 := by norm_num
  have tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have pτ : |val p * val τ| ≤ 103 / 100 * (Φ * Y) := by
    rw [vτ, abs_of_pos (mul_pos p0 τ0)]
    refine (mul_le_mul (by linarith only [p2] : val p ≤ 101 / 100 * Φ) τ2 τ0.le (by positivity)).trans ?_
    linarith only [V0]
  have lτ : |val l * val τ| ≤ 1 / 100 * (Φ * Y) := by
    rw [vτ, abs_mul, abs_of_pos τ0]
    refine (mul_le_mul lb τ2 τ0.le (by positivity)).trans ?_
    norm_num; linarith only [V0]
  have pb : |val p * val τ| ≤ 2 ^ 1000 := by linarith only [pτ, hV, big, V0]
  obtain ⟨fh, k1⟩ := opM_mul m hP.fp fτ pb
  obtain ⟨fe, ve⟩ := prodM_err m hP.fp fτ (Ea := Ea) (Eb := Eb) (by rw [abs_of_pos p0]; linarith only [hEa, p1, hΦ])
    (by rw [vτ, abs_of_pos τ0]; exact lo) (by omega) pb
  set h := ExecFloat.Binary.mul p τ m
  set e := ExecFloat.Binary.fma p τ (-h) m
  have b1 : |val p * val τ - val h| ≤ 1 / 100 * (Φ * Y) := by
    rw [abs_sub_comm]; linarith only [k1, pτ, η1, V0]
  have s1 := abs_add_le (val l * val τ) (val e)
  rw [ve] at s1
  obtain ⟨fg, k2⟩ := opM_fma m hP.fq fτ fe (by rw [ve]; linarith only [s1, lτ, b1, hV, big, V0])
  rw [ve] at k2
  set g := ExecFloat.Binary.fma l τ e m
  have hb := abs_le_of_sub k1
  have gb := abs_le_of_sub k2
  have s2 := abs_add_le (val h) (val g)
  have s2b : |val h + val g| ≤ 11 / 10 * (Φ * Y) := by
    linarith only [s2, hb, gb, η1, s1, pτ, lτ, b1, V0]
  obtain ⟨fw, k3⟩ := opM_add m fh fg (by linarith only [s2b, hV, big, V0])
  have wb := abs_le_of_sub k3
  set w := ExecFloat.Binary.add h g m
  have wq : |val w * val q| ≤ 2 * (Φ * Y) * 1 := by
    rw [abs_mul]; refine mul_le_mul ?_ (hq.trans (by norm_num)) (abs_nonneg _) (by positivity)
    linarith only [wb, s2b, η1, V0]
  have s3 := abs_add_le (val w * val q) (val g)
  obtain ⟨fL, k4⟩ := opM_fma m fw fq fg (by
    linarith only [s3, wq, gb, η1, s1, lτ, b1, hV, big, V0])
  rw [vτ] at k1 k2
  obtain ⟨r1, r2, r3, r4⟩ := real hΦ hY hP.err hP.lo e0 n1 hq ht' (by positivity) η1 k1 k2 k3 k4
  have V' : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have V9 := two_zpow_pos (-900)
  refine fixDD_faithful hm fh fL (by linarith only [r3, Vlo, V', V9, V0]) (by rw [p1000]; linarith only [r4, hV, big, V0]) r2
    (by rw [abs_of_pos V0]; linarith only [Vlo, V', V9]) (by rw [abs_of_pos V0]; exact r1)

end Mathri.Special.BesselIn.F64
