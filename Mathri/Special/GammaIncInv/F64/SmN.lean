/-
The residual for `a < 2^-40`, `x ≤ 1`, where `P = 1 - Q` and the factor `1 + m` are both nearly 1:
`log((1 - Q)/(1 + m)) = -n + n·m - p²/2 - p³/3 + …`, `n = Q + m`, `p = n·(1 - m)` (`n_real`), as the program has it (`ds_ok`).
-/
module

public import Mathri.Special.GammaIncInv.F64.SmP
import Mathri.F64.TwoSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F64

set_option exponentiation.threshold 2000

private theorem am {x y A B : ℝ} (h : |x| ≤ A) (k : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

/-- The terms after `-n`. -/
noncomputable def nPol (n m : ℝ) : ℝ := n * m - (n * (1 - m)) ^ 2 / 2 - (n * (1 - m)) ^ 3 / 3

theorem npol_step {n m n' m' N a e : ℝ} (hn : |n| ≤ N) (hn' : |n'| ≤ N) (N1 : N ≤ 1 / 2 ^ 16) (hm : |m| ≤ 2 * a) (hm' : |m'| ≤ 2 * a) (a1 : a ≤ 1 / 2 ^ 40)
    (e1 : |n' - n| ≤ e) (e2 : |m' - m| ≤ 1 / 2 ^ 47 * a) : |nPol n' m' - nPol n m| ≤ 1 / 2 ^ 15 * e + 1 / 2 ^ 61 * a := by
  have a0 : 0 ≤ a := by have := (abs_nonneg _).trans hm; linarith only [this]
  have N0 := (abs_nonneg _).trans hn
  have e0 := (abs_nonneg _).trans e1
  have o : ∀ {t : ℝ}, |t| ≤ 2 * a → |1 - t| ≤ 1001 / 1000 := fun {t} h => by
    norm_num at a1; rw [abs_le] at h ⊢; constructor <;> linarith only [h.1, h.2, a1]
  -- `p`
  have dp : |n' * (1 - m') - n * (1 - m)| ≤ 1002 / 1000 * e + 1 / 2 ^ 62 * a := by
    have t := abs_add_le ((n' - n) * (1 - m')) (n * (m - m'))
    rw [show (n' - n) * (1 - m') + n * (m - m') = n' * (1 - m') - n * (1 - m) by ring] at t
    have k1 := am e1 (o hm')
    have k2 := am hn ((abs_sub_comm m m').le.trans e2)
    have k3 := mul_le_mul_of_nonneg_right N1 (by positivity : 0 ≤ 1 / 2 ^ 47 * a)
    norm_num at *; linarith only [t, k1, k2, k3, e0, a0]
  have p1 : |n * (1 - m)| ≤ 1001 / 1000 / 2 ^ 16 := (am hn (o hm)).trans (by norm_num at *; linarith only [N1])
  have p2 : |n' * (1 - m')| ≤ 1001 / 1000 / 2 ^ 16 := (am hn' (o hm')).trans (by norm_num at *; linarith only [N1])
  have d1 : |n' * m' - n * m| ≤ 1 / 2 ^ 39 * e + 1 / 2 ^ 63 * a := by
    have t := abs_add_le ((n' - n) * m') (n * (m' - m))
    rw [show (n' - n) * m' + n * (m' - m) = n' * m' - n * m by ring] at t
    have k1 := am e1 hm'
    have k2 := am hn e2
    have k3 := mul_le_mul_of_nonneg_right N1 (by positivity : 0 ≤ 1 / 2 ^ 47 * a)
    have k4 := mul_le_mul_of_nonneg_left a1 e0
    norm_num at *; linarith only [t, k1, k2, k3, k4]
  unfold nPol
  generalize n' * (1 - m') = p' at *
  generalize n * (1 - m) = p at *
  have q1 : |(p' - p) * (p' + p)| ≤ (1002 / 1000 * e + 1 / 2 ^ 62 * a) * (2002 / 1000 / 2 ^ 16) := am dp ((abs_add_le _ _).trans ((add_le_add p2 p1).trans (le_of_eq (by ring))))
  have q2 : |(p' - p) * (p' ^ 2 + p' * p + p ^ 2)| ≤ (1002 / 1000 * e + 1 / 2 ^ 62 * a) * (1 / 2 ^ 28) := am dp (by
    have s1 := am p2 p2
    have s2 := am p2 p1
    have s3 := am p1 p1
    have := abs_add_three (p' * p') (p' * p) (p * p)
    rw [show p' ^ 2 + p' * p + p ^ 2 = p' * p' + p' * p + p * p by ring]
    norm_num at *; linarith only [this, s1, s2, s3])
  rw [show n' * m' - p' ^ 2 / 2 - p' ^ 3 / 3 - (n * m - p ^ 2 / 2 - p ^ 3 / 3) = n' * m' - n * m - (p' - p) * (p' + p) / 2 - (p' - p) * (p' ^ 2 + p' * p + p ^ 2) / 3 by ring]
  rw [abs_le] at d1 q1 q2 ⊢
  norm_num at *
  constructor <;> linarith only [d1.1, d1.2, q1.1, q1.2, q2.1, q2.2, e0, a0]

/-- **The series** of `log((1 - Q)/(1 + m))`. -/
theorem n_real {Q m a : ℝ} (Q0 : 0 ≤ Q) (Q1 : Q ≤ 1 / 2 ^ 17) (hm : |m| ≤ 1003 / 1000 * a) (a1 : a ≤ 1 / 2 ^ 40) :
    |-(Q + m) + nPol (Q + m) m - (Real.log (1 - Q) - Real.log (1 + m))| ≤ 101 / 100 * Q ^ 4 + 1 / 2 ^ 69 * Q + 1 / 2 ^ 69 * a := by
  have a0 : 0 ≤ a := by have := (abs_nonneg _).trans hm; linarith only [this]
  have m1 : |m| ≤ 1 / 2 ^ 39 := hm.trans (by norm_num at *; linarith only [a1])
  have h1 := Real.abs_log_sub_add_sum_range_le (x := Q) (by rw [abs_of_nonneg Q0]; norm_num at *; linarith only [Q1]) 3
  have h2 := Real.abs_log_sub_add_sum_range_le (x := -m) (by rw [abs_neg]; norm_num at *; linarith only [m1]) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, abs_neg, sub_neg_eq_add, abs_of_nonneg Q0] at h1 h2
  norm_num at h1 h2
  have r1 : Q ^ 4 / (1 - Q) ≤ 101 / 100 * Q ^ 4 := by
    rw [div_le_iff₀ (by norm_num at Q1; linarith only [Q1])]
    have := mul_le_mul_of_nonneg_left (by norm_num at Q1; linarith only [Q1] : 1 ≤ 101 / 100 * (1 - Q)) (by positivity : 0 ≤ Q ^ 4)
    linarith only [this]
  have r2 : |m| ^ 3 / (1 - |m|) ≤ 1 / 2 ^ 77 * a := by
    have M0 := abs_nonneg m
    have s1 := am hm (am m1 m1)
    rw [abs_mul, abs_mul] at s1
    rw [div_le_iff₀ (by norm_num at m1; linarith only [m1])]
    have k := mul_le_mul_of_nonneg_left (by norm_num at m1 ⊢; linarith only [m1] : 9 / 10 ≤ 1 - |m|) (by positivity : 0 ≤ 1 / 2 ^ 77 * a)
    have e3 : |m| ^ 3 = |m| * (m * m) := by rw [← abs_mul_abs_self m]; ring
    norm_num at *; linarith only [s1, k, a0, e3]
  -- the rest of the polynomial
  have s0 : |Q + m| ≤ 1 / 2 ^ 16 := by rw [abs_le] at m1 ⊢; norm_num at *; constructor <;> linarith only [m1.1, m1.2, Q0, Q1]
  have aQ : |Q| ≤ Q := (abs_of_nonneg Q0).le
  have u0 := am m1 m1
  have u1 := am aQ u0
  have u2 := am hm u0
  have u3 := am s0 u0
  have u4 : |(Q + m) * (Q + m) * (m * m)| ≤ (Q + 1003 / 1000 * a) * (1 / 2 ^ 16 * (1 / 2 ^ 39 * (1 / 2 ^ 39))) := by
    rw [mul_assoc]; exact am ((abs_add_le _ _).trans (add_le_add aQ hm)) u3
  have u5 : |(Q + m) * ((Q + m) * (Q + m) * (m * (1 - m + m * m / 3)))| ≤ (Q + 1003 / 1000 * a) * (1 / 2 ^ 16 * (1 / 2 ^ 16) * (1 / 2 ^ 39 * 2)) :=
    am ((abs_add_le _ _).trans (add_le_add aQ hm)) (am (am s0 s0) (am m1 (by rw [abs_le] at m1 u0 ⊢; norm_num at *; constructor <;> linarith only [m1.1, m1.2, u0.1, u0.2])))
  have k1 := h1.trans r1
  have k2 := h2.trans r2
  have e : -(Q + m) + nPol (Q + m) m - (Real.log (1 - Q) - Real.log (1 + m)) =
      -(Q + Q ^ 2 / 2 + Q ^ 3 / 3 + Real.log (1 - Q)) + (-m + m ^ 2 / 2 + Real.log (1 + m)) + Q * (m * m) + 2 / 3 * (m * (m * m)) - (Q + m) * (Q + m) * (m * m) / 2 + (Q + m) * ((Q + m) * (Q + m) * (m * (1 - m + m * m / 3))) := by
    unfold nPol; ring
  rw [e]
  rw [abs_le] at k1 k2 u1 u2 u4 u5 ⊢
  norm_num at *
  constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, u1.1, u1.2, u2.1, u2.2, u4.1, u4.2, u5.1, u5.2, Q0, a0]

/-! ## The program -/

private theorem c13 : Fin64 (d64 4599676419421066581) ∧ val (d64 4599676419421066581) = 6004799503160661 / 18014398509481984 := by
  have := of_decodes (w := 4599676419421066581) (q := 6004799503160661 / 18014398509481984) (by decide +kernel); push_cast at this; exact this
private theorem c12 : Fin64 (d64 4602678819172646912) ∧ val (d64 4602678819172646912) = 1 / 2 := by
  have := of_decodes (w := 4602678819172646912) (q := 1 / 2) (by decide +kernel); push_cast at this; exact this

/-- `d` and `ds` of the program. -/
def dN (n0 m1 : Binary64) : Binary64 := -(n0 * (one - m1))
def dsN (n0 n1 m1 m2 ql : Binary64) : Binary64 :=
  dN n0 m1 * dN n0 m1 * (dN n0 m1 * d64 4599676419421066581 - d64 4602678819172646912) + (n0 * m1 - (n1 + (ql + m2)))

/-- The terms from the second order on. -/
private theorem hi_ok {n0 m1 : Binary64} {S : ℝ} (f0 : Fin64 n0) (g1 : Fin64 m1) (S1 : S ≤ 11 / 10) (h0 : |val n0| ≤ S) (k1 : |val m1| ≤ 1 / 2 ^ 39) :
    Fin64 (dN n0 m1 * dN n0 m1 * (dN n0 m1 * d64 4599676419421066581 - d64 4602678819172646912)) ∧
      |val (dN n0 m1 * dN n0 m1 * (dN n0 m1 * d64 4599676419421066581 - d64 4602678819172646912)) - (-((val n0 * (1 - val m1)) ^ 2 / 2) - (val n0 * (1 - val m1)) ^ 3 / 3)| ≤
        85 / 10 / 2 ^ 53 * S ^ 2 + 12 * (1 / 2 ^ 1000) ∧
      |val (dN n0 m1 * dN n0 m1 * (dN n0 m1 * d64 4599676419421066581 - d64 4602678819172646912))| ≤ 92 / 100 * S ^ 2 + 20 * (1 / 2 ^ 1000) := by
  have S0 := (abs_nonneg _).trans h0
  have big : ∀ {z : ℝ}, |z| ≤ 100 → |z| ≤ 2 ^ 1000 := fun h => h.trans (by norm_num)
  unfold dN
  obtain ⟨o1, o2⟩ := one_val
  obtain ⟨x1, x2⟩ := c13
  obtain ⟨y1, y2⟩ := c12
  generalize hη : (1 : ℝ) / 2 ^ 1000 = η at *
  have η0 : 0 ≤ η := by rw [← hη]; positivity
  have ηs : η ≤ 1 / 2 ^ 200 := by rw [← hη]; norm_num
  -- `1 - m1`
  have u1 : |1 - val m1| ≤ 1001 / 1000 := by rw [abs_le] at k1 ⊢; norm_num at k1 ⊢; constructor <;> linarith only [k1.1, k1.2]
  obtain ⟨fc, -, ec⟩ := op_sub o1 g1 (by rw [o2]; exact big (u1.trans (by norm_num)))
  rw [o2, hη] at ec
  have ec' : |val (one - m1) - (1 - val m1)| ≤ 1002 / 1000 / 2 ^ 53 := by norm_num at ηs ⊢; linarith only [ec, u1, ηs]
  generalize one - m1 = c at *
  have u2 : |val c| ≤ 1002 / 1000 := by
    have := abs_add_le (val c - (1 - val m1)) (1 - val m1); rw [sub_add_cancel] at this; norm_num at ec'; linarith only [this, ec', u1]
  have w0 := am h0 u2
  obtain ⟨fw, -, ew⟩ := op_mul f0 fc (big (w0.trans (by linarith only [S1])))
  rw [hη] at ew
  have ew' : |val (n0 * c) - val n0 * (1 - val m1)| ≤ 201 / 100 / 2 ^ 53 * S + η := by
    have := abs_add_le (val (n0 * c) - val n0 * val c) (val n0 * (val c - (1 - val m1)))
    rw [show val (n0 * c) - val n0 * val c + val n0 * (val c - (1 - val m1)) = val (n0 * c) - val n0 * (1 - val m1) by ring] at this
    have k := am h0 ec'
    norm_num at *; linarith only [this, k, ew, w0, S0]
  generalize n0 * c = w at *
  have p0 : |val n0 * (1 - val m1)| ≤ 1001 / 1000 * S := (am h0 u1).trans (le_of_eq (by ring))
  generalize hp : val n0 * (1 - val m1) = p at *
  have w1 : |val w| ≤ 1002 / 1000 * S + η := by
    have := abs_add_le (val w - p) p; rw [sub_add_cancel] at this; norm_num at *; linarith only [this, ew', p0, S0]
  have w2 : |val w| ≤ 111 / 100 := by norm_num at ηs; linarith only [w1, S1, ηs]
  have fd := neg_fin fw
  have vd : val (-w) = -val w := val_neg fw
  have pS := am p0 p0
  have S2 : S ^ 2 ≤ 11 / 10 * S := by rw [sq]; exact mul_le_mul_of_nonneg_right S1 S0
  have ηS : η * S ≤ 11 / 10 * η := by have := mul_le_mul_of_nonneg_left S1 η0; linarith only [this]
  have ηη : η * η ≤ η := mul_le_of_le_one_right η0 (ηs.trans (by norm_num))
  have SS0 := sq_nonneg S
  -- `d²`
  have e0 := am w1 w1
  obtain ⟨fe, -, ee⟩ := op_mul fd fd (by rw [vd, neg_mul_neg]; exact big ((am w2 w2).trans (by norm_num)))
  rw [hη, vd, neg_mul_neg] at ee
  have ee' : |val (-w * -w) - p ^ 2| ≤ 52 / 10 / 2 ^ 53 * S ^ 2 + 10 * η := by
    have := abs_add_le (val (-w * -w) - val w * val w) ((val w - p) * (val w + p))
    rw [show val (-w * -w) - val w * val w + (val w - p) * (val w + p) = val (-w * -w) - p ^ 2 by ring] at this
    have k := am ew' ((abs_add_le (val w) p).trans (add_le_add w1 p0))
    norm_num at *; linarith only [this, k, ee, e0, ηS, ηη, η0, SS0]
  -- the factor
  obtain ⟨fh, -, eh⟩ := op_mul fd x1 (by rw [vd, x2]; exact big ((am ((abs_neg _).le.trans w2) (by norm_num : |(6004799503160661 / 18014398509481984 : ℝ)| ≤ 1)).trans (by norm_num)))
  rw [hη, vd, x2] at eh
  have h2 : |-val w * (6004799503160661 / 18014398509481984)| ≤ 111 / 100 * (1 / 3) := am ((abs_neg _).le.trans w2) (by norm_num [abs_le])
  have eh' : |val (-w * d64 4599676419421066581) - -p / 3| ≤ 15 / 10 / 2 ^ 53 := by
    have := abs_add_three (val (-w * d64 4599676419421066581) - -val w * (6004799503160661 / 18014398509481984)) (-val w * (6004799503160661 / 18014398509481984 - 1 / 3)) (-(val w - p) * (1 / 3))
    rw [show val (-w * d64 4599676419421066581) - -val w * (6004799503160661 / 18014398509481984) + -val w * (6004799503160661 / 18014398509481984 - 1 / 3) + -(val w - p) * (1 / 3) = val (-w * d64 4599676419421066581) - -p / 3 by ring] at this
    have k := am ((abs_neg _).le.trans w2) (by norm_num [abs_le] : |(6004799503160661 / 18014398509481984 - 1 / 3 : ℝ)| ≤ 1 / 2 ^ 54)
    have k' := am ((abs_neg _).le.trans ew') (by norm_num [abs_le] : |(1 / 3 : ℝ)| ≤ 1 / 3)
    norm_num at *; linarith only [this, k, k', eh, h2, ηs, S1]
  generalize -w * d64 4599676419421066581 = h at *
  have h3 : |val h| ≤ 38 / 100 := by
    have := abs_add_le (val h - -val w * (6004799503160661 / 18014398509481984)) (-val w * (6004799503160661 / 18014398509481984)); rw [sub_add_cancel] at this
    norm_num at *; linarith only [this, eh, h2, ηs]
  have h4 : |val h - 1 / 2| ≤ 88 / 100 := by rw [abs_le] at h3 ⊢; constructor <;> linarith only [h3.1, h3.2]
  obtain ⟨fk, -, ek⟩ := op_sub fh y1 (by rw [y2]; exact big (h4.trans (by norm_num)))
  rw [hη, y2] at ek
  generalize h - d64 4602678819172646912 = k at *
  have ek' : |val k - (-p / 3 - 1 / 2)| ≤ 24 / 10 / 2 ^ 53 := by
    have := abs_add_le (val k - (val h - 1 / 2)) (val h - -p / 3)
    rw [show val k - (val h - 1 / 2) + (val h - -p / 3) = val k - (-p / 3 - 1 / 2) by ring] at this
    norm_num at *; linarith only [this, ek, h4, eh', ηs]
  have k3 : |val k| ≤ 9 / 10 := by
    have := abs_add_le (val k - (val h - 1 / 2)) (val h - 1 / 2); rw [sub_add_cancel] at this; norm_num at *; linarith only [this, ek, h4, ηs]
  generalize -w * -w = e at *
  have e3 : |val e| ≤ 101 / 100 * S ^ 2 + 10 * η := by
    have := abs_add_le (val e - p ^ 2) (p * p); rw [show val e - p ^ 2 + p * p = val e by ring] at this
    norm_num at *; linarith only [this, ee', pS, SS0]
  have g0 := am e3 k3
  have eb : |val e| ≤ 2 := by norm_num at ηs; linarith only [e3, S2, S1, ηs]
  obtain ⟨fg, -, eg⟩ := op_mul fe fk (big ((am eb k3).trans (by norm_num)))
  rw [hη] at eg
  have eg' : |val (e * k) - (-(p ^ 2 / 2) - p ^ 3 / 3)| ≤ 85 / 10 / 2 ^ 53 * S ^ 2 + 12 * η := by
    have := abs_add_three (val (e * k) - val e * val k) ((val e - p ^ 2) * val k) (p * p * (val k - (-p / 3 - 1 / 2)))
    rw [show val (e * k) - val e * val k + (val e - p ^ 2) * val k + p * p * (val k - (-p / 3 - 1 / 2)) = val (e * k) - (-(p ^ 2 / 2) - p ^ 3 / 3) by ring] at this
    have k5 := am ee' k3
    have k6 := am pS ek'
    norm_num at *; linarith only [this, k5, k6, eg, g0, SS0, η0]
  have g1' : |val (e * k)| ≤ 92 / 100 * S ^ 2 + 20 * η := by
    have := abs_add_le (val (e * k) - val e * val k) (val e * val k); rw [sub_add_cancel] at this; norm_num at *; linarith only [this, eg, g0, SS0, η0]
  exact ⟨fg, eg', g1'⟩

/-- The terms of the first order after `-n0`, and `n0*m1`. -/
private theorem lo_ok {n0 n1 m1 m2 ql : Binary64} {S a : ℝ} (f0 : Fin64 n0) (f1 : Fin64 n1) (g1 : Fin64 m1) (g2 : Fin64 m2) (fq : Fin64 ql) (S1 : S ≤ 11 / 10) (a0 : 1 / 2 ^ 460 ≤ a) (a1 : a ≤ 1 / 2 ^ 40)
    (h0 : |val n0| ≤ S) (h1 : |val n1| ≤ 1 / 2 ^ 52 * S) (k1 : |val m1| ≤ 2 * a) (k2 : |val m2| ≤ 1 / 2 ^ 48 * a) (hq : |val ql| ≤ 1 / 2 ^ 52 * S) :
    Fin64 (n0 * m1 - (n1 + (ql + m2))) ∧ |val (n0 * m1 - (n1 + (ql + m2))) - (val n0 * val m1 - (val n1 + val ql + val m2))| ≤ 5 / 2 ^ 93 * S + 1 / 2 ^ 95 * a ∧
      |val (n0 * m1 - (n1 + (ql + m2)))| ≤ 1 / 2 ^ 38 * S + 1 / 2 ^ 47 * a := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * a := le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 500))
  have t' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * a := t.trans (mul_le_mul_of_nonneg_right (by norm_num) ap.le)
  have S0 := (abs_nonneg _).trans h0
  have big : ∀ {z : ℝ}, |z| ≤ 100 → |z| ≤ 2 ^ 1000 := fun h => h.trans (by norm_num)
  generalize hη : (1 : ℝ) / 2 ^ 1000 = η at *
  have η0 : 0 ≤ η := by rw [← hη]; positivity
  have ηs : η ≤ 1 / 2 ^ 200 := by rw [← hη]; norm_num
  have aS : a * S ≤ 1 / 2 ^ 40 * S := mul_le_mul_of_nonneg_right a1 S0
  have aS0 := mul_nonneg ap.le S0
  -- the first order
  have b0 := am h0 k1
  have b0' : |val n0 * val m1| ≤ 2 * (a * S) := b0.trans (le_of_eq (by ring))
  obtain ⟨z1, -, l1⟩ := op_mul f0 g1 (big (b0'.trans (by norm_num at aS; linarith only [aS, S1])))
  have b1 := (abs_add_le (val ql) (val m2)).trans (add_le_add hq k2)
  have sm : 1 / 2 ^ 52 * S ≤ 1 / 2 ^ 50 ∧ 1 / 2 ^ 48 * a ≤ 1 / 2 ^ 80 := by norm_num at a1 ⊢; exact ⟨by linarith only [S1], by linarith only [a1]⟩
  obtain ⟨z2, -, l2⟩ := op_add fq g2 (big (b1.trans (by norm_num at sm ⊢; linarith only [sm.1, sm.2])))
  rw [hη] at l1 l2
  generalize ql + m2 = B2 at *
  have b2 : |val B2| ≤ 1001 / 1000 * (1 / 2 ^ 52 * S + 1 / 2 ^ 48 * a) + η := by
    have := abs_add_le (val B2 - (val ql + val m2)) (val ql + val m2); rw [sub_add_cancel] at this; norm_num at *; linarith only [this, l2, b1, S0, ap]
  have b3 := (abs_add_le (val n1) (val B2)).trans (add_le_add h1 b2)
  have ηs' : η ≤ 1 / 2 ^ 80 := ηs.trans (by norm_num)
  obtain ⟨z3, -, l3⟩ := op_add f1 z2 (big (b3.trans (by norm_num at sm ηs' ⊢; linarith only [sm.1, sm.2, ηs'])))
  rw [hη] at l3
  generalize n1 + B2 = B3 at *
  have b4 : |val B3| ≤ 201 / 100 * (1 / 2 ^ 52 * S) + 101 / 100 * (1 / 2 ^ 48 * a) + 3 * η := by
    have := abs_add_le (val B3 - (val n1 + val B2)) (val n1 + val B2); rw [sub_add_cancel] at this; norm_num at *; linarith only [this, l3, b3, S0, ap, η0]
  generalize n0 * m1 = B1 at *
  have b5 : |val B1| ≤ 201 / 100 * (a * S) + η := by
    have := abs_add_le (val B1 - val n0 * val m1) (val n0 * val m1); rw [sub_add_cancel] at this; norm_num at *; linarith only [this, l1, b0', aS0]
  have b6 := (abs_sub (val B1) (val B3)).trans (add_le_add b5 b4)
  obtain ⟨z4, -, l4⟩ := op_sub z1 z3 (big (b6.trans (by norm_num at sm ηs' aS ⊢; linarith only [sm.1, sm.2, ηs', aS, S1])))
  rw [hη] at l4
  generalize B1 - B3 = B4 at *
  have b7 : |val B4| ≤ 202 / 100 * (a * S) + 202 / 100 * (1 / 2 ^ 52 * S) + 102 / 100 * (1 / 2 ^ 48 * a) + 6 * η := by
    have := abs_add_le (val B4 - (val B1 - val B3)) (val B1 - val B3); rw [sub_add_cancel] at this; norm_num at *; linarith only [this, l4, b6, S0, ap, η0, aS0]
  refine ⟨z4, ?_, by norm_num at *; linarith only [b7, aS, t', S0, ap]⟩
  generalize val n0 * val m1 = N at *
  have r2 := abs_add_three (val B1 - N) (-(val B3 - (val n1 + val B2))) (-(val B2 - (val ql + val m2)))
  have r3 := abs_add_le (val B4 - (val B1 - val B3)) (val B1 - N + -(val B3 - (val n1 + val B2)) + -(val B2 - (val ql + val m2)))
  rw [show val B4 - (val B1 - val B3) + (val B1 - N + -(val B3 - (val n1 + val B2)) + -(val B2 - (val ql + val m2))) = val B4 - (N - (val n1 + val ql + val m2)) by ring] at r3
  rw [abs_neg, abs_neg] at r2
  norm_num at *
  linarith only [r2, r3, l1, l2, l3, l4, b0', b1, b3, b6, aS, t', S0, ap, η0]

theorem ds_ok {n0 n1 m1 m2 ql : Binary64} {S a : ℝ} (f0 : Fin64 n0) (f1 : Fin64 n1) (g1 : Fin64 m1) (g2 : Fin64 m2) (fq : Fin64 ql) (S1 : S ≤ 11 / 10) (a0 : 1 / 2 ^ 460 ≤ a) (a1 : a ≤ 1 / 2 ^ 40)
    (h0 : |val n0| ≤ S) (h1 : |val n1| ≤ 1 / 2 ^ 52 * S) (k1 : |val m1| ≤ 2 * a) (k2 : |val m2| ≤ 1 / 2 ^ 48 * a) (hq : |val ql| ≤ 1 / 2 ^ 52 * S) :
    Fin64 (dsN n0 n1 m1 m2 ql) ∧ |val (dsN n0 n1 m1 m2 ql) - (nPol (val n0) (val m1) - (val n1 + val ql + val m2))| ≤ 1 / 2 ^ 49 * S ^ 2 + 1 / 2 ^ 88 * S + 1 / 2 ^ 88 * a := by
  obtain ⟨u1, u2, u3⟩ := hi_ok f0 g1 S1 h0 (k1.trans (by norm_num at a1 ⊢; linarith only [a1]))
  obtain ⟨v1, v2, v3⟩ := lo_ok f0 f1 g1 g2 fq S1 a0 a1 h0 h1 k1 k2 hq
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * a := le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 500))
  have t' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * a := t.trans (mul_le_mul_of_nonneg_right (by norm_num) ap.le)
  have S0 := (abs_nonneg _).trans h0
  have big : ∀ {z : ℝ}, |z| ≤ 100 → |z| ≤ 2 ^ 1000 := fun h => h.trans (by norm_num)
  have S2 : S ^ 2 ≤ 11 / 10 * S := by rw [sq]; exact mul_le_mul_of_nonneg_right S1 S0
  have SS0 := sq_nonneg S
  unfold dsN nPol
  generalize dN n0 m1 * dN n0 m1 * (dN n0 m1 * d64 4599676419421066581 - d64 4602678819172646912) = G at *
  generalize n0 * m1 - (n1 + (ql + m2)) = B4 at *
  have b8 := (abs_add_le (val G) (val B4)).trans (add_le_add u3 v3)
  generalize (1 : ℝ) / 2 ^ 1000 = η at *
  obtain ⟨z5, -, l5⟩ := op_add u1 v1 (big (b8.trans (by norm_num at a1 t' ⊢; linarith only [a1, t', S1, S2])))
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * a := le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200))
  have l6 := l5.trans (add_le_add_right t2 _)
  refine ⟨z5, ?_⟩
  generalize (val n0 * (1 - val m1)) ^ 2 / 2 = P2 at *
  generalize (val n0 * (1 - val m1)) ^ 3 / 3 = P3 at *
  have r1 := abs_add_three (val (G + B4) - (val G + val B4)) (val G - (-P2 - P3)) (val B4 - (val n0 * val m1 - (val n1 + val ql + val m2)))
  rw [show val (G + B4) - (val G + val B4) + (val G - (-P2 - P3)) + (val B4 - (val n0 * val m1 - (val n1 + val ql + val m2))) =
    val (G + B4) - (val n0 * val m1 - P2 - P3 - (val n1 + val ql + val m2)) by ring] at r1
  clear t t2 l5
  norm_num at *
  linarith only [r1, l6, b8, u2, v2, t', S0, ap, SS0]

end Mathri.Special.GammaIncInv.F64
