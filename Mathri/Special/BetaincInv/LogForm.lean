/-
The logarithm of `I_x(a, b)` for the parameter `a ≤ 1` of the smaller of `x` and `1 - x`, `x (a+b) ≤ 1` with a slack, as the binary64 inverse has it:
`log I = a log 2 (log2 (l x) + L) - log P + log J` (`log_inc`) with `l = A + (a-1)/2` and the table's `L = smL A a` of the forward function at `A = b`, `P = 1`
for `b ≥ 8` and at `A = b + 8`, `P = ∏_{i<8} (1 + a/(b+i))` below (`tT_shift`); `J` is the series, of which 58 terms for `x ≤ 1/2` and 30 for
`x ≤ 1/4` are within `2^-62 a` in proportion (`ser_tail`).
-/
module

public import Mathri.Special.BetaincInv.SReal
public import Mathri.Special.BetaincReg.F64.SmallReal
import Mathri.Special.BetaincReg.SmallLow
import Mathri.Real.Log2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincInv

open Set FloatLib.Numerics Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64

variable {a b x : ℝ}

/-! ## The front factor -/

theorem tT_log {A : ℝ} (ha : 0 < a) (hA : 1 ≤ A) (h0 : 0 < x) :
    Real.log (tT a A x) = a * Real.log 2 * (Real.logb 2 ((A + (a - 1) / 2) * x) + smL A a) := by
  have A0 : 0 < A := by linarith only [hA]
  have l0 : 0 < A + (a - 1) / 2 := by linarith only [hA, ha]
  have L0 := Mathri.Real.log2_pos.ne'
  rw [tT_eq ha A0 h0, Real.log_exp, Real.logb, Real.log_mul l0.ne' h0.ne', smL]
  field_simp
  ring

/-- `∏_{i<n} (1 + a/(b+i))`. -/
noncomputable def prS (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => prS a b n * (1 + a / (b + n))

theorem prS_pos (ha : 0 < a) (hb : 0 < b) : ∀ n, 0 < prS a b n
  | 0 => one_pos
  | n + 1 => mul_pos (prS_pos ha hb n) (by positivity)

theorem tT_shift (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) : ∀ n : ℕ, tT a (b + n) x = tT a b x * prS a b n
  | 0 => by simp [prS]
  | n + 1 => by
    have bn : 0 < b + n := by positivity
    have an : 0 < a + (b + n) := by positivity
    have g1 := Real.Gamma_pos_of_pos bn
    have g2 := Real.Gamma_pos_of_pos an
    have g3 := Real.Gamma_pos_of_pos ha
    have x0 := Real.rpow_pos_of_pos h0 a
    rw [prS, ← mul_assoc, ← tT_shift ha hb h0 n]
    simp only [tT, ProbabilityTheory.beta]
    rw [show b + ((n + 1 : ℕ) : ℝ) = b + n + 1 by push_cast; ring, show a + (b + n + 1) = a + (b + n) + 1 by ring, Real.Gamma_add_one bn.ne',
      Real.Gamma_add_one an.ne']
    field_simp
    ring

/-- `log I`. -/
theorem log_inc (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (n : ℕ) (hn : 1 ≤ b + n) :
    Real.log (betainc a b x) =
      a * Real.log 2 * (Real.logb 2 ((b + n + (a - 1) / 2) * x) + smL (b + n) a) - Real.log (prS a b n) + Real.log (jr a b x) := by
  have T0 := tT_pos ha hb h0
  have P0 := prS_pos ha hb n
  have I0 : 0 < betainc a b x := betainc_pos ha hb h0 h1.le
  rw [← tT_log ha hn h0, tT_shift ha hb h0 n, Real.log_mul T0.ne' P0.ne', jr, Real.log_div I0.ne' T0.ne']
  ring

/-! ## The tail of the series -/

private theorem cb_big' : ∀ n : ℕ, (n : ℝ) ≤ b → |cb b n| ≤ b ^ n / n.factorial
  | 0, _ => by simp [cb]
  | n + 1, h => by
    have n0 : (0 : ℝ) < n + 1 := by positivity
    have hn : (n : ℝ) + 1 ≤ b := by exact_mod_cast h
    have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [cb, abs_mul, abs_div, abs_of_pos n0, abs_of_nonpos (by linarith only [hn] : (n : ℝ) + 1 - b ≤ 0), Nat.factorial_succ, pow_succ]
    refine (mul_le_mul (cb_big' n (by linarith only [hn])) (div_le_div_of_nonneg_right (by linarith only [n0] : -((n : ℝ) + 1 - b) ≤ b) n0.le)
      (div_nonneg (by linarith only [hn]) n0.le) (div_nonneg (pow_nonneg (by linarith only [hn, n0]) _) f0.le)).trans (le_of_eq ?_)
    push_cast; field_simp

/-- `x` at most, for `m ≤ b`. -/
private def xm (X : ℚ) (m : ℕ) : ℚ := min X (1025 / 1024 / m)

private def tb (N : ℕ) (X : ℚ) (m : ℕ) : Bool := decide (cq m N * xm X m ^ N * 2 ^ 62 ≤ N * (1 - xm X m) ^ (2 * m + 1))

/-- What the two lengths have to satisfy. -/
private structure Len (N : ℕ) (X : ℚ) : Prop where
  n0 : 26 ≤ N
  x1 : X ≤ 1025 / 2048
  cell : ∀ m < N, 1 ≤ m → tb N X m = true
  big : (1025 / 1024 : ℚ) ^ N * 2 ^ 62 * 413 ≤ N * N.factorial
  one : X ^ N * 2 ^ 62 * (2048 / 1023) ≤ N

private theorem len58 : Len 58 (1025 / 2048) := ⟨by norm_num, le_rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem len30 : Len 30 (1025 / 4096) := ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem big_le {N : ℕ} {X : ℚ} (W : Len N X) (ha : 0 < a) (hb : 1 ≤ b) (h0 : 0 < x) (hx : x ≤ X) (hr : x * (a + b) ≤ 1025 / 1024) :
    |cb b N| * x ^ N * 2 ^ 62 ≤ N * (1 - x) ^ (2 * b - 1) := by
  have b0 : 0 < b := by linarith only [hb]
  have X1 : (X : ℝ) ≤ 1025 / 2048 := by have := (Rat.cast_le (K := ℝ)).2 W.x1; push_cast at this; exact this
  have x2 := hx.trans X1
  have y0 : 0 < 1 - x := by linarith only [x2]
  have xa : 0 ≤ x * a := by positivity
  have bx : x * b ≤ 1025 / 1024 := by linarith only [hr, xa]
  have N0 : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by norm_num) W.n0
  rcases lt_or_ge b N with h | h
  · obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, (m : ℝ) ≤ b ∧ b < m + 1 := ⟨⌊b⌋₊, Nat.floor_le b0.le, Nat.lt_floor_add_one b⟩
    have hm : m < N := by exact_mod_cast m1.trans_lt h
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) < m + 1 := hb.trans_lt m2
      have : (0 : ℝ) < m := by linarith only [this]
      exact_mod_cast this
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have t' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true (W.cell m hm hm1))
    push_cast at t'
    have xl : x ≤ (xm X m : ℝ) := by
      unfold xm; push_cast
      refine le_min hx ?_
      rw [le_div_iff₀ m0]
      exact (mul_le_mul_of_nonneg_left m1 h0.le).trans bx
    have x1 : (xm X m : ℝ) ≤ 1025 / 2048 := by unfold xm; push_cast; exact (min_le_left _ _).trans X1
    have c0 : (0 : ℝ) ≤ cq m N := by exact_mod_cast cq_nonneg m N
    have k1 : |cb b N| * x ^ N ≤ cq m N * (xm X m : ℝ) ^ N :=
      mul_le_mul (cb_le m1 m2 N) (pow_le_pow_left₀ h0.le xl N) (by positivity) c0
    have k2 : (1 - (xm X m : ℝ)) ^ (2 * m + 1) ≤ (1 - x) ^ (2 * m + 1) :=
      pow_le_pow_left₀ (by linarith only [x1]) (by linarith only [xl]) _
    have k3 : (1 - x) ^ (2 * m + 1) ≤ (1 - x) ^ (2 * b - 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge y0 (by linarith only [h0]) (by push_cast; linarith only [m2])
    have k4 := mul_le_mul_of_nonneg_left (k2.trans k3) N0.le
    linarith only [t', k1, k4]
  · have k1 : |cb b N| * x ^ N ≤ (1025 / 1024) ^ N / (N.factorial : ℕ) := by
      refine (mul_le_mul_of_nonneg_right (cb_big' N h) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, ← mul_pow, mul_comm b x]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) bx N) (by positivity)
    have k2 : (1 / 413 : ℝ) ≤ (1 - x) ^ (2 * b - 1) := by
      have p := (pow_bd ha b0 h0 x2 (by linarith only [hr, x2])).2
      rw [Real.rpow_neg y0.le, inv_le_comm₀ (Real.rpow_pos_of_pos y0 b) (by norm_num)] at p
      have q := pow_le_pow_left₀ (by norm_num) p 2
      have e : ((1 - x) ^ b) ^ 2 = (1 - x) ^ (2 * b) := by
        rw [mul_comm 2 b, Real.rpow_mul y0.le, Real.rpow_two]
      rw [e] at q
      have r : (1 - x) ^ (2 * b) ≤ (1 - x) ^ (2 * b - 1) := Real.rpow_le_rpow_of_exponent_ge y0 (by linarith only [h0]) (by linarith only)
      norm_num at q ⊢; linarith only [q, r]
    have f0 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    have k3 := (Rat.cast_le (K := ℝ)).2 W.big
    push_cast at k3
    have k4 : (1025 / 1024 : ℝ) ^ N / (N.factorial : ℕ) * 2 ^ 62 ≤ N * (1 / 413) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ f0]; linarith only [k3]
    have k5 := mul_le_mul_of_nonneg_left k2 N0.le
    linarith only [k1, k4, k5]

private theorem ser_len {N : ℕ} {X : ℚ} (W : Len N X) (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ X) (hr : x * (a + b) ≤ 1025 / 1024) :
    |jr a b x - a * ib a b x N| ≤ a * (1 / 2 ^ 62) * jr a b x := by
  have X1 : (X : ℝ) ≤ 1025 / 2048 := by have := (Rat.cast_le (K := ℝ)).2 W.x1; push_cast at this; exact this
  have x2 := hx.trans X1
  have h1 : x < 1 := by linarith only [x2]
  have y0 : 0 < 1 - x := by linarith only [h1]
  have T0 := tT_pos ha hb h0
  have N0 : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by norm_num) W.n0
  have k : ∀ M : ℝ, (∀ t ∈ Ioo 0 x, (1 - t) ^ (b - 1) * (1 - x) ^ (-b) ≤ M) → 0 ≤ M →
      |jr a b x - a * ib a b x N| ≤ a * (|cb b N| * x ^ N * M / N) := fun M hM M0 => by
    have s := ser_near ha hb h0 h1 (n := N) (lt_of_lt_of_le (by norm_num) W.n0) hM
    have e : jr a b x - a * ib a b x N = (betainc a b x - tT a b x * (a * ib a b x N)) / tT a b x := by unfold jr; field_simp
    rw [e, abs_div, abs_of_pos T0, div_le_iff₀ T0]
    refine s.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ha.le) T0.le
    exact div_le_div_of_nonneg_left (by positivity) N0 (by linarith only [ha])
  rcases le_or_gt 1 b with b1 | b1
  · refine (k ((1 - x) ^ (-b)) (fun t ht => ?_) (Real.rpow_nonneg y0.le _)).trans ?_
    · have t1 : 0 ≤ 1 - t := by linarith only [ht.2, h1]
      exact mul_le_of_le_one_left (Real.rpow_nonneg y0.le _) (Real.rpow_le_one t1 (by linarith only [ht.1]) (by linarith only [b1]))
    · rw [mul_assoc a]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left (jr_ge1 ha b1 h0 h1) (by positivity))) ha.le
      have l := mul_le_mul_of_nonneg_right (big_le W ha b1 h0 hx hr) (Real.rpow_nonneg y0.le (-b))
      have e : (1 - x) ^ (2 * b - 1) * (1 - x) ^ (-b) = (1 - x) ^ (b - 1) := by rw [← Real.rpow_add y0]; congr 1; ring
      rw [mul_assoc (N : ℝ), e] at l
      rw [div_le_iff₀ N0]
      linarith only [l]
  · refine (k (2048 / 1023) (fun t ht => ?_) (by norm_num)).trans ?_
    · have t1 : 1 - x ≤ 1 - t := by linarith only [ht.2]
      calc (1 - t) ^ (b - 1) * (1 - x) ^ (-b) ≤ (1 - x) ^ (b - 1) * (1 - x) ^ (-b) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos y0 t1 (by linarith only [b1])) (Real.rpow_nonneg y0.le _)
        _ = (1 - x)⁻¹ := by rw [← Real.rpow_add y0, ← Real.rpow_neg_one]; congr 1; ring
        _ ≤ 2048 / 1023 := by rw [inv_le_comm₀ y0 (by norm_num)]; norm_num; linarith only [x2]
    · have k2 : |cb b N| * x ^ N ≤ 1 * (X : ℝ) ^ N :=
        mul_le_mul (cb_one hb b1.le N) (pow_le_pow_left₀ h0.le hx N) (by positivity) one_pos.le
      have k3 := (Rat.cast_le (K := ℝ)).2 W.one
      push_cast at k3
      rw [mul_assoc a]
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      have k4 := mul_le_mul_of_nonneg_left (jr_ge2 ha hb b1.le h0 h1) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 62)
      refine le_trans ?_ k4
      rw [div_le_iff₀ N0]
      linarith only [k2, k3]

/-- **The series**: 58 terms for `x ≤ 1/2`, 30 for `x ≤ 1/4`. -/
theorem ser_tail (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hr : x * (a + b) ≤ 1025 / 1024) :
    (x ≤ 1025 / 2048 → |jr a b x - a * ib a b x 58| ≤ a * (1 / 2 ^ 62) * jr a b x) ∧
      (x ≤ 1025 / 4096 → |jr a b x - a * ib a b x 30| ≤ a * (1 / 2 ^ 62) * jr a b x) :=
  ⟨fun hx => ser_len len58 ha hb h0 (by push_cast; exact hx) hr, fun hx => ser_len len30 ha hb h0 (by push_cast; exact hx) hr⟩

end Mathri.Special.BetaincInv
