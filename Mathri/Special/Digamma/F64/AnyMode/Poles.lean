/-
`-1/x - 1/(x + 1) - 1/(x + 2)` in any rounding mode, for `-2 < x < 1` (`polesM_spec`).
-/
module

public import Mathri.Special.Digamma.F64.AnyMode.Recip
import Mathri.F64.Mode
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Digamma.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A sum of values of known sizes. -/
theorem ad_err (m : Mode) {a b : Binary64} {A B : ℝ} (fa : Fin64 a) (fb : Fin64 b) (hA : |val a| ≤ A) (hB : |val b| ≤ B)
    (h : A + B ≤ 2 ^ 1000) :
    Fin64 (ad m a b) ∧ |val (ad m a b) - (val a + val b)| ≤ (A + B) / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (ad m a b)| ≤ A + B + (A + B) / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have s := (abs_add_le (val a) (val b)).trans (add_le_add hA hB)
  have big : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 1000 = 2 ^ (1000 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f, e⟩ := addM_err m fa fb (s.trans (h.trans big))
  rw [u2_eq] at e
  have e' : |val (ad m a b) - (val a + val b)| ≤ (A + B) / 2 ^ 52 + 1 / 2 ^ 1000 := by linarith only [e, s, eta_le2]
  exact ⟨f, e', by have := abs_le_of_sub e'; linarith only [this, s]⟩

/-- The sizes of the poles. -/
noncomputable def sizeP (x : ℝ) : ℝ := 1 / |x| + 1 / |1 + x| + 1 / |2 + x|

/-- The distances of a double from `-1` and `-2`. -/
theorem far_poles {x : Binary64} (fx : Fin64 x) (h1 : -2 < val x) (hn : val x ≠ -1) :
    1 / 2 ^ 60 ≤ |1 + val x| ∧ 1 / 2 ^ 60 ≤ |2 + val x| := by
  have t : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 := by norm_num
  have key : ∀ (n : ℤ) (e : ℕ), e ≤ 60 → ∀ v : ℝ, v = n * (1 / 2 ^ e) → v ≠ 0 → 1 / 2 ^ 60 ≤ |v| := by
    intro n e he v hv h0
    have n0 : n ≠ 0 := by rintro rfl; rw [Int.cast_zero, zero_mul] at hv; exact h0 hv
    have : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs n0
    rw [hv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ e)]
    have k : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ e := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
    exact k.trans (le_mul_of_one_le_left (by positivity) this)
  constructor
  · rcases le_or_gt (1 / 2) |val x| with h | h
    · obtain ⟨n, e⟩ := exists_int_of_le (onGrid_val fx) (-1) (by norm_num at h ⊢; exact h)
      norm_num at e
      refine key (n + 2 ^ 53) 53 (by norm_num) _ ?_ (fun h => hn (by linarith only [h]))
      rw [e]; push_cast; ring
    · have := (abs_lt.1 h).1
      rw [abs_of_pos (by linarith only [this])]; linarith only [this, t]
  · rcases le_or_gt 1 |val x| with h | h
    · obtain ⟨n, e⟩ := exists_int_of_le (onGrid_val fx) 0 (by norm_num; exact h)
      norm_num at e
      refine key (n + 2 ^ 53) 52 (by norm_num) _ ?_ (by linarith only [h1])
      rw [e]; push_cast; ring
    · have := (abs_lt.1 h).1
      rw [abs_of_pos (by linarith only [this])]; linarith only [this, t]

/-- **The three poles.** -/
theorem polesM_spec (m : Mode) (b : Bool) {x : Binary64} (fx : Fin64 x) (h1 : -2 < val x) (h2 : val x < 1) (hn : val x ≠ -1)
    (lo : 1 / 2 ^ 990 ≤ |val x|) (lo' : b = false → 1 / 2 ^ 481 ≤ |val x|) :
    Fin64 (polesM m b x).1 ∧ Fin64 (polesM m b x).2 ∧
      |val (polesM m b x).1 + val (polesM m b x).2 + (1 / val x + 1 / (1 + val x) + 1 / (2 + val x))| ≤ sizeP (val x) / 2 ^ 92 ∧
      |val (polesM m b x).1| ≤ 11 / 10 * sizeP (val x) ∧ |val (polesM m b x).2| ≤ sizeP (val x) / 2 ^ 46 ∧
      sizeP (val x) ≤ 2 ^ 992 := by
  obtain ⟨d1, d2⟩ := far_poles fx h1 hn
  have hx2 : |val x| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
  obtain ⟨f0, v0⟩ := w0_spec
  obtain ⟨g1, v1⟩ := w1_spec
  obtain ⟨g2, v2⟩ := w2_spec
  have A0 : Arg b x (d64 0) (val x) := ⟨fx, f0, by rw [v0, add_zero, sub_self, abs_zero]; positivity,
    by rw [v0, abs_zero]; positivity, lo, lo', by linarith only [hx2]⟩
  have A2 := shM_spec m b g2 fx (by rw [v2]; norm_num) (by rw [v2]) (by rw [v2]; exact hx2) (by rw [v2]; exact d2)
  rw [v2] at A2
  have A1 : Arg b (shM m (d64 w1) x).1 (shM m (d64 w1) x).2 (1 + val x) := shM_one m b fx h1 h2 d1
  obtain ⟨a1, a2, a3, a4, a5⟩ := recM_spec m b A0
  obtain ⟨b1, b2, b3, b4, b5⟩ := recM_spec m b A1
  obtain ⟨c1, c2, c3, c4, c5⟩ := recM_spec m b A2
  unfold polesM sizeP
  dsimp only
  have X0 : 0 < |val x| := lt_of_lt_of_le (by positivity) lo
  have X1 : 0 < |1 + val x| := lt_of_lt_of_le (by positivity) d1
  have X2 : 0 < |2 + val x| := lt_of_lt_of_le (by positivity) d2
  have up : ∀ {U : ℝ} (e : ℕ), 1 / 2 ^ e ≤ |U| → 1 / |U| ≤ 2 ^ e := fun {U} e h => by
    have p : 0 < |U| := lt_of_lt_of_le (by positivity) h
    rw [div_le_iff₀ p]; rw [div_le_iff₀ (by positivity)] at h; linarith only [h]
  have U0 := up 990 lo
  have U1 := up 60 d1
  have U2 := up 60 d2
  have i0 : |1 / val x| = 1 / |val x| := by rw [abs_div, abs_one]
  have i1 : |1 / (1 + val x)| = 1 / |1 + val x| := by rw [abs_div, abs_one]
  have i2 : |1 / (2 + val x)| = 1 / |2 + val x| := by rw [abs_div, abs_one]
  have l0 : 1 / 2 ≤ 1 / |val x| := one_div_le_one_div_of_le X0 hx2
  have l2 : 1 / 3 ≤ 1 / |2 + val x| := one_div_le_one_div_of_le X2 (by
    rw [abs_of_pos (by linarith only [h1])]; linarith only [h2])
  have l1 : 0 < 1 / |1 + val x| := by positivity
  set Q0 := 1 / |val x|
  set Q1 := 1 / |1 + val x|
  set Q2 := 1 / |2 + val x|
  set p0 := recM m b x (d64 0)
  set p1 := recM m b (shM m (d64 w1) x).1 (shM m (d64 w1) x).2
  set p2 := recM m b (shM m (d64 w2) x).1 (shM m (d64 w2) x).2
  have sz : ∀ {q r Q : ℝ}, |q + r| ≤ Q / 2 ^ 49 → |r| = Q → |q| ≤ 1001 / 1000 * Q ∧ 999 / 1000 * Q ≤ |q| := by
    intro q r Q h e
    have t1 := abs_sub (q + r) r
    have t2 := abs_sub (q + r) q
    rw [add_sub_cancel_right] at t1
    rw [add_sub_cancel_left] at t2
    have : 0 ≤ Q := e ▸ abs_nonneg r
    constructor <;> linarith only [t1, t2, h, e, this]
  have s0 := sz a5 i0
  have s1 := sz b5 i1
  have s2 := sz c5 i2
  have B : (4 : ℝ) * 2 ^ 990 ≤ 2 ^ 1000 := by norm_num
  have B' : (2 : ℝ) ^ 60 ≤ 2 ^ 990 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have B3 : (4 : ℝ) * 2 ^ 990 = 2 ^ 992 := by norm_num
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t1 : (1 : ℝ) / 2 ^ 997 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have tt : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have one : (1 : ℝ) ≤ 2 ^ 990 := one_le_pow₀ (by norm_num)
  obtain ⟨e1, e2, e3, e4, e5⟩ := t2sM_spec m a1 b1 (by linarith only [s0.1, U0, B, one]) (by linarith only [s1.1, U1, B, B', one])
    (.inl (by linarith only [s0.2, l0, tt]))
  set s := t2sM m p0.1 p1.1
  have hs := abs_le_of_sub e3
  have hs' := abs_add_le (val p0.1) (val p1.1)
  have sA : |val s.1| ≤ 101 / 100 * (Q0 + Q1) := by linarith only [hs, hs', s0.1, s1.1, t0, l0, l1]
  obtain ⟨g1', g2', g3, g4, g5⟩ := t2sM_spec m e1 c1 (by linarith only [sA, U0, U1, B, B', one]) (by linarith only [s2.1, U2, B, B', one])
    (.inr (by linarith only [s2.2, l2, tt]))
  set t := t2sM m s.1 p2.1
  have ht := abs_le_of_sub g3
  have ht' := abs_add_le (val s.1) (val p2.1)
  have eA : |val s.2| ≤ 101 / 100 * (Q0 + Q1) / 2 ^ 49 := by linarith only [e4, s0.1, s1.1, t1, l0, l1]
  have eB : |val t.2| ≤ 102 / 100 * (Q0 + Q1 + Q2) / 2 ^ 49 := by linarith only [g4, sA, s2.1, t1, l0, l1, l2]
  obtain ⟨n1, n2, n3⟩ := ad_err m e2 g2' eA eB (by linarith only [U0, U1, U2, B, B', one, l0, l1, l2])
  obtain ⟨o1, o2, o3⟩ := ad_err m a2 b2 a4 b4 (by linarith only [U0, U1, U2, B, B', one, l0, l1, l2])
  obtain ⟨q1, q2, q3⟩ := ad_err m o1 c2 o3 c4 (by linarith only [U0, U1, U2, B, B', one, l0, l1, l2, t0])
  obtain ⟨r1, r2, r3⟩ := ad_err m n1 q1 n3 q3 (by linarith only [U0, U1, U2, B, B', one, l0, l1, l2, t0])
  refine ⟨g1', r1, ?_, ?_, ?_, ?_⟩
  · set F := ad m (ad m s.2 t.2) (ad m (ad m p0.2 p1.2) p2.2)
    set G := ad m s.2 t.2
    set H := ad m (ad m p0.2 p1.2) p2.2
    set I := ad m p0.2 p1.2
    rw [show val t.1 + val F + (1 / val x + 1 / (1 + val x) + 1 / (2 + val x)) =
      (val p0.1 + val p0.2 + 1 / val x) + (val p1.1 + val p1.2 + 1 / (1 + val x)) + (val p2.1 + val p2.2 + 1 / (2 + val x)) +
      (val s.1 + val s.2 - (val p0.1 + val p1.1)) + (val t.1 + val t.2 - (val s.1 + val p2.1)) +
      (val F - (val G + val H)) + (val G - (val s.2 + val t.2)) + (val H - (val I + val p2.2)) + (val I - (val p0.2 + val p1.2)) by ring]
    refine (abs_add_le _ _).trans ?_
    have k1 := abs_add_le ((val p0.1 + val p0.2 + 1 / val x) + (val p1.1 + val p1.2 + 1 / (1 + val x)) + (val p2.1 + val p2.2 + 1 / (2 + val x)) +
      (val s.1 + val s.2 - (val p0.1 + val p1.1)) + (val t.1 + val t.2 - (val s.1 + val p2.1)) +
      (val F - (val G + val H)) + (val G - (val s.2 + val t.2))) (val H - (val I + val p2.2))
    have k2 := abs_add_le ((val p0.1 + val p0.2 + 1 / val x) + (val p1.1 + val p1.2 + 1 / (1 + val x)) + (val p2.1 + val p2.2 + 1 / (2 + val x)) +
      (val s.1 + val s.2 - (val p0.1 + val p1.1)) + (val t.1 + val t.2 - (val s.1 + val p2.1)) +
      (val F - (val G + val H))) (val G - (val s.2 + val t.2))
    have k3 := abs_add_le ((val p0.1 + val p0.2 + 1 / val x) + (val p1.1 + val p1.2 + 1 / (1 + val x)) + (val p2.1 + val p2.2 + 1 / (2 + val x)) +
      (val s.1 + val s.2 - (val p0.1 + val p1.1)) + (val t.1 + val t.2 - (val s.1 + val p2.1))) (val F - (val G + val H))
    have k4 := abs_add_le ((val p0.1 + val p0.2 + 1 / val x) + (val p1.1 + val p1.2 + 1 / (1 + val x)) + (val p2.1 + val p2.2 + 1 / (2 + val x)) +
      (val s.1 + val s.2 - (val p0.1 + val p1.1))) (val t.1 + val t.2 - (val s.1 + val p2.1))
    have k5 := abs_add_le ((val p0.1 + val p0.2 + 1 / val x) + (val p1.1 + val p1.2 + 1 / (1 + val x)) + (val p2.1 + val p2.2 + 1 / (2 + val x)))
      (val s.1 + val s.2 - (val p0.1 + val p1.1))
    have k6 := abs_add_le ((val p0.1 + val p0.2 + 1 / val x) + (val p1.1 + val p1.2 + 1 / (1 + val x))) (val p2.1 + val p2.2 + 1 / (2 + val x))
    have k7 := abs_add_le (val p0.1 + val p0.2 + 1 / val x) (val p1.1 + val p1.2 + 1 / (1 + val x))
    linarith only [k1, k2, k3, k4, k5, k6, k7, a3, b3, c3, e5, g5, r2, n2, q2, o2, s0.1, s1.1, s2.1, sA, t0, t1, l0, l1, l2]
  · linarith only [ht, ht', sA, s2.1, t0, l0, l1, l2]
  · linarith only [r3, t0, l0, l1, l2]
  · linarith only [U0, U1, U2, B3, B', one]

end Mathri.Special.Digamma.F64.AnyMode
