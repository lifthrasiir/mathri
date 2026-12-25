/-
The middle range of `Mathri.Complex.Log.F64.Re` (`midF_close`): the arguments `u` and `d`, `b` of its
two ways, and the choice between them.
-/
module

public import Mathri.Complex.Log.F64.Re
import Mathri.Complex.Log.F64.Ways
import Mathri.Complex.Log.Real
import Mathri.F64.Exact
import Mathri.F64.Ovf
import Mathri.F64.EndsX
import Mathri.F64.Sign
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.F64 (Fin64 val d64 OnGrid fmt)

set_option exponentiation.threshold 2000

/-! ## The arguments of the three ways -/

/-- `u` rounded once. -/
theorem uF64_near (one : Bool) {X : Binary64} (fX : Fin64 X) :
    Fin64 (uF64 one X) ∧
      |val (uF64 one X) - (off one + val X)| ≤ 1 / 2 ^ 53 * |off one + val X| := by
  cases one
  · simp only [uF64, off, Bool.false_eq_true, ite_false, zero_add, sub_self, abs_zero]
    exact ⟨fX, by positivity⟩
  simp only [uF64, off, ite_true]
  obtain ⟨f1, v1⟩ := wOne_spec
  obtain ⟨fc, vc⟩ := wspec wLarge (2 ^ 100) (by decide +kernel)
  obtain ⟨fa, va⟩ := absF_spec fX
  have hc : d64 wLarge < absF X ↔ 2 ^ 100 < |val X| := by
    rw [F64.lt_iff fc fa, vc, va]; push_cast; exact Iff.rfl
  by_cases h : d64 wLarge < absF X
  · rw [ite_eq_left (decide_eq_true h)]
    have h' := hc.1 h
    refine ⟨fX, ?_⟩
    rw [show val X - (1 + val X) = -1 by ring, abs_neg, abs_one]
    have := abs_sub_abs_le_abs_sub (val X) (-1)
    rw [abs_neg, abs_one, sub_neg_eq_add, add_comm (val X)] at this
    norm_num at h' ⊢; linarith only [this, h']
  · rw [ite_eq_right (by simpa using h)]
    have h' := not_lt.1 (mt hc.2 h)
    have hs := abs_add_le (1 : ℝ) (val X)
    rw [abs_one] at hs
    have big : (1 : ℝ) + 2 ^ 100 ≤ 2 ^ 1000 := by norm_num
    obtain ⟨f, v, -⟩ := F64.op_add f1 fX (by rw [v1]; linarith only [hs, h', big])
    have r := add_rel (F64.onGrid_val f1) (F64.onGrid_val fX)
    rw [← v, v1] at r
    exact ⟨f, r⟩

theorem ltw {a b : Binary64} {x y : ℝ} (fa : Fin64 a) (fb : Fin64 b) (va : val a = x)
    (vb : val b = y) : decide (a < b) = true ↔ x < y := by
  rw [decide_eq_true_iff, F64.lt_iff fa fb, va, vb]

theorem maxF_spec {U Y : Binary64} (fU : Fin64 U) (fY : Fin64 Y) :
    Fin64 (maxF U Y) ∧ val (maxF U Y) = max |val U| |val Y| := by
  obtain ⟨fa, va⟩ := absF_spec fU
  obtain ⟨fb, vb⟩ := absF_spec fY
  unfold maxF
  by_cases h : |val U| < |val Y|
  · rw [ite_eq_left ((ltw fa fb va vb).2 h), max_eq_right h.le]; exact ⟨fb, vb⟩
  · rw [ite_eq_right (fun h' => h ((ltw fa fb va vb).1 h')), max_eq_left (not_lt.1 h)]
    exact ⟨fa, va⟩

/-- `d` and `b` near the unit circle. -/
theorem dF_spec (one : Bool) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y)
    (h1 : 1 / 4 < (off one + val X) ^ 2 + val Y ^ 2)
    (h2 : (off one + val X) ^ 2 + val Y ^ 2 ≤ 9 / 4)
    (h3 : one = false → 1 / 2 ≤ max |val X| |val Y|) :
    let d := dF one X (absF (uF64 one X)) (absF Y)
    let b := bF one Y (absF (uF64 one X)) (absF Y)
    Fin64 d ∧ Fin64 b ∧ |val d| ≤ 1 ∧ |val b| ≤ 3 / 2 ∧
      (1 + val d) ^ 2 + val b ^ 2 = (off one + val X) ^ 2 + val Y ^ 2 := by
  have bd : ∀ {a b : ℝ}, a ^ 2 + b ^ 2 ≤ 9 / 4 → |a| ≤ 3 / 2 := by
    intro a b h
    exact abs_le_of_sq_le_sq (by linarith only [h, sq_nonneg b]) (by norm_num)
  have bU := bd h2
  have bY := bd (a := val Y) (b := off one + val X) (by linarith only [h2])
  have big : (100 : ℝ) ≤ 2 ^ 1000 := by norm_num
  cases one
  · -- the larger of `|x|`, `|y|`
    simp only [off, Bool.false_eq_true, ite_false, zero_add] at h1 h2 bU ⊢
    have h3 := h3 rfl
    obtain ⟨fa, va⟩ := absF_spec fX
    obtain ⟨fb, vb⟩ := absF_spec fY
    obtain ⟨f1, v1⟩ := wOne_spec
    have key : ∀ {A B : Binary64} {x y : ℝ}, Fin64 A → Fin64 B → val A = |x| → val B = |y| →
        1 / 2 ≤ |x| → |x| ≤ 3 / 2 → |y| ≤ 3 / 2 → Fin64 (A - d64 wOne) ∧ Fin64 B ∧
          |val (A - d64 wOne)| ≤ 1 ∧ |val B| ≤ 3 / 2 ∧
          (1 + val (A - d64 wOne)) ^ 2 + val B ^ 2 = x ^ 2 + y ^ 2 := by
      intro A B x y fA fB hA hB l1 l2 l3
      have e := F64.sterbenz (F64.onGrid_val fA) (F64.onGrid_val f1)
        (by rw [hA, v1]; linarith only [l2]) (by rw [hA, v1]; linarith only [l1])
      obtain ⟨f, v, -⟩ := F64.op_sub fA f1 (by
        rw [hA, v1, abs_le]; constructor <;> linarith only [l1, l2, big])
      rw [v, e, hA, v1]
      refine ⟨f, fB, ?_, by rw [hB, abs_abs]; exact l3, ?_⟩
      · rw [abs_le]; constructor <;> linarith only [l1, l2]
      · rw [hB, show 1 + (|x| - 1) = |x| by ring, sq_abs, sq_abs]
    simp only [dF, bF, uF64, Bool.false_eq_true, ite_false]
    by_cases h : |val X| < |val Y|
    · have hd := (ltw fa fb va vb).2 h
      rw [ite_eq_left hd, ite_eq_left hd]
      rw [max_eq_right h.le] at h3
      have := key fb fa vb va h3 bY bU
      rwa [add_comm (val Y ^ 2)] at this
    · have hd : ¬ decide (absF X < absF Y) = true := fun h' => h ((ltw fa fb va vb).1 h')
      rw [ite_eq_right hd, ite_eq_right hd]
      rw [max_eq_left (not_lt.1 h)] at h3
      exact key fa fb va vb h3 bU bY
  · simp only [off, ite_true] at h1 h2 bU ⊢
    simp only [dF, bF, ite_true]
    obtain ⟨u1, u2⟩ := abs_le.1 bU
    obtain ⟨f1, v1⟩ := wMOne_spec
    obtain ⟨f2, v2⟩ := wMTwo_spec
    by_cases h : val X < -1
    · rw [ite_eq_left ((ltw fX f1 rfl v1).2 h)]
      have e := F64.sterbenz (F64.onGrid_neg (F64.onGrid_val fX)) (F64.onGrid_neg (F64.onGrid_val f2))
        (by rw [v2]; linarith only [u1]) (by rw [v2]; linarith only [h])
      obtain ⟨f, v, -⟩ := F64.op_sub f2 fX (by
        rw [v2, abs_le]; constructor <;> linarith only [u1, h, big])
      rw [show -val X - -val (d64 wMTwo) = val (d64 wMTwo) - val X by ring] at e
      rw [v, e, v2]
      refine ⟨f, fY, ?_, bY, by ring⟩
      rw [abs_le]; constructor <;> linarith only [u1, h]
    · rw [ite_eq_right (fun h' => h ((ltw fX f1 rfl v1).1 h'))]
      refine ⟨fX, fY, ?_, bY, rfl⟩
      rw [abs_le]; constructor <;> linarith only [u2, not_lt.1 h]

/-! ## The real part -/

section

variable {sc : Option Nat} {kw : ℕ} {L : ℝ} {lg lp : Binary64 → Binary64}

private theorem to_nF {P : Binary64} {p : ℝ} (h : |val P - p| ≤ 1 / 2 ^ 53 * |p|) :
    |val P - p| ≤ 1 / 2 ^ 53 * |p| + 2 ^ (-1074 : ℤ) :=
  h.trans (le_add_of_nonneg_right (by positivity))

theorem sq_le_of {p : ℝ} {n : ℕ} (h : |p| ≤ 2 ^ n) : p ^ 2 ≤ 2 ^ (2 * n) := by
  rw [← sq_abs, mul_comm, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem le_sq_of {p : ℝ} {n : ℕ} (h : 1 / 2 ^ n ≤ |p|) : 1 / 2 ^ (2 * n) ≤ p ^ 2 := by
  have := pow_le_pow_left₀ (by positivity) h 2
  rwa [sq_abs, div_pow, one_pow, ← pow_mul, mul_comm n 2] at this

/-- The middle range. -/
theorem midF_close (hs : ScaleOK64 sc kw L) (hl : LogsOK L lg lp) {one : Bool}
    {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y)
    (hhi : max |val (uF64 one X)| |val Y| ≤ 2 ^ 500)
    (hlo : 1 / 2 ^ 500 ≤ max |val (uF64 one X)| |val Y|) :
    F64.Close64 (midF one lg lp X Y (uF64 one X))
      (Real.log ((off one + val X) ^ 2 + val Y ^ 2) / L / 2) 3 := by
  obtain ⟨fU, eU⟩ := uF64_near one fX
  set U := uF64 one X with hUd
  set u := off one + val X with hu
  obtain ⟨m1, m2⟩ := max_le_iff.1 hhi
  have a1 := abs_sub_abs_le_abs_sub u (val U)
  rw [abs_sub_comm] at a1
  have a2 := abs_sub_abs_le_abs_sub (val U) u
  have u0 := abs_nonneg u
  have t5 : (2 : ℝ) ^ 505 = 32 * 2 ^ 500 := by norm_num
  have p5 : (0 : ℝ) < 2 ^ 500 := by positivity
  have hV : 1 / 2 ^ 1002 ≤ u ^ 2 + val Y ^ 2 := by
    rcases le_max_iff.1 hlo with h | h
    · have t : (1 : ℝ) / 2 ^ 501 = 1 / 2 * (1 / 2 ^ 500) := by norm_num
      have := le_sq_of (p := u) (n := 501) (by rw [t]; linarith only [a2, eU, h, u0])
      linarith only [this, sq_nonneg (val Y)]
    · have t : (1 : ℝ) / 2 ^ 501 ≤ 1 / 2 ^ 500 := by norm_num
      have := le_sq_of (p := val Y) (n := 501) (t.trans h)
      linarith only [this, sq_nonneg u]
  obtain ⟨fW, eW⟩ := nF_near fU fY (to_nF eU) (by rw [sub_self, abs_zero]; positivity)
    (by linarith only [a1, eU, m1, t5, p5, u0]) (by linarith only [m2, t5, p5]) hV
  have hV0 : 0 < u ^ 2 + val Y ^ 2 := lt_of_lt_of_le (by positivity) hV
  obtain ⟨fh, vh⟩ := wHalf_spec
  obtain ⟨f2, v2⟩ := wTwo_spec
  have far := far_close hs hl fW hV0 eW
  unfold midF
  by_cases h1 : 1 / 2 < val (nF U Y)
  · rw [ite_eq_left ((ltw fh fW vh rfl).2 h1)]
    by_cases h2 : 2 < val (nF U Y)
    · rw [ite_eq_left ((ltw f2 fW v2 rfl).2 h2)]; exact far (.inr h2.le)
    · rw [ite_eq_right (fun h' => h2 ((ltw f2 fW v2 rfl).1 h'))]
      have h2 := not_lt.1 h2
      obtain ⟨c1, c2⟩ := abs_le.1 eW
      have l1 : 1 / 2 - 1 / 2 ^ 40 ≤ u ^ 2 + val Y ^ 2 := by linarith only [c2, h1, hV0]
      have l2 : u ^ 2 + val Y ^ 2 ≤ 9 / 4 := by linarith only [c1, h2, hV0]
      have l3 : one = false → 1 / 2 ≤ max |val X| |val Y| := by
        intro ho
        by_contra hc
        have hc := max_lt_iff.1 (not_le.1 hc)
        have g4 : OnGrid (1 / 4) := ⟨1, -2, by norm_num, by norm_num, by norm_num⟩
        have g2 : OnGrid (1 / 2) := ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
        have hU : U = X := by rw [hUd, ho]; rfl
        have sq : ∀ {P : Binary64}, Fin64 P → |val P| < 1 / 2 →
            Fin64 (P * P) ∧ 0 ≤ val (P * P) ∧ val (P * P) ≤ 1 / 4 := by
          intro P fP hP
          have hp : val P * val P ≤ 1 / 4 := by
            rw [← abs_mul_abs_self]
            have := mul_le_mul hP.le hP.le (abs_nonneg _) (by norm_num)
            norm_num at this ⊢; linarith only [this]
          have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
          have f := F64.mul_fin fP fP (by
            rw [abs_of_nonneg (mul_self_nonneg _)]; linarith only [hp, big])
          rw [F64.mul_val f]
          exact ⟨f, F64.rn_ge F64.onGrid_zero (mul_self_nonneg _), F64.rn_le g4 hp⟩
        obtain ⟨q1, q2, q3⟩ := sq fX hc.1
        obtain ⟨r1, r2, r3⟩ := sq fY hc.2
        have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
        have f := F64.add_fin q1 r1 (by
          rw [abs_of_nonneg (add_nonneg q2 r2)]; linarith only [q3, r3, big])
        have hle : val (X * X + Y * Y) ≤ 1 / 2 := by
          rw [F64.add_val f]; exact F64.rn_le g2 (by linarith only [q3, r3])
        rw [hU] at h1
        exact absurd h1 (not_lt.2 hle)
      obtain ⟨fd, fb, bd, bb, e⟩ := dF_spec one fX fY (by norm_num at l1 ⊢; linarith only [l1]) l2 l3
      obtain ⟨fR, hR⟩ := nearF_spec fd fb bd bb
      have eT : 2 * val (dF one X (absF U) (absF Y)) + val (dF one X (absF U) (absF Y)) ^ 2 +
          val (bF one Y (absF U) (absF Y)) ^ 2 = u ^ 2 + val Y ^ 2 - 1 := by
        rw [← e]; ring
      rw [eT] at hR
      have := near_close hs hl fR (by linarith only [l1]) hR
      rwa [show 1 + (u ^ 2 + val Y ^ 2 - 1) = u ^ 2 + val Y ^ 2 by ring] at this
  · rw [ite_eq_right (fun h' => h1 ((ltw fh fW vh rfl).1 h'))]; exact far (.inl (not_lt.1 h1))

end

end Mathri.Complex.Log
