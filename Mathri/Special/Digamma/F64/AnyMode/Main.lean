/-
The pair of `ψ(x)` on the main range of `Mathri.Special.Digamma.F64.AnyMode.Fn`, in any rounding mode: `sum_lt` for `x < 1`
(`ψ(x + 3)` and the three poles), `sum_ge` above.
-/
module

public import Mathri.Special.Digamma.F64.AnyMode.Poles
public import Mathri.Special.Digamma.F64.AnyMode.Row
import Mathri.Special.Digamma.F64.Parts
import Mathri.Special.F64.ShiftIdx
import Mathri.F64.Mode
import Mathri.F64.Exact
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Special.Digamma.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by norm_num

/-- A move of the argument. -/
private theorem psi_mv {t h : ℝ} (ht : 1 ≤ t) (hh : |h| ≤ t / 30 / 2 ^ 52) :
    |psi (t + h) - psi t| ≤ 11 / 20 / 2 ^ 55 := by
  have t0 : 0 < t := by linarith only [ht]
  have k := abs_psi_expand_le (r := t / 30 / 2 ^ 52) t0 hh (by linarith only [t0]) 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul, zero_add] at k
  refine k.trans ?_
  have e : t / 30 / 2 ^ 52 / t = 1 / 30 / 2 ^ 52 := by field_simp
  rw [e]
  have z := hz2_le ht
  have z2 : Mathri.Real.hz 2 t / (1 - 1 / 30 / 2 ^ 52) ≤ (1 / t + 1 / t ^ 2) * (1001 / 1000) := by
    rw [div_le_iff₀ (by norm_num)]
    have p : 0 < 1 / t + 1 / t ^ 2 := by positivity
    linarith only [z, p]
  have n : 0 ≤ t / 30 / 2 ^ 52 := by positivity
  refine (mul_le_mul hh z2 (div_nonneg (Mathri.Real.hz_nonneg _ t0) (by norm_num)) n).trans ?_
  rw [show t / 30 / 2 ^ 52 * ((1 / t + 1 / t ^ 2) * (1001 / 1000)) = (1 + 1 / t) * (1001 / 1000 / 30 / 2 ^ 52) by field_simp]
  have : 1 / t ≤ 1 := by rw [div_le_one t0]; exact ht
  linarith only [this]

theorem psi_bd {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 16) : |psi y| ≤ 3 := by
  have a := abs_le.1 psi1_near.1
  have m1 := psi_mono (by norm_num) h1
  have m2 := psi_mono (by linarith only [h1]) h2
  have b := abs_le.1 (asy_val false (a := 16) (by norm_num))
  have l : Real.log 16 ≤ 28 / 10 := by
    refine (Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ 2 ^ 4 by norm_num)).trans ?_
    rw [Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith only [this]
  simp only [Bool.false_eq_true, ite_false] at b
  rw [abs_le]; constructor <;> linarith only [a.1, b.2, l, m1, m2]

/-- The recurrence. -/
theorem psi_three {x : ℝ} (h1 : -2 < x) (h0 : x ≠ 0) (hn : x ≠ -1) :
    psi x = psi (x + 3) - (1 / x + 1 / (1 + x) + 1 / (2 + x)) := by
  have r : ∀ k : ℕ, x + k ≠ 0 → (∀ j : ℕ, x + j ≠ 0) := fun _ _ j hj => by
    rcases j with _ | _ | j
    · exact h0 (by simpa using hj)
    · exact hn (by push_cast at hj; linarith only [hj])
    · push_cast at hj; have := Nat.cast_nonneg (α := ℝ) j; linarith only [hj, this, h1]
  have all : ∀ j : ℕ, x + j ≠ 0 := r 0 (by simpa using h0)
  have a := psi_step (x := x) (fun n hx => all n (by linarith only [hx]))
  have b := psi_step (x := x + 1) (fun n hx => all (n + 1) (by push_cast; linarith only [hx]))
  have c := psi_step (x := x + 2) (fun n hx => all (n + 2) (by push_cast; linarith only [hx]))
  rw [show x + 1 + 1 = x + 2 by ring] at b
  rw [show x + 2 + 1 = x + 3 by ring] at c
  rw [add_comm 1 x, add_comm 2 x]
  linarith only [a, b, c]

/-- The poles are as large as `ψ`. -/
theorem sizeP_le {x : ℝ} (h1 : -2 < x) (h2 : x < 1) (h0 : x ≠ 0) (hn : x ≠ -1) : sizeP x ≤ |psi x| + 11 := by
  have e := psi_three h1 h0 hn
  have b := psi_bd (y := x + 3) (by linarith only [h1]) (by linarith only [h2])
  have i : ∀ {U : ℝ}, 1 / 2 ≤ |U| → 1 / |U| ≤ 2 := fun h => by
    have := one_div_le_one_div_of_le (by norm_num) h; norm_num at this ⊢; exact this
  have ab : ∀ U : ℝ, |1 / U| = 1 / |U| := fun U => by rw [abs_div, abs_one]
  have T : |1 / x + 1 / (1 + x) + 1 / (2 + x)| ≤ |psi x| + 3 := by
    rw [show 1 / x + 1 / (1 + x) + 1 / (2 + x) = psi (x + 3) - psi x by rw [e]; ring]
    exact (abs_sub _ _).trans (by linarith only [b])
  unfold sizeP
  rcases lt_or_ge |x| (1 / 2) with h | h
  · obtain ⟨a1, a2⟩ := abs_lt.1 h
    have j1 := i (U := 1 + x) (by rw [abs_of_pos (by linarith only [a1])]; linarith only [a1])
    have j2 := i (U := 2 + x) (by rw [abs_of_pos (by linarith only [a1])]; linarith only [a1])
    have t1 := abs_sub (1 / x + 1 / (1 + x) + 1 / (2 + x)) (1 / (1 + x) + 1 / (2 + x))
    have t2 := abs_add_le (1 / (1 + x)) (1 / (2 + x))
    rw [show 1 / x + 1 / (1 + x) + 1 / (2 + x) - (1 / (1 + x) + 1 / (2 + x)) = 1 / x by ring, ab] at t1
    rw [ab, ab] at t2
    linarith only [t1, t2, T, j1, j2]
  rcases lt_or_ge |1 + x| (1 / 2) with k | k
  · obtain ⟨a1, a2⟩ := abs_lt.1 k
    have j1 := i h
    have j2 := i (U := 2 + x) (by rw [abs_of_pos (by linarith only [a1])]; linarith only [a1])
    have t1 := abs_sub (1 / x + 1 / (1 + x) + 1 / (2 + x)) (1 / x + 1 / (2 + x))
    have t2 := abs_add_le (1 / x) (1 / (2 + x))
    rw [show 1 / x + 1 / (1 + x) + 1 / (2 + x) - (1 / x + 1 / (2 + x)) = 1 / (1 + x) by ring, ab] at t1
    rw [ab, ab] at t2
    linarith only [t1, t2, T, j1, j2]
  · have j1 := i h
    have j2 := i k
    have t1 := abs_sub (1 / x + 1 / (1 + x) + 1 / (2 + x)) (1 / x + 1 / (1 + x))
    have t2 := abs_add_le (1 / x) (1 / (1 + x))
    rw [show 1 / x + 1 / (1 + x) + 1 / (2 + x) - (1 / x + 1 / (1 + x)) = 1 / (2 + x) by ring, ab] at t1
    rw [ab, ab] at t2
    linarith only [t1, t2, T, j1, j2]

/-- The row of `x + 3`, for `-2 < x < 1`. -/
private theorem row_lt (m : Mode) {T : List (BitVec 64)} (hT : RowsAny T) {x : Binary64} (fx : Fin64 x) (h1 : -2 < val x)
    (h2 : val x < 1) (h7 : rowR (ad m x (d64 w3)) ≠ 0x70#32) :
    Fin64 (rowM m T x (d64 w3)).1 ∧ Fin64 (rowM m T x (d64 w3)).2 ∧
      |val (rowM m T x (d64 w3)).1 + val (rowM m T x (d64 w3)).2 - psi (val x + 3)| ≤ 33 / 40 / 2 ^ 55 ∧
      |val (rowM m T x (d64 w3)).2| ≤ 1 / 2 ^ 50 ∧ |psi (val x + 3)| ≤ 3 ∧
      1 / 2 ^ 20 ≤ |val (rowM m T x (d64 w3)).1| := by
  obtain ⟨f3, v3⟩ := w3_spec
  have e0 := eta_le2
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fy, ey⟩ := addM_err m fx f3 (by rw [v3, abs_of_pos (by linarith only [h1])]; linarith only [h2, big])
  obtain ⟨-, vy⟩ := addM_spec m fx f3 (by rw [v3, abs_of_pos (by linarith only [h1])]; linarith only [h2, big])
  rw [v3, u2_eq, abs_of_pos (by linarith only [h1] : 0 < val x + 3)] at ey
  rw [v3] at vy
  have y1 : 1 ≤ val (ad m x (d64 w3)) := by
    have := Model.roundAt_mono fmt (show 1 ≤ val x + 3 by linarith only [h1]) m
    rw [roundAtM_of_onGrid m (w1_spec.2 ▸ onGrid_val w1_spec.1)] at this
    rw [show val (ad m x (d64 w3)) = _ from vy]; exact this
  unfold rowM
  have ey' := abs_le.1 ey
  obtain ⟨c, fc, vc, hc, c1, c3, H⟩ := cellM_spec m hT fy y1 (by linarith only [ey'.2, e0, t0, h1, h2]) h7
  change |val (ExecFloat.Binary.add x (d64 w3) m) - c| ≤ _ at hc
  have hc' := abs_le.1 hc
  set y := ad m x (d64 w3)
  have c4 : c ≤ 5 := by linarith only [hc'.1, ey'.2, e0, t0, h1, h2]
  -- `c - 3`, exact
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fc) 0 (by rw [vc, abs_of_pos (by linarith only [c1])]; norm_num; exact c1)
  rw [vc] at hn
  norm_num at hn
  have gn : c - 3 = ((n - 3 * 2 ^ 52 : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by rw [hn]; push_cast; norm_num; ring
  have nb : |(n - 3 * 2 ^ 52 : ℤ)| ≤ 2 ^ 53 := by
    have : |((n - 3 * 2 ^ 52 : ℤ) : ℝ)| ≤ 2 ^ 53 := by
      have a1 : ((n - 3 * 2 ^ 52 : ℤ) : ℝ) = (c - 3) * 2 ^ 52 := by rw [hn]; push_cast; ring
      rw [a1, abs_le]; constructor <;> linarith only [c1, c4]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  obtain ⟨fo, vo⟩ := subM_exact m fc f3 (by
    rw [vc, v3]; refine le_trans ?_ big; rw [abs_le]; constructor <;> norm_num <;> linarith only [c1, c4])
    (by rw [vc, v3, gn]; exact onGrid_of_int_le _ _ nb (by norm_num))
  rw [vc, v3] at vo
  have d1 : |val x - (c - 3)| ≤ c / 32 + 1 / 2 ^ 49 := by
    rw [abs_le]; constructor <;> linarith only [hc'.1, hc'.2, ey'.1, ey'.2, e0, t0, h1, h2]
  obtain ⟨fz, ez⟩ := subM_err m fx fo (by rw [vo]; linarith only [d1, c4, big])
  obtain ⟨-, vz⟩ := subM_spec m fx fo (by rw [vo]; linarith only [d1, c4, big])
  rw [vo, u2_eq] at ez
  rw [vo] at vz
  set z := sb m x (sb m (dW T y 12) (d64 w3)) with hz
  change |val z - (val x - (c - 3))| ≤ _ at ez
  -- `z` is a multiple of `2^-112`
  have hzg : ∃ k : ℤ, val z * 2 ^ 112 = k := by
    rcases le_or_gt (1 / 2 ^ 60) |val z| with h | h
    · obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fz) (-60) (by norm_num at h ⊢; exact h)
      exact ⟨k, by rw [hk, mul_assoc]; norm_num⟩
    · have n0 : (n - 3 * 2 ^ 52 : ℤ) ≠ 0 := by
        intro h0; rw [h0, Int.cast_zero, zero_mul] at gn; exact c3 (by linarith only [gn])
      have cl : 1 / 2 ^ 52 ≤ |c - 3| := by
        rw [gn, abs_mul, ← Int.cast_abs]
        have : (1 : ℝ) ≤ ((|n - 3 * 2 ^ 52| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs n0
        norm_num at this ⊢; linarith only [this]
      have dz : |val x - (c - 3)| ≤ 1 / 2 ^ 59 := by
        have := abs_sub_abs_le_abs_sub (val x - (c - 3)) (val z)
        rw [abs_sub_comm (val x - (c - 3)) (val z)] at this
        linarith only [this, ez, h, d1, c4, e0, t0]
      have xl : 1 / 2 ^ 60 ≤ |val x| := by
        have := abs_sub_abs_le_abs_sub (c - 3) (val x)
        rw [abs_sub_comm (c - 3) (val x)] at this
        linarith only [this, dz, cl]
      obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fx) (-60) (by norm_num at xl ⊢; exact xl)
      have e1 : val x - (c - 3) = ((k - (n - 3 * 2 ^ 52) * 2 ^ 60 : ℤ) : ℝ) * 2 ^ (-112 : ℤ) := by
        have p52 : (2 : ℝ) ^ (-52 : ℤ) = 2 ^ 60 * 2 ^ (-112 : ℤ) := by norm_num
        rw [gn, hk, p52, show (-60 - 52 : ℤ) = -112 from rfl]
        generalize (2 : ℝ) ^ (-112 : ℤ) = Z
        push_cast; ring
      have g : OnGrid (val x - (c - 3)) := by
        rw [e1]
        refine onGrid_of_int_le _ _ ?_ (by norm_num)
        have : |((k - (n - 3 * 2 ^ 52) * 2 ^ 60 : ℤ) : ℝ)| ≤ 2 ^ 53 := by
          have a1 : ((k - (n - 3 * 2 ^ 52) * 2 ^ 60 : ℤ) : ℝ) = (val x - (c - 3)) * 2 ^ 112 := by rw [e1, mul_assoc]; norm_num
          rw [a1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 112)]
          linarith only [dz]
        rw [← Int.cast_abs] at this; exact_mod_cast this
      exact ⟨k - (n - 3 * 2 ^ 52) * 2 ^ 60, by rw [show val z = _ from vz, roundAtM_of_onGrid m g, e1, mul_assoc]; norm_num⟩
  have hh : |c + val z - (val x + 3)| ≤ (val x + 3) / 30 / 2 ^ 52 := by
    rw [show c + val z - (val x + 3) = val z - (val x - (c - 3)) by ring]
    linarith only [ez, d1, hc'.1, ey'.2, e0, t0, h1, h2]
  have hh' := abs_le.1 hh
  obtain ⟨k1, k2, k3, k4, -, k6⟩ := H z fz hzg (by
    rw [abs_le]; constructor <;> linarith only [hh'.1, hh'.2, ey'.1, ey'.2, e0, t0, h1, h2])
  refine ⟨k1, k2, ?_, k4, psi_bd (by linarith only [h1]) (by linarith only [h2]), ?_⟩
  swap
  · have a1 := abs_sub (val (dKM m T y z).1) (val (dKM m T y z).1 + val (dKM m T y z).2 - psi (c + val z) - val (dKM m T y z).2)
    have a2 := abs_sub (val (dKM m T y z).1 + val (dKM m T y z).2 - psi (c + val z)) (val (dKM m T y z).2)
    rw [show val (dKM m T y z).1 - (val (dKM m T y z).1 + val (dKM m T y z).2 - psi (c + val z) - val (dKM m T y z).2) =
      psi (c + val z) by ring] at a1
    change 1 / 2 ^ 20 ≤ |val (dKM m T y z).1|
    linarith only [a1, a2, k3, k4, k6]
  have mv := psi_mv (t := val x + 3) (by linarith only [h1]) hh
  rw [add_sub_cancel] at mv
  have := abs_add_le (val (dKM m T y z).1 + val (dKM m T y z).2 - psi (c + val z)) (psi (c + val z) - psi (val x + 3))
  rw [sub_add_sub_cancel] at this
  exact this.trans (by linarith only [k3, mv])

/-- **`x < 1`.** -/
theorem sum_lt (m : Mode) (b : Bool) {T : List (BitVec 64)} (hT : RowsAny T) {x : Binary64} (fx : Fin64 x) (h1 : -2 < val x)
    (h2 : val x < 1) (hn : val x ≠ -1) (lo : 1 / 2 ^ 990 ≤ |val x|) (lo' : b = false → 1 / 2 ^ 481 ≤ |val x|)
    (hg : geOne x = false) (h7 : rowR (ad m x (d64 w3)) ≠ 0x70#32) :
    Fin64 (sumM m b T x).1 ∧ Fin64 (sumM m b T x).2 ∧
      |val (sumM m b T x).1 + val (sumM m b T x).2 - psi (val x)| ≤ 33 / 40 / 2 ^ 55 + (|psi (val x)| + 15) / 2 ^ 90 ∧
      |val (sumM m b T x).2| ≤ (|psi (val x)| + 15) / 2 ^ 45 ∧ |psi (val x)| ≤ 2 ^ 993 := by
  have x0 : val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) lo)
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := row_lt m hT fx h1 h2 h7
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := polesM_spec m b fx h1 h2 hn lo lo'
  have sz := sizeP_le h1 h2 x0 hn
  have e := psi_three h1 x0 hn
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t1 : (1 : ℝ) / 2 ^ 997 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have B : (16 : ℝ) * 2 ^ 992 ≤ 2 ^ 1000 := by norm_num
  have B3 : (2 : ℝ) * 2 ^ 992 = 2 ^ 993 := by norm_num
  have B2 : (1024 : ℝ) ≤ 2 ^ 992 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have tt : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 6 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  unfold sumM
  rw [hg]
  simp only [Bool.false_eq_true, ite_false]
  set r := rowM m T x (d64 w3)
  set p := polesM m b x
  have S1 : 1 / 3 ≤ sizeP (val x) := by
    unfold sizeP
    have : 1 / 3 ≤ 1 / |2 + val x| := one_div_le_one_div_of_le (by rw [abs_of_pos (by linarith only [h1])]; linarith only [h1])
      (by rw [abs_of_pos (by linarith only [h1])]; linarith only [h2])
    have q1 : 0 ≤ 1 / |val x| := by positivity
    have q2 : 0 ≤ 1 / |1 + val x| := by positivity
    linarith only [this, q1, q2]
  have r1a : |val r.1| ≤ 4 := by
    have a1 := abs_sub (val r.1 + val r.2 - psi (val x + 3)) (val r.2 - psi (val x + 3))
    have a2 := abs_sub (val r.2) (psi (val x + 3))
    rw [show val r.1 + val r.2 - psi (val x + 3) - (val r.2 - psi (val x + 3)) = val r.1 by ring] at a1
    linarith only [a1, a2, r3, r4, r5]
  -- a summand that is not tiny
  have nz : 1 / 2 ^ 900 ≤ |val p.1| ∨ 1 / 2 ^ 900 ≤ |val r.1| := .inr ((one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans r6)
  obtain ⟨g1, g2, g3, g4, g5⟩ := t2sM_spec m p1 r1 (by linarith only [p4, p6, B, B2]) (by linarith only [r1a, B, B2]) nz
  set t := t2sM m p.1 r.1
  have tA : |val t.2| ≤ (11 / 10 * sizeP (val x) + 4) / 2 ^ 48 := by linarith only [g4, p4, r1a, t1, S1]
  obtain ⟨n1, n2, n3⟩ := ad_err m p2 r2 p5 r4 (by linarith only [p6, B, B2, S1])
  obtain ⟨q1, q2, q3⟩ := ad_err m g2 n1 tA n3 (by linarith only [p6, B, B2, S1, t0])
  have pv0 := abs_nonneg (psi (val x))
  refine ⟨g1, q1, ?_, by linarith only [q3, sz, t0, S1, pv0], ?_⟩
  · rw [show ∀ F : ℝ, val t.1 + F - psi (val x) = (val p.1 + val p.2 + (1 / val x + 1 / (1 + val x) + 1 / (2 + val x))) +
      (val r.1 + val r.2 - psi (val x + 3)) + (val t.1 + val t.2 - (val p.1 + val r.1)) +
      (F - (val t.2 + val (ad m p.2 r.2))) + (val (ad m p.2 r.2) - (val p.2 + val r.2)) from fun F => by rw [e]; ring]
    refine (abs_add_le _ _).trans ?_
    set F := ad m t.2 (ad m p.2 r.2)
    have k1 := abs_add_le ((val p.1 + val p.2 + (1 / val x + 1 / (1 + val x) + 1 / (2 + val x))) +
      (val r.1 + val r.2 - psi (val x + 3)) + (val t.1 + val t.2 - (val p.1 + val r.1))) (val F - (val t.2 + val (ad m p.2 r.2)))
    have k2 := abs_add_le ((val p.1 + val p.2 + (1 / val x + 1 / (1 + val x) + 1 / (2 + val x))) +
      (val r.1 + val r.2 - psi (val x + 3))) (val t.1 + val t.2 - (val p.1 + val r.1))
    have k3 := abs_add_le (val p.1 + val p.2 + (1 / val x + 1 / (1 + val x) + 1 / (2 + val x))) (val r.1 + val r.2 - psi (val x + 3))
    linarith only [k1, k2, k3, p3, r3, g5, q2, n2, p4, r1a, sz, t0, t1, S1, pv0]
  · have a1 := abs_sub (psi (val x + 3)) (1 / val x + 1 / (1 + val x) + 1 / (2 + val x))
    have a2 := abs_add_le (1 / val x + 1 / (1 + val x)) (1 / (2 + val x))
    have a3 := abs_add_le (1 / val x) (1 / (1 + val x))
    rw [← e] at a1
    have s : sizeP (val x) = |1 / val x| + |1 / (1 + val x)| + |1 / (2 + val x)| := by
      unfold sizeP; rw [abs_div, abs_div, abs_div, abs_one]
    linarith only [a1, a2, a3, s, r5, p6, B3, B2]

/-- **`1 ≤ x < 16`.** -/
theorem sum_ge (m : Mode) (b : Bool) {T : List (BitVec 64)} (hT : RowsAny T) {x : Binary64} (fx : Fin64 x) (h1 : 1 ≤ val x)
    (h2 : val x < 16) (hg : geOne x = true) (h7 : rowR (ad m x (d64 0)) ≠ 0x70#32) :
    Fin64 (sumM m b T x).1 ∧ Fin64 (sumM m b T x).2 ∧
      |val (sumM m b T x).1 + val (sumM m b T x).2 - psi (val x)| ≤ 31 / 32 / 2 ^ 54 * |psi (val x)| ∧
      |val (sumM m b T x).2| ≤ 1 / 2 ^ 45 ∧ |psi (val x)| ≤ 2 ^ 993 := by
  obtain ⟨f0, v0⟩ := w0_spec
  have gx := onGrid_val fx
  have xb : |val x| ≤ 2 ^ (1023 : ℤ) := by rw [abs_of_pos (by linarith only [h1])]; linarith only [h2, big]
  obtain ⟨fy, vy⟩ := addM_exact m fx f0 (by rw [v0, add_zero]; exact xb) (by rw [v0, add_zero]; exact gx)
  rw [v0, add_zero] at vy
  have ye : ad m x (d64 0) = x := Mathri.Special.F64.eq_of_val vy (by linarith only [h1])
  rw [ye] at h7
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t1 : (1 : ℝ) / 2 ^ 997 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have tt : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨c, fc, vc, hc, c1, -, H⟩ := cellM_spec m hT fx h1 h2 h7
  have hc' := abs_le.1 hc
  obtain ⟨fo, vo⟩ := subM_exact m fc f0 (by rw [v0, sub_zero, vc, abs_of_pos (by linarith only [c1])]; linarith only [hc'.1, h2, big])
    (by rw [v0, sub_zero]; exact onGrid_val fc)
  rw [vc, v0, sub_zero] at vo
  have gz : OnGrid (val x - c) := by
    have := sterbenz gx (vc ▸ onGrid_val fc) (by linarith only [hc'.2, c1]) (by linarith only [hc'.1, c1])
    rw [← this]; exact Mathri.F64.onGrid_roundAt _
  obtain ⟨fz, vz⟩ := subM_exact m fx fo (by rw [vo]; refine hc.trans ?_; linarith only [hc'.1, h2, big]) (by rw [vo]; exact gz)
  rw [vo] at vz
  obtain ⟨mm, hm⟩ := exists_int_of_le gx 0 (by rw [abs_of_pos (by linarith only [h1])]; norm_num; exact h1)
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fc) 0 (by rw [vc, abs_of_pos (by linarith only [c1])]; norm_num; exact c1)
  rw [vc] at hn
  obtain ⟨r1, r2, -, r4, r5, r6⟩ := H _ fz ⟨(mm - n) * 2 ^ 60, by rw [vz, hm, hn]; push_cast; norm_num; ring⟩
    (by rw [vz, add_sub_cancel, sub_self, abs_zero]; positivity)
  rw [vz, add_sub_cancel] at r5 r6
  have er : rowM m T x (d64 0) = dKM m T x (ExecFloat.Binary.sub x (ExecFloat.Binary.sub (dW T x 12) (d64 0) m) m) := by
    unfold rowM; rw [ye]
  rw [← er] at r1 r2 r4 r5
  unfold sumM
  rw [hg]
  simp only [ite_true]
  set r := rowM m T x (d64 0)
  set V := |psi (val x)| with hV
  have hV16 : V ≤ 2 ^ 63 := psi_le16 h1 h2
  have r1a : |val r.1| ≤ 2 * V + 1 / 2 ^ 50 := by
    have a1 := abs_sub (val r.1 + val r.2 - psi (val x)) (val r.2 - psi (val x))
    have a2 := abs_sub (val r.2) (psi (val x))
    rw [show val r.1 + val r.2 - psi (val x) - (val r.2 - psi (val x)) = val r.1 by ring] at a1
    linarith only [a1, a2, r5, r4, r6, hV]
  have r1b : 1 / 2 ^ 20 ≤ |val r.1| := by
    have a1 := abs_sub (val r.1) (val r.1 + val r.2 - psi (val x) - val r.2)
    have a2 := abs_sub (val r.1 + val r.2 - psi (val x)) (val r.2)
    rw [show val r.1 - (val r.1 + val r.2 - psi (val x) - val r.2) = psi (val x) by ring] at a1
    linarith only [a1, a2, r5, r4, r6, hV]
  have B : (2 : ℝ) ^ 70 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have B' : (2 : ℝ) ^ 63 ≤ 2 ^ 993 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g1, g2, g3, g4, g5⟩ := t2sM_spec m f0 r1 (by rw [v0, abs_zero]; positivity) (by linarith only [r1a, hV16, B])
    (.inr (tt.trans r1b))
  rw [v0, abs_zero, zero_add] at g4
  rw [v0, abs_zero, zero_add, zero_add] at g5
  set t := t2sM m (d64 0) r.1
  obtain ⟨n1, n2, n3⟩ := ad_err m f0 r2 (A := 0) (by rw [v0, abs_zero]) r4 (by linarith only [B])
  rw [v0, zero_add] at n2
  have hV0 : V ≤ 3 := psi_bd h1 h2.le
  obtain ⟨q1, q2, q3⟩ := ad_err m g2 n1 g4 n3 (by linarith only [r1a, hV0, B, t0, t1])
  refine ⟨g1, q1, ?_, by linarith only [q3, r1a, hV0, t0, t1], hV16.trans B'⟩
  rw [show ∀ F : ℝ, val t.1 + F - psi (val x) = (val r.1 + val r.2 - psi (val x)) + (val t.1 + val t.2 - val r.1) +
      (F - (val t.2 + val (ad m (d64 0) r.2))) + (val (ad m (d64 0) r.2) - val r.2) from fun F => by ring]
  refine (abs_add_le _ _).trans ?_
  set F := ad m t.2 (ad m (d64 0) r.2)
  have k1 := abs_add_le ((val r.1 + val r.2 - psi (val x)) + (val t.1 + val t.2 - val r.1)) (val F - (val t.2 + val (ad m (d64 0) r.2)))
  have k2 := abs_add_le (val r.1 + val r.2 - psi (val x)) (val t.1 + val t.2 - val r.1)
  linarith only [k1, k2, r5, r6, g5, q2, n2, r1a, hV0, t0, t1]

end Mathri.Special.Digamma.F64.AnyMode
