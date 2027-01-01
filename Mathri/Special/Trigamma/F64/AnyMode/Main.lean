/-
The pair of `ψ₁(x)` in any rounding mode (`Mathri.Special.Trigamma.F64.AnyMode.Fn`): `invSqM_spec` for `1/x²`, `sum_lt` for
`x < 1`, `sum_ge` above.
-/
module

public import Mathri.Special.Trigamma.F64.AnyMode.Row
public import Mathri.Special.Digamma.F64.AnyMode.Poles
import Mathri.Special.Trigamma.F64.Parts
import Mathri.Special.Trigamma.Real
import Mathri.Special.F64.ShiftIdx
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Exact
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Special.Trigamma.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Digamma.F64 (rowR dW)
open Mathri.Special.Digamma.F64.AnyMode

set_option exponentiation.threshold 2000

private theorem big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by norm_num

/-- **`1/x²`.** -/
theorem invSqM_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 480 ≤ val x) (h1 : val x ≤ 1) :
    Fin64 (invSqM m x).1 ∧ Fin64 (invSqM m x).2 ∧
      |val (invSqM m x).1 + val (invSqM m x).2 - 1 / val x ^ 2| ≤ 1 / val x ^ 2 / 2 ^ 96 ∧
      |val (invSqM m x).2| ≤ 1 / val x ^ 2 / 2 ^ 48 ∧ |val (invSqM m x).1| ≤ 11 / 10 * (1 / val x ^ 2) := by
  obtain ⟨fn, vn⟩ := wN1_spec
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have e0 := eta_le2
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 / val x := ⟨_, rfl⟩
  have Qx : Q * val x = 1 := by rw [hQ]; field_simp
  have Q1 : 1 ≤ Q := by rw [hQ, le_div_iff₀ x0]; linarith only [h1]
  have Q2 : Q ≤ 2 ^ 480 := by rw [hQ, div_le_iff₀ x0]; rw [div_le_iff₀ (by positivity)] at h0; linarith only [h0]
  have eA : 1 / val x ^ 2 = Q * Q := by rw [hQ]; field_simp
  have eq0 : val (d64 wN1) / val x = -Q := by rw [vn, hQ]; ring
  have b480 : (2 : ℝ) ^ 480 ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨fq, eq⟩ := divM_err m fn fx x0.ne' (by rw [eq0, abs_neg, abs_of_pos (by linarith only [Q1])]; linarith only [Q2, b480])
  rw [eq0, abs_neg, abs_of_pos (by linarith only [Q1] : 0 < Q), u2_eq, sub_neg_eq_add] at eq
  rw [eA]
  unfold invSqM
  dsimp only
  set q := ExecFloat.Binary.div (d64 wN1) x m
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = val q * val x + 1 := ⟨_, rfl⟩
  have qe : val q = -(Q * (1 - δ)) := by rw [hδ, show -(Q * (1 - (val q * val x + 1))) = val q * (Q * val x) by ring, Qx, mul_one]
  have dd : |δ| ≤ 11 / 10 / 2 ^ 52 := by
    have : δ = (val q + Q) * val x := by rw [hδ, add_mul, Qx]
    rw [this, abs_mul, abs_of_pos x0]
    have m1 := mul_le_mul_of_nonneg_right eq x0.le
    have m2 := mul_le_mul_of_nonneg_right (e0.trans t0) x0.le
    linarith only [m1, m2, Qx, h1]
  have d' := abs_le.1 dd
  have qa : |val q| = Q * (1 - δ) := by
    rw [qe, abs_neg, abs_of_nonneg (mul_nonneg (by linarith only [Q1]) (by linarith only [d'.2]))]
  have qu : |val q| ≤ 101 / 100 * Q := by
    have := mul_le_mul_of_nonneg_left (show 1 - δ ≤ 101 / 100 by linarith only [d'.1]) (show 0 ≤ Q by linarith only [Q1])
    rw [qa]; linarith only [this]
  have ql : 1 / 2 ≤ |val q| := by
    have := mul_le_mul Q1 (show 1 / 2 ≤ 1 - δ by linarith only [d'.2]) (by norm_num) (by linarith only [Q1])
    rw [qa]; linarith only [this]
  have b500 : (101 : ℝ) / 100 * 2 ^ 480 ≤ 2 ^ (500 : ℤ) := by norm_num
  have l484 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 480 := by
    rw [show (1 : ℝ) / 2 ^ 480 = 2 ^ (-480 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have l484' : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 := by
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ub := qu.trans ((mul_le_mul_of_nonneg_left Q2 (by norm_num : (0 : ℝ) ≤ 101 / 100)).trans b500)
  have one5 : (1 : ℝ) ≤ 2 ^ (500 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨fr, er⟩ := resM_spec m false fq fx (by rw [← hδ]; exact dd.trans (by norm_num))
    (fun _ => ⟨l484'.trans ql, ub⟩)
    (fun _ => by rw [abs_of_pos x0]; exact ⟨l484.trans h0, h1.trans one5⟩)
  rw [← hδ] at er
  obtain ⟨fh, fe, ve⟩ := dkPM_spec m fq fq (.inr (l484'.trans ql)) ub (.inr (l484'.trans ql)) ub
  set r := resM m false q x
  obtain ⟨A, hA⟩ : ∃ A, A = Q * Q := ⟨_, rfl⟩
  rw [← hA]
  have A1 : 1 ≤ A := by rw [hA]; exact one_le_mul_of_one_le_of_one_le Q1 Q1
  have A2 : A ≤ 2 ^ 960 := by
    rw [hA]; exact (mul_le_mul Q2 Q2 (by linarith only [Q1]) (by positivity)).trans (le_of_eq (by rw [← pow_add]))
  have qq : val q * val q = A * ((1 - δ) * (1 - δ)) := by rw [qe, hA]; ring
  have dl : δ * δ ≤ 5 / 4 / 2 ^ 104 := by
    have := mul_le_mul dd dd (abs_nonneg _) (by positivity); rw [abs_mul_abs_self] at this; linarith only [this]
  have dl0 := mul_self_nonneg δ
  have b960 : (4 : ℝ) * 2 ^ 960 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have q2 : |val q * val q| ≤ 101 / 100 * A := by
    rw [qq, abs_mul, abs_of_pos (by linarith only [A1] : 0 < A), mul_comm (101 / 100 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [A1])
    rw [abs_le]; constructor <;> linarith only [d'.1, d'.2, dl, dl0]
  obtain ⟨-, eh⟩ := mulM_err m fq fq (by linarith only [q2, A2, b960])
  rw [u2_eq] at eh
  set h := ExecFloat.Binary.mul q q m with hh
  set e := dkPM m q q h
  have hhA : |val h - val q * val q| ≤ 103 / 100 / 2 ^ 52 * A := by linarith only [eh, q2, e0, t0, A1]
  have ha : |val h| ≤ 102 / 100 * A := by have := abs_le_of_sub hhA; linarith only [this, q2, A1]
  have ea : |val e| ≤ 103 / 100 / 2 ^ 52 * A := by rw [ve, abs_sub_comm]; exact hhA
  have ra : |val r| ≤ 12 / 10 / 2 ^ 52 := by have := abs_le_of_sub er; linarith only [this, dd, t0]
  obtain ⟨fd, ed, da⟩ := ad_err m fr fr ra ra (le_trans (by norm_num) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 1000))
  set d := ad m r r
  have da' : |val d| ≤ 5 / 2 / 2 ^ 52 := by linarith only [da, t0]
  have d2 : |val d - 2 * δ| ≤ 5 / 2 ^ 104 := by
    have k := abs_add_le (val d - (val r + val r)) (2 * (val r - δ))
    rw [show val d - (val r + val r) + 2 * (val r - δ) = val d - 2 * δ by ring, abs_mul, abs_two] at k
    linarith only [k, ed, er, dd, t0]
  have dh : |val d * val h| ≤ 26 / 10 / 2 ^ 52 * A := by
    rw [abs_mul]
    have := mul_le_mul da' ha (abs_nonneg _) (by positivity)
    linarith only [this, A1]
  obtain ⟨fp, ep⟩ := mulM_err m fd fh (by linarith only [dh, A2, A1, b960])
  rw [u2_eq] at ep
  set p := ExecFloat.Binary.mul d h m
  have pa : |val p| ≤ 27 / 10 / 2 ^ 52 * A := by have := abs_le_of_sub ep; linarith only [this, dh, e0, t0, A1]
  have b1000 : (4 : ℝ) * 2 ^ 960 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨fl, el, la⟩ := ad_err m fe fp ea pa (by linarith only [A2, A1, b1000])
  refine ⟨fh, fl, ?_, by linarith only [la, t0, A1], by linarith only [ha, A1]⟩
  set l := ad m e p
  have i1 : |(val d - 2 * δ) * val h| ≤ 6 / 2 ^ 104 * A := by
    rw [abs_mul]; have := mul_le_mul d2 ha (abs_nonneg _) (by positivity); linarith only [this, A1]
  have i2 : |2 * δ * (val h - val q * val q)| ≤ 3 / 2 ^ 104 * A := by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul (mul_le_mul_of_nonneg_left dd (by norm_num : (0 : ℝ) ≤ 2)) hhA (abs_nonneg _) (by positivity)
    linarith only [this, A1]
  have i3 : |val q * val q * (1 + 2 * δ) - A| ≤ 5 / 2 ^ 104 * A := by
    rw [show val q * val q * (1 + 2 * δ) - A = A * (δ * δ * (2 * δ - 3)) by rw [qq]; ring, abs_mul, abs_of_pos (by linarith only [A1] : 0 < A), mul_comm _ A]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [A1])
    rw [abs_mul, abs_of_nonneg dl0]
    have : |2 * δ - 3| ≤ 4 := by rw [abs_le]; constructor <;> linarith only [d'.1, d'.2]
    have := mul_le_mul dl this (abs_nonneg _) (by positivity)
    linarith only [this]
  rw [show val h + val l - A = (val l - (val e + val p)) + (val p - val d * val h) + (val d - 2 * δ) * val h +
    2 * δ * (val h - val q * val q) + (val q * val q * (1 + 2 * δ) - A) by rw [ve]; ring]
  have k1 := abs_add_le ((val l - (val e + val p)) + (val p - val d * val h) + (val d - 2 * δ) * val h + 2 * δ * (val h - val q * val q))
    (val q * val q * (1 + 2 * δ) - A)
  have k2 := abs_add_le ((val l - (val e + val p)) + (val p - val d * val h) + (val d - 2 * δ) * val h) (2 * δ * (val h - val q * val q))
  have k3 := abs_add_le ((val l - (val e + val p)) + (val p - val d * val h)) ((val d - 2 * δ) * val h)
  have k4 := abs_add_le (val l - (val e + val p)) (val p - val d * val h)
  linarith only [k1, k2, k3, k4, i1, i2, i3, el, ep, dh, e0, t0, A1]

/-- A move of the argument. -/
private theorem psi1_mv {t h : ℝ} (ht : 1 ≤ t) (hh : |h| ≤ t / 30 / 2 ^ 52) : |psi1 (t + h) - psi1 t| ≤ 27 / 50 / 2 ^ 54 * psi1 t := by
  have t0 : 0 < t := by linarith only [ht]
  have k := abs_psi1_expand_le t0 hh (by linarith only [ht]) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, zero_add, one_mul, mul_one, pow_one,
    Nat.cast_one] at k
  rw [← psi1_hz] at k
  have s3 := Mathri.Real.summable_hz (k := 1 + 2) (by norm_num) t0
  have s2 := Mathri.Real.summable_hz (k := 2) (by norm_num) t0
  have h32 : t * Mathri.Real.hz (1 + 2) t ≤ psi1 t := by
    rw [psi1_hz]
    unfold Mathri.Real.hz
    rw [← tsum_mul_left]
    refine (s3.mul_left t).tsum_le_tsum (fun m => ?_) s2
    have m0 := Nat.cast_nonneg (α := ℝ) m
    have p : 0 < t + m := by linarith only [t0, m0]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ (t + m) 2, one_mul, mul_comm t]
    exact mul_le_mul_of_nonneg_left (by linarith only [m0]) (by positivity)
  refine k.trans ?_
  have n3 := Mathri.Real.hz_nonneg (1 + 2) t0
  have := mul_le_mul_of_nonneg_right hh (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * (1 + 1)) n3)
  refine this.trans ?_
  have p := psi1_pos' t0
  rw [show t / 30 / 2 ^ 52 * (2 * (1 + 1) * Mathri.Real.hz (1 + 2) t) = 4 / 30 / 2 ^ 52 * (t * Mathri.Real.hz (1 + 2) t) by ring]
  linarith only [mul_le_mul_of_nonneg_left h32 (show (0 : ℝ) ≤ 4 / 30 / 2 ^ 52 by positivity), p]

/-- The row of `x + 1`, for `0 < x < 1`. -/
private theorem row_lt (m : Mode) {T : List (BitVec 64)} (hT : RowsAny T) {x : Binary64} (fx : Fin64 x) (h1 : 0 < val x)
    (h2 : val x < 1) :
    Fin64 (rowM m T x (d64 w1)).1 ∧ Fin64 (rowM m T x (d64 w1)).2 ∧
      |val (rowM m T x (d64 w1)).1 + val (rowM m T x (d64 w1)).2 - psi1 (val x + 1)| ≤ 3 / 2 / 2 ^ 54 * psi1 (val x + 1) ∧
      |val (rowM m T x (d64 w1)).2| ≤ 1 / 2 ^ 48 := by
  obtain ⟨f3, v3⟩ := w1_spec
  have e0 := eta_le2
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fy, ey⟩ := addM_err m fx f3 (by rw [v3, abs_of_pos (by linarith only [h1])]; linarith only [h2, big])
  obtain ⟨-, vy⟩ := addM_spec m fx f3 (by rw [v3, abs_of_pos (by linarith only [h1])]; linarith only [h2, big])
  rw [v3, u2_eq, abs_of_pos (by linarith only [h1] : 0 < val x + 1)] at ey
  rw [v3] at vy
  have y1 : 1 ≤ val (ad m x (d64 w1)) := by
    have := Model.roundAt_mono fmt (show 1 ≤ val x + 1 by linarith only [h1]) m
    rw [roundAtM_of_onGrid m (w1_spec.2 ▸ onGrid_val w1_spec.1)] at this
    rw [show val (ad m x (d64 w1)) = _ from vy]; exact this
  unfold rowM
  have ey' := abs_le.1 ey
  obtain ⟨c, fc, vc, hc, c1, c3, H⟩ := cellM_spec m hT fy y1 (by linarith only [ey'.2, e0, t0, h1, h2])
  change |val (ExecFloat.Binary.add x (d64 w1) m) - c| ≤ _ at hc
  have hc' := abs_le.1 hc
  set y := ad m x (d64 w1)
  have c4 : c ≤ 3 := by linarith only [hc'.1, ey'.2, e0, t0, h1, h2]
  -- `c - 1`, exact
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fc) 0 (by rw [vc, abs_of_pos (by linarith only [c1])]; norm_num; exact c1)
  rw [vc] at hn
  norm_num at hn
  have gn : c - 1 = ((n - 2 ^ 52 : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by rw [hn]; push_cast; norm_num; ring
  have nb : |(n - 2 ^ 52 : ℤ)| ≤ 2 ^ 53 := by
    have : |((n - 2 ^ 52 : ℤ) : ℝ)| ≤ 2 ^ 53 := by
      have a1 : ((n - 2 ^ 52 : ℤ) : ℝ) = (c - 1) * 2 ^ 52 := by rw [hn]; push_cast; ring
      rw [a1, abs_le]; constructor <;> linarith only [c1, c4]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  obtain ⟨fo, vo⟩ := subM_exact m fc f3 (by
    rw [vc, v3]; refine le_trans ?_ big; rw [abs_le]; constructor <;> norm_num <;> linarith only [c1, c4])
    (by rw [vc, v3, gn]; exact onGrid_of_int_le _ _ nb (by norm_num))
  rw [vc, v3] at vo
  have d1 : |val x - (c - 1)| ≤ c / 32 + 1 / 2 ^ 49 := by
    rw [abs_le]; constructor <;> linarith only [hc'.1, hc'.2, ey'.1, ey'.2, e0, t0, h1, h2]
  obtain ⟨fz, ez⟩ := subM_err m fx fo (by rw [vo]; linarith only [d1, c4, big])
  obtain ⟨-, vz⟩ := subM_spec m fx fo (by rw [vo]; linarith only [d1, c4, big])
  rw [vo, u2_eq] at ez
  rw [vo] at vz
  set z := sb m x (sb m (dW T y 12) (d64 w1)) with hz
  change |val z - (val x - (c - 1))| ≤ _ at ez
  -- `z` is a multiple of `2^-112`
  have hzg : ∃ k : ℤ, val z * 2 ^ 112 = k := by
    rcases le_or_gt (1 / 2 ^ 60) |val z| with h | h
    · obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fz) (-60) (by norm_num at h ⊢; exact h)
      exact ⟨k, by rw [hk, mul_assoc]; norm_num⟩
    · have n0 : (n - 2 ^ 52 : ℤ) ≠ 0 := by
        intro h0; rw [h0, Int.cast_zero, zero_mul] at gn; exact c3 (by linarith only [gn])
      have cl : 1 / 2 ^ 52 ≤ |c - 1| := by
        rw [gn, abs_mul, ← Int.cast_abs]
        have : (1 : ℝ) ≤ ((|n - 2 ^ 52| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs n0
        norm_num at this ⊢; linarith only [this]
      have dz : |val x - (c - 1)| ≤ 1 / 2 ^ 59 := by
        have := abs_sub_abs_le_abs_sub (val x - (c - 1)) (val z)
        rw [abs_sub_comm (val x - (c - 1)) (val z)] at this
        linarith only [this, ez, h, d1, c4, e0, t0]
      have xl : 1 / 2 ^ 60 ≤ |val x| := by
        have := abs_sub_abs_le_abs_sub (c - 1) (val x)
        rw [abs_sub_comm (c - 1) (val x)] at this
        linarith only [this, dz, cl]
      obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fx) (-60) (by norm_num at xl ⊢; exact xl)
      have e1 : val x - (c - 1) = ((k - (n - 2 ^ 52) * 2 ^ 60 : ℤ) : ℝ) * 2 ^ (-112 : ℤ) := by
        have p52 : (2 : ℝ) ^ (-52 : ℤ) = 2 ^ 60 * 2 ^ (-112 : ℤ) := by norm_num
        rw [gn, hk, p52, show (-60 - 52 : ℤ) = -112 from rfl]
        generalize (2 : ℝ) ^ (-112 : ℤ) = Z
        push_cast; ring
      have g : OnGrid (val x - (c - 1)) := by
        rw [e1]
        refine onGrid_of_int_le _ _ ?_ (by norm_num)
        have : |((k - (n - 2 ^ 52) * 2 ^ 60 : ℤ) : ℝ)| ≤ 2 ^ 53 := by
          have a1 : ((k - (n - 2 ^ 52) * 2 ^ 60 : ℤ) : ℝ) = (val x - (c - 1)) * 2 ^ 112 := by rw [e1, mul_assoc]; norm_num
          rw [a1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 112)]
          linarith only [dz]
        rw [← Int.cast_abs] at this; exact_mod_cast this
      exact ⟨k - (n - 2 ^ 52) * 2 ^ 60, by rw [show val z = _ from vz, roundAtM_of_onGrid m g, e1, mul_assoc]; norm_num⟩
  have hh : |c + val z - (val x + 1)| ≤ (val x + 1) / 30 / 2 ^ 52 := by
    rw [show c + val z - (val x + 1) = val z - (val x - (c - 1)) by ring]
    linarith only [ez, d1, hc'.1, ey'.2, e0, t0, h1, h2]
  have hh' := abs_le.1 hh
  obtain ⟨k1, k2, k4, k3, -⟩ := H z fz hzg (by
    rw [abs_le]; constructor <;> linarith only [hh'.1, hh'.2, ey'.1, ey'.2, e0, t0, h1, h2])
  refine ⟨k1, k2, ?_, k4⟩
  have mv := psi1_mv (t := val x + 1) (by linarith only [h1]) hh
  rw [add_sub_cancel] at mv
  have := abs_add_le (val (dKM m T y z).1 + val (dKM m T y z).2 - psi1 (c + val z)) (psi1 (c + val z) - psi1 (val x + 1))
  rw [sub_add_sub_cancel] at this
  have p := psi1_pos' (t := val x + 1) (by linarith only [h1])
  exact this.trans (by linarith only [k3, mv, (abs_le.1 mv).2, p])

/-- **`x < 1`.** -/
theorem sum_lt (m : Mode) {T : List (BitVec 64)} (hT : RowsAny T) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 480 ≤ val x)
    (h2 : val x < 1) (hg : geOne x = false) :
    Fin64 (sumM m T x).1 ∧ Fin64 (sumM m T x).2 ∧
      |val (sumM m T x).1 + val (sumM m T x).2 - psi1 (val x)| ≤ 31 / 32 / 2 ^ 54 * psi1 (val x) ∧
      |val (sumM m T x).2| ≤ psi1 (val x) / 2 ^ 44 ∧ 1 ≤ psi1 (val x) ∧ psi1 (val x) ≤ 2 ^ 962 := by
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  obtain ⟨r1, r2, r3, r4⟩ := row_lt m hT fx x0 h2
  obtain ⟨p1, p2, p3, p4, p5⟩ := invSqM_spec m fx h0 h2.le
  have t1 : (1 : ℝ) / 2 ^ 997 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have tt : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hst := psi1_step x0
  have hP := psi1_le' (t := val x + 1) (by linarith only [x0])
  have hP0 := psi1_pos' (t := val x + 1) (by linarith only [x0])
  have V1 : 1 ≤ 1 / val x ^ 2 := by rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ x0.le h2.le
  have V2 : 1 / val x ^ 2 ≤ 2 ^ 960 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) h0 2
    have k := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 ^ 960 by positivity)
    refine le_trans (le_of_eq ?_) k
    rw [one_div, inv_pow, ← pow_mul]; exact (mul_inv_cancel₀ (by positivity)).symm
  have hP1 : psi1 (val x + 1) ≤ 2 := by
    have a1 : 1 / (val x + 1) ≤ 1 := by rw [div_le_one (by linarith only [x0])]; linarith only [x0]
    have a2 : 1 / (val x + 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith only [x0])
    linarith only [hP, a1, a2]
  have hR : psi1 (val x + 1) ≤ 4 / 5 * (1 / val x ^ 2) := by
    refine hP.trans ?_
    have e : 4 / 5 * (1 / val x ^ 2) - (1 / (val x + 1) + 1 / (val x + 1) ^ 2) =
        (4 + 8 * val x - 6 * val x ^ 2 - 5 * val x ^ 3) / (5 * (val x ^ 2 * (val x + 1) ^ 2)) := by field_simp; ring
    have x2 : val x ^ 2 ≤ val x := by
      have := mul_le_mul_of_nonneg_left h2.le x0.le; linarith only [this]
    have x3 : val x ^ 3 ≤ val x := by
      have := mul_le_mul_of_nonneg_left (x2.trans h2.le) x0.le; linarith only [this]
    have : 0 ≤ 4 / 5 * (1 / val x ^ 2) - (1 / (val x + 1) + 1 / (val x + 1) ^ 2) := by
      rw [e]; exact div_nonneg (by linarith only [x2, x3, h2]) (by positivity)
    linarith only [this]
  unfold sumM
  rw [hg]
  simp only [Bool.false_eq_true, ite_false]
  rw [hst]
  set r := rowM m T x (d64 w1)
  set p := invSqM m x
  set A := 1 / val x ^ 2
  set B := psi1 (val x + 1)
  have r1a : |val r.1| ≤ 3 := by
    have a1 := abs_sub (val r.1 + val r.2 - B) (val r.2 - B)
    have a2 := abs_sub (val r.2) B
    rw [show val r.1 + val r.2 - B - (val r.2 - B) = val r.1 by ring] at a1
    rw [abs_of_pos hP0] at a2
    linarith only [a1, a2, r3, r4, hP1, hP0]
  have p1b : 1 / 2 ^ 2 ≤ |val p.1| := by
    have a1 := abs_sub (val p.1) (val p.1 + val p.2 - A - val p.2)
    have a2 := abs_sub (val p.1 + val p.2 - A) (val p.2)
    rw [show val p.1 - (val p.1 + val p.2 - A - val p.2) = A by ring, abs_of_pos (by linarith only [V1] : 0 < A)] at a1
    linarith only [a1, a2, p3, p4, V1]
  have B1 : (2 : ℝ) * 2 ^ 960 ≤ 2 ^ 1000 := by norm_num
  have B3 : (3 : ℝ) ≤ 2 ^ 960 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (show 2 ≤ 960 by norm_num))
  have B4 : (4 : ℝ) * 2 ^ 960 = 2 ^ 962 := by norm_num
  obtain ⟨g1, g2, g3, g4, g5⟩ := t2sM_spec m p1 r1 (by linarith only [p5, V2, B1]) (by linarith only [r1a, B1, B3])
    (.inl (tt.trans p1b))
  set t := t2sM m p.1 r.1
  have tA : |val t.2| ≤ (11 / 10 * A + 4) / 2 ^ 48 := by linarith only [g4, p5, r1a, t1, V1]
  obtain ⟨n1, n2, n3⟩ := ad_err m p2 r2 p4 r4 (by linarith only [V2, B1, B3, V1])
  obtain ⟨q1, q2, q3⟩ := ad_err m g2 n1 tA n3 (by linarith only [V2, B1, B3, V1, t0])
  refine ⟨g1, q1, ?_, by linarith only [q3, t0, V1, hP0], by linarith only [V1, hP0], by linarith only [V2, hP1, B3, B4]⟩
  rw [show ∀ F : ℝ, val t.1 + F - (A + B) = (val p.1 + val p.2 - A) + (val r.1 + val r.2 - B) + (val t.1 + val t.2 - (val p.1 + val r.1)) +
      (F - (val t.2 + val (ad m p.2 r.2))) + (val (ad m p.2 r.2) - (val p.2 + val r.2)) from fun F => by ring]
  refine (abs_add_le _ _).trans ?_
  set F := ad m t.2 (ad m p.2 r.2)
  have k1 := abs_add_le ((val p.1 + val p.2 - A) + (val r.1 + val r.2 - B) + (val t.1 + val t.2 - (val p.1 + val r.1)))
    (val F - (val t.2 + val (ad m p.2 r.2)))
  have k2 := abs_add_le ((val p.1 + val p.2 - A) + (val r.1 + val r.2 - B)) (val t.1 + val t.2 - (val p.1 + val r.1))
  have k3 := abs_add_le (val p.1 + val p.2 - A) (val r.1 + val r.2 - B)
  linarith only [k1, k2, k3, p3, r3, g5, q2, n2, p5, r1a, hR, t0, t1, V1, hP0]

/-- **`1 ≤ x < 16`.** -/
theorem sum_ge (m : Mode) {T : List (BitVec 64)} (hT : RowsAny T) {x : Binary64} (fx : Fin64 x) (h1 : 1 ≤ val x)
    (h2 : val x < 16) (hg : geOne x = true) :
    Fin64 (sumM m T x).1 ∧ Fin64 (sumM m T x).2 ∧
      |val (sumM m T x).1 + val (sumM m T x).2 - psi1 (val x)| ≤ 31 / 32 / 2 ^ 54 * psi1 (val x) ∧
      |val (sumM m T x).2| ≤ 1 / 2 ^ 44 ∧ 1 / 2 ^ 12 ≤ psi1 (val x) ∧ psi1 (val x) ≤ 2 := by
  obtain ⟨f0, v0⟩ := w0_spec
  have gx := onGrid_val fx
  have xb : |val x| ≤ 2 ^ (1023 : ℤ) := by rw [abs_of_pos (by linarith only [h1])]; linarith only [h2, big]
  obtain ⟨fy, vy⟩ := addM_exact m fx f0 (by rw [v0, add_zero]; exact xb) (by rw [v0, add_zero]; exact gx)
  rw [v0, add_zero] at vy
  have ye : ad m x (d64 0) = x := Mathri.Special.F64.eq_of_val vy (by linarith only [h1])
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t1 : (1 : ℝ) / 2 ^ 997 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have tt : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨c, fc, vc, hc, c1, -, H⟩ := cellM_spec m hT fx h1 h2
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
  obtain ⟨r1, r2, r4, r5, r6⟩ := H _ fz ⟨(mm - n) * 2 ^ 60, by rw [vz, hm, hn]; push_cast; norm_num; ring⟩
    (by rw [vz, add_sub_cancel, sub_self, abs_zero]; positivity)
  rw [vz, add_sub_cancel] at r5 r6
  have er : rowM m T x (d64 0) = dKM m T x (ExecFloat.Binary.sub x (ExecFloat.Binary.sub (dW T x 12) (d64 0) m) m) := by
    unfold rowM; rw [ye]
  rw [← er] at r1 r2 r4 r5
  unfold sumM
  rw [hg]
  simp only [ite_true]
  set r := rowM m T x (d64 0)
  have av : |psi1 (val x)| = psi1 (val x) := abs_of_pos (psi1_pos' (by linarith only [h1]))
  have hV0 : psi1 (val x) ≤ 2 := by
    refine (psi1_le' h1).trans ?_
    have a1 : 1 / val x ≤ 1 := by rw [div_le_one (by linarith only [h1])]; exact h1
    have a2 : 1 / val x ^ 2 ≤ 1 := by rw [div_le_one (by have := h1; positivity)]; exact one_le_pow₀ h1
    linarith only [a1, a2]
  set V := psi1 (val x)
  have r1a : |val r.1| ≤ 2 * V + 1 / 2 ^ 48 := by
    have a1 := abs_sub (val r.1 + val r.2 - V) (val r.2 - V)
    have a2 := abs_sub (val r.2) (V)
    rw [show val r.1 + val r.2 - V - (val r.2 - V) = val r.1 by ring] at a1
    rw [av] at a2
    linarith only [a1, a2, r5, r4, r6]
  have r1b : 1 / 2 ^ 20 ≤ |val r.1| := by
    have a1 := abs_sub (val r.1) (val r.1 + val r.2 - V - val r.2)
    have a2 := abs_sub (val r.1 + val r.2 - V) (val r.2)
    rw [show val r.1 - (val r.1 + val r.2 - V - val r.2) = V by ring] at a1
    rw [av] at a1
    linarith only [a1, a2, r5, r4, r6]
  have B : (2 : ℝ) ^ 70 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g1, g2, g3, g4, g5⟩ := t2sM_spec m f0 r1 (by rw [v0, abs_zero]; positivity) (by linarith only [r1a, hV0, B])
    (.inr (tt.trans r1b))
  rw [v0, abs_zero, zero_add] at g4
  rw [v0, abs_zero, zero_add, zero_add] at g5
  set t := t2sM m (d64 0) r.1
  obtain ⟨n1, n2, n3⟩ := ad_err m f0 r2 (A := 0) (by rw [v0, abs_zero]) r4 (by linarith only [B])
  rw [v0, zero_add] at n2
  obtain ⟨q1, q2, q3⟩ := ad_err m g2 n1 g4 n3 (by linarith only [r1a, hV0, B, t0, t1])
  refine ⟨g1, q1, ?_, by linarith only [q3, r1a, hV0, t0, t1], r6, hV0⟩
  rw [show ∀ F : ℝ, val t.1 + F - V = (val r.1 + val r.2 - V) + (val t.1 + val t.2 - val r.1) +
      (F - (val t.2 + val (ad m (d64 0) r.2))) + (val (ad m (d64 0) r.2) - val r.2) from fun F => by ring]
  refine (abs_add_le _ _).trans ?_
  set F := ad m t.2 (ad m (d64 0) r.2)
  have k1 := abs_add_le ((val r.1 + val r.2 - V) + (val t.1 + val t.2 - val r.1)) (val F - (val t.2 + val (ad m (d64 0) r.2)))
  have k2 := abs_add_le (val r.1 + val r.2 - V) (val t.1 + val t.2 - val r.1)
  linarith only [k1, k2, r5, r6, g5, q2, n2, r1a, hV0, t0, t1]

end Mathri.Special.Trigamma.F64.AnyMode
