/-
A product for small exp2m1 and exp10m1 inputs. Use the binary64 number
immediately below the logarithm. An absolute error bound on exp(t)-1-t
puts the exact product strictly below the magnitude of the answer.
-/
module

public import Mathri.F64.RaisedMul
public import Mathri.Expm1.F64.AnyMode.NoFma.BaseSpec
public import Mathri.F64.Quick
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Directed
import Mathri.F64.Bits
import Mathri.F64.ModeDD
import Mathri.F64.Class
import Mathri.F64.Special
import Mathri.Promise

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- Bounds on the gap L − c and on the argument x for each coefficient. -/
structure BxSlope (c : Binary64) (L R : ℝ) (p : ℤ) : Prop where
  zero : KeepsZero c
  fin : Fin64 c
  pos : 0 < val c
  log : 0 < L
  gap : 2 * L * L / 2^56 ≤ L - val c
  hi : L - val c ≤ 57 / 8 * L / 2^56
  small : R ≤ 1 / 2^56
  tiny : R * L ≤ (if p = 0 then 3 / 4 else 3) / 2^56

theorem bxSlope_bound {x L R : ℝ} {c : Binary64} {p : ℤ}
    (a : BxSlope c L R p) (hx : |x| ≤ R) (hne : x ≠ 0) :
    let t := Real.exp (x * L) - 1
    |x| * val c < |t| ∧ |t| ≤ 1 ∧
      |x * val c - t| ≤ (if p = 0 then 1 else 2) * ulp t ∧
      (p = 0 → |t| ≤ |x| * val c + ulp |t|) := by
  dsimp only
  have ax := abs_pos.mpr hne
  have log := a.log
  have t0 : 0 < |x| * L := mul_pos ax log
  have xL := (mul_le_mul_of_nonneg_right hx log.le).trans a.tiny
  have xt : |x * L| ≤ 3 / 2^56 := by
    rw [abs_mul, abs_of_pos log]
    split at xL <;> linarith only [xL]
  have e := Real.abs_exp_sub_one_sub_id_le (x := x * L) (xt.trans (by norm_num))
  have e1 : |Real.exp (x * L) - 1 - x * L| < |x| * (L - val c) := by
    refine e.trans_lt ?_
    rw [mul_pow, ← sq_abs]
    have l : |x| * L ^ 2 < L - val c := by
      have u := mul_le_mul_of_nonneg_right (hx.trans a.small) (sq_nonneg L)
      linarith only [u, a.gap, sq_pos_of_pos log]
    exact (show |x| ^ 2 * L ^ 2 = |x| * (|x| * L ^ 2) by ring).trans_lt
      (mul_lt_mul_of_pos_left l ax)
  have d := abs_sub_abs_le_abs_sub (x * L) (Real.exp (x * L) - 1)
  rw [abs_mul, abs_of_pos log, abs_sub_comm (x * L) (Real.exp (x * L) - 1)] at d
  have lt : |x| * val c < |Real.exp (x * L) - 1| := by linarith only [d, e1]
  have k : |Real.exp (x * L) - 1| ≤ 1 := by
    have l := abs_sub_abs_le_abs_sub (Real.exp (x * L) - 1) (x * L)
    have u := pow_le_pow_left₀ (abs_nonneg _) xt 2
    rw [sq_abs] at u
    linarith only [l, u, xt, e]
  have hdiff : |x * val c - x * L| ≤ 57 / 8 * (|x| * L) / 2^56 := by
    rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_nonneg (le_trans (by positivity) a.gap)]
    linarith only [mul_le_mul_of_nonneg_left a.hi ax.le]
  have e2 : |Real.exp (x * L) - 1 - x * L| ≤
      (if p = 0 then 3 / 4 else 3) / 2^56 * (|x| * L) := by
    refine e.trans ?_
    rw [← sq_abs, abs_mul, abs_of_pos log, sq]
    exact mul_le_mul_of_nonneg_right xL t0.le
  have e3 := abs_sub_le (x * val c) (x * L) (Real.exp (x * L) - 1)
  rw [abs_sub_comm (x * L)] at e3
  have u := ulp_ge (Real.exp (x * L) - 1)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
  refine ⟨lt, k, ?_, ?_⟩
  · split_ifs at e2 ⊢ <;> linarith only [u, e3, hdiff, e2, d, t0]
  · intro h
    rw [ite_eq_left h] at e2
    have e4 := abs_sub_abs_le_abs_sub (Real.exp (x * L) - 1) (x * val c)
    rw [abs_mul, abs_of_pos a.pos, abs_sub_comm (Real.exp (x * L) - 1) (x * val c)] at e4
    have v := ulp_ge |Real.exp (x * L) - 1|
    rw [abs_abs, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at v
    linarith only [v, e3, hdiff, e2, d, t0, e4]

/-- Use the next magnitude for p = 0 and the ordinary product at p ≥ 2. -/
def bxMul (m : Mode) (c x : Binary64) (p : ℤ) : Binary64 :=
  if p = 0 then raised m c x else ExecFloat.Binary.mul x c m

theorem bxMul_close {x c : Binary64} {L R : ℝ} {p : ℤ}
    (a : BxSlope c L R p) (hp : p = 0 ∨ 2 ≤ p) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (fx : Fin64 x) (hx : |val x| ≤ R) :
    let t := Real.exp (val x * L) - 1
    let y := bxMul m c x p
    (Fin64 y ∧ |val y - t| ≤ 2 ^ p * ulp t) ∧ (val x = 0 → y = x) := by
  dsimp only [bxMul]
  by_cases hz : val x = 0
  · have z := a.zero m hm
    have r : (if p = 0 then raised m c x else ExecFloat.Binary.mul x c m) = x := by
      have h0 := sp64_zero fx hz
      have h1 := toNatBits_lt64 x
      have t : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by omega
      rcases t with t | t <;> rw [← ExecFloat.Binary.ofNatBits_toNatBits x, t] <;> split
      · exact z.1.2
      · exact z.1.1
      · exact z.2.2
      · exact z.2.1
    rw [r, hz, zero_mul, Real.exp_zero, sub_self, sub_zero, abs_zero]
    exact ⟨⟨fx, mul_nonneg (by positivity) (le_trans (by rw [abs_zero, mul_zero]) (ulp_ge 0))⟩,
      fun _ => rfl⟩
  obtain ⟨h, b, he, h'⟩ := bxSlope_bound a hx hz
  refine ⟨?_, fun e => absurd e hz⟩
  rcases hp with rfl | hp
  · rw [ite_eq_left rfl, zpow_zero, one_mul]
    refine raised_spec hm a.fin a.pos fx hz h (h' rfl) b ?_ ?_
    · intro z
      exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg z a.log.le))
    · intro z
      exact sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg z a.log.le))
  · have pn : p ≠ 0 := by omega
    rw [ite_eq_right pn] at he ⊢
    obtain ⟨fy, v⟩ := direct_mul_spec m a.fin fx b (by rw [abs_mul, abs_of_pos a.pos]; exact h.le) he
    refine F64.close_mono (m := 2) ⟨fy, ?_⟩ hp
    rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
    exact v.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)))

end Mathri.Expm1
