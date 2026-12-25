/-
The kernels of the binary32 `expint` for `x > 0` (`Mathri.Special.Expint.posM`) against `Ei`, in
round-to-nearest, for any binary64 `log` within 2 ulp: `ser_spec` (the series), `zero_spec32` (around the
zero) and `large_spec` (from `12` on), all within `2^-26·|Ei(x)|`; `expintR_over`, `expintR_under`: the
ends of the range.
-/
module

public import Mathri.Special.Expint.F32.P0.Cert
public import Mathri.Log.Spec
import Mathri.Special.ExpintE1.F32.P0.Kernel
import Mathri.Real.ErfcxTay
import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F32.Grid
import Mathri.F32.Directed
import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Special.Expint

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv decodes_dq)
open Mathri.Special.Dawson (pvQ pvQ_cast)
open Mathri.Special.Shi (farM far_err)
open Mathri.Special.ExpintE1 (exp_neg_le expintE1R expintE1R_le expintE1R_nonneg)
open Mathri.Special.Expint.F32.P0.Data (S wG wZH wZL R P)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

private theorem exp_le (n : ℕ) : Real.exp n ≤ 3 ^ n := by
  have h : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith only [this]
  have := pow_le_pow_left₀ (Real.exp_pos 1).le h n
  rwa [← Real.exp_nat_mul, mul_one] at this

/-! ## The constants -/

theorem binS_cast (n : ℕ) (s : ℚ) :
    ((binS n s : ℚ) : ℝ) = ∑ k ∈ Finset.range n, (binC k : ℝ) * (s : ℝ) ^ (k + 1) := by
  unfold binS
  push_cast
  rw [pvQ_cast, pv_map_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ]; ring

theorem cR_mem : (cLo : ℝ) ≤ cR ∧ cR ≤ cHi := by
  obtain ⟨c1, c2⟩ := (Enclosure.converges_log (by norm_num : (0 : ℚ) < 48)).contains 90
  have hε : (48 : ℝ) ^ 220 / (220 + 1).factorial * Real.exp 48 ≤ 1 / 2 ^ 80 := by
    have h := exp_le 48
    push_cast at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h := abs_bin_sub_le (Or.inr rfl) hε (by norm_num) le_rfl
  have hb := binS_cast 220 (-48)
  push_cast at hb c1 c2
  rw [show (-1 : ℝ) * 48 = -48 by norm_num, ← hb] at h
  have h0 := cR_eq (x := 48) (by norm_num)
  have h1 := expintE1R_le (x := 48) (by norm_num)
  have h2 := expintE1R_nonneg (x := 48) (by norm_num)
  have h3 := (exp_neg_le 48).trans (by norm_num : (1 : ℝ) / 2.7 ^ 48 ≤ 1 / 2 ^ 68)
  push_cast at h3
  have hs : (1 : ℝ) / 2 ^ 80 * 48 + 1 / 2 ^ 68 ≤ 1 / 2 ^ 66 := by norm_num
  obtain ⟨a1, a2⟩ := abs_le.1 h
  have h30 := Real.exp_pos (-48)
  unfold cLo cHi
  push_cast
  constructor <;> linarith only [c1, c2, a1, a2, h0, h1, h2, h3, hs, h30]

theorem G_near : |(dq wG : ℝ) + cR| ≤ 1 / 2 ^ 50 := by
  obtain ⟨-, -, g1, g2⟩ := G_ok
  have g1' := (Rat.cast_le (K := ℝ)).2 g1
  have g2' := (Rat.cast_le (K := ℝ)).2 g2
  push_cast at g1' g2'
  obtain ⟨h1, h2⟩ := cR_mem
  rw [abs_le]; constructor <;> linarith only [g1', g2', h1, h2]

theorem zq_mem : (1 : ℝ) / 4 ≤ zq ∧ (zq : ℝ) ≤ 1 / 2 ∧ (37 : ℝ) / 100 ≤ zq ∧ (zq : ℝ) ≤ 373 / 1000 := by
  have h : 1 / 4 ≤ zq ∧ zq ≤ 1 / 2 ∧ 37 / 100 ≤ zq ∧ zq ≤ 373 / 1000 := by decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this

/-- **`Ei(zq)` is tiny.** -/
theorem ei_zq : |expintR zq| ≤ 1 / 2 ^ 58 := by
  obtain ⟨-, z2, -, -⟩ := zq_mem
  have hz0 : (0 : ℝ) < zq := by have := zq_mem.1; linarith only [this]
  have hzq : (0 : ℚ) < zq := by exact_mod_cast hz0
  obtain ⟨c1, c2⟩ := (Enclosure.converges_log hzq).contains 90
  have hε : (1 / 2 : ℝ) ^ 30 / (30 + 1).factorial * Real.exp (1 / 2) ≤ 1 / 2 ^ 60 := by
    have h := (Real.exp_le_exp.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by simpa using exp_le 1)
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h := abs_bin_sub_le (Or.inl rfl) hε hz0.le z2
  rw [one_mul, ← binS_cast] at h
  obtain ⟨-, -, b1, b2⟩ := Z_ok
  have b1' := (Rat.cast_le (K := ℝ)).2 b1
  have b2' := (Rat.cast_le (K := ℝ)).2 b2
  push_cast at b1' b2'
  obtain ⟨h1, h2⟩ := cR_mem
  obtain ⟨a1, a2⟩ := abs_le.1 h
  rw [expintR_eq hz0.ne', abs_le]
  constructor <;> linarith only [b1', b2', h1, h2, a1, a2, c1, c2, z2]

theorem expintR_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : expintR x ≤ expintR y := by
  have := expintR_sub_ge hx h
  linarith only [this, h]

/-- **`Ei` away from its zero.** -/
theorem abs_ei_ge {x : ℝ} (hx : 0 < x) : 2.7 * |x - zq| - 1 / 2 ^ 58 ≤ |expintR x| := by
  have hz0 : (0 : ℝ) < zq := by have := zq_mem.1; linarith only [this]
  obtain ⟨e1, e2⟩ := abs_le.1 ei_zq
  rcases le_total x zq with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    have h1 := expintR_sub_ge hx h
    have h2 := neg_le_abs (expintR x)
    linarith only [h1, h2, e1, e2]
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    have h1 := expintR_sub_ge hz0 h
    have h2 := le_abs_self (expintR x)
    linarith only [h1, h2, e1, e2]

/-! ## On the reals -/

/-- **The series**, up to `12`. -/
theorem ser_real {x : ℝ} (h0 : 0 < x) (hx : x ≤ 12) :
    |2 ^ 30 * x * pv serT (x / 32) + (dq wG + Real.log x) - expintR x| ≤
      1 / 2 ^ 40 * x + 1 / 2 ^ 50 := by
  have hε : (12 : ℝ) ^ 60 / (60 + 1).factorial * Real.exp 12 ≤ 1 / 2 ^ 40 := by
    have h := exp_le 12
    push_cast at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h := abs_bin_sub_le (Or.inl rfl) hε h0.le hx
  have e : ∑ k ∈ Finset.range 60, (binC k : ℝ) * (1 * x) ^ (k + 1) =
      2 ^ 30 * x * pv serT (x / 32) := by
    unfold serT
    rw [pv_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    have : (32 : ℝ) ^ k ≠ 0 := by positivity
    rw [div_pow, pow_succ, one_mul]; field_simp
  rw [e, one_mul] at h
  obtain ⟨a1, a2⟩ := abs_le.1 h
  obtain ⟨b1, b2⟩ := abs_le.1 G_near
  rw [expintR_eq h0.ne', abs_le]
  constructor <;> linarith only [a1, a2, b1, b2]

/-- **Around the zero.** -/
theorem zero_real {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 1 / 2) :
    |(x - zq) * pv Rq (4 * x - 3 / 2) - expintR x| ≤ 1 / 2 ^ 28 * |x - zq| + 1 / 2 ^ 58 := by
  have he : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 1 / 2 →
      |pv expT (4 * x - 3 / 2) - Real.exp x| ≤ ((1 / 2 ^ 60 : ℚ) : ℝ) := by
    intro x x1 x2
    have hx0 : 0 < x := by linarith only [x1]
    have h := abs_exp_sub_sum_le x 20
    rw [abs_of_pos hx0, abs_sub_comm] at h
    have e : pv expT (4 * x - 3 / 2) = ∑ k ∈ Finset.range 20, x ^ k / (k.factorial : ℝ) := by
      unfold expT
      rw [pv_pshift, pv_map_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [show (3 : ℝ) / 2 + (4 * x - 3 / 2) = 4 * x by ring, mul_pow]
      have : (4 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rw [e]
    refine h.trans ?_
    have h3 := (Real.exp_le_exp.2 (by linarith only [x2] : x ≤ 1)).trans (by simpa using exp_le 1)
    have h4 := pow_le_pow_left₀ hx0.le x2 20
    refine (mul_le_mul (div_le_div_of_nonneg_right h4 (by positivity)) h3 (Real.exp_pos _).le
      (by positivity)).trans ?_
    norm_num [Nat.factorial]
  obtain ⟨z1, z2, -, -⟩ := zq_mem
  have h := zero_spec (p := Rq) (e := expT) (z := zq) (δ := 1 / 2 ^ 28) (δe := 1 / 2 ^ 60)
    (η := 1 / 2 ^ 58) (by norm_num) ⟨z1, z2⟩ (by push_cast; exact ei_zq) he R_res h1 h2
  push_cast at h; exact h

private theorem base12 : |Real.exp 12 * pv Pq (7 / 16) / 12 - expintR 12| ≤
    ((1 / 2 ^ 28 : ℚ) : ℝ) * (Real.exp 12 / 12) := by
  have hε : (12 : ℝ) ^ 60 / (60 + 1).factorial * Real.exp 12 ≤ 1 / 2 ^ 40 := by
    have h := exp_le 12
    push_cast at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h := abs_bin_sub_le (Or.inl rfl) hε (by norm_num) le_rfl
  have hb := binS_cast 60 12
  push_cast at hb
  rw [one_mul, ← hb] at h
  obtain ⟨l1, l2⟩ := (Enclosure.converges_log (by norm_num : (0 : ℚ) < 12)).contains 80
  obtain ⟨c1, c2⟩ := (Enclosure.converges_expNeg (by norm_num : (0 : ℚ) ≤ 12)).contains 80
  obtain ⟨b1, b2, b3, b4⟩ := P_base
  have b1' := (Rat.cast_le (K := ℝ)).2 b1
  have b2' := (Rat.cast_le (K := ℝ)).2 b2
  have b3' := (Rat.cast_le (K := ℝ)).2 b3
  have b4' := (Rat.cast_le (K := ℝ)).2 b4
  push_cast [pvQ_cast] at b1' b2' b3' b4' c1 c2 l1 l2
  obtain ⟨g1, g2⟩ := cR_mem
  obtain ⟨a1, a2⟩ := abs_le.1 h
  have hE := Real.exp_pos 12
  have he := Real.exp_pos (-12)
  have hEe : Real.exp 12 * Real.exp (-12) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hF := expintR_eq (x := 12) (by norm_num)
  set F := expintR 12
  set Lo : ℝ := ((Enclosure.log 12 80).lo : ℝ) + binS 60 12 - cHi
  set Hi : ℝ := ((Enclosure.log 12 80).hi : ℝ) + binS 60 12 - cLo
  have hLo : Lo - 12 / 2 ^ 40 ≤ F := by linarith only [hF, a1, l1, g2]
  have hHi : F ≤ Hi + 12 / 2 ^ 40 := by linarith only [hF, a2, l2, g1]
  have hHi0 : 0 ≤ Hi := by linarith only [b3', l1, l2, g1, g2]
  have d1 := mul_le_mul_of_nonneg_right hLo he.le
  have d2 := mul_le_mul_of_nonneg_right hHi he.le
  have d3 := mul_le_mul_of_nonneg_left c1 b3'
  have d4 := mul_le_mul_of_nonneg_left c2 hHi0
  have d5 := mul_le_mul_of_nonneg_left c2 (by positivity : (0 : ℝ) ≤ 12 / 2 ^ 40)
  have key : |pv Pq (7 / 16) / 12 - F * Real.exp (-12)| ≤ 1 / 2 ^ 28 / 12 := by
    rw [abs_le]; constructor <;> linarith only [d1, d2, d3, d4, d5, b1', b2', b4']
  have := mul_le_mul_of_nonneg_left key hE.le
  rw [show Real.exp 12 * pv Pq (7 / 16) / 12 - F =
      Real.exp 12 * (pv Pq (7 / 16) / 12 - F * Real.exp (-12)) by
    linear_combination F * hEe, abs_mul, abs_of_pos hE]
  push_cast
  linarith only [this]

/-- **`P` on `[12, 96]`.** -/
theorem P_spec {x : ℝ} (hx : 12 ≤ x) (hx2 : x ≤ 96) :
    |Real.exp x * pv Pq (12 / x - 9 / 16) / x - expintR x| ≤ 1 / 2 ^ 28 * (Real.exp x / x) := by
  have h := far_spec (p := Pq) (κ := 1 / 2 ^ 28) (by norm_num) (n := 64) P_res (by norm_num) base12
    hx hx2
  push_cast at h; exact h

/-- **Overflow.** -/
theorem expintR_over {x : ℝ} (hx : 12222096 / 131072 ≤ x) : 2 ^ 128 ≤ expintR x := by
  refine le_trans ?_ (expintR_mono (by norm_num) hx)
  have h := P_spec (x := 12222096 / 131072) (by norm_num) (by norm_num)
  have hc := ((Enclosure.converges_expNeg (by norm_num : (0 : ℚ) ≤ 12222096 / 131072)).contains 220).2
  have hb := (Rat.cast_le (K := ℝ)).2 P_over
  push_cast [pvQ_cast] at hb hc
  set b : ℝ := 12222096 / 131072 with hbd
  have hE := Real.exp_pos b
  have h1 := (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 ^ 128)).trans hb
  have h2 := mul_le_mul_of_nonneg_left h1 hE.le
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
  have h3 := (abs_le.1 h).2
  have e : Real.exp b * ((pv Pq (12 / b - 9 / 16) - 1 / 2 ^ 28) / b) =
      Real.exp b * pv Pq (12 / b - 9 / 16) / b - 1 / 2 ^ 28 * (Real.exp b / b) := by ring
  rw [e] at h2
  exact h2.trans (sub_le_comm.1 h3)

/-- **The last results in range.** -/
theorem expintR_under {x : ℝ} (h0 : 0 < x) (hx : x ≤ 12222095 / 131072) :
    (1 + 1 / 2 ^ 25) * expintR x ≤ F32.maxR := by
  have hmax : F32.maxR = 16777215 * 2 ^ 104 := by
    rw [F32.maxR, F32.posMax_eq]; norm_cast
  rw [hmax]
  refine le_trans (mul_le_mul_of_nonneg_left (expintR_mono h0 hx) (by positivity)) ?_
  have h := P_spec (x := 12222095 / 131072) (by norm_num) (by norm_num)
  have hc := ((Enclosure.converges_expNeg (by norm_num : (0 : ℚ) ≤ 12222095 / 131072)).contains 220).1
  have hb := (Rat.cast_le (K := ℝ)).2 P_under
  push_cast [pvQ_cast] at hb hc
  set b : ℝ := 12222095 / 131072 with hbd
  have hE := Real.exp_pos b
  have h1 := hb.trans (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 16777215 * 2 ^ 104))
  have h2 := mul_le_mul_of_nonneg_left h1 hE.le
  rw [mul_left_comm (Real.exp b) (16777215 * 2 ^ 104), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one] at h2
  have h3 := mul_le_mul_of_nonneg_left (abs_le.1 h).1 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 25)
  have e : Real.exp b * ((1 + 1 / 2 ^ 25) * ((pv Pq (12 / b - 9 / 16) + 1 / 2 ^ 28) / b)) =
      (1 + 1 / 2 ^ 25) *
        (Real.exp b * pv Pq (12 / b - 9 / 16) / b + 1 / 2 ^ 28 * (Real.exp b / b)) := by ring
  rw [e] at h2
  linarith only [h2, h3]

/-- `P ≥ 3/4`. -/
theorem P_ge {x : ℝ} (hx : 12 ≤ x) (hx2 : x ≤ 96) : 3 / 4 ≤ pv Pq (12 / x - 9 / 16) := by
  have ht0 : 0 < x := by linarith only [hx]
  have hw1 : 1 / 8 ≤ 12 / x := by rw [le_div_iff₀ ht0]; linarith only [hx2]
  have hw2 : 12 / x ≤ 1 := by rw [div_le_iff₀ ht0]; linarith only [hx]
  have hb := abs_pv_le_pbnd (padd Pq [-1]) (w := 7 / (8 * (8 : ℕ))) (by positivity) 8
    (-(7 / 16)) (s := 12 / x - 9 / 16) (by push_cast; linarith only [hw1])
    (by push_cast; linarith only [hw2])
  have hr := (Rat.cast_le (K := ℝ)).2 P_low
  have h := (abs_le.1 (hb.trans hr)).1
  rw [pv_padd] at h
  simp only [pv_cons, pv_nil] at h
  push_cast at h
  linarith only [h]

/-! ## The kernels -/

private theorem h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
private theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]
private theorem hη : 2 * η ≤ 1 / 2 ^ 700 := by norm_num [η]

/-- The `log` of a binary32. -/
private theorem log_err {L : Binary64 → Binary64} (hL : Mathri.Log.LogSpec64 L 1) {z : Binary64}
    (zf : Fin64 z) (h0 : 1 / 2 ^ 149 ≤ val z) (h4 : val z ≤ 16) :
    Fin64 (L z) ∧ |val (L z) - Real.log (val z)| ≤ 1 / 2 ^ 44 ∧ |Real.log (val z)| ≤ 120 := by
  have hz : 0 < val z := lt_of_lt_of_le (by positivity) h0
  obtain ⟨f, e⟩ := hL.1 z zf hz
  have hb : |Real.log (val z)| ≤ 120 := by
    have l2 : Real.log 2 ≤ 7 / 10 := by
      have := Real.log_two_lt_d9; norm_num at this ⊢; linarith only [this]
    have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have a1 := Real.log_le_log (by positivity) h0
    have a2 := Real.log_le_log hz h4
    rw [one_div, Real.log_inv, Real.log_pow] at a1
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at a2
    push_cast at a1 a2
    rw [abs_le]; constructor <;> linarith only [a1, a2, l2, l0]
  refine ⟨f, e.trans ?_, hb⟩
  by_cases hv : Real.log (val z) = 0
  · rw [hv]
    have h1 : F64.ulp 0 ≤ 1 / 2 ^ 52 := by
      have : F64.ulp 0 = 1 / 2 ^ 1074 := by
        unfold F64.ulp
        rw [Formats.BinaryInterchange.Model.ulpAt_zero, fmt_minSub, bpow_two]; norm_num
      rw [this]; norm_num
    norm_num at h1 ⊢; linarith only [h1]
  · have h := F64.ulp_le_of_lt (E := 7) hv (by norm_num)
      (by have : (2 : ℝ) ^ (7 : ℤ) = 128 := by norm_num
          rw [this]; linarith only [hb])
    have h2 : (2 : ℝ) ^ ((7 : ℤ) - 53) = 1 / 2 ^ 46 := by norm_num
    rw [h2] at h
    norm_num at h ⊢; linarith only [h]

private theorem val_min {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a) :
    1 / 2 ^ 149 ≤ F32.val a := by
  have := F32.min_le_abs_val ha hp.ne'
  rw [abs_of_pos hp] at this
  refine le_trans (le_of_eq ?_) this
  rw [zpow_neg, one_div]; norm_cast

/-- The errors of the series put together, on reals. -/
private theorem ser_err {x A T H q M s l g lx y F : ℝ} (hx : 1 / 2 ^ 149 ≤ x)
    (hA : A = 2 ^ 30 * x) (hT : |T - A| ≤ 1 / 2 ^ 51 * A) (hH : |H - q| ≤ 1 / 2 ^ 60)
    (hH1 : |H| ≤ 1 / 2 ^ 18) (hM : |M - T * H| ≤ 2 * u * |T * H| + 2 * η) (hg : |g| ≤ 1)
    (hl : |l - lx| ≤ 1 / 2 ^ 44) (hlx : |lx| ≤ 120) (hs : |s - (g + l)| ≤ 2 * u * |g + l| + 2 * η)
    (hy : |y - (M + s)| ≤ 2 * u * |M + s| + 2 * η)
    (hr : |A * q + (g + lx) - F| ≤ 1 / 2 ^ 40 * x + 1 / 2 ^ 50) :
    |y - F| ≤ 1 / 2 ^ 28 * x + 1 / 2 ^ 40 := by
  rw [hu] at hM hs hy
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hA0 : 0 < A := by rw [hA]; positivity
  have hη1 : 2 * η ≤ 1 / 2 ^ 60 := hη.trans (by norm_num)
  have hη2 : 2 * η ≤ 1 / 2 ^ 100 * x := by
    have : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 149) := by norm_num
    linarith only [this, hx, hη]
  have h1 : |(T - A) * H| ≤ 1 / 2 ^ 51 * A * (1 / 2 ^ 18) := by
    rw [abs_mul]; exact mul_le_mul hT hH1 (abs_nonneg _) (by positivity)
  have h2 : |A * (H - q)| ≤ A * (1 / 2 ^ 60) := by
    rw [abs_mul, abs_of_pos hA0]; exact mul_le_mul_of_nonneg_left hH hA0.le
  have h3 : |A * H| ≤ A * (1 / 2 ^ 18) := by
    rw [abs_mul, abs_of_pos hA0]; exact mul_le_mul_of_nonneg_left hH1 hA0.le
  have h4 : |T * H| ≤ 2 * (A * (1 / 2 ^ 18)) := by
    have := abs_add_le ((T - A) * H) (A * H)
    rw [show (T - A) * H + A * H = T * H by ring] at this
    have hs : 1 / 2 ^ 51 * A * (1 / 2 ^ 18) ≤ A * (1 / 2 ^ 18) := by
      have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 51 ≤ 1)
        (mul_nonneg hA0.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 18))
      linarith only [this]
    linarith only [this, h1, h3, hs]
  have h5 : |M - A * q| ≤ 1 / 2 ^ 29 * x := by
    have a1 := abs_sub_le M (T * H) (A * q)
    have a2 := abs_add_le ((T - A) * H) (A * (H - q))
    rw [show (T - A) * H + A * (H - q) = T * H - A * q by ring] at a2
    linarith only [a1, a2, hM, h1, h2, h4, hη2, hA, hx0]
  have h6 : |M| ≤ 2 ^ 14 * x + 1 := by
    have := abs_sub_abs_le_abs_sub M (T * H)
    linarith only [this, hM, h4, hη1, hA, hx0]
  have h7 : |g + l| ≤ 122 := by
    have a1 := abs_add_le g l
    have a2 := abs_sub_abs_le_abs_sub l lx
    linarith only [a1, a2, hg, hl, hlx]
  have h8 : |s| ≤ 123 := by
    have := abs_sub_abs_le_abs_sub s (g + l)
    linarith only [this, hs, h7, hη1]
  have h9 := abs_add_le M s
  obtain ⟨a1, a2⟩ := abs_le.1 h5
  obtain ⟨b1, b2⟩ := abs_le.1 hs
  obtain ⟨c1, c2⟩ := abs_le.1 hy
  obtain ⟨d1, d2⟩ := abs_le.1 hr
  obtain ⟨e1, e2⟩ := abs_le.1 hl
  rw [abs_le]
  constructor <;>
    linarith only [a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, h6, h7, h8, h9, hη1, hx0]

/-- **The series**: below `1/4` and from `1/2` to `12`. -/
theorem ser_spec {L : Binary64 → Binary64} (hL : Mathri.Log.LogSpec64 L 1) {a : Binary32}
    (ha : F32.Fin32 a) (hp : 0 < F32.val a) (h12 : F32.val a ≤ 12)
    (hz : F32.val a ≤ 1 / 4 ∨ 1 / 2 ≤ F32.val a) :
    Fin64 (serM L (extM .nearest a)) ∧
      |val (serM L (extM .nearest a)) - expintR (F32.val a)| ≤ 1 / 2 ^ 26 * |expintR (F32.val a)| ∧
      |expintR (F32.val a)| ≤ 2 ^ 100 := by
  obtain ⟨zf, zv⟩ := extM_spec .nearest ha
  have hmin := val_min ha hp
  obtain ⟨Lf, Le, Lb⟩ := log_err hL zf (by rw [zv]; exact hmin) (by rw [zv]; linarith only [h12])
  rw [zv] at Le Lb
  obtain ⟨cf, cv⟩ := of_decodes (w := w30) (q := 2 ^ 30) (by decide +kernel)
  obtain ⟨df, dv⟩ := of_decodes (w := wm5) (q := 1 / 32) (by decide +kernel)
  obtain ⟨gf, gv⟩ := of_decodes (decodes_dq G_ok.1)
  have g1 : |(dq wG : ℝ)| ≤ 1 := by exact_mod_cast G_ok.2.1
  change Fin64 (f64w w30) at cf
  change val (f64w w30) = _ at cv
  change Fin64 (f64w wm5) at df
  change val (f64w wm5) = _ at dv
  change Fin64 (f64w wG) at gf
  change val (f64w wG) = _ at gv
  push_cast at cv dv
  have hr := ser_real hp h12
  have hge := abs_ei_ge hp
  unfold serM
  set b := F32.val a
  have hη' : 2 * η ≤ 1 / 2 ^ 60 := hη.trans (by norm_num)
  -- w = a/32
  have eW : b * (1 / 32) = b / 32 := by ring
  have hW0 : 0 < b / 32 := by positivity
  have hW1 : b / 32 ≤ 3 / 8 := by linarith only [h12]
  obtain ⟨wf, we⟩ := mulM_exact (m := .nearest) zf df
    (by rw [zv, dv, eW, abs_of_pos hW0, h1023]; exact hW1.trans (by norm_num))
    (by rw [zv, dv, eW]
        obtain ⟨mm, ee, he, hm, hee⟩ := F32.onGrid_val ha
        have : b / 32 = (mm : ℝ) * 2 ^ (ee - 5) := by
          rw [show b = _ from he, zpow_sub₀ (by norm_num)]; norm_num; ring
        rw [this]
        exact onGrid_of_int _ _ (by omega) (by omega))
  rw [zv, dv, eW] at we
  change Fin64 (mul64M .nearest (extM .nearest a) (f64w wm5)) at wf
  change val (mul64M .nearest (extM .nearest a) (f64w wm5)) = _ at we
  set w := mul64M .nearest (extM .nearest a) (f64w wm5)
  have hWR : |b / 32| ≤ ((3 / 8 : ℚ) : ℝ) := by rw [abs_of_pos hW0]; push_cast; exact hW1
  -- H
  obtain ⟨S1, S2, S3, S4, S5⟩ := S_ok
  obtain ⟨Hf, He⟩ := Erf.hornerM_HornerErr .nearest (R := 3 / 8) (by norm_num) (by norm_num) wf
    (by rw [we]; exact hWR) (forall₂_dq S1)
    (fun c hc => of_decide_eq_true (List.all_eq_true.1 S2 c hc)) (by decide)
  rw [hornerR_eq_pv, we] at He
  have S3' := (Rat.cast_le (K := ℝ)).2 S3
  have S4' := (Rat.cast_le (K := ℝ)).2 S4
  have S5' := (Rat.cast_le (K := ℝ)).2 S5
  push_cast at S3' S4' S5'
  have hG := (abs_pv_le hWR (S.map dq)).trans S4'
  have hD := (abs_pv_le hWR (padd (S.map dq) (psmul (-1) serT))).trans S5'
  rw [pv_padd, pv_psmul, Rat.cast_neg, Rat.cast_one] at hD
  set p := pv (S.map dq) (b / 32)
  set q := pv serT (b / 32)
  set H := hornerM .nearest w S
  have h1 := He.trans S3'
  have hH : |val H - q| ≤ 1 / 2 ^ 60 := by
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 hD
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2]
  have hHb : |val H| ≤ 1 / 2 ^ 18 := by
    have := abs_sub_abs_le_abs_sub (val H) p
    have hs : (1 : ℝ) / 2 ^ 61 + 1 / 2 ^ 19 ≤ 1 / 2 ^ 18 := by norm_num
    linarith only [this, h1, hG, hs]
  -- T = 2^30·a
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ 30 * b := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have eA : b * 2 ^ 30 = A := by rw [hA]; ring
  rw [← hA] at hr
  obtain ⟨Tf, Te⟩ := mulM_err (m := .nearest) zf cf
    (by rw [zv, cv, eA, abs_of_pos hA0, h1023]
        exact (by linarith only [h12, hA] : A ≤ 12 * 2 ^ 30).trans (by norm_num))
  rw [zv, cv, eA, abs_of_pos hA0, hu] at Te
  change Fin64 (mul64M .nearest (extM .nearest a) (f64w w30)) at Tf
  change |val (mul64M .nearest (extM .nearest a) (f64w w30)) - _| ≤ _ at Te
  set T := mul64M .nearest (extM .nearest a) (f64w w30)
  have Te' : |val T - A| ≤ 1 / 2 ^ 51 * A := by
    have : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 149) := by norm_num
    linarith only [Te, this, hmin, hη, hp, hA]
  have hTb : |val T| ≤ 2 ^ 40 := by
    have := abs_sub_abs_le_abs_sub (val T) A
    rw [abs_of_pos hA0] at this
    linarith only [this, Te', h12, hp, hA]
  have hTH : |val T * val H| ≤ 2 ^ 40 * (1 / 2 ^ 18) := by
    rw [abs_mul]; exact mul_le_mul hTb hHb (abs_nonneg _) (by positivity)
  obtain ⟨Mf, Me⟩ := mulM_err (m := .nearest) Tf Hf (hTH.trans (by rw [h1023]; norm_num))
  change Fin64 (mul64M .nearest T H) at Mf
  change |val (mul64M .nearest T H) - _| ≤ _ at Me
  set M := mul64M .nearest T H
  have hMb : |val M| ≤ 2 ^ 30 := by
    have := abs_sub_abs_le_abs_sub (val M) (val T * val H)
    rw [hu] at Me
    linarith only [this, Me, hTH, hη']
  -- s = Γ + l
  have hgl : |(dq wG : ℝ) + val (L (extM .nearest a))| ≤ 122 := by
    have a1 := abs_add_le (dq wG : ℝ) (val (L (extM .nearest a)))
    have a2 := abs_sub_abs_le_abs_sub (val (L (extM .nearest a))) (Real.log b)
    linarith only [a1, a2, g1, Le, Lb]
  obtain ⟨sf, se⟩ := addM_err (m := .nearest) gf Lf
    (by rw [gv, h1023]; exact hgl.trans (by norm_num))
  rw [gv] at se
  change Fin64 (add64M .nearest (f64w wG) (L (extM .nearest a))) at sf
  change |val (add64M .nearest (f64w wG) (L (extM .nearest a))) - _| ≤ _ at se
  set s := add64M .nearest (f64w wG) (L (extM .nearest a))
  have hsb : |val s| ≤ 123 := by
    have := abs_sub_abs_le_abs_sub (val s) (dq wG + val (L (extM .nearest a)))
    rw [hu] at se
    linarith only [this, se, hgl, hη']
  obtain ⟨yf, ye⟩ := addM_err (m := .nearest) Mf sf
    (((abs_add_le _ _).trans (add_le_add hMb hsb)).trans (by rw [h1023]; norm_num))
  have hfin := ser_err hmin hA Te' hH hHb Me g1 Le Lb se ye hr
  refine ⟨yf, ?_, ?_⟩
  · refine le_trans hfin ?_
    obtain ⟨-, -, z3, z4⟩ := zq_mem
    rcases hz with h | h
    · rw [abs_of_nonpos (by linarith only [h, z3] : b - zq ≤ 0)] at hge
      linarith only [hge, h, z3, hp]
    · rw [abs_of_nonneg (by linarith only [h, z4] : 0 ≤ b - zq)] at hge
      linarith only [hge, h, z4, hp]
  · have hyb : |val (add64M .nearest M s)| ≤ 2 ^ 40 := by
      have a1 := abs_sub_abs_le_abs_sub (val (add64M .nearest M s)) (val M + val s)
      have a2 := abs_add_le (val M) (val s)
      change |val (add64M .nearest M s) - _| ≤ _ at ye
      rw [hu] at ye
      linarith only [a1, a2, ye, hMb, hsb, hη']
    have a3 := abs_sub_abs_le_abs_sub (expintR b) (val (add64M .nearest M s))
    rw [abs_sub_comm] at a3
    have a4 : |val (add64M .nearest M s) - expintR b| ≤ _ := hfin
    linarith only [a3, a4, hyb, h12]

/-- **Around the zero**, `1/4 ≤ a ≤ 1/2`. -/
theorem zero_spec32 {a : Binary32} (ha : F32.Fin32 a) (h1 : 1 / 4 ≤ F32.val a)
    (h2 : F32.val a ≤ 1 / 2) :
    Fin64 (zeroM (extM .nearest a)) ∧
      |val (zeroM (extM .nearest a)) - expintR (F32.val a)| ≤ 1 / 2 ^ 26 * |expintR (F32.val a)| ∧
      |expintR (F32.val a)| ≤ 2 ^ 100 := by
  obtain ⟨zf, zv⟩ := extM_spec .nearest ha
  have hp : 0 < F32.val a := by linarith only [h1]
  -- a = n/2^25
  obtain ⟨n, hn⟩ : ∃ n : ℤ, F32.val a = n / 2 ^ 25 := by
    obtain ⟨mm, ee, he, hm, hee⟩ := F32.onGrid_val ha
    have h25 : -25 ≤ ee := by
      by_contra hc
      have h3 : (2 : ℝ) ^ ee ≤ 2 ^ (-26 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h4 : (mm : ℝ) < 2 ^ 24 := by
        have := (abs_lt.1 hm).2
        exact_mod_cast this
      have h5 : (0 : ℝ) < 2 ^ ee := by positivity
      have h6 : (mm : ℝ) * 2 ^ ee < 2 ^ 24 * 2 ^ ee := mul_lt_mul_of_pos_right h4 h5
      have h7 : (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
      rw [h7] at h3
      rw [he] at h1
      linarith only [h1, h3, h6]
    refine ⟨mm * 2 ^ (ee + 25).toNat, ?_⟩
    rw [he]
    have e : (2 : ℝ) ^ ee = 2 ^ (ee + 25).toNat / 2 ^ 25 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ (by norm_num)]
      norm_num
    push_cast
    rw [e]; ring
  obtain ⟨z1, z2, z3, z4⟩ := Z_grid
  have z1' : (dq wZH : ℝ) = 399976787 / 2 ^ 30 := by
    have : (dq wZH : ℝ) * 2 ^ 30 = 399976787 := by exact_mod_cast z1
    linarith only [this]
  have z2' := (Rat.cast_le (K := ℝ)).2 z2
  have z3' := (Rat.cast_le (K := ℝ)).2 z3
  have z4' := (Rat.cast_le (K := ℝ)).2 z4
  push_cast at z2' z3' z4'
  have hzq : (zq : ℝ) = dq wZH + dq wZL := by unfold zq; push_cast; rfl
  obtain ⟨Zf, Zv⟩ := of_decodes (decodes_dq Z_ok.1)
  obtain ⟨Lf, Lv⟩ := of_decodes (decodes_dq Z_ok.2.1)
  obtain ⟨cf, cv⟩ := of_decodes (w := wFour) (q := 4) (by decide +kernel)
  obtain ⟨df, dv⟩ := of_decodes (w := w32) (q := 3 / 2) (by decide +kernel)
  change Fin64 (f64w wZH) at Zf
  change val (f64w wZH) = _ at Zv
  change Fin64 (f64w wZL) at Lf
  change val (f64w wZL) = _ at Lv
  change Fin64 (f64w wFour) at cf
  change val (f64w wFour) = _ at cv
  change Fin64 (f64w w32) at df
  change val (f64w w32) = _ at dv
  push_cast at cv dv
  have hr := zero_real h1 h2
  have hge := abs_ei_ge hp
  have hq := zq_mem
  unfold zeroM
  set b := F32.val a
  have hη' : 2 * η ≤ 1 / 2 ^ 100 := hη.trans (by norm_num)
  have nb : (n : ℝ) = b * 2 ^ 25 := by rw [hn]; field_simp
  have n1 : 2 ^ 23 ≤ n := by
    have : ((2 ^ 23 : ℤ) : ℝ) ≤ n := by push_cast; linarith only [nb, h1]
    exact_mod_cast this
  have n2 : n ≤ 2 ^ 24 := by
    have : (n : ℝ) ≤ ((2 ^ 24 : ℤ) : ℝ) := by push_cast; linarith only [nb, h2]
    exact_mod_cast this
  -- the distance from the zero
  have hD27 : 1 / 2 ^ 27 ≤ |b - zq| := by
    rcases le_or_gt n 12499274 with h | h
    · have h' : (n : ℝ) ≤ 12499274 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith only [nb, h', z3'])]
      linarith only [nb, h', z3']
    · have h' : (12499275 : ℝ) ≤ n := by
        have : 12499275 ≤ n := by omega
        exact_mod_cast this
      rw [abs_of_nonneg (by linarith only [nb, h', z4'])]
      linarith only [nb, h', z4']
  have hD1 : |b - zq| ≤ 1 / 4 := by
    rw [abs_le]; constructor <;> linarith only [h1, h2, hq.1, hq.2.1]
  -- d = a - zh, exactly
  have e1 : b - dq wZH = ((n * 2 ^ 5 - 399976787 : ℤ) : ℝ) * 2 ^ (-30 : ℤ) := by
    rw [z1', hn]; push_cast
    rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]; ring
  have b1 : |b - (dq wZH : ℝ)| ≤ 1 := by
    rw [z1', abs_le]; constructor <;> linarith only [h1, h2]
  obtain ⟨d1f, d1v⟩ := subM_exact (m := .nearest) zf Zf
    (by rw [zv, Zv, h1023]; exact b1.trans (by norm_num))
    (by rw [zv, Zv, e1]
        exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
  rw [zv, Zv] at d1v
  -- D = d - zl
  have e2 : b - dq wZH - dq wZL = b - zq := by rw [hzq]; ring
  obtain ⟨d2f, d2e⟩ := subM_err (m := .nearest) d1f Lf
    (by rw [d1v, Lv, e2, h1023]; exact hD1.trans (by norm_num))
  rw [d1v, Lv, e2, hu] at d2e
  change Fin64 (sub64M .nearest (sub64M .nearest (extM .nearest a) (f64w wZH)) (f64w wZL)) at d2f
  change |val (sub64M .nearest (sub64M .nearest (extM .nearest a) (f64w wZH)) (f64w wZL)) - _| ≤ _
    at d2e
  set D := sub64M .nearest (sub64M .nearest (extM .nearest a) (f64w wZH)) (f64w wZL)
  -- t = 4a - 3/2, exactly
  have e3 : b * 4 = ((n : ℤ) : ℝ) * 2 ^ (-23 : ℤ) := by
    rw [hn, show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num]; ring
  obtain ⟨t1f, t1v⟩ := mulM_exact (m := .nearest) zf cf
    (by rw [zv, cv, abs_of_pos (by positivity), h1023]
        exact (by linarith only [h2] : b * 4 ≤ 2).trans (by norm_num))
    (by rw [zv, cv, e3]
        exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
  rw [zv, cv] at t1v
  have e4 : b * 4 - 3 / 2 = ((n - 12582912 : ℤ) : ℝ) * 2 ^ (-23 : ℤ) := by
    rw [hn, show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num]; push_cast; ring
  have b4 : |b * 4 - 3 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  obtain ⟨tf, tv⟩ := subM_exact (m := .nearest) t1f df
    (by rw [t1v, dv, h1023]; exact b4.trans (by norm_num))
    (by rw [t1v, dv, e4]
        exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
  rw [t1v, dv, mul_comm b 4] at tv
  rw [mul_comm b 4] at b4
  change Fin64 (sub64M .nearest (mul64M .nearest (extM .nearest a) (f64w wFour)) (f64w w32)) at tf
  change val (sub64M .nearest (mul64M .nearest (extM .nearest a) (f64w wFour)) (f64w w32)) = _ at tv
  set t := sub64M .nearest (mul64M .nearest (extM .nearest a) (f64w wFour)) (f64w w32)
  have htR : |4 * b - 3 / 2| ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; exact b4
  -- H
  obtain ⟨R1, R2, R3, R4⟩ := R_ok
  obtain ⟨Hf, He⟩ := Erf.hornerM_HornerErr .nearest (R := 1 / 2) (by norm_num) (by norm_num) tf
    (by rw [tv]; exact htR) (forall₂_dq R1)
    (fun c hc => of_decide_eq_true (List.all_eq_true.1 R2 c hc)) (by decide)
  rw [hornerR_eq_pv, tv] at He
  have R3' := (Rat.cast_le (K := ℝ)).2 R3
  have R4' := (Rat.cast_le (K := ℝ)).2 R4
  push_cast at R3' R4'
  have hG := (abs_pv_le htR (R.map dq)).trans R4'
  change |_ * pv (R.map dq) _ - _| ≤ _ at hr
  set p := pv (R.map dq) (4 * b - 3 / 2)
  set H := hornerM .nearest t R
  have hH := He.trans R3'
  have hHb : |val H| ≤ 9 := by
    have := abs_sub_abs_le_abs_sub (val H) p
    linarith only [this, hH, hG]
  obtain ⟨E, hE⟩ : ∃ E, E = b - zq := ⟨_, rfl⟩
  rw [← hE] at d2e hD27 hD1 hr hge
  have d2e' : |val D - E| ≤ 1 / 2 ^ 51 * |E| := by linarith only [d2e, hη', hD27]
  have hDb : |val D| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val D) E
    linarith only [this, d2e', hD1]
  have hDH : |val D * val H| ≤ 1 * 9 := by
    rw [abs_mul]; exact mul_le_mul hDb hHb (abs_nonneg _) (by norm_num)
  obtain ⟨yf, ye⟩ := mulM_err (m := .nearest) d2f Hf (hDH.trans (by rw [h1023]; norm_num))
  change Fin64 (mul64M .nearest D H) at yf
  change |val (mul64M .nearest D H) - _| ≤ _ at ye
  set y := mul64M .nearest D H
  rw [hu] at ye
  have k1 : |(val D - E) * val H| ≤ 1 / 2 ^ 51 * |E| * 9 := by
    rw [abs_mul]; exact mul_le_mul d2e' hHb (abs_nonneg _) (by positivity)
  have k2 : |E * (val H - p)| ≤ |E| * (1 / 2 ^ 48) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hH (abs_nonneg _)
  have k3 : |E * p| ≤ |E| * 8 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hG (abs_nonneg _)
  have k4 := abs_add_le ((val D - E) * val H) (E * (val H - p))
  rw [show (val D - E) * val H + E * (val H - p) = val D * val H - E * p by ring] at k4
  have k5 := abs_sub_abs_le_abs_sub (val D * val H) (E * p)
  have k6 := abs_sub_le (val y) (val D * val H) (E * p)
  have k7 := abs_sub_le (val y) (E * p) (expintR b)
  have k8 := abs_sub_abs_le_abs_sub (expintR b) (E * p)
  rw [abs_sub_comm (expintR b)] at k8
  refine ⟨yf, ?_, ?_⟩
  · linarith only [ye, k1, k2, k3, k4, k5, k6, k7, hr, hge, hD27, hη']
  · linarith only [k3, k8, hr, hD1]

private theorem qconst : dq w12 = 12 ∧ dq wC = 9 / 16 := by decide +kernel

/-- **Large `a`.** -/
theorem large_spec {a : Binary32} (ha : F32.Fin32 a) (h12 : 12 ≤ F32.val a)
    (h96 : F32.val a ≤ 96) :
    let y := farM .nearest w12 wC P (extM .nearest a) (Mathri.Exp.expE T512 .nearest (extM .nearest a))
    Fin64 y ∧ |val y - expintR (F32.val a)| ≤ 1 / 2 ^ 26 * expintR (F32.val a) := by
  intro y
  obtain ⟨zf, zv⟩ := extM_spec .nearest ha
  set b := F32.val a
  have hb0 : 0 < b := by linarith only [h12]
  obtain ⟨Ef, Ee, -⟩ := Mathri.Exp.expE_spec tab512OK .nearest zf
    (by rw [zv, abs_of_pos hb0]; linarith only [h96])
  rw [zv] at Ee
  have hw1 : 1 / 8 ≤ 12 / b := by rw [le_div_iff₀ hb0]; linarith only [h96]
  have hw2 : 12 / b ≤ 1 := by rw [div_le_iff₀ hb0]; linarith only [h12]
  have hX1 : 1 / 2 ^ 500 ≤ Real.exp b := by
    refine le_trans (by norm_num) (Real.one_le_exp hb0.le)
  have hX2 : Real.exp b ≤ 2 ^ 500 := by
    have h : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith only [this]
    calc Real.exp b ≤ Real.exp ((96 : ℕ) * 1) := Real.exp_le_exp.2 (by push_cast; linarith only [h96])
      _ = Real.exp 1 ^ 96 := Real.exp_nat_mul _ _
      _ ≤ 3 ^ 96 := pow_le_pow_left₀ (Real.exp_pos 1).le h _
      _ ≤ _ := by norm_num
  obtain ⟨q1, q2⟩ := qconst
  have q1' : (dq w12 : ℝ) = 12 := by rw [q1]; norm_num
  have q2' : (dq wC : ℝ) = 9 / 16 := by rw [q2]; norm_num
  obtain ⟨yf, ye⟩ := far_err P_ok .nearest ha (by linarith only [h12]) (by linarith only [h96]) Ef hX1 hX2 Ee
    (by rw [q1', q2', abs_le]; constructor <;> linarith only [hw1, hw2])
  rw [q1', q2'] at ye
  refine ⟨yf, ?_⟩
  have h1 := P_spec h12 h96
  have h2 := P_ge h12 h96
  change |_ - Real.exp b * pv Pq (12 / b - 9 / 16) / b| ≤ _ at ye
  have hXa : 0 < Real.exp b / b := div_pos (Real.exp_pos b) hb0
  have h3 := mul_le_mul_of_nonneg_left h2 hXa.le
  have e : Real.exp b * pv Pq (12 / b - 9 / 16) / b =
      Real.exp b / b * pv Pq (12 / b - 9 / 16) := by ring
  rw [e] at h1 ye
  have h4 := abs_sub_le (val y) (Real.exp b / b * pv Pq (12 / b - 9 / 16)) (expintR b)
  have h5 := (abs_le.1 h1).2
  have ye' : |val y - Real.exp b / b * pv Pq (12 / b - 9 / 16)| ≤ 1 / 2 ^ 44 * (Real.exp b / b) := ye
  linarith only [h1, h3, h4, h5, ye', hXa]

end Mathri.Special.Expint
