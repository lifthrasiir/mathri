/-
`Tay` of the rows of the binary64 `K₀` and `K₁` about small centres (`tayKFs`): as `tayKF`, with the rest of Taylor's formula from
`e^x·K_n(x) ≤ 512` for `x ≥ 1/256`, where `tayKF` has 256 for `x ≥ 1/8`.
-/
module

public import Mathri.Special.BesselK.F64.Rows
import Mathri.Special.BesselK.Int

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Finset Mathri.Poly Mathri.Real Mathri.Special.Ball Mathri.Special.Laplace Mathri.Special.BesselI Mathri.Special.BesselI.F64
  Mathri.Special.F64.TayRow

private theorem lapK_le1 {n : ℕ} (hn : n ≤ 1) {x : ℝ} (hx : 1 / 256 ≤ x) : 0 ≤ lapK n 0 x ∧ lapK n 0 x ≤ 512 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  refine ⟨mom_nonneg (lapK_ok (by omega) hx0) 0 x, ?_⟩
  have h1 := lapK_nonneg hx0 0
  have h2 := lapK_nonneg hx0 1
  have hb := (mul_kR_one_bounds hx0).2
  rw [kR_eq_lap, lapK_one hx0, mul_left_comm] at hb
  have hb' := le_of_mul_le_mul_left hb (Real.exp_pos _)
  simp only [zero_add] at hb'
  have h4 : lapK 0 0 x + lapK 0 1 x ≤ 512 := by
    have a := mul_le_mul_of_nonneg_right hx (add_nonneg h1 h2)
    have b : x * (lapK 0 0 x + lapK 0 1 x) ≤ x * 512 := by linarith only [hb', hx]
    exact le_of_mul_le_mul_left b hx0
  interval_cases n
  · linarith only [h4, h2]
  · rw [lapK_one hx0]; simp only [zero_add]; exact h4

private theorem lapK_taylor1 {n : ℕ} (hn : n ≤ 1) {c z ρ η : ℝ} (hη : 0 < η) (hz : |z| ≤ ρ) (h1 : 1 / 256 ≤ c - ρ - η) (N : ℕ) :
    |lapK n 0 (c + z) - BesselI.sm (fun k => (-1) ^ k * (lapK n k c / k.factorial)) (N + 1) z| ≤
      |z| * (ρ ^ N / η ^ (N + 1) * 512) := by
  have h := lap_taylor (c := c) hη hz (lapK_ok (show n ≤ 2 by omega) (lt_of_lt_of_le (by norm_num) h1)) (N + 1)
  obtain ⟨b0, b1⟩ := lapK_le1 hn h1
  refine le_trans (le_of_eq ?_) (h.trans (tail_le hz hη b0 b1))
  rw [BesselI.sm, lapK]
  congr 2
  exact sum_congr rfl fun k _ => by rw [lapK]; ring

/-- The check of a row of `8·e^x·K_n(x)` about `a/2^j`, `n ≤ 1`, for small centres. -/
def tayKOKs (P N Ne Ns Nl g e n j a en : ℕ) (G₀ : B) (C : RowC) : Bool :=
  BesselK.momOK Ns g e j a && decide (n ≤ 1) && decide (C.s = j + (C.s - j)) &&
    decide (256 * (C.b + en) + 2 ^ C.s ≤ 256 * (a * 2 ^ (C.s - j))) &&
    coefOK P 3 N en 512 (BesselK.ordK n 0 (BesselK.momK P (N + 3) Ne Ns Nl g e j G₀ a)) C

/-- **`Tay` of a row**, for small centres. -/
theorem tayKFs {P N Ne Ns Nl g e n j a en : ℕ} {G₀ : B} (hG : In P G₀ gK) {C : RowC}
    (h : tayKOKs P N Ne Ns Nl g e n j a en G₀ C = true) : Tay (kF n) ((a : ℝ) / 2 ^ j) C := by
  simp only [tayKOKs, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, hn⟩, h2⟩, h3⟩, h4⟩ := h
  have ha : 0 < a := by
    simp only [BesselK.momOK, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact (Nat.two_pow_pos e).trans_le h1.1.1.1.1
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have hm := BesselK.momK_ok (P := P) (N := N + 3) (Ne := Ne) (Nl := Nl) hG h1
  push_cast at hm
  have hm := BesselK.ordK_ok (show n ≤ 2 by omega) (by positivity : 0 < (a : ℝ) / 2 ^ j) _ 0 (hm.congr fun i => by rw [zero_add])
  have hv : 0 < en ∧ C.v - C.u ≤ C.b := by
    unfold coefOK at h4; split at h4
    · exact absurd h4 Bool.false_ne_true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4; exact ⟨h4.1.1.1.1.2, h4.1.2⟩
  have h3' : 256 * ((C.b : ℝ) + en) + 2 ^ C.s ≤ 256 * (a * 2 ^ (C.s - j)) := by exact_mod_cast h3
  have e' : (a : ℝ) / 2 ^ j = a * 2 ^ (C.s - j) / 2 ^ C.s := by
    conv_rhs => rw [h2, pow_add, Nat.add_sub_cancel_left]
    field_simp
  have t : Tay (fun x => 2 ^ 3 * lapK n 0 x) ((a : ℝ) / 2 ^ j) C := by
    refine coef_tay (F := lapK n 0) (hm.congr fun i => by rw [zero_add]) h4 (by simp) fun z hz => ?_
    refine lapK_taylor1 hn (div_pos (show (0 : ℝ) < en by exact_mod_cast hv.1) hs) hz ?_ N
    rw [e', ← sub_div, ← sub_div, le_div_iff₀ hs]
    linarith only [h3']
  have hv' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast hv.2
  have en0 : (0 : ℝ) ≤ en := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ C.b := Nat.cast_nonneg _
  have c0 : 0 < (a : ℝ) / 2 ^ j := by positivity
  obtain ⟨t1, t2⟩ := t
  refine ⟨by rw [kF_of_pos c0]; exact t1, fun z h1 h2 => ?_⟩
  have z0 : 0 < (a : ℝ) / 2 ^ j + z := by
    have : 0 < (a : ℝ) / 2 ^ j + ((C.u : ℝ) - C.v) / 2 ^ C.s := by
      rw [e', ← add_div]; exact div_pos (by linarith only [h3', hs, en0, hv']) hs
    linarith only [this, h1]
  rw [kF_of_pos c0, kF_of_pos z0]
  exact t2 z h1 h2

end Mathri.Special.BesselK.F64
