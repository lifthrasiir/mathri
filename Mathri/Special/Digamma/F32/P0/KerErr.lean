/-
The errors of the two parts of the fast binary32 `digamma` (`Mathri.Special.Digamma.F32.P0.Ker`) in every rounding mode: `posM` against
`ψ` (`posM_spec`) and `cotM` against the cotangent (`cotM_spec`).
-/
module

public import Mathri.Special.Digamma.F32.P0.KerReal
import Mathri.Special.Digamma.F32.P0.KerLn
import Mathri.Special.Digamma.F32.P0.KerSum
import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.Lgamma.F32.Log
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Digamma.F32.Fast

open Mathri.IR Mathri.F64 Mathri.Asinh Mathri.Special.Digamma FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem one64 : Fin64 (d64 w1) ∧ val (d64 w1) = 1 := by
  have := of_decodes (w := w1) (q := 1) (by decide +kernel); push_cast at this; exact this

private theorem eight64 : Fin64 (d64 w8) ∧ val (d64 w8) = 8 := by
  have := of_decodes (w := w8) (q := 8) (by decide +kernel); push_cast at this; exact this

private theorem three64 : Fin64 (d64 w3) ∧ val (d64 w3) = 3 := by
  have := of_decodes (w := w3) (q := 3) (by decide +kernel); push_cast at this; exact this

private theorem cut64 : Fin64 (d64 wCut) ∧ val (d64 wCut) = 2 ^ 40 := by
  have := of_decodes (w := wCut) (q := 2 ^ 40) (by decide +kernel); push_cast at this; exact this

/-! ## `ψ(b)` -/

theorem aP_bd {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 8) : 0 ≤ aP v ∧ aP v ≤ 7 / 100 := by
  have q : ∀ n : ℕ, v ^ n ≤ (1 / 8) ^ n ∧ 0 ≤ v ^ n := fun n => ⟨pow_le_pow_left₀ h0 h1 n, by positivity⟩
  have q2 := q 2; have q4 := q 4; have q6 := q 6; have q8 := q 8
  have e : v ^ 4 ≤ v ^ 2 := pow_le_pow_of_le_one h0 (h1.trans (by norm_num)) (by norm_num)
  have e8 : v ^ 8 ≤ v ^ 2 := pow_le_pow_of_le_one h0 (h1.trans (by norm_num)) (by norm_num)
  rw [show aP v = v / 2 + v ^ 2 * (6004799503160661 / 2 ^ 56) - v ^ 4 * (4803839602528529 / 2 ^ 59) +
    v ^ 6 * (285942833483841 / 2 ^ 56) - v ^ 8 * (4803839602528529 / 2 ^ 60) by unfold aP; ring]
  norm_num at q2 q4 q6 q8 ⊢
  constructor
  · linarith only [h0, e, e8, q2.2, q4.2, q6.2]
  · linarith only [h1, q2.1, q4.2, q6.1, q8.2]

/-- The cut of the shift. -/
private theorem cut_spec {b : Binary64} (fb : Fin64 b) (h0 : 1 / 2 ^ 27 ≤ val b) :
    Fin64 (if b < d64 wCut then b else d64 wCut) ∧ 1 / 2 ^ 27 ≤ val (if b < d64 wCut then b else d64 wCut) ∧
      val (if b < d64 wCut then b else d64 wCut) ≤ 2 ^ 40 ∧
      |sR (val (if b < d64 wCut then b else d64 wCut)) - sR (val b)| ≤ 4 / 2 ^ 39 ∧
      sR (val (if b < d64 wCut then b else d64 wCut)) ≤ 8 / val b + 4 / 2 ^ 39 := by
  have B0 : 0 < val b := lt_of_lt_of_le (by positivity) h0
  have hlt : b < d64 wCut ↔ val b < 2 ^ 40 := by rw [F64.lt_iff fb cut64.1, cut64.2]
  by_cases h : val b < 2 ^ 40
  · rw [ite_eq_left (hlt.2 h)]
    exact ⟨fb, h0, h.le, by rw [sub_self, abs_zero]; positivity, by
      have := (sR_le B0).1; have p : (0 : ℝ) ≤ 4 / 2 ^ 39 := by positivity
      linarith only [this, p]⟩
  · rw [ite_eq_right (fun c => h (hlt.1 c)), cut64.2]
    have h' := not_lt.1 h
    have s1 := sR_le (b := 2 ^ 40) (by positivity)
    have s2 := sR_le B0
    have e1 : (8 : ℝ) / 2 ^ 40 = 4 / 2 ^ 39 := by norm_num
    have e2 : 8 / val b ≤ 8 / 2 ^ 40 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h'
    have p1 : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
    have p2 : 0 < 1 / val b := by positivity
    have p3 : 0 < 8 / val b := by positivity
    refine ⟨cut64.1, by norm_num, le_rfl, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith only [s1.1, s1.2, s2.1, s2.2, e1, e2, p1, p2]
    · linarith only [s1.1, e1, p3]

private theorem pos_real {y d L A S Sc Sb ℓ ℓ0 a P U : ℝ} (h1 : |L - ℓ| ≤ 1 / 2 ^ 40) (h2 : |ℓ - ℓ0| ≤ 2 / 2 ^ 52) (h3 : |A - a| ≤ 1 / 2 ^ 50)
    (h4 : |d - (L - A)| ≤ 100 / 2 ^ 52 + 1 / 2 ^ 1000) (h5 : |S - Sc| ≤ 45 / 2 ^ 51 * Sc) (h6 : |Sc - Sb| ≤ 4 / 2 ^ 39) (h7 : Sc ≤ 8 * U + 4 / 2 ^ 39)
    (h8 : |y - (d - S)| ≤ (110 + 9 * U) / 2 ^ 52 + 1 / 2 ^ 1000) (h9 : |P + Sb - (ℓ0 - a)| ≤ 5 / 2 ^ 39) (hU : 0 < U) :
    |y - P| ≤ 10 / 2 ^ 39 + U / 2 ^ 41 := by
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
  generalize (1 : ℝ) / 2 ^ 1000 = T at h4 h8 t
  rw [abs_le] at *
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 t ⊢
  constructor
  · linarith only [h1.1, h2.1, h3.2, h4.1, h5.2, h6.2, h7, h8.1, h9.2, hU, t]
  · linarith only [h1.2, h2.2, h3.1, h4.2, h5.1, h6.1, h7, h8.2, h9.1, hU, t]

/-- **`ψ(b)`**, for `2^-27 ≤ b ≤ 2^128`. -/
theorem posM_spec (m : Mode) {b : Binary64} (fb : Fin64 b) (h0 : 1 / 2 ^ 27 ≤ val b) (h1 : val b ≤ 2 ^ 128) :
    Fin64 (posM m b) ∧ |val (posM m b) - psi (val b)| ≤ 10 / 2 ^ 39 + 1 / val b / 2 ^ 41 := by
  have B0 : 0 < val b := lt_of_lt_of_le (by positivity) h0
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have sm6 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fz, ez, -⟩ := addS m fb eight64.1 (S := val b + 8) (by rw [eight64.2, abs_of_pos (by linarith only [B0])])
    (by linarith only [h1, show (2 : ℝ) ^ 128 + 8 ≤ 2 ^ 1000 by norm_num])
  rw [eight64.2] at ez
  have ez' : |val (add64M m b (d64 w8)) - (val b + 8)| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 900) * (val b + 8) := by
    refine ez.trans ?_
    have : 1 / 2 ^ 900 * 1 ≤ 1 / 2 ^ 900 * (val b + 8) := mul_le_mul_of_nonneg_left (by linarith only [B0]) (by positivity)
    rw [add_mul]; linarith only [this, sm]
  obtain ⟨-, hlog⟩ := Mathri.Lgamma.log_near (by linarith only [B0]) ez'
  have z8 : 8 ≤ val (add64M m b (d64 w8)) := by
    obtain ⟨-, v⟩ := addM_spec m fb eight64.1 (by
      rw [eight64.2, abs_of_pos (by linarith only [B0])]
      linarith only [h1, show (2 : ℝ) ^ 128 + 8 ≤ 2 ^ (1023 : ℤ) by norm_num])
    change 8 ≤ val (ExecFloat.Binary.add b (d64 w8) m)
    rw [v, eight64.2]
    have g : OnGrid (8 : ℝ) := by simpa using onGrid_of_int 8 0 (by norm_num) (by norm_num)
    have := FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt_mono fmt (show (8 : ℝ) ≤ val b + 8 by linarith only [B0]) m
    rwa [roundAtM_of_onGrid m g] at this
  have zu : val (add64M m b (d64 w8)) ≤ 2 ^ 129 := by
    have := (abs_le.1 ez').2
    have t : (1 / 2 ^ 52 + 1 / 2 ^ 900) * (val b + 8) ≤ 1 / 4 * (val b + 8) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [B0])
    linarith only [this, t, h1, show (5 : ℝ) / 4 * (2 ^ 128 + 8) ≤ 2 ^ 129 by norm_num]
  obtain ⟨fL, eL⟩ := lnM_spec m fz z8 zu
  obtain ⟨fc, c0, c1, c2, c3⟩ := cut_spec fb h0
  obtain ⟨fS, eS⟩ := sM_spec m fc c0 c1
  unfold posM
  dsimp only
  set z := add64M m b (d64 w8)
  set c := if b < d64 wCut then b else d64 wCut
  -- `1/z`
  have V0 : 0 < 1 / (val b + 8) := by positivity
  have V1 : 1 / (val b + 8) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith only [B0])
  have Z0 : 0 < val z := by linarith only [z8]
  have hz1 : |1 / val z - 1 / (val b + 8)| ≤ 1 / 8 * (1 / 2 ^ 52 + 1 / 2 ^ 900) := by
    rw [show 1 / val z - 1 / (val b + 8) = -((val z - (val b + 8)) / (val b + 8)) * (1 / val z) by field_simp; ring, abs_mul, abs_neg,
      abs_div, abs_of_pos (show 0 < val b + 8 by linarith only [B0]), abs_of_pos (by positivity : 0 < 1 / val z), mul_comm (1 / 8 : ℝ)]
    exact mul_le_mul ((div_le_iff₀ (by linarith only [B0])).2 ez') (one_div_le_one_div_of_le (by norm_num) z8) (by positivity) (by positivity)
  obtain ⟨fv, ev, -⟩ := divS m one64.1 fz Z0.ne' (S := 1 / 8) (by
    rw [one64.2, abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le (by norm_num) z8) (by norm_num)
  rw [one64.2] at ev
  have ev' : |val (div64M m (d64 w1) z) - 1 / (val b + 8)| ≤ 1 / 2 ^ 53 := by
    have := abs_add_le (val (div64M m (d64 w1) z) - 1 / val z) (1 / val z - 1 / (val b + 8))
    rw [sub_add_sub_cancel] at this
    refine this.trans ((add_le_add ev hz1).trans ?_)
    linarith only [sm6, show 1 / 8 / 2 ^ 52 + 1 / 2 ^ 60 + 1 / 8 * (1 / 2 ^ 52 + 1 / 2 ^ 900) ≤ (1 : ℝ) / 2 ^ 53 by norm_num]
  obtain ⟨fA, eA⟩ := aOps_spec m fv (V := 1 / (val b + 8)) (by rw [abs_of_pos V0]; exact V1.trans (by norm_num)) ev'
  have hA := aP_bd V0.le V1
  have hser := psi_ser8 (z := val b + 8) (by linarith only [B0])
  rw [psi_shift B0] at hser
  change Fin64 (aM m (div64M m (d64 w1) z)) at fA
  change |val (aM m (div64M m (d64 w1) z)) - aP (1 / (val b + 8))| ≤ _ at eA
  have he1 := Mathri.Lgamma.e1_le
  have hl0 : 0 ≤ Real.log (val b + 8) := Real.log_nonneg (by linarith only [B0])
  have hl1 : Real.log (val b + 8) ≤ 91 := by
    have h3 : Real.log (val b + 8) ≤ Real.log (2 ^ 129) :=
      Real.log_le_log (by linarith only [B0]) (by linarith only [h1, show (2 : ℝ) ^ 128 + 8 ≤ 2 ^ 129 by norm_num])
    rw [Real.log_pow] at h3; push_cast at h3
    linarith only [h3, Mathri.Real.log2_lt]
  have hlog' : |Real.log (val z) - Real.log (val b + 8)| ≤ 2 / 2 ^ 52 := hlog.trans (he1.trans (by norm_num))
  set L := lnM m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z))
  set A := aM m (div64M m (d64 w1) z)
  set a := aP (1 / (val b + 8))
  set ℓ := Real.log (val b + 8)
  have bL : |val L| ≤ 92 := by
    have := abs_le.1 (eL.trans (show (1 : ℝ) / 2 ^ 40 ≤ 1 / 4 by norm_num))
    have h3 := abs_le.1 (hlog'.trans (show (2 : ℝ) / 2 ^ 52 ≤ 1 / 4 by norm_num))
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, h3.1, h3.2, hl0, hl1]
  have bA : |val A| ≤ 1 := by
    have := abs_le.1 (eA.trans (show (1 : ℝ) / 2 ^ 50 ≤ 1 / 4 by norm_num))
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hA.1, hA.2]
  obtain ⟨fd, ed, bd⟩ := subS m fL fA (S := 100) ((abs_sub _ _).trans (by linarith only [bL, bA])) (by norm_num)
  have U0 : 0 < 1 / val b := by positivity
  have U1 : 1 / val b ≤ 2 ^ 27 := by
    rw [div_le_iff₀ B0]; have := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 2 ^ 27); norm_num at this ⊢; linarith only [this]
  have e8 : 8 / val b = 8 * (1 / val b) := by ring
  rw [e8] at c3
  have bS : |val (sM m c)| ≤ 1 + 17 / 2 * (1 / val b) := by
    have h3 := abs_sub_abs_le_abs_sub (val (sM m c)) (sR (val c))
    have sc0 : 0 < sR (val c) := lt_of_lt_of_le (by positivity) (sR_le (lt_of_lt_of_le (by positivity) c0)).2
    rw [abs_of_pos sc0] at h3
    have h4 : 45 / 2 ^ 51 * sR (val c) ≤ 1 / 64 * sR (val c) := mul_le_mul_of_nonneg_right (by norm_num) sc0.le
    have h5 : (4 : ℝ) / 2 ^ 39 ≤ 1 / 64 := by norm_num
    linarith only [h3, h4, h5, eS, c3, U0]
  obtain ⟨fy, ey, -⟩ := subS m fd fS (S := 102 + 17 / 2 * (1 / val b)) (by
      refine (abs_sub _ _).trans ?_
      have h3 : (100 : ℝ) / 2 ^ 52 ≤ 1 / 4 := by norm_num
      linarith only [bd, bS, h3, sm6, show (1 : ℝ) / 2 ^ 60 ≤ 1 / 4 by norm_num])
    (by linarith only [U1, show (102 : ℝ) + 17 / 2 * 2 ^ 27 ≤ 2 ^ 1000 by norm_num])
  refine ⟨fy, pos_real (y := val (sub64M m (sub64M m L A) (sM m c))) (U := 1 / val b) eL hlog' eA ed eS c2 c3 (ey.trans ?_) hser U0⟩
  have : (102 + 17 / 2 * (1 / val b)) / 2 ^ 52 ≤ (110 + 9 * (1 / val b)) / 2 ^ 52 :=
    div_le_div_of_nonneg_right (by linarith only [U0]) (by positivity)
  linarith only [this]

/-! ## The cotangent -/

private theorem quo_eq {n d N D : ℝ} (hd : d ≠ 0) (hD : D ≠ 0) : n / d - N / D = ((n - N) - N * ((d - D) / D)) / d := by
  field_simp; ring

private theorem quo_split {V : ℝ} (hV : V ≠ 0) (hD : 1 - V * V ≠ 0) :
    (1 - V * V * 3) / (V * (1 - V * V)) = 1 / V - 2 * V / (1 - V * V) := by
  rw [eq_sub_iff_add_eq, div_add_div _ _ (mul_ne_zero hV hD) hD, div_eq_div_iff (mul_ne_zero (mul_ne_zero hV hD) hD) hV]
  ring

private theorem cot_real {w q p3 n d1 d V W : ℝ} (hV : V ≠ 0) (hV1 : |V| ≤ 51 / 100) (hW : W = V * V)
    (e1 : |w - W| ≤ 1 / 2 ^ 53) (e2 : |p3 - w * 3| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 1000) (e3 : |n - (1 - p3)| ≤ 2 / 2 ^ 52 + 1 / 2 ^ 1000)
    (e4 : |d1 - (1 - w)| ≤ 2 / 2 ^ 52 + 1 / 2 ^ 1000) (e5 : |d - V * d1| ≤ 2 * |V| / 2 ^ 52 + 1 / 2 ^ 1000) (e5' : 1 / 2 ^ 1000 ≤ |V| / 2 ^ 53)
    (hQ : q = n / d) : |q - (1 - W * 3) / (V * (1 - W))| ≤ 1 / |V| * (1 / 2 ^ 47) ∧ |q| ≤ 3 / 2 / |V| ∧ d ≠ 0 := by
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
  have a0 : 0 < |V| := abs_pos.2 hV
  have hW0 : 0 ≤ W := by rw [hW]; exact mul_self_nonneg V
  have hW1 : W ≤ 2601 / 10000 := by
    rw [hW, ← abs_mul_abs_self]; have := mul_le_mul hV1 hV1 a0.le (by norm_num); linarith only [this]
  have n1 : |n - (1 - W * 3)| ≤ 5 / 2 ^ 52 := by
    generalize (1 : ℝ) / 2 ^ 1000 = T at e2 e3 t
    rw [abs_le] at *; norm_num at e1 e2 e3 t ⊢
    constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, t]
  have n2 : |d1 - (1 - W)| ≤ 3 / 2 ^ 52 := by
    generalize (1 : ℝ) / 2 ^ 1000 = T at e4 t
    rw [abs_le] at *; norm_num at e1 e4 t ⊢
    constructor <;> linarith only [e1.1, e1.2, e4.1, e4.2, t]
  have n3 : |d - V * (1 - W)| ≤ 6 / 2 ^ 52 * |V| := by
    have h1 := abs_add_le (d - V * d1) (V * (d1 - (1 - W)))
    rw [show d - V * d1 + V * (d1 - (1 - W)) = d - V * (1 - W) by ring, abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left n2 a0.le
    have h3 : 2 * |V| / 2 ^ 52 + |V| / 2 ^ 53 + |V| * (3 / 2 ^ 52) ≤ 6 / 2 ^ 52 * |V| := by
      rw [show 2 * |V| / 2 ^ 52 + |V| / 2 ^ 53 + |V| * (3 / 2 ^ 52) = 11 / 2 / 2 ^ 52 * |V| by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) a0.le
    linarith only [h1, h2, h3, e5, e5']
  have hD : 7399 / 10000 * |V| ≤ |V * (1 - W)| := by
    rw [abs_mul, abs_of_pos (show 0 < 1 - W by linarith only [hW1]), mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hW1]) a0.le
  have hd : 7398 / 10000 * |V| ≤ |d| := by
    have h1 := abs_sub_abs_le_abs_sub (V * (1 - W)) d
    rw [abs_sub_comm] at h1
    have h2 : 6 / 2 ^ 52 * |V| ≤ 1 / 10000 * |V| := mul_le_mul_of_nonneg_right (by norm_num) a0.le
    linarith only [h1, h2, n3, hD]
  have d0 : 0 < |d| := lt_of_lt_of_le (by positivity) hd
  have dn : d ≠ 0 := abs_pos.1 d0
  have D0 : V * (1 - W) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hD)
  have hN : |1 - W * 3| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hW0, hW1]
  have key : |q - (1 - W * 3) / (V * (1 - W))| ≤ 1 / |V| * (1 / 2 ^ 47) := by
    have e : q - (1 - W * 3) / (V * (1 - W)) = ((n - (1 - W * 3)) - (1 - W * 3) * ((d - V * (1 - W)) / (V * (1 - W)))) / d := by
      rw [hQ]; exact quo_eq dn D0
    rw [e, abs_div, div_le_iff₀ d0]
    have h1 := abs_sub (n - (1 - W * 3)) ((1 - W * 3) * ((d - V * (1 - W)) / (V * (1 - W))))
    have h2 : |(d - V * (1 - W)) / (V * (1 - W))| ≤ 9 / 2 ^ 52 := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 D0)]
      refine n3.trans ?_
      have := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 9 / 2 ^ 52)
      have h4 : 6 / 2 ^ 52 * |V| ≤ 9 / 2 ^ 52 * (7399 / 10000) * |V| := mul_le_mul_of_nonneg_right (by norm_num) a0.le
      linarith only [this, h4]
    have h3 : |(1 - W * 3) * ((d - V * (1 - W)) / (V * (1 - W)))| ≤ 1 * (9 / 2 ^ 52) := by
      rw [abs_mul]; exact mul_le_mul hN h2 (abs_nonneg _) (by norm_num)
    have h4 : 1 / |V| * (1 / 2 ^ 47) * (7398 / 10000 * |V|) ≤ 1 / |V| * (1 / 2 ^ 47) * |d| := mul_le_mul_of_nonneg_left hd (by positivity)
    have h5 : 1 / |V| * (1 / 2 ^ 47) * (7398 / 10000 * |V|) = 1 / 2 ^ 47 * (7398 / 10000) := by field_simp
    rw [h5] at h4
    refine le_trans ?_ h4
    norm_num at h1 h3 n1 ⊢
    linarith only [h1, h3, n1]
  refine ⟨key, ?_, dn⟩
  have h1 := abs_sub_abs_le_abs_sub q ((1 - W * 3) / (V * (1 - W)))
  have h2 : |(1 - W * 3) / (V * (1 - W))| ≤ 14 / 10 * (1 / |V|) := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 D0)]
    have := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 14 / 10 * (1 / |V|))
    have e : 14 / 10 * (1 / |V|) * (7399 / 10000 * |V|) = 14 / 10 * (7399 / 10000) := by field_simp
    rw [e] at this
    linarith only [this, hN]
  have h3 : 1 / |V| * (1 / 2 ^ 47) ≤ 1 / |V| * (1 / 10) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  rw [show 3 / 2 / |V| = 3 / 2 * (1 / |V|) by ring]
  linarith only [h1, h2, h3, key]

theorem qP_bd {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 2) : 0 ≤ qP w ∧ qP w ≤ 3 / 2 := by
  have q : ∀ n : ℕ, w ^ n ≤ (1 / 2) ^ n ∧ 0 ≤ w ^ n := fun n => ⟨pow_le_pow_left₀ h0 h1 n, by positivity⟩
  have q1 := q 1; have q2 := q 2; have q3 := q 3; have q4 := q 4; have q5 := q 5; have q6 := q 6; have q7 := q 7; have q8 := q 8
  rw [show qP w = 2904524823136211 / 2 ^ 51 + w ^ 1 * (5932014154646659 / 2 ^ 55) + w ^ 2 * (1249699319850057 / 2 ^ 55) +
    w ^ 3 * (4700871642552041 / 2 ^ 59) + w ^ 4 * (573333526404287 / 2 ^ 58) + w ^ 5 * (2269747834427425 / 2 ^ 62) +
    w ^ 6 * (2259657344839851 / 2 ^ 64) + w ^ 7 * (4510526850871055 / 2 ^ 67) + w ^ 8 * (1126666110619955 / 2 ^ 67) by unfold qP; ring]
  norm_num at q1 q2 q3 q4 q5 q6 q7 q8 ⊢
  constructor
  · linarith only [q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, q8.2]
  · linarith only [q1.1, q2.1, q3.1, q4.1, q5.1, q6.1, q7.1, q8.1]

/-- The cotangent over the reals. -/
noncomputable def cR (v : ℝ) : ℝ := Real.pi * Real.tan (Real.pi * -v + Real.pi / 2)

/-- **The cotangent**, for `2^-50 ≤ |v| ≤ 1/2 + 2^-16`. -/
theorem cotM_spec (m : Mode) {v : Binary64} (fv : Fin64 v) (h0 : 1 / 2 ^ 50 ≤ |val v|) (h1 : |val v| ≤ 1 / 2 + 1 / 2 ^ 16) :
    Fin64 (cotM m v) ∧ |val (cotM m v) - cR (val v)| ≤ 3 / 2 ^ 39 + 1 / |val v| / 2 ^ 46 ∧ |cR (val v)| ≤ 2 / |val v| + 1 ∧
      1 / |val v| - 3 ≤ |cR (val v)| := by
  have sm6 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have a0 : 0 < |val v| := lt_of_lt_of_le (by positivity) h0
  have vn : val v ≠ 0 := abs_pos.1 a0
  have h1' : |val v| ≤ 51 / 100 := h1.trans (by norm_num)
  have hW1 : |val v * val v| ≤ 27 / 100 := by
    rw [abs_mul]; have := mul_le_mul h1' h1' a0.le (by norm_num); linarith only [this]
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1' : val v * val v ≤ 27 / 100 := (le_abs_self _).trans hW1
  obtain ⟨fw, ew, -⟩ := mulS m fv fv (S := 27 / 100) hW1 (by norm_num)
  have ew' : |val (mul64M m v v) - val v * val v| ≤ 1 / 2 ^ 53 := ew.trans (by
    linarith only [sm6, show (27 : ℝ) / 100 / 2 ^ 52 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 53 by norm_num])
  obtain ⟨fq, eq⟩ := qOps_spec m fw (W := val v * val v) (hW1.trans (by norm_num)) ew'
  unfold cotM
  dsimp only
  set w := mul64M m v v
  have bw := abs_le.1 (ew'.trans (show (1 : ℝ) / 2 ^ 53 ≤ 1 / 100 by norm_num))
  obtain ⟨f3, e3, b3⟩ := mulS m fw three64.1 (S := 1) (by
    rw [three64.2, abs_le]; constructor <;> linarith only [bw.1, bw.2, hW0, hW1']) (by norm_num)
  rw [three64.2] at e3
  have b3' : |val (mul64M m w (d64 w3))| ≤ 3 / 2 := b3.trans (by
    linarith only [sm6, show (1 : ℝ) + 1 / 2 ^ 52 + 1 / 2 ^ 60 ≤ 3 / 2 by norm_num])
  have c3 := abs_le.1 (e3.trans (show (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 / 100 by linarith only [sm6, show (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 60 ≤ 1 / 100 by norm_num]))
  obtain ⟨fn, en, -⟩ := subS m one64.1 f3 (S := 2) (by
    change |val (d64 w1) - val (mul64M m w (d64 w3))| ≤ 2
    rw [one64.2, abs_le]; constructor <;> linarith only [c3.1, c3.2, bw.1, bw.2, hW0, hW1']) (by norm_num)
  rw [one64.2] at en
  obtain ⟨fd, ed, -⟩ := subS m one64.1 fw (S := 2) (by
    rw [one64.2, abs_le]; constructor <;> linarith only [bw.1, bw.2, hW0, hW1']) (by norm_num)
  rw [one64.2] at ed
  have cd := abs_le.1 (ed.trans (show (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 / 100 by linarith only [sm6, show (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 60 ≤ 1 / 100 by norm_num]))
  have bd1 : |val (sub64M m (d64 w1) w)| ≤ 2 := by
    change |val (ExecFloat.Binary.sub (d64 w1) w m)| ≤ 2
    rw [abs_le]; constructor <;> linarith only [cd.1, cd.2, bw.1, bw.2, hW0, hW1']
  obtain ⟨fD, eD, -⟩ := mulS m fv fd (S := 2 * |val v|) (by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right bd1 a0.le) (by linarith only [h1', show (2 : ℝ) ≤ 2 ^ 1000 by norm_num])
  have tv : (1 : ℝ) / 2 ^ 1000 ≤ |val v| / 2 ^ 53 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 50 / 2 ^ 53 := by norm_num
    exact this.trans (div_le_div_of_nonneg_right h0 (by positivity))
  have R := cot_real vn h1' rfl ew' e3 en ed eD tv rfl
  set n := sub64M m (d64 w1) (mul64M m w (d64 w3))
  set d := mul64M m v (sub64M m (d64 w1) w)
  obtain ⟨r1, r2, r3⟩ := R
  set U := 1 / |val v| with hU
  have U0 : 0 < U := by positivity
  have U2 : 1 ≤ U := by rw [hU, le_div_iff₀ a0]; linarith only [h1']
  have U1 : U ≤ 2 ^ 50 := by
    rw [hU, div_le_iff₀ a0]
    have := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 2 ^ 50); norm_num at this ⊢; linarith only [this]
  have eU : 3 / 2 / |val v| = 3 / 2 * U := by rw [hU]; ring
  rw [eU] at r2
  obtain ⟨fQ, eQ, -⟩ := divS m fn fD r3 (S := 3 / 2 * U) r2 (by linarith only [U1, show (3 : ℝ) / 2 * 2 ^ 50 ≤ 2 ^ 1000 by norm_num])
  have hq := qP_bd hW0 (hW1'.trans (by norm_num))
  have bq := abs_le.1 (eq.trans (show (1 : ℝ) / 2 ^ 49 ≤ 1 / 100 by norm_num))
  have bq' : |val (qM m w)| ≤ 8 / 5 := by rw [abs_le]; constructor <;> linarith only [bq.1, bq.2, hq.1, hq.2]
  obtain ⟨fP, eP, -⟩ := mulS m fv fq (S := 1) (by
    rw [abs_mul]; have := mul_le_mul h1' bq' (abs_nonneg _) (by norm_num); linarith only [this]) (by norm_num)
  have hvq : |val v * val (qM m w) - val v * qP (val v * val v)| ≤ 1 / 2 ^ 49 := by
    rw [← mul_sub, abs_mul]; have := mul_le_mul h1' eq (abs_nonneg _) (by norm_num); norm_num at this ⊢; linarith only [this]
  have hvQ : |val v * qP (val v * val v)| ≤ 4 / 5 := by
    rw [abs_mul, abs_of_nonneg hq.1]; have := mul_le_mul h1' hq.2 hq.1 (by norm_num); linarith only [this]
  set C0 := (1 - val v * val v * 3) / (val v * (1 - val v * val v))
  set P0 := val v * qP (val v * val v)
  have hc := cot_near h1 vn
  change |cR (val v) - (C0 - P0)| ≤ _ at hc
  have R1 : |val (div64M m n d) - C0| ≤ U / 2 ^ 47 + 2 * U / 2 ^ 52 := by
    have := abs_add_le (val (div64M m n d) - val n / val d) (val n / val d - C0)
    rw [sub_add_sub_cancel] at this
    linarith only [this, eQ, r1, sm6, U2, show (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 / 2 ^ 52 by norm_num]
  have R2 : |val (mul64M m v (qM m w)) - P0| ≤ 5 / 2 ^ 51 := by
    have := abs_add_le (val (mul64M m v (qM m w)) - val v * val (qM m w)) (val v * val (qM m w) - P0)
    rw [sub_add_sub_cancel] at this
    linarith only [this, eP, hvq, sm6, show (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 60 + 1 / 2 ^ 49 ≤ 5 / 2 ^ 51 by norm_num]
  -- the size of the quotient
  have hV := abs_le.1 h1'
  have n1 : 1 - val v * val v ≠ 0 := by linarith only [hW1']
  have eC : C0 = 1 / val v - 2 * val v / (1 - val v * val v) := by
    exact quo_split vn n1
  have b2 : |2 * val v / (1 - val v * val v)| ≤ 7 / 5 := by
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_of_pos (show 0 < 1 - val v * val v by linarith only [hW1']),
      div_le_iff₀ (by linarith only [hW1'])]
    linarith only [h1', hW1']
  have hU' : |1 / val v| = U := by rw [abs_div, abs_one]
  have cu := abs_sub (1 / val v) (2 * val v / (1 - val v * val v))
  have cl := abs_sub_abs_le_abs_sub (1 / val v) (2 * val v / (1 - val v * val v))
  rw [← eC, hU'] at cu cl
  have U3 : 19 / 10 ≤ U := by rw [hU, le_div_iff₀ a0]; linarith only [h1']
  have k1 : U / 2 ^ 47 + 2 * U / 2 ^ 52 ≤ 1 / 100 * U := by
    rw [show U / 2 ^ 47 + 2 * U / 2 ^ 52 = (1 / 2 ^ 47 + 2 / 2 ^ 52) * U by ring]; exact mul_le_mul_of_nonneg_right (by norm_num) U0.le
  have k2 : (5 : ℝ) / 2 ^ 51 ≤ 1 / 100 := by norm_num
  have bQ := abs_sub_abs_le_abs_sub (val (div64M m n d)) C0
  have bP := abs_sub_abs_le_abs_sub (val (mul64M m v (qM m w))) P0
  obtain ⟨fy, ey, -⟩ := subS m fQ fP (S := 3 * U) ((abs_sub _ _).trans (by linarith only [bQ, bP, R1, R2, k1, k2, cu, b2, hvQ, U3]))
    (by linarith only [U1, show (3 : ℝ) * 2 ^ 50 ≤ 2 ^ 1000 by norm_num])
  refine ⟨fy, ?_, ?_, ?_⟩
  · have t1 := abs_add_le (val (sub64M m (div64M m n d) (mul64M m v (qM m w))) - (val (div64M m n d) - val (mul64M m v (qM m w))))
      ((val (div64M m n d) - C0) - (val (mul64M m v (qM m w)) - P0))
    have t2 := abs_sub (val (div64M m n d) - C0) (val (mul64M m v (qM m w)) - P0)
    have t3 := abs_add_le ((val (sub64M m (div64M m n d) (mul64M m v (qM m w))) - (val (div64M m n d) - val (mul64M m v (qM m w)))) +
      ((val (div64M m n d) - C0) - (val (mul64M m v (qM m w)) - P0))) ((C0 - P0) - cR (val v))
    rw [abs_sub_comm (C0 - P0)] at t3
    have e : (val (sub64M m (div64M m n d) (mul64M m v (qM m w))) - (val (div64M m n d) - val (mul64M m v (qM m w)))) +
      ((val (div64M m n d) - C0) - (val (mul64M m v (qM m w)) - P0)) + ((C0 - P0) - cR (val v)) =
        val (sub64M m (div64M m n d) (mul64M m v (qM m w))) - cR (val v) := by ring
    rw [e] at t3
    have g : 3 * U / 2 ^ 52 + 1 / 2 ^ 60 + (U / 2 ^ 47 + 2 * U / 2 ^ 52 + 5 / 2 ^ 51) ≤ U / 2 ^ 46 := by
      norm_num; linarith only [U2]
    have ey' : |val (sub64M m (div64M m n d) (mul64M m v (qM m w))) - (val (div64M m n d) - val (mul64M m v (qM m w)))| ≤
        3 * U / 2 ^ 52 + 1 / 2 ^ 60 := ey.trans (by linarith only [sm6])
    linarith only [t1, t2, t3, g, ey', R1, R2, hc]
  · have t1 := abs_sub_abs_le_abs_sub (cR (val v)) (C0 - P0)
    have t2 := abs_sub C0 P0
    rw [show 2 / |val v| = 2 * U by rw [hU]; ring]
    linarith only [t1, t2, hc, cu, b2, hvQ, U3, show (3 : ℝ) / 2 ^ 39 ≤ 1 / 100 by norm_num]
  · have t1 := abs_sub_abs_le_abs_sub (C0 - P0) (cR (val v))
    rw [abs_sub_comm (C0 - P0)] at t1
    have t2 := abs_sub_abs_le_abs_sub C0 P0
    linarith only [t1, t2, hc, cl, b2, hvQ, show (3 : ℝ) / 2 ^ 39 ≤ 1 / 100 by norm_num]

end Mathri.Special.Digamma.F32.Fast
