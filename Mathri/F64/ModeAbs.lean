/-
Binary64 operations in any rounding mode with an absolute bound of the rounding: below `2^-j` in magnitude
it is at most `2^-(j+53)` (`roundAtM_abs`), half of the relative bound for a value just below a power
of two. `mulM_abs` and `fmaM_abs` are one operation on inexact operands, as `Mathri.Atan.sq_mulB` and
`sq_fmaB` are in round-to-nearest; `dir_faithful` is the last rounding of a value moved against the
direction of the mode.
-/
module

public import Mathri.F64.Mode
public import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.Err

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- A rounding in any mode is within an ulp. -/
theorem roundAtM_ulp (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ ulp z := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ z

/-- **The absolute bound**: a value of at most `2^-j` is rounded by at most `2^-(j+53)`. -/
theorem roundAtM_abs (m : Mode) {z : ℝ} {j : ℕ} (hj : j ≤ 900) (h : |z| ≤ 1 / 2 ^ j) :
    |Model.roundAt fmt z m - z| ≤ 1 / 2 ^ (j + 53) := by
  have e1 : (1 : ℝ) / 2 ^ j = 2 ^ (-(j : ℤ)) := by rw [zpow_neg, zpow_natCast, one_div]
  have e2 : (1 : ℝ) / 2 ^ (j + 53) = 2 ^ (-(j : ℤ) - 53) := by
    rw [show -(j : ℤ) - 53 = -((j + 53 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, one_div]
  by_cases h0 : z = 0
  · rw [h0, roundAtM_of_onGrid m onGrid_zero, sub_zero, abs_zero]; positivity
  rcases lt_or_eq_of_le h with h | h
  · rw [e1] at h
    rw [e2]
    exact (roundAtM_ulp m z).trans (ulp_le_of_lt h0 (by omega) h)
  · have g : OnGrid ((2 : ℝ) ^ (-(j : ℤ))) := by
      simpa using onGrid_of_int 1 (-(j : ℤ)) (by norm_num) (by omega)
    have gz : OnGrid z := by
      rw [e1] at h
      rcases abs_cases z with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] at h
      · rw [h]; exact g
      · rw [show z = -(2 : ℝ) ^ (-(j : ℤ)) by linarith only [h]]; exact onGrid_neg g
    rw [roundAtM_of_onGrid m gz, sub_self, abs_zero]; positivity

private theorem mul_le' {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem size {x X E M : ℝ} (e : |x - X| ≤ E) (h : |X| ≤ M) : |x| ≤ M + E := by
  have := abs_sub_abs_le_abs_sub x X; linarith only [this, e, h]

private theorem big1023 {x : ℝ} {j : ℕ} (h : x ≤ 1 / 2 ^ j) : x ≤ (2 : ℝ) ^ (1023 : ℤ) := by
  refine h.trans (le_trans ?_ (one_le_zpow₀ (by norm_num) (by norm_num)))
  rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)

private theorem err2 {a b A B EA EB MA MB : ℝ} (ea : |a - A| ≤ EA) (eb : |b - B| ≤ EB) (hA : |A| ≤ MA)
    (hB : |B| ≤ MB) : |a * b - A * B| ≤ (MA + EA) * EB + MB * EA := by
  have k1 := mul_le' (size ea hA) eb
  have k2 := mul_le' hB ea
  rw [show a * b - A * B = a * (b - B) + B * (a - A) by ring]
  exact (abs_add_le _ _).trans (add_le_add k1 k2)

/-- One multiplication on inexact operands in the mode `m`, below `2^-j`. -/
theorem mulM_abs (m : Mode) {a b : Binary64} {A B EA EB MA MB M E : ℝ} (j : ℕ) (fa : Fin64 a) (fb : Fin64 b)
    (ea : |val a - A| ≤ EA) (eb : |val b - B| ≤ EB) (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hj : j ≤ 900)
    (hM : MA * MB ≤ M) (hb : (MA + EA) * (MB + EB) ≤ 1 / 2 ^ j)
    (hE : (MA + EA) * EB + MB * EA + 1 / 2 ^ (j + 53) ≤ E) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧ |val (ExecFloat.Binary.mul a b m) - A * B| ≤ E ∧
      |A * B| ≤ M := by
  have hp := (mul_le' (size ea hA) (size eb hB)).trans hb
  obtain ⟨f, v⟩ := mulM_spec m fa fb (big1023 hp)
  have r := roundAtM_abs m hj hp
  rw [← v] at r
  refine ⟨f, ?_, (mul_le' hA hB).trans hM⟩
  have := abs_sub_le (val (ExecFloat.Binary.mul a b m)) (val a * val b) (A * B)
  linarith only [this, r, err2 ea eb hA hB, hE]

/-- One FMA on inexact operands in the mode `m`, below `2^-j`. -/
theorem fmaM_abs (m : Mode) {a b c : Binary64} {A B C EA EB EC MA MB MC M E : ℝ} (j : ℕ) (fa : Fin64 a)
    (fb : Fin64 b) (fc : Fin64 c) (ea : |val a - A| ≤ EA) (eb : |val b - B| ≤ EB) (ec : |val c - C| ≤ EC)
    (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hC : |C| ≤ MC) (hj : j ≤ 900) (hM : MA * MB + MC ≤ M)
    (hb : (MA + EA) * (MB + EB) + (MC + EC) ≤ 1 / 2 ^ j)
    (hE : (MA + EA) * EB + MB * EA + EC + 1 / 2 ^ (j + 53) ≤ E) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧ |val (ExecFloat.Binary.fma a b c m) - (A * B + C)| ≤ E ∧
      |A * B + C| ≤ M := by
  have hp : |val a * val b + val c| ≤ 1 / 2 ^ j :=
    (abs_add_le _ _).trans ((add_le_add (mul_le' (size ea hA) (size eb hB)) (size ec hC)).trans hb)
  obtain ⟨f, v⟩ := fmaM_val m fa fb fc (big1023 hp)
  have r := roundAtM_abs m hj hp
  rw [← v] at r
  refine ⟨f, ?_, ((abs_add_le _ _).trans (add_le_add (mul_le' hA hB) hC)).trans hM⟩
  have t1 := abs_sub_le (val (ExecFloat.Binary.fma a b c m)) (val a * val b + val c) (A * B + C)
  have t2 := abs_add_le (val a * val b - A * B) (val c - C)
  rw [show val a * val b - A * B + (val c - C) = val a * val b + val c - (A * B + C) by ring] at t2
  linarith only [t1, t2, r, err2 ea eb hA hB, ec, hE]

/-- **One directed rounding** is faithful for a value on the side of `f` that the mode rounds away from, by
at most an ulp: below `f` in round-up, above a positive `f` in the others. -/
theorem dir_faithful {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {v f : ℝ} (f0 : 0 < f)
    (hu : m = .up → v ≤ f ∧ f ≤ v + ulp f) (hd : m ≠ .up → f ≤ v ∧ v ≤ f + ulp f) :
    |Model.roundAt fmt v m - f| ≤ ulp f := by
  have up_le : ∀ z : ℝ, z ≤ Model.roundAt fmt z .up := fun z =>
    (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1
  have dn_le : ∀ z : ℝ, Model.roundAt fmt z .down ≤ z := fun z =>
    (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1
  have e : ∀ m', |Model.roundAt fmt f m' - f| ≤ ulp f := fun m' => roundAtM_ulp m' f
  by_cases h : m = .up
  · subst h
    obtain ⟨h1, h2⟩ := hu rfl
    have k1 := Model.roundAt_mono fmt h1 .up
    have k2 := (abs_le.1 (e .up)).2
    have k3 := up_le v
    rw [abs_le]; constructor <;> linarith only [k1, k2, k3, h2]
  · obtain ⟨h1, h2⟩ := hd h
    have k1 := Model.roundAt_mono fmt h1 m
    have k2 := (abs_le.1 (e m)).1
    have k3 : Model.roundAt fmt v m ≤ v := by
      rcases hm with c | c | c
      · rw [c]; exact dn_le v
      · exact absurd c h
      · rw [c]
        exact ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v).1 (f0.le.trans h1)).2.1
    rw [abs_le]; constructor <;> linarith only [k1, k2, k3, h2]

end Mathri.F64
