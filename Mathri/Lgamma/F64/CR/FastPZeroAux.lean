/-
Parts of the zero cells of the lgamma fast model: exact zeros at `u = 0`, the scaled
coefficients and the exact `u = x - c`.
-/
module

public import Mathri.Lgamma.F64.CR.FastPCell
public import Mathri.Lgamma.F64.CR.FastCell
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Real (pv pv_cons)
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

theorem rz : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero

theorem mul_zero_val {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : val a * val b = 0) :
    Fin64 (a * b) ∧ val (a * b) = 0 := by
  have f : Fin64 (a * b) := mul_fin fa fb (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [mul_val f, h, rz]⟩

theorem add_zero_val {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : val a + val b = 0) :
    Fin64 (a + b) ∧ val (a + b) = 0 := by
  have f : Fin64 (a + b) := add_fin fa fb (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [add_val f, h, rz]⟩

private theorem sub_zero_val {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : val a - val b = 0) :
    Fin64 (a - b) ∧ val (a - b) = 0 := by
  have f : Fin64 (a - b) := sub_fin fa fb (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [sub_val f, h, rz]⟩

private theorem fma_zero_val {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h : val a * val b + val c = 0) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧ val (ExecFloat.Binary.fma a b c) = 0 := by
  have f : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin fa fb fc (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [fma_val f, h, rz]⟩

/-- A double-double times zero is exactly zero. -/
theorem ddMulD_zero (nf : Bool) {h : Binary64 × Binary64} {u : Binary64} (f1 : Fin64 h.1)
    (f2 : Fin64 h.2) (fu : Fin64 u) (b1 : |val h.1| ≤ 2 ^ 64) (hu : val u = 0) :
    Fin64 (ddMulD nf h u).1 ∧ Fin64 (ddMulD nf h u).2 ∧ val (ddMulD nf h u).1 = 0 ∧
      val (ddMulD nf h u).2 = 0 := by
  have p := mul_zero_val f1 fu (by rw [hu, mul_zero])
  have tp : Fin64 (pdTP nf h.1 u (h.1 * u)) ∧ val (pdTP nf h.1 u (h.1 * u)) = 0 := by
    cases nf
    · have nn := val_neg p.1
      exact fma_zero_val f1 fu (neg_fin p.1) (by rw [hu, nn, p.2]; ring)
    · have z := dkP_zero f1 fu (by
        refine lt_of_le_of_lt b1 ?_; norm_num) (by rw [hu, abs_zero]; positivity) (Or.inr hu)
      exact ⟨z.2.1, z.2.2.1⟩
  have ma : Fin64 (pdMA nf h.2 u (pdTP nf h.1 u (h.1 * u))) ∧
      val (pdMA nf h.2 u (pdTP nf h.1 u (h.1 * u))) = 0 := by
    cases nf
    · exact fma_zero_val f2 fu tp.1 (by rw [hu, tp.2]; ring)
    · have q := mul_zero_val f2 fu (by rw [hu, mul_zero])
      exact add_zero_val q.1 tp.1 (by rw [q.2, tp.2, add_zero])
  have s := add_zero_val p.1 ma.1 (by rw [p.2, ma.2, add_zero])
  have d := sub_zero_val s.1 p.1 (by rw [s.2, p.2, sub_zero])
  have e := sub_zero_val ma.1 d.1 (by rw [ma.2, d.2, sub_zero])
  exact ⟨s.1, e.1, s.2, e.2⟩

/-- The double-double sum of zero and zero. -/
theorem ddAdd_zero {a b : Binary64 × Binary64} (f1 : Fin64 a.1) (f2 : Fin64 a.2)
    (g1 : Fin64 b.1) (g2 : Fin64 b.2) (h1 : val a.1 = 0) (h2 : val a.2 = 0) (h3 : val b.1 = 0)
    (h4 : val b.2 = 0) :
    Fin64 (ddAdd a b).1 ∧ Fin64 (ddAdd a b).2 ∧ val (ddAdd a b).1 = 0 ∧
      val (ddAdd a b).2 = 0 := by
  have s := add_zero_val f1 g1 (by rw [h1, h3, add_zero])
  have bb := sub_zero_val s.1 f1 (by rw [s.2, h1, sub_zero])
  have x := sub_zero_val s.1 bb.1 (by rw [s.2, bb.2, sub_zero])
  have y := sub_zero_val f1 x.1 (by rw [h1, x.2, sub_zero])
  have w := sub_zero_val g1 bb.1 (by rw [h3, bb.2, sub_zero])
  have e := add_zero_val y.1 w.1 (by rw [y.2, w.2, add_zero])
  have l := add_zero_val f2 g2 (by rw [h2, h4, add_zero])
  have t := add_zero_val e.1 l.1 (by rw [e.2, l.2, add_zero])
  have z1 := add_zero_val s.1 t.1 (by rw [s.2, t.2, add_zero])
  have d := sub_zero_val z1.1 s.1 (by rw [z1.2, s.2, sub_zero])
  have z2 := sub_zero_val t.1 d.1 (by rw [t.2, d.2, sub_zero])
  exact ⟨z1.1, z2.1, z1.2, z2.2⟩

private theorem pv_scale (e : ℕ) (u : ℝ) : ∀ (l : List ℚ) (n : ℕ),
    pv ((l.zipIdx n).map fun p => p.1 / 2 ^ (p.2 * e)) (u * 2 ^ e) = pv l u / 2 ^ (n * e)
  | [], n => by simp [pv]
  | c :: cs, n => by
    simp only [List.zipIdx_cons, List.map_cons, pv_cons, pv_scale e u cs (n + 1)]
    push_cast
    rw [show (n + 1) * e = n * e + e by ring, pow_add]
    field_simp

theorem cellPv_scale {e : ℕ} {H : List Nat} (h1 : (zfScale e H).all isFinW = true)
    (h2 : H.all isFinW = true) (h : zfScaleOK e H = true) (u : ℝ) :
    cellPv (zfScale e H) (u * 2 ^ e) = cellPv H u := by
  rw [cellPv_eq h1, cellPv_eq h2, of_decide_eq_true h, pv_scale]
  simp

/-- `u = x - c` is exact: `x` and `c` are multiples of `2^(k - 52)`. -/
theorem zf_sub {x c : Binary64} (fx : Fin64 x) (fc : Fin64 c) {R : ℝ} {k : ℕ}
    (hk : k ≤ 4) (hR : R ≤ 1 / 16) (hc : R + 2 ^ k / 2 ≤ |val c|)
    (hx : |val x - val c| ≤ R) :
    ∃ n : ℤ, |n| ≤ 2 ^ 53 ∧ val x - val c = n * 2 ^ ((k : ℤ) - 53) ∧
      Fin64 (x - c) ∧ val (x - c) = val x - val c := by
  have hcx : (2 : ℝ) ^ k / 2 ≤ |val x| := by
    have := abs_sub_abs_le_abs_sub (val c) (val x)
    rw [abs_sub_comm] at this
    linarith only [this, hx, hc]
  have e2 : (2 : ℝ) ^ ((k : ℤ) - 1) = 2 ^ k / 2 := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
  have hk0 : (0 : ℝ) < 2 ^ k / 2 := by positivity
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hx
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) ((k : ℤ) - 1) (e2 ▸ hcx)
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fc) ((k : ℤ) - 1) (by
    rw [e2]; linarith only [hc, hR0])
  have ek : (k : ℤ) - 1 - 52 = (k : ℤ) - 53 := by ring
  rw [ek] at hn hm
  have hd : val x - val c = ((n - m : ℤ) : ℝ) * 2 ^ ((k : ℤ) - 53) := by
    rw [hn, hm]; push_cast; ring
  have hp : (2 : ℝ) ^ (-53 : ℤ) ≤ 2 ^ ((k : ℤ) - 53) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hnm : |n - m| ≤ 2 ^ 53 := by
    have h1 : |((n - m : ℤ) : ℝ)| * 2 ^ (-53 : ℤ) ≤ 1 / 16 := by
      have h2 := mul_le_mul_of_nonneg_left hp (abs_nonneg ((n - m : ℤ) : ℝ))
      have h3 : |((n - m : ℤ) : ℝ)| * 2 ^ ((k : ℤ) - 53) = |val x - val c| := by
        rw [hd, abs_mul, abs_of_pos (two_zpow_pos _)]
      exact (h2.trans_eq h3).trans (hx.trans hR)
    have h4 : |((n - m : ℤ) : ℝ)| ≤ 2 ^ 53 := by
      have : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
      rw [this] at h1
      have : (0 : ℝ) < 2 ^ 53 := by positivity
      rw [mul_one_div, div_le_iff₀ this] at h1
      have e : (1 : ℝ) / 16 * 2 ^ 53 ≤ 2 ^ 53 := by norm_num
      exact h1.trans e
    rw [← Int.cast_abs] at h4
    exact_mod_cast h4
  have hg : OnGrid (val x - val c) := by
    rw [hd]; exact onGrid_of_int_le _ _ hnm (by omega)
  have fd : Fin64 (x - c) := sub_fin fx fc (by
    have : (1 : ℝ) / 16 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hx, hR, this])
  exact ⟨n - m, hnm, hd, fd, by rw [sub_val fd, roundAt_of_onGrid hg]⟩

end Mathri.Lgamma
