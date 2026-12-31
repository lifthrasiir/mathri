/-
The exponent `W = a·(l - 1 - ln l)`, `l = x/a`, as a pair (`eAll`), `W = 0` included, and the pair of `√W` (`rAll`).
-/
module

public import Mathri.Special.GammaInc.ExpA
public import Mathri.Special.GammaInc.ExpE
public import Mathri.Special.GammaInc.RootE
import Mathri.F64.DekkerS
import Mathri.F64.Exact
import Mathri.F64.Sqrt
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

def eAll (b : Bool) (a ia x xs kd : Binary64) (i : ℕ) : Binary64 × Binary64 :=
  let s := ePair b a ia x xs kd i
  eMul b a s.1 s.2

/-- What the pair is, near `W`. -/
structure ENear (E El : Binary64) (W : ℝ) : Prop where
  fE : Fin64 E
  fl : Fin64 El
  sum : |val E + val El - W| ≤ (1 / 2 ^ 62 + 1 / 2 ^ 67) * W
  hi : |val E - W| ≤ 101 / 100 * (1 / 2 ^ 53) * W
  lo : |val El| ≤ 101 / 100 * (1 / 2 ^ 53) * W

/-- `l - 1 - ln l` is 0 or not tiny. -/
theorem T_low {a x : ℝ} (ha : OnGrid a) (hx : OnGrid x) (a1 : 1 ≤ a) (x0 : 0 < x) (h : x ≠ a) : 1 / 2 ^ 112 ≤ expT (x / a) := by
  have a0 : 0 < a := by linarith only [a1]
  have l0 : 0 < x / a := by positivity
  rcases le_or_gt (x / a) (72 / 100) with h1 | h1
  · exact le_trans (by norm_num) (expT_far l0 (.inl h1))
  rcases le_or_gt (138 / 100) (x / a) with h2 | h2
  · exact le_trans (by norm_num) (expT_far l0 (.inr h2))
  have s := sep ha hx a1 (by rw [lt_div_iff₀ a0] at h1; linarith only [h1, a0]) h
  have e : x / a - 1 = (x - a) / a := by field_simp
  have d : 1 / 2 ^ 54 ≤ |x / a - 1| := by rw [e, abs_div, abs_of_pos a0, le_div_iff₀ a0]; exact s
  have k := expT_ge (d := x / a - 1) (by linarith only [h1]) (by linarith only [h2])
  rw [show 1 + (x / a - 1) = x / a by ring] at k
  have d2 := pow_le_pow_left₀ (by positivity) d 2
  rw [sq_abs] at d2
  have d3 := mul_le_mul d2 (show (1 : ℝ) / 3 ≤ 1 / 2 - (x / a - 1) / 3 by linarith only [h2]) (by norm_num) (sq_nonneg _)
  exact le_trans (by norm_num) (d3.trans k)

private theorem T_high {l : ℝ} (h1 : 1 / 2 ^ 1190 ≤ l) (h2 : l ≤ 2 ^ 498) : expT l ≤ 2 ^ 498 := by
  have l0 : 0 < l := lt_of_lt_of_le (by positivity) h1
  unfold expT
  rcases le_or_gt 1 l with h | h
  · have := Real.log_nonneg h; linarith only [this, h2]
  · have k := Real.log_le_log (by positivity) h1
    rw [one_div, Real.log_inv, Real.log_pow] at k
    have := Real.log_two_lt_d9
    push_cast at k
    have n : (1190 : ℝ) ≤ 2 ^ 498 := by norm_num
    linarith only [k, this, h, n]

private theorem mz {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x * val y = 0) : Fin64 (x * y) ∧ val (x * y) = 0 := by
  obtain ⟨f, v, -⟩ := op_mul fx fy (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [v, h]; exact roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))⟩

private theorem az {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x = 0) (h' : val y = 0) : Fin64 (x + y) ∧ val (x + y) = 0 := by
  obtain ⟨f, v, -⟩ := op_add fx fy (by rw [h, h', add_zero, abs_zero]; positivity)
  exact ⟨f, by rw [v, h, h', add_zero]; exact roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))⟩

private theorem sz {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x = 0) (h' : val y = 0) : Fin64 (x - y) ∧ val (x - y) = 0 := by
  obtain ⟨f, v, -⟩ := op_sub fx fy (by rw [h, h', sub_zero, abs_zero]; positivity)
  exact ⟨f, by rw [v, h, h', sub_zero]; exact roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))⟩

/-- The error of a product with 0. -/
theorem mulE_zero (b : Bool) {a s : Binary64} (fa : Fin64 a) (a0 : 0 < val a) (a1 : (2 : ℝ) ^ (-484 : ℤ) ≤ val a) (a2 : val a ≤ 2 ^ 498) (fs : Fin64 s) (hs : val s = 0) :
    (Fin64 (a * s) ∧ val (a * s) = 0) ∧ Fin64 (mulE b a s (a * s)) ∧ val (mulE b a s (a * s)) = 0 := by
  obtain ⟨p1, p2⟩ := mz fa fs (by rw [hs, mul_zero])
  refine ⟨⟨p1, p2⟩, ?_⟩
  cases b
  · have aa : |val a| = val a := abs_of_pos a0
    obtain ⟨M, K, E, va, h1, h2, -, hM, hK, hK2, -, hE⟩ := dkH_halves fa (by rw [aa]; exact a1) (by
      rw [aa]; exact a2.trans (by norm_num))
    obtain ⟨z1, z2⟩ := dkH_of_zero fs hs
    have b1 : |val (dkH a)| ≤ 2 ^ 600 := by
      have k : |(K : ℝ)| ≤ 2 ^ 26 := by rw [← Int.cast_abs]; exact_mod_cast hK2
      have e : (2 : ℝ) ^ (E + 27) ≤ 2 ^ (475 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      rw [h2, abs_mul, abs_of_pos (two_zpow_pos (E + 27))]
      exact (mul_le_mul k e (two_zpow_pos _).le (by positivity)).trans (by norm_num)
    obtain ⟨l1, -, -⟩ := op_sub fa h1 ((abs_sub _ _).trans (by
      rw [aa]; have n : (2 : ℝ) ^ 498 + 2 ^ 600 ≤ 2 ^ 1000 := by norm_num
      linarith only [a2, b1, n]))
    obtain ⟨t1, t2⟩ := sz fs z1 hs z2
    obtain ⟨u1, u2⟩ := mz h1 z1 (by rw [z2, mul_zero])
    obtain ⟨u3, u4⟩ := sz u1 p1 u2 p2
    obtain ⟨u5, u6⟩ := mz h1 t1 (by rw [t2, mul_zero])
    obtain ⟨u7, u8⟩ := mz l1 z1 (by rw [z2, mul_zero])
    obtain ⟨u9, v1⟩ := az u5 u7 u6 u8
    obtain ⟨v2, v3⟩ := az u3 u9 u4 v1
    obtain ⟨v4, v5⟩ := mz l1 t1 (by rw [t2, mul_zero])
    exact az v2 v4 v3 v5
  · have vn : val (-(a * s)) = -val (a * s) := val_neg p1
    have z : val a * val s + val (-(a * s)) = 0 := by rw [vn, hs, p2]; ring
    have f := fma_fin fa fs (neg_fin p1) (by rw [z, abs_zero]; exact le_trans (by positivity) big900)
    exact ⟨f, by
      change val (ExecFloat.Binary.fma a s (-(a * s))) = 0
      rw [fma_val f, z]; exact roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))⟩

/-- `a·0`. -/
private theorem eMul_zero (b : Bool) {a s o : Binary64} (fa : Fin64 a) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498) (fs : Fin64 s) (fo : Fin64 o) (hs : val s = 0)
    (ho : val o = 0) : (Fin64 (eMul b a s o).1 ∧ val (eMul b a s o).1 = 0) ∧ Fin64 (eMul b a s o).2 ∧ val (eMul b a s o).2 = 0 := by
  obtain ⟨p1, p2⟩ := mz fa fs (by rw [hs, mul_zero])
  obtain ⟨o1, o2⟩ := mz fa fo (by rw [ho, mul_zero])
  have m := (mulE_zero b fa (by linarith only [a1]) (le_trans (by norm_num) a1) a2 fs hs).2
  obtain ⟨r1, r2⟩ := az m.1 o1 m.2 o2
  obtain ⟨e1, e2⟩ := az p1 r1 p2 r2
  obtain ⟨d1, d2⟩ := sz p1 e1 p2 e2
  exact ⟨⟨e1, e2⟩, az d1 r1 d2 r2⟩

theorem eAll_near (b : Bool) {a ia x xs kd : Binary64} {i : ℕ} {k : ℤ} (H : ERed a ia x xs kd i k) (h1 : 1 / 2 ^ 1190 ≤ val x / val a) :
    let W := val a * expT (val x / val a)
    (W = 0 ∨ 1 / 2 ^ 112 ≤ W) ∧ ENear (eAll b a ia x xs kd i).1 (eAll b a ia x xs kd i).2 W := by
  intro W
  have a0 : 0 < val a := by linarith only [H.a1]
  obtain ⟨f1, f2, e1, e2⟩ := ePair_near b H
  unfold eAll
  by_cases h : val x = val a
  · have T0 : expT (val x / val a) = 0 := by rw [h, div_self a0.ne']; unfold expT; rw [Real.log_one]; ring
    have W0 : W = 0 := by change val a * _ = 0; rw [T0, mul_zero]
    rw [T0] at e1 e2
    rw [mul_zero] at e1 e2
    have z1 : val (ePair b a ia x xs kd i).1 = 0 := by have := abs_le.1 e2; linarith only [this.1, this.2]
    have z2 : val (ePair b a ia x xs kd i).2 = 0 := by have := abs_le.1 e1; linarith only [this.1, this.2, z1]
    simp only
    generalize (ePair b a ia x xs kd i).1 = s at *
    generalize (ePair b a ia x xs kd i).2 = o at *
    refine ⟨.inl W0, ?_⟩
    rw [W0]
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := eMul_zero b H.fa H.a1 H.a2 f1 f2 z1 z2
    exact ⟨g1, g3, by rw [g2, g4]; norm_num, by rw [g2]; norm_num, by rw [g4]; norm_num⟩
  · have t1 := T_low (onGrid_val H.fa) (onGrid_val H.fx) H.a1 H.x0 h
    have t2 : expT (val x / val a) ≤ 2 ^ 498 := T_high h1 ((div_le_self H.x0.le H.a1).trans H.x2)
    obtain ⟨g1, g2, g3, g4, g5⟩ := eMul_near b H.fa f1 f2 H.a1 H.a2 t1 t2 e1 e2
    exact ⟨.inr (t1.trans (le_mul_of_one_le_left (le_trans (by positivity) t1) H.a1)), g1, g2, g3, g4, g5⟩

/-- `√W`. -/
def rAll (b : Bool) (E El : Binary64) : Binary64 × Binary64 :=
  let z := ExecFloat.Binary.sqrt E
  let zl := zRoot b z E El
  (z, if d64 0 < E then zl else d64 0)

theorem rAll_near (b : Bool) {E El : Binary64} {W : ℝ} (H : ENear E El W) (w1 : W = 0 ∨ 1 / 2 ^ 112 ≤ W) (w2 : W ≤ 2 ^ 10) :
    Fin64 (rAll b E El).1 ∧ Fin64 (rAll b E El).2 ∧ |val (rAll b E El).1 - √W| ≤ 203 / 100 * (1 / 2 ^ 53) * √W ∧
      |val (rAll b E El).2| ≤ 2 * (1 / 2 ^ 53) * √W ∧ |val (rAll b E El).1 + val (rAll b E El).2 - √W| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 67) * √W := by
  have z0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this
  unfold rAll
  simp only
  rcases w1 with h | h
  · subst h
    have e : val E = 0 := by have := abs_le.1 H.hi; linarith only [this.1, this.2]
    rw [ite_eq_right (by rw [lt_iff z0.1 H.fE, z0.2, e]; exact lt_irrefl _), z0.2, Real.sqrt_zero]
    have f : Fin64 (ExecFloat.Binary.sqrt E) := sqrt_fin H.fE e.ge
    have v : val (ExecFloat.Binary.sqrt E) = 0 := by
      rw [sqrt_val H.fE e.ge, e, Real.sqrt_zero]; exact roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))
    rw [v]
    exact ⟨f, z0.1, by norm_num, by norm_num, by norm_num⟩
  · have e : 0 < val E := by
      have := (abs_le.1 H.hi).1
      have W0 : 0 < W := lt_of_lt_of_le (by positivity) h
      have n : 101 / 100 * (1 / 2 ^ 53) * W ≤ 1 / 2 * W := mul_le_mul_of_nonneg_right (by norm_num) W0.le
      linarith only [this, n, W0]
    rw [ite_eq_left (by rw [lt_iff z0.1 H.fE, z0.2]; exact e)]
    exact zRoot_near b H.fE H.fl h w2 H.sum H.hi H.lo

end Mathri.Special.GammaInc
