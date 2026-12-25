/-
A binary64 value within an absolute error of a real, with the magnitudes and errors as numerals:
`Near a A e`, and one operation on such values (`Near.fmaN`, `Near.mul`, `Near.add`), whose
rounding is half an ulp of the binade the caller names (`rnd_half`), not `u·|z|`: up to twice as
sharp. Polynomials evaluated by a tree (Estrin) are bounded by one lemma per operation, each with
`norm_num` side conditions.
-/
module

public import Mathri.F64.FmaN
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Rounding a real below `2^E` in magnitude moves it by at most `2^(E-54)`. -/
theorem rnd_half {z : ℝ} (E : ℤ) (hE : -1021 ≤ E) (h : |z| < 2 ^ E) :
    |Model.roundAt fmt z - z| ≤ 2 ^ (E - 54) := by
  by_cases hz : z = 0
  · subst hz; rw [roundAt_of_onGrid onGrid_zero, sub_zero, abs_zero]; positivity
  · refine (Model.abs_roundAt_sub_le fmt z).trans ?_
    have h1 := ulp_le_of_lt hz hE h
    have h2 : Model.halfUlpAt fmt z = ulp z / 2 := rfl
    rw [h2, show E - 53 = (E - 54) + 1 by ring, zpow_add₀ (by norm_num), zpow_one] at *
    linarith only [h1]

/-- `a` is finite and within `e` of the real `A`. -/
def Near (a : Binary64) (A e : ℝ) : Prop := Fin64 a ∧ |val a - A| ≤ e

theorem Near.of_val {a : Binary64} {A : ℝ} (h : Fin64 a ∧ val a = A) : Near a A 0 :=
  ⟨h.1, by rw [h.2, sub_self, abs_zero]⟩

theorem Near.le {a : Binary64} {A e M : ℝ} (h : Near a A e) (hA : |A| ≤ M) : |val a| ≤ M + e := by
  have := abs_le_of_sub h.2; linarith only [this, hA]

private theorem two_pow_le {E : ℤ} (h : E ≤ 1000) : (2 : ℝ) ^ E ≤ 2 ^ (1000 : ℤ) :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem lt_fin {z : ℝ} {E : ℤ} (hE : E ≤ 1000) (h : |z| < 2 ^ E) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.le.trans ((two_pow_le hE).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- The product of two perturbed reals. -/
private theorem prod_near {x y A B ea eb MA MB : ℝ} (ha : |x - A| ≤ ea) (hb : |y - B| ≤ eb)
    (hA : |A| ≤ MA) (hB : |B| ≤ MB) :
    |x * y - A * B| ≤ MA * eb + (MB + eb) * ea ∧ |x * y| ≤ (MA + ea) * (MB + eb) := by
  have hx : |x| ≤ MA + ea := by have := abs_le_of_sub ha; linarith only [this, hA]
  have hy : |y| ≤ MB + eb := by have := abs_le_of_sub hb; linarith only [this, hB]
  refine ⟨?_, pm hx hy⟩
  have := err_mul ha hb hA hy
  linarith only [this]

/-- A rounded product. -/
theorem Near.mul {a b : Binary64} {A B ea eb : ℝ} (MA MB : ℝ) (E : ℤ) (ha : Near a A ea)
    (hb : Near b B eb) (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hE : -1021 ≤ E ∧ E ≤ 1000)
    (h1 : (MA + ea) * (MB + eb) < 2 ^ E) {e : ℝ}
    (he : MA * eb + (MB + eb) * ea + 2 ^ (E - 54) ≤ e) : Near (a * b) (A * B) e := by
  obtain ⟨p1, p2⟩ := prod_near ha.2 hb.2 hA hB
  have hz := p2.trans_lt h1
  have hf : Fin64 (a * b) := mul_fin ha.1 hb.1 (lt_fin hE.2 hz)
  refine ⟨hf, ?_⟩
  have hr := rnd_half E hE.1 hz
  rw [← mul_val hf] at hr
  have := abs_sub_le (val (a * b)) (val a * val b) (A * B)
  linarith only [this, hr, p1, he]

/-- A rounded sum. -/
theorem Near.add {a b : Binary64} {A B ea eb : ℝ} (M : ℝ) (E : ℤ) (ha : Near a A ea)
    (hb : Near b B eb) (hM : |A + B| ≤ M) (hE : -1021 ≤ E ∧ E ≤ 1000)
    (h1 : M + (ea + eb) < 2 ^ E) {e : ℝ} (he : ea + eb + 2 ^ (E - 54) ≤ e) :
    Near (a + b) (A + B) e := by
  have p1 : |val a + val b - (A + B)| ≤ ea + eb := by
    rw [show val a + val b - (A + B) = (val a - A) + (val b - B) by ring]
    exact (abs_add_le _ _).trans (add_le_add ha.2 hb.2)
  have hz : |val a + val b| < 2 ^ E := by
    have := abs_le_of_sub p1; linarith only [this, hM, h1]
  have hf : Fin64 (a + b) := add_fin ha.1 hb.1 (lt_fin hE.2 hz)
  refine ⟨hf, ?_⟩
  have hr := rnd_half E hE.1 hz
  rw [← add_val hf] at hr
  have := abs_sub_le (val (a + b)) (val a + val b) (A + B)
  linarith only [this, hr, p1, he]

/-- `ab + c` with FMA or without (`nf`): the product below `2^Ep`, the sum below `2^E`. -/
theorem Near.fmaN (nf : Bool) {a b c : Binary64} {A B C ea eb ec : ℝ} (MA MB M : ℝ) (Ep E : ℤ)
    (ha : Near a A ea) (hb : Near b B eb) (hc : Near c C ec) (hA : |A| ≤ MA) (hB : |B| ≤ MB)
    (hM : |A * B + C| ≤ M) (hEp : -1021 ≤ Ep ∧ Ep ≤ 1000) (hE : -1021 ≤ E ∧ E ≤ 1000)
    (h1 : (MA + ea) * (MB + eb) < 2 ^ Ep)
    (h2 : M + (MA * eb + (MB + eb) * ea + ec + 2 ^ (Ep - 54)) < 2 ^ E) {e : ℝ}
    (he : MA * eb + (MB + eb) * ea + ec + 2 ^ (Ep - 54) + 2 ^ (E - 54) ≤ e) :
    Near (F64.fmaN nf a b c) (A * B + C) e := by
  cases nf
  · obtain ⟨p1, -⟩ := prod_near ha.2 hb.2 hA hB
    have hp0 : (0 : ℝ) < 2 ^ (Ep - 54) := by positivity
    have q1 : |val a * val b + val c - (A * B + C)| ≤ MA * eb + (MB + eb) * ea + ec := by
      rw [show val a * val b + val c - (A * B + C) = (val a * val b - A * B) + (val c - C) by ring]
      exact (abs_add_le _ _).trans (add_le_add p1 hc.2)
    have hz : |val a * val b + val c| < 2 ^ E := by
      have := abs_le_of_sub q1; linarith only [this, hM, h2, hp0]
    have hf : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin ha.1 hb.1 hc.1 (lt_fin hE.2 hz)
    refine ⟨hf, ?_⟩
    have hr := rnd_half E hE.1 hz
    rw [← fma_val hf] at hr
    have := abs_sub_le (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c) (A * B + C)
    simp only [F64.fmaN, Bool.false_eq_true, ↓reduceIte]
    linarith only [this, hr, q1, he, hp0]
  · exact Near.add M E (Near.mul MA MB Ep ha hb hA hB hEp h1 le_rfl) hc hM hE
      (by linarith only [h2]) (by linarith only [he])

/-- `ab + c`, with FMA or without: one rounding of `ab + δ + c`, `δ` the rounding of the product
(0 with FMA). -/
theorem fmaN_round (nf : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h1 : |val a * val b| ≤ 2 ^ (1000 : ℤ)) (h2 : |val c| ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (F64.fmaN nf a b c) ∧ ∃ δ : ℝ, |δ| ≤ u * |val a * val b| + η ∧
      (∀ E : ℤ, -1021 ≤ E → |val a * val b| < 2 ^ E → |δ| ≤ 2 ^ (E - 54)) ∧
      val (F64.fmaN nf a b c) = Model.roundAt fmt (val a * val b + δ + val c) := by
  have e10 : (2 : ℝ) ^ (1000 : ℤ) + 2 ^ (1000 : ℤ) + 2 ^ (1000 : ℤ) + 1 ≤ 2 ^ (1023 : ℤ) := by norm_num
  cases nf
  · simp only [F64.fmaN, Bool.false_eq_true, ↓reduceIte]
    have ff : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin fa fb fc (by
      have := abs_add_le (val a * val b) (val c)
      have h0 := abs_nonneg (val c)
      linarith only [this, h1, h2, e10, h0])
    refine ⟨ff, 0, by rw [abs_zero]; positivity, fun E _ _ => by rw [abs_zero]; positivity, ?_⟩
    rw [add_zero, fma_val ff]
  · simp only [F64.fmaN, ↓reduceIte]
    have fp : Fin64 (a * b) := mul_fin fa fb (h1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have e := roundAt_err (val a * val b)
    rw [← mul_val fp] at e
    have hp : |val (a * b)| ≤ 2 ^ (1000 : ℤ) + 2 ^ (1000 : ℤ) + 1 := by
      have k := abs_le_of_sub e
      have hu : u * |val a * val b| ≤ |val a * val b| :=
        mul_le_of_le_one_left (abs_nonneg _) (by norm_num [u])
      have hη : η ≤ 1 := by norm_num
      linarith only [k, hu, hη, h1]
    have fs : Fin64 (a * b + c) := add_fin fp fc (by
      have := abs_add_le (val (a * b)) (val c)
      linarith only [this, hp, h2, e10])
    refine ⟨fs, val (a * b) - val a * val b, e, fun E hE h => ?_, ?_⟩
    · have := rnd_half E hE h; rwa [← mul_val fp] at this
    · rw [add_val fs]; congr 1; ring

/-- A larger error. -/
theorem Near.mono {a : Binary64} {A e e' : ℝ} (h : Near a A e) (he : e ≤ e') : Near a A e' :=
  ⟨h.1, h.2.trans he⟩

end Mathri.F64
