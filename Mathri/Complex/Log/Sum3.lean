/-
The sum of three binary64 values to within `2^-51` of itself, whatever cancels (`sum3F_rel`; with
the sharp constant `sum3F_near`): two
2Sums, whose error terms are added to the rounded sum at the end. When the second 2Sum has an
error, its two operands do not cancel (Sterbenz), so both error terms are small against the sum;
when it has none, the last addition is the only rounding.
-/
module

public import Mathri.F64.TwoSum
public import Mathri.Complex.Basic
import Mathri.Complex.Err
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR Mathri.F64

/-- `p + q + r`. -/
def sum3F (p q r : Binary64) : Binary64 :=
  let a := t2s p q
  let b := t2s a.1 r
  b.1 + (a.2 + b.2)

/-- `sum3F` on the parameters `p`, `q`, `r`. -/
def sum3IR : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "2Sum of p and q: a and its error a_lo") <|
  .let_ "a" (.add64 (v# 2) (v# 1)) <|
  .let_ "a_bb" (.sub64 (v# 0) (v# 3)) <|
  .let_ "a_lo" (.add64 (.sub64 (v# 4) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 3) (v# 0))) <|
  .note (.rem "2Sum of a and r: b and its error b_lo") <|
  .let_ "b" (.add64 (v# 2) (v# 3)) <|
  .let_ "b_bb" (.sub64 (v# 0) (v# 3)) <|
  .let_ "b_lo" (.add64 (.sub64 (v# 4) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 5) (v# 0))) <|
  .note (.rem "both error terms go into the last addition") <|
  .add64 (v# 2) (.add64 (v# 3) (v# 0))

/-- A call of `sum3IR`. -/
def sum3E {Γ : List Ty} (p q r : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["p", "q", "r"]) "clog_sum3" .hot sum3IR
    (.tcons p (.tcons q (.tcons r .tnil)))

theorem sum3E_eval {Γ : List Ty} (p q r : Exp Γ .f64) (ρ : Env Γ) :
    (sum3E p q r).eval ρ = sum3F (p.eval ρ) (q.eval ρ) (r.eval ρ) := rfl

/-! ## The error -/

set_option exponentiation.threshold 2000

/-- An addition is off by at most `2^-53` of the sum: a sum below the normal range is exact. -/
theorem add_rel {A B : ℝ} (hA : OnGrid A) (hB : OnGrid B) :
    |Model.roundAt fmt (A + B) - (A + B)| ≤ 1 / 2 ^ 53 * |A + B| := by
  by_cases h : |A + B| < 2 ^ (-1021 : ℤ)
  · rw [roundAt_of_onGrid (onGrid_add_small hA hB h), sub_self, abs_zero]; positivity
  · have := Mathri.Complex.rn_rel (v := A + B)
      (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (not_lt.1 h))
    refine this.trans (le_of_eq ?_); norm_num

/-- Two grid points whose sum is not one do not cancel. -/
theorem le_of_not_onGrid {A B : ℝ} (hA : OnGrid A) (hB : OnGrid B) (h : ¬ OnGrid (A + B)) :
    |A| ≤ 2 * |A + B| := by
  by_contra hc
  have hc := not_le.1 hc
  apply h
  have key : ∀ {A B : ℝ}, OnGrid A → OnGrid B → 0 ≤ A → 2 * |A + B| < |A| → OnGrid (A + B) := by
    intro A B hA hB h0 hc
    rw [abs_of_nonneg h0] at hc
    have h1 := (le_abs_self (A + B))
    have h2 := (neg_le_abs (A + B))
    have := sterbenz hA (onGrid_neg hB) (by linarith only [h1, h2, hc]) (by linarith only [h1, h2, hc])
    rw [sub_neg_eq_add] at this
    rw [← this]; exact onGrid_roundAt _
  rcases le_total 0 A with h0 | h0
  · exact key hA hB h0 hc
  · have := key (onGrid_neg hA) (onGrid_neg hB) (by linarith only [h0])
      (by rwa [show -A + -B = -(A + B) by ring, abs_neg, abs_neg])
    rw [show A + B = -(-A + -B) by ring]; exact onGrid_neg this

/-- The error of the last two additions, on real numbers: `t + e + f` is the sum, `t` the rounded
one of `s + r`. -/
theorem sum3_real {s r e f : ℝ} (gs : OnGrid s) (gr : OnGrid r) (ge : OnGrid e) (gf : OnGrid f)
    (he : |e| ≤ 1 / 2 ^ 51 * |s|) (hf : Model.roundAt fmt (s + r) + f = s + r) :
    |Model.roundAt fmt (Model.roundAt fmt (s + r) + Model.roundAt fmt (e + f)) - (s + r + e)| ≤
      (1 / 2 ^ 53 + 1 / 2 ^ 90) * |s + r + e| := by
  have gt := onGrid_roundAt (s + r)
  have gg := onGrid_roundAt (e + f)
  have r1 := add_rel gt gg
  by_cases h0 : OnGrid (s + r)
  · -- no error in `s + r`: the last addition is the only rounding
    have e1 := roundAt_of_onGrid h0
    have f0 : f = 0 := by rw [e1] at hf; linarith only [hf]
    rw [f0, add_zero, roundAt_of_onGrid ge, e1] at r1 ⊢
    have := abs_nonneg (s + r + e)
    linarith only [r1, this]
  · have hs := le_of_not_onGrid gs gr h0
    have r2 := add_rel gs gr
    have r3 := add_rel ge gf
    set t := Model.roundAt fmt (s + r)
    set g := Model.roundAt fmt (e + f)
    have hf' : f = -(t - (s + r)) := by linarith only [hf]
    have hfa : |f| ≤ 1 / 2 ^ 52 * |s + r| := by
      rw [hf', abs_neg]; have := abs_nonneg (s + r); linarith only [r2, this]
    have hea : |e| ≤ 1 / 2 ^ 50 * |s + r| := by linarith only [he, hs]
    have hef : |e + f| ≤ 1 / 2 ^ 49 * |s + r| := by
      have := abs_add_le e f; have := abs_nonneg (s + r); linarith
    have hT : |s + r| ≤ 2 * |s + r + e| := by
      have h1 := abs_sub_abs_le_abs_sub (s + r) (s + r + e)
      rw [show s + r - (s + r + e) = -e by ring, abs_neg] at h1
      have := abs_nonneg (s + r); linarith only [h1, hea, this]
    have hx : t + g - (s + r + e) = g - (e + f) := by rw [hf']; ring
    have hx' : |t + g - (s + r + e)| ≤ 1 / 2 ^ 100 * |s + r + e| := by
      rw [hx]; have := abs_nonneg (s + r + e); linarith only [r3, hef, hT, this]
    have h2 := abs_sub_abs_le_abs_sub (t + g) (s + r + e)
    have h3 := abs_sub_le (Model.roundAt fmt (t + g)) (t + g) (s + r + e)
    have := abs_nonneg (s + r + e)
    linarith only [r1, hx', h2, h3, this]

/-- **The sum of three binary64 values, relatively accurate.** -/
theorem sum3F_near {p q r : Binary64} (fp : Fin64 p) (fq : Fin64 q) (fr : Fin64 r)
    (hp : |val p| ≤ 2 ^ 898) (hq : |val q| ≤ 2 ^ 898) (hr : |val r| ≤ 2 ^ 898) :
    Fin64 (sum3F p q r) ∧
      |val (sum3F p q r) - (val p + val q + val r)| ≤
        (1 / 2 ^ 53 + 1 / 2 ^ 90) * |val p + val q + val r| := by
  have c9 : (2 : ℝ) ^ 900 = 4 * 2 ^ 898 := by norm_num
  have c10 : (2 : ℝ) ^ 900 * 64 ≤ 2 ^ 1000 := by norm_num
  have cp : (0 : ℝ) < 2 ^ 898 := by positivity
  generalize hK : (2 : ℝ) ^ 898 = K at hp hq hr c9 cp
  obtain ⟨f1, f2, v1, s1⟩ := t2s_spec fp fq (by rw [c9]; linarith only [hp, cp])
    (by rw [c9]; linarith only [hq, cp])
  have r1 := add_rel (onGrid_val fp) (onGrid_val fq)
  rw [← v1] at r1
  have hpq := abs_add_le (val p) (val q)
  have a1 : |val (t2s p q).1| ≤ 3 * K := by
    have := abs_sub_abs_le_abs_sub (val (t2s p q).1) (val p + val q)
    linarith only [this, r1, hpq, hp, hq, cp]
  obtain ⟨f3, f4, v2, s2⟩ := t2s_spec f1 fr (by rw [c9]; linarith only [a1, cp])
    (by rw [c9]; linarith only [hr, cp])
  have r2 := add_rel (onGrid_val f1) (onGrid_val fr)
  rw [← v2] at r2
  set s := val (t2s p q).1
  set e := val (t2s p q).2
  set t := val (t2s (t2s p q).1 r).1
  set f := val (t2s (t2s p q).1 r).2
  have hsr := abs_add_le s (val r)
  have at' : |t| ≤ 5 * K := by
    have := abs_sub_abs_le_abs_sub t (s + val r)
    linarith only [this, r2, hsr, a1, hr, cp]
  have he : |e| ≤ 1 / 2 ^ 51 * |s| := by
    have e1 : e = -(s - (val p + val q)) := by linarith only [s1]
    have := abs_sub_abs_le_abs_sub (val p + val q) s
    rw [abs_sub_comm] at this
    rw [e1, abs_neg]; have := abs_nonneg s; linarith
  have hf : |f| ≤ K := by
    have e1 : f = -(t - (s + val r)) := by linarith only [s2]
    rw [e1, abs_neg]; linarith only [r2, hsr, a1, hr, cp]
  have he' : |e| ≤ K := by linarith only [he, a1, cp]
  have hef := abs_add_le e f
  obtain ⟨f5, v3, r3⟩ := op_add f2 f4 (by
    change |e + f| ≤ _; linarith only [hef, he', hf, c9, c10, cp])
  have r3' := add_rel (onGrid_val f2) (onGrid_val f4)
  rw [← v3] at r3'
  have a5 : |val ((t2s p q).2 + (t2s (t2s p q).1 r).2)| ≤ 3 * K := by
    have h1 := abs_sub_abs_le_abs_sub (val ((t2s p q).2 + (t2s (t2s p q).1 r).2)) (e + f)
    change |_ - (e + f)| ≤ 1 / 2 ^ 53 * |e + f| at r3'
    linarith only [h1, r3', hef, he', hf, cp]
  have ht5 := abs_add_le t (val ((t2s p q).2 + (t2s (t2s p q).1 r).2))
  obtain ⟨f6, v4, -⟩ := op_add f3 f5 (by
    change |t + _| ≤ _; linarith only [ht5, at', a5, c9, c10, cp])
  refine ⟨f6, ?_⟩
  have := sum3_real (onGrid_val f1) (onGrid_val fr) (onGrid_val f2) (onGrid_val f4) he
    (by rw [← v2]; exact s2)
  rw [← v2, ← v3] at this
  have eT : val p + val q + val r = s + val r + e := by linarith only [s1]
  rw [eT]
  change |val (_ + _) - _| ≤ _
  rw [v4]
  exact this

theorem sum3F_rel {p q r : Binary64} (fp : Fin64 p) (fq : Fin64 q) (fr : Fin64 r)
    (hp : |val p| ≤ 2 ^ 898) (hq : |val q| ≤ 2 ^ 898) (hr : |val r| ≤ 2 ^ 898) :
    Fin64 (sum3F p q r) ∧
      |val (sum3F p q r) - (val p + val q + val r)| ≤ 1 / 2 ^ 51 * |val p + val q + val r| := by
  obtain ⟨f, h⟩ := sum3F_near fp fq fr hp hq hr
  have := abs_nonneg (val p + val q + val r)
  exact ⟨f, by linarith only [h, this]⟩

end Mathri.Complex.Log
