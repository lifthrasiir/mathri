/-
The real numbers of the kernel of `tanh` (`Mathri.Sinh.tqLF`) on the rows from 4 to 20, where
`|r| ≤ 1/4`: the polynomials' errors grow with the octave, but the slope `A ≤ 3/7^⌊c⌋` falls faster
(`slope_conv`), so that the formula stays within `9·2^-64` of `tanh (c + r)` (`tq_formulaB`), and
`T + l` within `1.45·2^-53·|l| + 10·2^-64` (`tq_errB`). A unit of the result is `2^-53`.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickErr
public import Mathri.Sinh.F64.CR.TanhQuickTable
import Mathri.F64.Err
import Mathri.Sinh.F64.CR.TanhQuickConv
import Mathri.Sinh.F64.CR.TanhQuickRed

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64

/-- The unit of the relative errors. -/
local notation "e₅₃" => (1 / 9007199254740992 : ℝ)

/-- The slope and the convergent's error, in each octave. -/
theorem slope_conv {i : ℕ} (h1 : 192 ≤ i) (h2 : i < 264) {A R : ℝ} (hA0 : 0 < A)
    (hA : A * 7 ^ (tqM i / 1024) ≤ 3) (hR : |R| ≤ 2 ^ (i / 32) / 1024) :
    |R| ≤ 1 / 4 ∧ A ≤ 3 / 2401 ∧ A * |R| ≤ 79 / 10 ^ 6 ∧
      A * (|R| * ((R ^ 2) ^ 4 / 90000)) ≤ 375 / 100 / 2 ^ 64 := by
  have hR0 := abs_nonneg R
  have hw : (R ^ 2) ^ 4 = |R| ^ 8 := by rw [← sq_abs]; ring
  have key : ∀ (n : ℕ) (ρ : ℝ), n ≤ tqM i / 1024 → |R| ≤ ρ → ρ ≤ 1 / 4 → 4 ≤ n →
      3 / 7 ^ n * ρ ≤ 79 / 10 ^ 6 → 3 / 7 ^ n * (ρ * (ρ ^ 8 / 90000)) ≤ 375 / 100 / 2 ^ 64 →
      |R| ≤ 1 / 4 ∧ A ≤ 3 / 2401 ∧ A * |R| ≤ 79 / 10 ^ 6 ∧
        A * (|R| * ((R ^ 2) ^ 4 / 90000)) ≤ 375 / 100 / 2 ^ 64 := by
    intro n ρ hn hρ hρ1 hn4 c1 c2
    have a1 : A ≤ 3 / 7 ^ n := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) hA0.le).trans hA
    have a2 : (3 : ℝ) / 7 ^ n ≤ 3 / 2401 := by
      have : (7 : ℝ) ^ 4 ≤ 7 ^ n := pow_le_pow_right₀ (by norm_num) hn4
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num at this ⊢; exact this)
    have p8 := pow_le_pow_left₀ hR0 hρ 8
    refine ⟨hρ.trans hρ1, a1.trans a2, (mul_le_mul a1 hρ hR0 (by positivity)).trans c1, ?_⟩
    rw [hw]
    refine (mul_le_mul a1 (mul_le_mul hρ (div_le_div_of_nonneg_right p8 (by norm_num)) (by positivity)
      (hR0.trans hρ)) (by positivity) (by positivity)).trans c2
  have hM : 65 * 2 ^ (i / 32) ≤ tqM i := by
    unfold tqM; exact Nat.mul_le_mul_right _ (by omega)
  rcases (by omega : i / 32 = 6 ∨ i / 32 = 7 ∨ i / 32 = 8) with h | h | h <;> rw [h] at hR hM
  · exact key 4 (1 / 16) (by omega) (hR.trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact key 8 (1 / 8) (by omega) (hR.trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact key 16 (1 / 4) (by omega) (hR.trans (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- The parts of the quotient for `|R| ≤ 1/4`. -/
theorem tq_partsB {T R : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hR : |R| ≤ 1 / 4) :
    0 ≤ R ^ 2 ∧ R ^ 2 ≤ 1 / 16 ∧ |T * R * (1 + 2 / 21 * R ^ 2)| ≤ 252 / 1000 ∧
      748 / 1000 ≤ 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) + T * R * (1 + 2 / 21 * R ^ 2) ∧
      |tqG T R| ≤ 37 / 100 := by
  have w0 : 0 ≤ R ^ 2 := by positivity
  have w1 : R ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg R) hR 2; norm_num at this ⊢; exact this
  have hv : |T * R| ≤ 1 * (1 / 4) := pm (by rw [abs_of_nonneg hT0]; exact hT1) hR
  have hP : |1 + 2 / 21 * R ^ 2| ≤ 1006 / 1000 := by
    rw [abs_of_nonneg (by positivity)]; linarith only [w1]
  have h := (pm hv hP).trans (show (1 * (1 / 4) * (1006 / 1000) : ℝ) ≤ 252 / 1000 by norm_num)
  have hq : 0 ≤ R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) := by positivity
  have hD : 748 / 1000 ≤ 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) + T * R * (1 + 2 / 21 * R ^ 2) := by
    linarith only [(abs_le.1 h).1, hq]
  refine ⟨w0, w1, h, hD, ?_⟩
  unfold tqG
  rw [abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) hD), div_le_iff₀ (lt_of_lt_of_le (by norm_num) hD)]
  have h2 : |-(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))| ≤ 1 / 16 * (1 / 3 + 1 / 105 * (1 / 16)) := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul w1 (by linarith only [w1]) (by positivity) (by norm_num)
  have := abs_sub (-(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))) (T * R * (1 + 2 / 21 * R ^ 2))
  have h2' := h2.trans (show (1 / 16 * (1 / 3 + 1 / 105 * (1 / 16)) : ℝ) ≤ 209 / 10 ^ 4 by norm_num)
  linarith only [this, h2', h, hD]

/-- **The formula** on the rows from 4 up. -/
theorem tq_formulaB {T Tl A Al R c : ℝ} (hT0 : 99 / 100 ≤ T) (hT1 : T ≤ 1) (hR : |R| ≤ 1 / 4)
    (hTl : |Tl| ≤ 1 / 2 ^ 54) (hA0 : 0 < A) (hA1 : A ≤ 3 / 2401) (hAl : |Al| ≤ A / 2 ^ 53)
    (tT : |T + Tl - Real.tanh c| ≤ 1 / 2 ^ 80) (tA : |A + Al - (1 - Real.tanh c ^ 2)| ≤ 1 / 2 ^ 78)
    (hcv : A * (|R| * ((R ^ 2) ^ 4 / 90000)) ≤ 375 / 100 / 2 ^ 64) :
    |T + (A * R + (A * R * tqG T R + (R * Al + Tl))) - Real.tanh (c + R)| ≤ 9 / 2 ^ 64 := by
  have hT0' : 0 ≤ T := by linarith only [hT0]
  obtain ⟨w0, w1, hv0, hD0, hG⟩ := tq_partsB hT0' hT1 hR
  have hconv := tanh_conv hR
  have hadd := tanh_add' c R
  have hRa := abs_nonneg R
  set Th := Real.tanh c
  set τ := Real.tanh R
  set P := 1 + 2 / 21 * R ^ 2 with hP
  set Q := 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) with hQ
  set τ' := R * P / Q with hτ'
  have hQ1 : 1 ≤ Q := by
    have : 0 ≤ R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) := by positivity
    rw [hQ]; linarith only [this]
  have hQ0 : Q ≠ 0 := by linarith only [hQ1]
  have hPa : |P| ≤ 1006 / 1000 := by rw [hP, abs_of_nonneg (by positivity)]; linarith only [w1]
  have t1 : |τ'| ≤ 1006 / 1000 * |R| := by
    rw [hτ', abs_div, abs_mul, abs_of_pos (by linarith only [hQ1] : 0 < Q),
      div_le_iff₀ (by linarith only [hQ1])]
    have a := mul_le_mul_of_nonneg_left hPa hRa
    have b := mul_le_mul_of_nonneg_left hQ1 (by positivity : 0 ≤ 1006 / 1000 * |R|)
    linarith only [a, b]
  set κ := |R| * ((R ^ 2) ^ 4 / 90000)
  have hκ1 : κ ≤ 1 / 10 ^ 6 := by
    have := mul_le_mul hR (div_le_div_of_nonneg_right (pow_le_pow_left₀ w0 w1 4) (by norm_num : (0 : ℝ) ≤ 90000))
      (by positivity) (by norm_num)
    exact this.trans (by norm_num)
  have t1' : |τ'| ≤ 252 / 1000 := t1.trans (by linarith only [hR])
  have t2 : |τ| ≤ 253 / 1000 := by have := abs_le_of_sub hconv; linarith only [this, t1', hκ1]
  have hTT : |T - Th| ≤ 1 / 2 ^ 53 := by
    rw [show T - Th = (T + Tl - Th) - Tl by ring]
    refine (abs_sub _ _).trans ?_; norm_num at tT hTl ⊢; linarith only [tT, hTl]
  have hThb : |Th| ≤ 1001 / 1000 := by
    have := abs_sub_abs_le_abs_sub Th T
    rw [abs_sub_comm, abs_of_pos (by linarith only [hT0] : 0 < T)] at this
    norm_num at hTT; linarith only [this, hTT, hT1]
  have d1 : 746 / 1000 ≤ 1 + Th * τ := by
    have := (abs_le.1 (pm hThb t2)).1; norm_num at this ⊢; linarith only [this]
  have d2 : 746 / 1000 ≤ 1 + T * τ' := by
    have := (abs_le.1 (pm (show |T| ≤ 1 by rw [abs_of_nonneg hT0']; exact hT1) t1')).1
    norm_num at this ⊢; linarith only [this]
  have hGe : R * (1 + tqG T R) = τ' / (1 + T * τ') := by
    have hD : Q + T * R * P ≠ 0 := ne_of_gt (by linarith only [hD0])
    have e1 : 1 + T * τ' = (Q + T * R * P) / Q := by rw [hτ']; field_simp
    have e2 : 1 + tqG T R = P / (Q + T * R * P) := by
      unfold tqG
      change 1 + (-(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2)) - T * R * P) / (Q + T * R * P) = _
      rw [eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD, hQ, hP]; ring
    rw [e1, e2, hτ']; field_simp
  have p1 : 0 < 1 + Th * τ := by linarith only [d1]
  have p2 : 0 < 1 + T * τ' := by linarith only [d2]
  have dF : |τ / (1 + Th * τ) - R * (1 + tqG T R)| ≤ 18 / 10 * (κ + 64 / 1000 / 2 ^ 53) := by
    rw [hGe]
    have e : τ / (1 + Th * τ) - τ' / (1 + T * τ') =
        ((τ - τ') + τ * (τ' * (T - Th))) / ((1 + Th * τ) * (1 + T * τ')) := by
      rw [div_sub_div _ _ p1.ne' p2.ne']; congr 1; ring
    rw [e, abs_div, abs_of_pos (mul_pos p1 p2), div_le_iff₀ (mul_pos p1 p2)]
    have hd : 556 / 1000 ≤ (1 + Th * τ) * (1 + T * τ') := by
      have := mul_le_mul d1 d2 (by norm_num) p1.le; norm_num at this ⊢; linarith only [this]
    have m := pm t2 (pm t1' hTT)
    have a := abs_add_le (τ - τ') (τ * (τ' * (T - Th)))
    have hκ0 : 0 ≤ κ := by positivity
    have b := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 18 / 10 * (κ + 64 / 1000 / 2 ^ 53))
    norm_num [-abs_mul] at m b ⊢; linarith only [a, m, hconv, b, hκ0]
  have hF : |τ / (1 + Th * τ)| ≤ 34 / 100 := by
    rw [abs_div, abs_of_pos p1, div_le_iff₀ p1]; linarith only [t2, d1]
  have e : T + (A * R + (A * R * tqG T R + (R * Al + Tl))) - Real.tanh (c + R) =
      (T + Tl - Th) + -(A * (τ / (1 + Th * τ) - R * (1 + tqG T R))) +
        (A + Al - (1 - Th ^ 2)) * (τ / (1 + Th * τ)) +
        -(Al * (τ / (1 + Th * τ) - R * (1 + tqG T R)) + Al * (R * tqG T R)) := by
    rw [hadd]; ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  rw [abs_neg, abs_neg]
  have m1 : |A * (τ / (1 + Th * τ) - R * (1 + tqG T R))| ≤ A * (18 / 10 * (κ + 64 / 1000 / 2 ^ 53)) :=
    pm (abs_of_pos hA0).le dF
  have m2 := pm tA hF
  have hAl' : |Al| ≤ 3 / 2401 / 2 ^ 53 := hAl.trans (div_le_div_of_nonneg_right hA1 (by positivity))
  have m3 := pm hAl' (dF.trans (show 18 / 10 * (κ + 64 / 1000 / 2 ^ 53) ≤ 1 / 10 ^ 5 by
    norm_num; linarith only [hκ1]))
  have m4 : |Al * (R * tqG T R)| ≤ 3 / 2401 / 2 ^ 53 * (1 / 4 * (37 / 100)) := pm hAl' (pm hR hG)
  have a1 := abs_add_le (Al * (τ / (1 + Th * τ) - R * (1 + tqG T R))) (Al * (R * tqG T R))
  norm_num [-abs_mul] at tT m1 m2 m3 m4 a1 hcv ⊢; linarith only [tT, m1, m2, m3, m4, a1, hcv, hA1]

/-- **The error of `T + l`** on the rows from 4 up. -/
theorem tq_errB {T Tl A Al R c g z i j l : ℝ} (hT0 : 99 / 100 ≤ T) (hT1 : T ≤ 1) (hR : |R| ≤ 1 / 4)
    (hTl : |Tl| ≤ 1 / 2 ^ 54) (hA0 : 0 < A) (hA1 : A ≤ 3 / 2401) (hAl : |Al| ≤ A / 2 ^ 53)
    (hAR : A * |R| ≤ 79 / 10 ^ 6)
    (tT : |T + Tl - Real.tanh c| ≤ 1 / 2 ^ 80) (tA : |A + Al - (1 - Real.tanh c ^ 2)| ≤ 1 / 2 ^ 78)
    (hcv : A * (|R| * ((R ^ 2) ^ 4 / 90000)) ≤ 375 / 100 / 2 ^ 64)
    (eg : |g - tqG T R| ≤ e₅₃ * 4) (ez : |z - A * R| ≤ e₅₃ * |A * R| + 1 / 2 ^ 200)
    (ei : |i - (R * Al + Tl)| ≤ 1 / 2 ^ 106) (ej : |j - (z * g + i)| ≤ e₅₃ * |z * g + i| + 1 / 2 ^ 200)
    (el : |l - (A * R + j)| ≤ e₅₃ * |A * R + j| + 1 / 2 ^ 200) :
    |T + l - Real.tanh (c + R)| ≤ e₅₃ * (145 / 100) * |l| + 10 / 2 ^ 64 ∧ |l| ≤ 12 / 10 ^ 5 := by
  have hT0' : 0 ≤ T := by linarith only [hT0]
  obtain ⟨-, -, -, -, hG⟩ := tq_partsB hT0' hT1 hR
  have hF := tq_formulaB hT0 hT1 hR hTl hA0 hA1 hAl tT tA hcv
  set G := tqG T R
  have hX : |A * R| ≤ 79 / 10 ^ 6 := by rw [abs_mul, abs_of_pos hA0]; exact hAR
  have hz : |z| ≤ 80 / 10 ^ 6 := by have := abs_le_of_sub ez; norm_num [-abs_mul] at this ⊢; linarith only [this, hX]
  have hg : |g| ≤ 38 / 100 := by have := abs_le_of_sub eg; linarith only [this, hG]
  have hAl' : |Al| ≤ 3 / 2401 / 2 ^ 53 := hAl.trans (div_le_div_of_nonneg_right hA1 (by positivity))
  have hi0 : |R * Al + Tl| ≤ 1 / 2 ^ 53 := by
    refine (abs_add_le _ _).trans ((add_le_add (pm hR hAl') hTl).trans (by norm_num))
  have hi : |i| ≤ 1 / 2 ^ 52 := by
    have := abs_le_of_sub ei; norm_num [-abs_mul] at this hi0 ⊢; linarith only [this, hi0]
  have dzg : |z * g - A * R * G| ≤ 4 / 10 ^ 20 := by
    have m1 := pm (ez.trans (show e₅₃ * |A * R| + 1 / 2 ^ 200 ≤ 89 / 10 ^ 22 by
      norm_num [-abs_mul]; linarith only [hX])) hg
    have m2 := pm hX eg
    rw [show z * g - A * R * G = (z - A * R) * g + A * R * (g - G) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_mul] at m1 m2 ⊢; linarith only [m1, m2]
  have hzg : |z * g + i| ≤ 31 / 10 ^ 6 := by
    refine (abs_add_le _ _).trans ((add_le_add (pm hz hg) hi).trans (by norm_num))
  have hj : |j| ≤ 32 / 10 ^ 6 := by
    have := abs_le_of_sub ej; norm_num [-abs_mul] at this ⊢; linarith only [this, hzg]
  have hAj : |A * R + j| ≤ 111 / 10 ^ 6 := by
    refine (abs_add_le _ _).trans ?_; linarith only [hX, hj]
  have hl0 : |A * R + j| ≤ 1001 / 1000 * |l| + 1 / 2 ^ 199 := by
    rw [abs_sub_comm] at el
    have := abs_le_of_sub el; norm_num [-abs_mul] at this ⊢; linarith only [this, abs_nonneg l, abs_nonneg (A * R + j)]
  have hl : |l| ≤ 112 / 10 ^ 6 := by have := abs_le_of_sub el; norm_num [-abs_mul] at this ⊢; linarith only [this, hAj]
  refine ⟨?_, ?_⟩
  · have e : T + l - Real.tanh (c + R) = (T + (A * R + (A * R * G + (R * Al + Tl))) - Real.tanh (c + R)) +
        (l - (A * R + j)) + (j - (z * g + i)) + ((z * g - A * R * G) + (i - (R * Al + Tl))) := by ring
    rw [e]
    refine (abs_add4 _ _ _ _).trans ?_
    have a := abs_add_le (z * g - A * R * G) (i - (R * Al + Tl))
    norm_num [-abs_mul] at hF el ej dzg ei hl0 a hzg ⊢
    linarith only [hF, el, ej, dzg, ei, hl0, a, hzg, abs_nonneg l]
  · exact hl.trans (by norm_num)

end Mathri.Sinh
