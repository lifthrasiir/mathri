/-
The accurate path of the correctly rounded binary64 `sinh` on `[2^-26, 1/16)`, as a model on natural
numbers in the fixed point `F = 2^190` of the binary64 `atan` (`Mathri.Atan.aF`), with its Horner
scheme.

On the word `w` of `a`, `A = a·F` exactly (`Mathri.Atan.arcA`), `U = ⌊A²/F⌋ ≈ a²·F`, the series

    H = c₀ + U·(c₁ + U·(… + U·c₇/F …)/F)/F      c_k = round(F/(2k + 3)!)

(every product truncated, `shCRHor`) approximates `F·P(a²)` with `P(v) = Σ_{k<8} v^k/(2k + 3)!`
(`shCRP`), and `S = A + ⌊⌊A·U/F⌋·H/F⌋ ≈ F·(a + a³·P(a²))`, the Taylor polynomial of `sinh` to
`a^17`. The output is `exp`'s word of `RN(S/F)` (`Mathri.Atan.arcOut`).

Horner's scheme stays within `2` of `F·P` and below `F/5` (`shCRHor_err`, for `U ≤ F/256`); `P` is
at most `1/5` and `1/4`-Lipschitz on `[0, 1/16]` (`shCRP_bnd`).
-/
module

public import Mathri.Atan.F64.CR.Acc

@[expose] public section

namespace Mathri.Sinh

open Mathri.Atan (aF arcA arcOut)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `round(F/(2k + 3)!)`. -/
def shCRc (k : ℕ) : ℕ := (2 * aF + (2 * k + 3).factorial) / (2 * (2 * k + 3).factorial)

/-- The coefficients `c_k … c_{k+m-1}`. -/
def shCRCs : ℕ → ℕ → List ℕ
  | _, 0 => []
  | k, m + 1 => shCRc k :: shCRCs (k + 1) m

/-- Horner in `u`: `c + u·(c' + …)/F`, every product truncated. -/
def shCRHor (u : ℕ) : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | c :: c' :: cs => c + u * shCRHor u (c' :: cs) / aF

/-- `S ≈ F·sinh a` from the word `w` of `a`. -/
def shAccSV (w : ℕ) : ℕ :=
  let A := arcA w
  let U := A * A / aF
  A + A * U / aF * shCRHor U (shCRCs 0 8) / aF

/-- **The accurate path on `[2^-26, 1/16)`**: the word of `RN(S/F)`. -/
def shAccSW (w : ℕ) : ℕ := arcOut (shAccSV w) false

/-! ## The series on real numbers -/

/-- `Σ_{i<m} v^i/(2(k + i) + 3)!`, by Horner. -/
noncomputable def shCRP : ℕ → ℕ → ℝ → ℝ
  | _, 0, _ => 0
  | k, m + 1, v => 1 / ((2 * k + 3).factorial : ℝ) + v * shCRP (k + 1) m v

theorem shCR_fact6 (k : ℕ) : (6 : ℝ) ≤ ((2 * k + 3).factorial : ℝ) := by
  have := Nat.factorial_le (show 3 ≤ 2 * k + 3 by omega)
  have h : (Nat.factorial 3 : ℝ) ≤ ((2 * k + 3).factorial : ℝ) := by exact_mod_cast this
  simpa [Nat.factorial] using h

/-- `P` is at most `1/5` and `1/4`-Lipschitz on `[0, 1/16]`. -/
theorem shCRP_bnd : ∀ (m k : ℕ) {v v' : ℝ}, 0 ≤ v' → v' ≤ v → v ≤ 1 / 16 →
    0 ≤ shCRP k m v ∧ shCRP k m v ≤ 1 / 5 ∧ |shCRP k m v - shCRP k m v'| ≤ (v - v') / 4
  | 0, k, v, v', _, h2, _ => by simp [shCRP]; linarith only [h2]
  | m + 1, k, v, v', h1, h2, h3 => by
      obtain ⟨b0, b1, bl⟩ := shCRP_bnd m (k + 1) h1 h2 h3
      obtain ⟨b0', b1', -⟩ := shCRP_bnd m (k + 1) h1 le_rfl (h2.trans h3)
      have hf := shCR_fact6 k
      have hc0 : 0 ≤ 1 / ((2 * k + 3).factorial : ℝ) := by positivity
      have hc1 : 1 / ((2 * k + 3).factorial : ℝ) ≤ 1 / 6 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hf
      have hv0 : 0 ≤ v := h1.trans h2
      simp only [shCRP]
      refine ⟨by positivity, ?_, ?_⟩
      · have : v * shCRP (k + 1) m v ≤ 1 / 16 * (1 / 5) := mul_le_mul h3 b1 b0 (by norm_num)
        linarith only [this, hc1]
      · have e : 1 / ((2 * k + 3).factorial : ℝ) + v * shCRP (k + 1) m v -
            (1 / ((2 * k + 3).factorial : ℝ) + v' * shCRP (k + 1) m v') =
            (v - v') * shCRP (k + 1) m v + v' * (shCRP (k + 1) m v - shCRP (k + 1) m v') := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [h2] : (0 : ℝ) ≤ v - v'),
          abs_of_nonneg b0, abs_of_nonneg h1]
        have t1 : (v - v') * shCRP (k + 1) m v ≤ (v - v') * (1 / 5) :=
          mul_le_mul_of_nonneg_left b1 (by linarith only [h2])
        have t2 : v' * |shCRP (k + 1) m v - shCRP (k + 1) m v'| ≤ 1 / 16 * ((v - v') / 4) :=
          mul_le_mul (h2.trans h3) bl (abs_nonneg _) (by norm_num)
        linarith only [t1, t2, h2]

/-! ## Horner's scheme -/

theorem shCR_nd_le (a : ℕ) : ((a / aF : ℕ) : ℝ) * 2 ^ 190 ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a (2 ^ 190)

theorem shCR_nd_gt (a : ℕ) : (a : ℝ) < ((a / aF : ℕ) : ℝ) * 2 ^ 190 + 2 ^ 190 := by
  exact_mod_cast Nat.lt_div_mul_add (a := a) (show 0 < 2 ^ 190 by positivity)

/-- The coefficient within `1/2` of `F/(2k + 3)!`. -/
theorem shCRc_err (k : ℕ) : |(shCRc k : ℝ) - 2 ^ 190 / ((2 * k + 3).factorial : ℝ)| ≤ 1 / 2 := by
  set n := (2 * k + 3).factorial with hn
  have hn0 : 0 < n := Nat.factorial_pos _
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 : ((shCRc k : ℕ) : ℝ) * (2 * n) ≤ 2 * 2 ^ 190 + n := by
    have := Nat.div_mul_le_self (2 * aF + n) (2 * n)
    have : ((shCRc k * (2 * n) : ℕ) : ℝ) ≤ ((2 * aF + n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have h2 : 2 * 2 ^ 190 + (n : ℝ) < ((shCRc k : ℕ) : ℝ) * (2 * n) + 2 * n := by
    have := Nat.lt_div_mul_add (a := 2 * aF + n) (show 0 < 2 * n by omega)
    have : ((2 * aF + n : ℕ) : ℝ) < ((shCRc k * (2 * n) + 2 * n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have l1 : (2 : ℝ) ^ 190 / n ≤ (shCRc k : ℝ) + 1 / 2 := by
    rw [div_le_iff₀ hnr]; nlinarith only [h2, hnr]
  have l2 : (shCRc k : ℝ) - 1 / 2 ≤ (2 : ℝ) ^ 190 / n := by
    rw [le_div_iff₀ hnr]; nlinarith only [h1, hnr]
  rw [abs_le]
  constructor <;> linarith only [l1, l2]

private theorem shCRHor_cons2 (u c c' : ℕ) (cs : List ℕ) :
    shCRHor u (c :: c' :: cs) = c + u * shCRHor u (c' :: cs) / aF := rfl

/-- **Horner's scheme**, for `U ≤ F/256`: within `2` of `F·P(U/F)`, and at most `F/5`. -/
theorem shCRHor_err {u : ℕ} (hu : u * 256 ≤ aF) : ∀ (m k : ℕ),
    |(shCRHor u (shCRCs k (m + 1)) : ℝ) - 2 ^ 190 * shCRP k (m + 1) (u / 2 ^ 190)| ≤ 2 ∧
      (shCRHor u (shCRCs k (m + 1)) : ℝ) ≤ 2 ^ 190 / 5
  | 0, k => by
      have hc := shCRc_err k
      have hf := shCR_fact6 k
      have hd : (2 : ℝ) ^ 190 / ((2 * k + 3).factorial : ℝ) ≤ 2 ^ 190 / 6 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hf
      show |(shCRc k : ℝ) - 2 ^ 190 * (1 / ((2 * k + 3).factorial : ℝ) + u / 2 ^ 190 * 0)| ≤ 2 ∧
        (shCRc k : ℝ) ≤ 2 ^ 190 / 5
      rw [mul_zero, add_zero, mul_one_div]
      have := abs_le.1 hc
      exact ⟨by rw [abs_le]; constructor <;> linarith only [this.1, this.2],
        by linarith only [this.2, hd]⟩
  | m + 1, k => by
      obtain ⟨ih1, ih2⟩ := shCRHor_err hu m (k + 1)
      have hc := shCRc_err k
      have hf := shCR_fact6 k
      have hd : (2 : ℝ) ^ 190 / ((2 * k + 3).factorial : ℝ) ≤ 2 ^ 190 / 6 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hf
      have e1 : shCRCs k (m + 1 + 1) = shCRc k :: shCRc (k + 1) :: shCRCs (k + 2) m := rfl
      have e2 : shCRCs (k + 1) (m + 1) = shCRc (k + 1) :: shCRCs (k + 2) m := rfl
      rw [e1, shCRHor_cons2, ← e2]
      set h := shCRHor u (shCRCs (k + 1) (m + 1)) with hh
      set P := shCRP (k + 1) (m + 1) ((u : ℝ) / 2 ^ 190) with hP
      have eP : shCRP k (m + 1 + 1) ((u : ℝ) / 2 ^ 190) =
          1 / ((2 * k + 3).factorial : ℝ) + (u : ℝ) / 2 ^ 190 * P := rfl
      rw [eP]
      have q1 := shCR_nd_le (u * h)
      have q2 := shCR_nd_gt (u * h)
      push_cast at q1 q2 ⊢
      have hu' : (u : ℝ) * 256 ≤ 2 ^ 190 := by exact_mod_cast hu
      have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      have hF : (0 : ℝ) < 2 ^ 190 := by positivity
      generalize ((u * h / aF : ℕ) : ℝ) = q at q1 q2 ⊢
      have hq1 : q ≤ (u : ℝ) * h / 2 ^ 190 := by rw [le_div_iff₀ hF]; exact q1
      have hq2 : (u : ℝ) * h / 2 ^ 190 < q + 1 := by rw [div_lt_iff₀ hF]; linarith only [q2]
      have hdiff : |(u : ℝ) * h / 2 ^ 190 - u * P| ≤ 2 / 256 := by
        have e : (u : ℝ) * h / 2 ^ 190 - u * P = u / 2 ^ 190 * (h - 2 ^ 190 * P) := by
          field_simp
        rw [e, abs_mul, abs_of_nonneg (by positivity)]
        have hv : (u : ℝ) / 2 ^ 190 ≤ 1 / 256 := by
          rw [div_le_div_iff₀ hF (by norm_num)]; linarith only [hu']
        calc (u : ℝ) / 2 ^ 190 * |(h : ℝ) - 2 ^ 190 * P| ≤ 1 / 256 * 2 :=
              mul_le_mul hv ih1 (abs_nonneg _) (by norm_num)
          _ = 2 / 256 := by norm_num
      have e3 : (2 : ℝ) ^ 190 * (1 / ((2 * k + 3).factorial : ℝ) + u / 2 ^ 190 * P) =
          2 ^ 190 / ((2 * k + 3).factorial : ℝ) + u * P := by field_simp
      rw [e3]
      have hc' := abs_le.1 hc
      have hd' := abs_le.1 hdiff
      have huh : (u : ℝ) * h / 2 ^ 190 ≤ 2 ^ 190 / 1280 := by
        rw [div_le_iff₀ hF]
        have : (u : ℝ) * h ≤ (2 ^ 190 / 256) * (2 ^ 190 / 5) :=
          mul_le_mul (by linarith only [hu']) ih2 hh0 (by positivity)
        linarith only [this]
      refine ⟨?_, by linarith only [hc'.2, hd, hq1, huh]⟩
      rw [abs_le]; constructor <;> linarith only [hc'.1, hc'.2, hq1, hq2, hd'.1, hd'.2]

end Mathri.Sinh
