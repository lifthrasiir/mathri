/-
Horner's scheme in binary64 in any rounding mode, on the words of the coefficients: with FMA
(`fma64 d p c`) or without (`c + d·p`, two roundings). For `|d| ≤ 621/10000` and coefficients of at
most `100`, the result is within `Es` of the exact polynomial (`hornM_spec`), where `Es` is a number
computed from the coefficients by the recursion of the error, each operation within `2u·|z| + 2η`
of its exact result (`Mathri.F64.roundAtM_err`).
-/
module

public import Mathri.Cbrt.Magic.Fit
public import Mathri.F64.Mode
public import Mathri.F64.Horner

@[expose] public section

namespace Mathri.Cbrt.Magic

set_option exponentiation.threshold 2000

open Mathri.Real Mathri.Real.Cheb Mathri.Cbrt Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- Horner's scheme on the words `ws` (constant term first), with FMA or without. -/
noncomputable def hornM (m : Mode) (fma : Bool) (d : Binary64) : List ℕ → Binary64
  | [] => f64w 0
  | [w] => f64w w
  | w :: w' :: ws =>
    if fma then fma64M m d (hornM m fma d (w' :: ws)) (f64w w)
    else add64M m (f64w w) (mul64M m d (hornM m fma d (w' :: ws)))

/-- The bound of `|P(d)|` on `|d| ≤ 621/10000`: `|c| + δ·B` along the list. -/
def Bs : List ℚ → ℚ
  | [] => 0
  | c :: cs => |c| + deltaQ * Bs cs

/-- The bound of the rounding error of Horner's scheme: with `E` that of the tail, an FMA step has
`δ·E + ε·(|c| + δ·B + δ·E) + H`, a product and a sum `e₁ = δ·E + ε·δ·(B + E) + H`, then
`e₁ + ε·(|c| + δ·B + e₁) + H`, where `ε = 2^-52`, `H = 2^-1000`. -/
def Es (fma : Bool) : List ℚ → ℚ
  | [] => 0
  | [_] => 0
  | c :: c' :: cs =>
    let E := Es fma (c' :: cs)
    let B := Bs (c' :: cs)
    if fma then deltaQ * E + (1 / 2 ^ 52) * (|c| + deltaQ * B + deltaQ * E) + 1 / 2 ^ 1000
    else
      let e1 := deltaQ * E + (1 / 2 ^ 52) * deltaQ * (B + E) + 1 / 2 ^ 1000
      e1 + (1 / 2 ^ 52) * (|c| + deltaQ * B + e1) + 1 / 2 ^ 1000

private theorem horner_add' {U H c m M a e B : ℝ} (hU : 0 ≤ U) (hm : |m - M| ≤ e)
    (hcM : |c + M| ≤ B) (ha : |a - (c + m)| ≤ U * |c + m| + H) :
    |a - (c + M)| ≤ e + U * (B + e) + H := by
  have h2 : |c + m| ≤ B + e := by
    have e' : c + m = (c + M) + (m - M) := by ring
    rw [e']; exact (abs_add_le _ _).trans (by linarith only [hm, hcM])
  have h3 : U * |c + m| ≤ U * (B + e) := mul_le_mul_of_nonneg_left h2 hU
  have e' : a - (c + M) = (a - (c + m)) + (m - M) := by ring
  rw [e']; refine (abs_add_le _ _).trans ?_; linarith only [ha, hm, h3]

/-- The errors stay small: `Es ≤ 2^-40` for coefficients of at most `100`. -/
theorem Es_le (fma : Bool) :
    ∀ qs : List ℚ, (∀ q ∈ qs, |q| ≤ 100) → Es fma qs ≤ 1 / 2 ^ 40 ∧ 0 ≤ Es fma qs ∧
      0 ≤ Bs qs ∧ Bs qs ≤ 107
  | [], _ => by simp [Es, Bs]
  | [c], h => by
    have := h c (by simp)
    refine ⟨by simp [Es], by simp [Es], by simp [Bs], ?_⟩
    simp only [Bs, mul_zero, add_zero]; linarith only [this]
  | c :: c' :: cs, h => by
    obtain ⟨e1, e2, b1, b2⟩ := Es_le fma (c' :: cs) (fun q hq => h q (by simp_all))
    have hc := h c (by simp)
    have h1000 : (0 : ℚ) < (2 ^ 1000)⁻¹ := by positivity
    have hB : Bs (c :: c' :: cs) = |c| + deltaQ * Bs (c' :: cs) := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Es]
      split_ifs <;> norm_num [deltaQ] at e1 e2 b1 b2 hc ⊢ <;> linarith only [e1, e2, b1, b2, hc,
          h1000]
    · simp only [Es]
      split_ifs <;> norm_num [deltaQ] at e1 e2 b1 b2 hc ⊢ <;>
        linarith only [e1, e2, b1, b2, hc, abs_nonneg c, h1000]
    · rw [hB]; norm_num [deltaQ]; nlinarith only [b1, abs_nonneg c]
    · rw [hB]; norm_num [deltaQ] at b2 hc ⊢; nlinarith only [b2, hc]


theorem Es_cons (fma : Bool) (c : ℚ) {cs : List ℚ} (h : cs ≠ []) :
    Es fma (c :: cs) = if fma = true then
        deltaQ * Es fma cs + (1 / 2 ^ 52) *
            (|c| + deltaQ * Bs cs + deltaQ * Es fma cs) + 1 / 2 ^ 1000
      else
        (deltaQ * Es fma cs + (1 / 2 ^ 52) * deltaQ * (Bs cs + Es fma cs) + 1 / 2 ^ 1000) +
          (1 / 2 ^ 52) * (|c| + deltaQ * Bs cs + (deltaQ * Es fma cs +
            (1 / 2 ^ 52) * deltaQ * (Bs cs + Es fma cs) + 1 / 2 ^ 1000)) + 1 / 2 ^ 1000 := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c' cs => simp only [Es]

/-- **Horner's scheme in any mode**: finite, within `Es` of the polynomial, which is within `Bs`. -/
theorem hornM_spec (m : Mode) (fma : Bool) {d : Binary64} (fd : Fin64 d)
    (hd : |val d| ≤ 621 / 10000) :
    ∀ ws : List ℕ, ws ≠ [] → (∀ w ∈ ws, ∃ q, cbQ w = some q ∧ |q| ≤ 100) →
      Fin64 (hornM m fma d ws) ∧
        |val (hornM m fma d ws) - pv (qsOf ws) (val d)| ≤ (Es fma (qsOf ws) : ℝ) ∧
        |pv (qsOf ws) (val d)| ≤ (Bs (qsOf ws) : ℝ)
  | [], h, _ => absurd rfl h
  | [w], _, hq => by
    obtain ⟨q, hw, hq100⟩ := hq w (by simp)
    obtain ⟨fw, vw⟩ := cbQ_spec hw
    have hqs : qsOf [w] = [q] := by simp [qsOf, hw]
    rw [hqs]
    refine ⟨by simpa [hornM] using fw, ?_, ?_⟩
    · simp only [hornM, vw, pv, mul_zero, add_zero, sub_self, abs_zero, Es]; norm_num
    · simp only [pv, mul_zero, add_zero, Bs]
      push_cast
      simp
  | w :: w' :: ws, _, hq => by
    obtain ⟨q, hw, hq100⟩ := hq w (by simp)
    obtain ⟨fw, vw⟩ := cbQ_spec hw
    obtain ⟨fp, ep, bp⟩ := hornM_spec m fma fd hd (w' :: ws) (List.cons_ne_nil _ _)
      (fun x hx => hq x (by simp_all))
    have hqs : qsOf (w :: w' :: ws) = q :: qsOf (w' :: ws) := by simp [qsOf, hw]
    have hall : ∀ x ∈ qsOf (w' :: ws), |x| ≤ 100 := by
      intro x hx
      simp only [qsOf, List.mem_map] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨y, hy, hy100⟩ := hq v (by simp_all)
      simpa [hy] using hy100
    obtain ⟨hE1, hE2, hB1, hB2⟩ := Es_le fma _ hall
    set E : ℚ := Es fma (qsOf (w' :: ws)) with hE
    set B : ℚ := Bs (qsOf (w' :: ws)) with hB
    set Q : ℝ := pv (qsOf (w' :: ws)) (val d) with hQ
    set P' : Binary64 := hornM m fma d (w' :: ws) with hP'
    have cast_le : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ (b : ℝ) := fun h => Rat.cast_le.2 h
    have hEr : (E : ℝ) ≤ 1 / 2 ^ 40 := by have := cast_le hE1; push_cast at this; exact this
    have hBr : (B : ℝ) ≤ 107 := by have := cast_le hB2; push_cast at this; exact this
    have hE0 : (0 : ℝ) ≤ E := by have := cast_le hE2; push_cast at this; exact this
    have hB0 : (0 : ℝ) ≤ B := by have := cast_le hB1; push_cast at this; exact this
    have hqr : |(q : ℝ)| ≤ 100 := by
      have := cast_le hq100; push_cast at this; simpa [Rat.cast_abs] using this
    have hPv : |val P'| ≤ B + E := by
      have := abs_sub_abs_le_abs_sub (val P') Q; linarith only [this, ep, bp]
    have hU : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
    have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
    have hH : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
    have hQe : pv (q :: qsOf (w' :: ws)) (val d) = q + val d * Q := rfl
    have hCB : |(q : ℝ) + val d * Q| ≤ |(q : ℝ)| + 621 / 10000 * B := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_mul hd bp (abs_nonneg _) (by norm_num)
    rw [hqs]
    have hBs : Bs (q :: qsOf (w' :: ws)) = |q| + 621 / 10000 * B := rfl
    have hBsr : ((Bs (q :: qsOf (w' :: ws)) : ℚ) : ℝ) = |(q : ℝ)| + 621 / 10000 * B := by
      rw [hBs]; push_cast [Rat.cast_abs]; ring
    have hsz : 621 / 10000 * (B + E) + |(q : ℝ)| ≤ 2 ^ 64 := by
      have : (621 / 10000 : ℝ) * (B + E) ≤ 621 / 10000 * (107 + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith only [hBr, hEr]
      have h40 : (1 : ℝ) / 2 ^ 40 ≤ 1 := by norm_num
      have : (621 / 10000 : ℝ) * (107 + 1) + 100 ≤ 2 ^ 64 := by norm_num
      linarith only [this, hqr, hEr, hBr, h40]
    have hwv : |val (f64w w : Binary64)| = |(q : ℝ)| := by
      rw [show val (f64w w : Binary64) = q from vw]
    have hne : qsOf (w' :: ws) ≠ [] := by simp [qsOf]
    have hEs := Es_cons fma q hne
    have hstep : Fin64 (hornM m fma d (w :: w' :: ws)) ∧
        |val (hornM m fma d (w :: w' :: ws)) - ((q : ℝ) + val d * Q)| ≤
          (Es fma (q :: qsOf (w' :: ws)) : ℝ) := by
      have hEs' : ((Es fma (q :: qsOf (w' :: ws)) : ℚ) : ℝ) =
          if fma = true then
            621 / 10000 * E + (1 / 2 ^ 52) *
                (|(q : ℝ)| + 621 / 10000 * B + 621 / 10000 * E) + 1 / 2 ^ 1000
          else
            (621 / 10000 * E + (1 / 2 ^ 52) * (621 / 10000) * (B + E) + 1 / 2 ^ 1000) +
              (1 / 2 ^ 52) * (|(q : ℝ)| + 621 / 10000 * B + (621 / 10000 * E +
                (1 / 2 ^ 52) * (621 / 10000) * (B + E) + 1 / 2 ^ 1000)) + 1 / 2 ^ 1000 := by
        rw [hEs]; split_ifs <;> push_cast [deltaQ, Rat.cast_abs] <;> ring
      rw [hEs']
      have hd' : |val d| ≤ 621 / 10000 := hd
      have hC : |val (f64w w : Binary64)| ≤ |(q : ℝ)| := hwv.le
      by_cases hf : fma = true
      · subst hf
        simp only [hornM, ite_true]
        obtain ⟨ff, ee, -⟩ := rm_fma m fd fp fw hd' hPv hC hsz
        refine ⟨ff, ?_⟩
        rw [show val (f64w w : Binary64) = q from vw] at ee
        have key := horner_fma (U := 2 * u) (H := 2 * η) (r := val d) (a := val P') (A := Q)
          (c := (q : ℝ)) (m := val (fma64M m d P' (f64w w))) (R := 621 / 10000) (e := E)
          (B := |(q : ℝ)| + 621 / 10000 * B) (by positivity) hd' ep hCB
          ee
        rw [hu] at key
        linarith only [key, hH]
      · have hf' : fma = false := by simpa using hf
        subst hf'
        simp only [hornM, Bool.false_eq_true, ↓reduceIte]
        have hmul : (621 / 10000 : ℝ) * (B + E) ≤ 2 ^ 64 := by linarith only [hBr, hEr, hE0, hB0]
        obtain ⟨fm, em, hmb⟩ := rm_mul m fd fp hd' hPv hmul
        have e1 := horner_mul (U := 2 * u) (H := 2 * η) (r := val d) (a := val P') (A := Q)
          (m := val (mul64M m d P')) (R := 621 / 10000) (e := E) (B := B)
              (by positivity) hd' ep bp em
        rw [hu] at e1
        have hm1 : |val (mul64M m d P')| ≤ 2 * (621 / 10000 * (B + E)) + 1 := hmb
        have hadd : |(q : ℝ)| + (2 * (621 / 10000 *
            (B + E)) + 1) ≤ 2 ^ 64 := by linarith only [hBr, hEr, hE0, hB0, hqr]
        obtain ⟨fa, ea, -⟩ := rm_add m fw fm hC hm1 hadd
        rw [show val (f64w w : Binary64) = q from vw] at ea
        refine ⟨fa, ?_⟩
        have key := horner_add' (U := 1 / 2 ^ 52) (H := 2 * η) (c := (q : ℝ)) (m := val
            (mul64M m d P'))
          (M := val d * Q) (a := val (add64M m (f64w w) (mul64M m d P')))
          (e := 621 / 10000 * E + 1 / 2 ^ 52 * (621 / 10000 * (B + E)) + 2 * η)
              (B := |(q : ℝ)| + 621 / 10000 * B)
          hU e1 hCB (by rw [hu] at ea; exact ea)
        linarith only [key, hH, hU, hB0, hE0, hqr, hBr, hEr]
    obtain ⟨hs1, hs2⟩ := hstep
    refine ⟨hs1, ?_, ?_⟩
    · rw [hQe]; exact hs2
    · rw [hQe, hBsr]; exact hCB

end Mathri.Cbrt.Magic
