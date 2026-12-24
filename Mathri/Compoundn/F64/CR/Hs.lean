/-
The short Horner of `compoundn_cr`'s accurate path (`cnHs`): `|log2(1 + u)|·2^320` for
`|u| ≤ 2^-52` given as `U = |u|·2^288`, from five coefficients `c'ⱼ = ⌊cⱼ/2^33⌋ ≈ 2^255/(j·ln 2)`
of `pow`'s `C` (`Mathri.Pow.PAccData.C`, `cⱼ ≈ 2^288/(j·ln 2)`): no new data.

    q = c'₁ ∓ U·(c'₂ ∓ U·(c'₃ ∓ U·(c'₄ ∓ U·c'₅/2^288)/2^288)/2^288)/2^288
    M = ⌊U·q/2^223⌋

(`∓`: `-` for `u > 0`, `+` for `u < 0`). Each truncation costs a unit of `q` (`2^-255`); the
series' tail after five terms is below `|u|^5·2^256` units. So `M` is within `4·U/2^223 + 1`
of `|log2(1 + u)|·2^320` (`cnHs_err`).
-/
module

public import Mathri.Pow.F64.CR.AccCheck
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The five coefficients `c'ⱼ = ⌊cⱼ/2^33⌋`. -/
def cnCs (D : PAccData) : List ℕ := (D.C.take 5).map (· / 2 ^ 33)

/-- Horner on `U` with the signs of `log(1 ± u)`, every product truncated at `2^288`. -/
def cnHor (neg : Bool) (U : ℕ) : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | c :: cs => if neg then c + U * cnHor neg U cs / 2 ^ 288 else c - U * cnHor neg U cs / 2 ^ 288

/-- **The short Horner**: `M ≈ |log2(1 ± U/2^288)|·2^320`; `neg` for `u < 0`. -/
def cnHs (D : PAccData) (neg : Bool) (U : ℕ) : ℕ := U * cnHor neg U (cnCs D) / 2 ^ 223

/-- One step of the short Horner against its exact value. -/
private theorem cnStep {neg : Bool} {U q c r : ℕ} {qs cs : ℝ} (hU : U ≤ 2 ^ 236)
    (hc1 : 2 ^ 250 ≤ c) (hc2 : c ≤ 2 ^ 256) (hq : q ≤ 2 ^ 257)
    (hr : r = if neg then c + U * q / 2 ^ 288 else c - U * q / 2 ^ 288)
    (ec : |(c : ℝ) - cs| ≤ 1 + 1 / 2 ^ 33) (eq : |(q : ℝ) - qs| ≤ 3) :
    r ≤ 2 ^ 257 ∧
      |(r : ℝ) - (cs - (if neg then -1 else 1) * ((U : ℝ) / 2 ^ 288) * qs)| ≤ 3 := by
  have hf : U * q / 2 ^ 288 ≤ 2 ^ 205 := by
    refine Nat.div_le_of_le_mul ?_
    calc U * q ≤ 2 ^ 236 * 2 ^ 257 := Nat.mul_le_mul hU hq
      _ = 2 ^ 288 * 2 ^ 205 := by rw [← pow_add, ← pow_add]
  have h1 : (2 : ℕ) ^ 205 ≤ 2 ^ 250 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hfc : U * q / 2 ^ 288 ≤ c := hf.trans (h1.trans hc1)
  have h2 : (2 : ℕ) ^ 256 + 2 ^ 205 ≤ 2 ^ 257 := by norm_num
  refine ⟨by cases neg <;> simp only [hr, ite_true, ite_false, Bool.false_eq_true] <;> omega, ?_⟩
  set f := U * q / 2 ^ 288 with hfd
  have hf1 : (f : ℝ) ≤ (U : ℝ) * q / 2 ^ 288 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (U * q) (2 ^ 288)
  have hf2 : (U : ℝ) * q / 2 ^ 288 < f + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have := Nat.lt_div_mul_add (a := U * q) (show 0 < 2 ^ 288 by positivity)
    rw [← hfd] at this
    have h : U * q < (f + 1) * 2 ^ 288 := by rw [add_mul, one_mul]; exact this
    exact_mod_cast h
  set x : ℝ := (U : ℝ) / 2 ^ 288 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 ^ 52 := by
    rw [hx, div_le_iff₀ (by positivity)]
    have : (U : ℝ) ≤ 2 ^ 236 := by exact_mod_cast hU
    exact this.trans (by norm_num)
  have hfx : |(f : ℝ) - x * q| ≤ 1 := by
    have e : x * q = (U : ℝ) * q / 2 ^ 288 := by rw [hx]; ring
    rw [e, abs_le]; constructor <;> linarith only [hf1, hf2]
  have hxq : |x * ((q : ℝ) - qs)| ≤ 3 / 2 ^ 52 := by
    rw [abs_mul, abs_of_nonneg hx0]
    have := mul_le_mul hx1 eq (abs_nonneg _) (by positivity)
    exact this.trans (by norm_num)
  have a1 := abs_le.1 ec
  have a2 := abs_le.1 hfx
  have a3 := abs_le.1 hxq
  have e3 : x * ((q : ℝ) - qs) = x * q - x * qs := by ring
  rw [e3] at a3
  have hsmall : (1 : ℝ) + 1 / 2 ^ 33 + 1 + 3 / 2 ^ 52 ≤ 3 := by norm_num
  cases neg
  · simp only [hr, ite_false, Bool.false_eq_true]
    rw [Nat.cast_sub hfc, abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, hsmall]
  · simp only [hr, ite_true]
    rw [Nat.cast_add, abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, hsmall]

/-- A coefficient `c' = ⌊c/2^33⌋`: its range and its error. -/
private theorem cnCoef {c j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 5)
    (h : |(c : ℝ) - 2 ^ 288 / ((j : ℕ) * Real.log 2)| ≤ 1) :
    2 ^ 250 ≤ c / 2 ^ 33 ∧ c / 2 ^ 33 ≤ 2 ^ 256 ∧
      |((c / 2 ^ 33 : ℕ) : ℝ) - 2 ^ 255 / ((j : ℕ) * Real.log 2)| ≤ 1 + 1 / 2 ^ 33 := by
  have hl1 := Mathri.Real.log2_gt
  have hl2 : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9; linarith only [this]
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj5 : (j : ℝ) ≤ 5 := by exact_mod_cast hj
  have hjL : (0 : ℝ) < j * Real.log 2 := mul_pos hj0 (by linarith only [hl1])
  set γ : ℝ := 2 ^ 255 / (j * Real.log 2) with hγ
  have e : (2 : ℝ) ^ 288 / (j * Real.log 2) = 2 ^ 33 * γ := by rw [hγ]; ring
  rw [e] at h
  have h1 := Nat.div_mul_le_self c (2 ^ 33)
  have h2 := Nat.lt_div_mul_add (a := c) (show 0 < 2 ^ 33 by positivity)
  set c' := c / 2 ^ 33 with hc'
  have h1' : (c' : ℝ) * 2 ^ 33 ≤ c := by exact_mod_cast h1
  have h2' : (c : ℝ) < c' * 2 ^ 33 + 2 ^ 33 := by exact_mod_cast h2
  have a := abs_le.1 h
  have hγ1 : 2 ^ 252 ≤ γ := by
    rw [hγ, le_div_iff₀ hjL]
    have : (j : ℝ) * Real.log 2 ≤ 5 * (7 / 10) := mul_le_mul hj5 hl2.le (by linarith only [hl1])
      (by norm_num)
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 ^ 252 by positivity)
    exact this.trans (by norm_num)
  have hγ2 : γ ≤ 2 ^ 255 * 2 := by
    rw [hγ, div_le_iff₀ hjL]
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have : 1 * (1 / 2) ≤ (j : ℝ) * Real.log 2 :=
      mul_le_mul hj1' (by linarith only [hl1]) (by norm_num) hj0.le
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 ^ 255 * 2 by positivity)
    exact le_trans (by norm_num) this
  have b : |(c' : ℝ) - γ| ≤ 1 + 1 / 2 ^ 33 := by
    rw [abs_le]; constructor
    · have : (γ - 1 - 1 / 2 ^ 33) * 2 ^ 33 ≤ c' * 2 ^ 33 := by
        have e2 : (γ - 1 - 1 / 2 ^ 33) * 2 ^ 33 = 2 ^ 33 * γ - 2 ^ 33 - 1 := by ring
        linarith only [a.1, h2', e2]
      have := le_of_mul_le_mul_right this (by positivity)
      linarith only [this]
    · have : (c' : ℝ) * 2 ^ 33 ≤ (γ + 1 / 2 ^ 33) * 2 ^ 33 := by
        have e2 : (γ + 1 / 2 ^ 33) * 2 ^ 33 = 2 ^ 33 * γ + 1 := by ring
        linarith only [a.2, h1', e2]
      have := le_of_mul_le_mul_right this (by positivity)
      linarith only [this]
  have b' := abs_le.1 b
  have hb1 : (2 : ℝ) ^ 250 ≤ c' := by
    have : (2 : ℝ) ^ 250 + 2 ≤ 2 ^ 252 := by norm_num
    have e2 : (1 : ℝ) / 2 ^ 33 ≤ 1 := by norm_num
    linarith only [b'.1, hγ1, this, e2]
  have hb2 : (c' : ℝ) ≤ 2 ^ 257 := by
    have : (2 : ℝ) ^ 255 * 2 + 2 ≤ 2 ^ 257 := by norm_num
    have e2 : (1 : ℝ) / 2 ^ 33 ≤ 1 := by norm_num
    linarith only [b'.2, hγ2, this, e2]
  refine ⟨by exact_mod_cast hb1, ?_, b⟩
  have h3 := h1'
  have h4 : (c : ℝ) ≤ 2 ^ 33 * γ + 1 := by linarith only [a.2]
  have h5 : γ ≤ 2 ^ 255 * (3 / 2) := by
    rw [hγ, div_le_iff₀ hjL]
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have : 1 * (69 / 100) ≤ (j : ℝ) * Real.log 2 :=
      mul_le_mul hj1' (by linarith only [hl1]) (by norm_num) hj0.le
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 ^ 255 * (3 / 2) by positivity)
    exact le_trans (by norm_num) this
  have h6 : (c' : ℝ) ≤ 2 ^ 256 := by
    have : (c' : ℝ) ≤ γ + 2 := by
      have e2 : (1 : ℝ) / 2 ^ 33 ≤ 1 := by norm_num
      linarith only [b'.2, e2]
    have : (2 : ℝ) ^ 255 * (3 / 2) + 2 ≤ 2 ^ 256 := by norm_num
    linarith only [‹(c' : ℝ) ≤ γ + 2›, h5, this]
  exact_mod_cast h6

/-- The series against `log(1 + u)`, divided by `u`. -/
private theorem cnSeries {u : ℝ} (hu0 : u ≠ 0) (hu : |u| ≤ 1 / 2 ^ 52) :
    |(2 ^ 255 / (1 * Real.log 2) - u * (2 ^ 255 / (2 * Real.log 2) -
        u * (2 ^ 255 / (3 * Real.log 2) - u * (2 ^ 255 / (4 * Real.log 2) -
        u * (2 ^ 255 / (5 * Real.log 2)))))) -
      2 ^ 255 * Real.log (1 + u) / (u * Real.log 2)| ≤ 1 / 8 := by
  have hl1 := Mathri.Real.log2_gt
  have hL : 0 < Real.log 2 := by linarith only [hl1]
  have hu1 : |u| < 1 := hu.trans_lt (by norm_num)
  have h := Mathri.Real.log_one_add_taylor hu1 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  set S : ℝ := 0 + (-1) ^ 0 * u ^ (0 + 1) / ((0 : ℕ) + 1) + (-1) ^ 1 * u ^ (1 + 1) / ((1 : ℕ) + 1) +
    (-1) ^ 2 * u ^ (2 + 1) / ((2 : ℕ) + 1) + (-1) ^ 3 * u ^ (3 + 1) / ((3 : ℕ) + 1) +
    (-1) ^ 4 * u ^ (4 + 1) / ((4 : ℕ) + 1) with hS
  have e : (2 ^ 255 / (1 * Real.log 2) - u * (2 ^ 255 / (2 * Real.log 2) -
        u * (2 ^ 255 / (3 * Real.log 2) - u * (2 ^ 255 / (4 * Real.log 2) -
        u * (2 ^ 255 / (5 * Real.log 2)))))) -
      2 ^ 255 * Real.log (1 + u) / (u * Real.log 2) =
      2 ^ 255 / (u * Real.log 2) * (S - Real.log (1 + u)) := by
    rw [hS]
    push_cast
    field_simp
    ring
  rw [e, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 255), abs_mul,
    abs_of_pos hL, abs_sub_comm]
  have hau : 0 < |u| := abs_pos.2 hu0
  have h1 : |u| ^ (5 + 1) / (1 - |u|) ≤ |u| * (1 / 2 ^ 259) := by
    have h5 : |u| ^ 5 ≤ (1 / 2 ^ 52) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hu 5
    have h6 : (1 : ℝ) / 2 ≤ 1 - |u| := by
      have : (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 := by norm_num
      linarith only [hu, this]
    rw [div_le_iff₀ (by linarith only [h6]), show 5 + 1 = 1 + 5 by norm_num, pow_add, pow_one,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hau.le
    have e1 : ((1 : ℝ) / 2 ^ 52) ^ 5 = 1 / 2 ^ 259 * (1 / 2) := by norm_num
    calc |u| ^ 5 ≤ 1 / 2 ^ 259 * (1 / 2) := e1 ▸ h5
      _ ≤ 1 / 2 ^ 259 * (1 - |u|) := mul_le_mul_of_nonneg_left h6 (by positivity)
  have h2 := h.trans h1
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  have e2 : 2 ^ 255 / (|u| * Real.log 2) * (|u| * (1 / 2 ^ 259)) = 1 / (16 * Real.log 2) * 1 := by
    field_simp
    ring
  rw [e2, mul_one]
  have h16 : (8 : ℝ) ≤ 16 * Real.log 2 := by linarith only [hl1]
  exact one_div_le_one_div_of_le (by norm_num) h16

/-- **The short Horner's error**: for `U ≤ 2^236` and `u = ±U/2^288`, `M` is within `4·U/2^223 + 1`
of `|log2(1 + u)|·2^320`. -/
theorem cnHs_err {D : PAccData} (hD : PAccOK D) (neg : Bool) {U : ℕ} (hU : U ≤ 2 ^ 236) :
    |(cnHs D neg U : ℝ) -
        |Real.logb 2 (1 + (if neg then -1 else 1) * (U : ℝ) / 2 ^ 288)| * 2 ^ 320| ≤
      4 * (U : ℝ) / 2 ^ 223 + 1 := by
  obtain ⟨hCl, hC, -, -⟩ := paCoefOK_spec hD.coef
  rcases Nat.eq_zero_or_pos U with hU0 | hU0
  · subst hU0
    simp only [cnHs, Nat.zero_div, Nat.cast_zero, mul_zero, zero_div, add_zero,
      Real.logb_one, abs_zero, zero_mul, sub_zero, zero_add]
    exact zero_le_one
  obtain ⟨c1, c2, c3, c4, c5, r, hl⟩ : ∃ a b c d e r, D.C = a :: b :: c :: d :: e :: r := by
    rcases hm : D.C with - | ⟨a, - | ⟨b, - | ⟨c, - | ⟨d, - | ⟨e, r⟩⟩⟩⟩⟩
    all_goals first
      | exact ⟨a, b, c, d, e, r, rfl⟩
      | (rw [hm] at hCl; simp at hCl)
  have g : ∀ j < 5, |(D.C.getD j 0 : ℝ) - 2 ^ 288 / ((j + 1 : ℕ) * Real.log 2)| ≤ 1 :=
    fun j hj => hC j (by omega)
  obtain ⟨a1, b1, e1⟩ := cnCoef (c := c1) (j := 1) le_rfl (by norm_num) (by
    have := g 0 (by norm_num); rwa [hl] at this)
  obtain ⟨a2, b2, e2⟩ := cnCoef (c := c2) (j := 2) (by norm_num) (by norm_num) (by
    have := g 1 (by norm_num); rwa [hl] at this)
  obtain ⟨a3, b3, e3⟩ := cnCoef (c := c3) (j := 3) (by norm_num) (by norm_num) (by
    have := g 2 (by norm_num); rwa [hl] at this)
  obtain ⟨a4, b4, e4⟩ := cnCoef (c := c4) (j := 4) (by norm_num) (by norm_num) (by
    have := g 3 (by norm_num); rwa [hl] at this)
  obtain ⟨a5, b5, e5⟩ := cnCoef (c := c5) (j := 5) (by norm_num) le_rfl (by
    have := g 4 (by norm_num); rwa [hl] at this)
  set d1 := c1 / 2 ^ 33
  set d2 := c2 / 2 ^ 33
  set d3 := c3 / 2 ^ 33
  set d4 := c4 / 2 ^ 33
  set d5 := c5 / 2 ^ 33
  have hcs : cnCs D = [d1, d2, d3, d4, d5] := by
    unfold cnCs; rw [hl]; rfl
  set q4 := if neg then d4 + U * d5 / 2 ^ 288 else d4 - U * d5 / 2 ^ 288 with h4
  set q3 := if neg then d3 + U * q4 / 2 ^ 288 else d3 - U * q4 / 2 ^ 288 with h3
  set q2 := if neg then d2 + U * q3 / 2 ^ 288 else d2 - U * q3 / 2 ^ 288 with h2
  set q1 := if neg then d1 + U * q2 / 2 ^ 288 else d1 - U * q2 / 2 ^ 288 with h1
  have hq : cnHs D neg U = U * q1 / 2 ^ 223 := by
    unfold cnHs; rw [hcs]; simp only [cnHor]; rfl
  have h57 : d5 ≤ 2 ^ 257 := b5.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have e5' := e5.trans (show (1 : ℝ) + 1 / 2 ^ 33 ≤ 3 by norm_num)
  obtain ⟨m4, f4⟩ := cnStep hU a4 b4 h57 h4 e4 e5'
  obtain ⟨m3, f3⟩ := cnStep hU a3 b3 m4 h3 e3 f4
  obtain ⟨m2, f2⟩ := cnStep hU a2 b2 m3 h2 e2 f3
  obtain ⟨-, f1⟩ := cnStep hU a1 b1 m2 h1 e1 f2
  set u : ℝ := (if neg then -1 else 1) * (U : ℝ) / 2 ^ 288 with hud
  have hux : (if neg then (-1 : ℝ) else 1) * ((U : ℝ) / 2 ^ 288) = u := by rw [hud]; ring
  rw [hux] at f1
  have hUr : (0 : ℝ) < U := by exact_mod_cast hU0
  have hau : |u| = (U : ℝ) / 2 ^ 288 := by
    rw [hud, abs_div, abs_mul, abs_of_pos hUr, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 288)]
    cases neg <;> simp
  have hu0 : u ≠ 0 := by
    rw [← abs_pos, hau]; positivity
  have hu1 : |u| ≤ 1 / 2 ^ 52 := by
    rw [hau, div_le_iff₀ (by positivity)]
    have : (U : ℝ) ≤ 2 ^ 236 := by exact_mod_cast hU
    exact this.trans (by norm_num)
  have hser := cnSeries hu0 hu1
  push_cast at f1
  set Qt : ℝ := 2 ^ 255 * Real.log (1 + u) / (u * Real.log 2) with hQt
  have hq1 : |(q1 : ℝ) - Qt| ≤ 4 := by
    have a := abs_le.1 f1
    have b := abs_le.1 hser
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2]
  have hL : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hu2 : -1 < u := by
    have := (abs_le.1 hu1).1
    have e : (-1 : ℝ) < -(1 / 2 ^ 52) := by norm_num
    linarith only [this, e]
  have hsign : 0 < Real.log (1 + u) / u := by
    rcases lt_or_gt_of_ne hu0 with h | h
    · exact div_pos_of_neg_of_neg (Real.log_neg (by linarith only [hu2]) (by linarith only [h])) h
    · exact div_pos (Real.log_pos (by linarith only [h])) h
  have hQ0 : 0 < Qt := by
    have e : Qt = 2 ^ 255 * (Real.log (1 + u) / u) / Real.log 2 := by
      rw [hQt, div_mul_eq_div_div, mul_div_assoc]
    rw [e]; positivity
  have hlog : |Real.logb 2 (1 + u)| * 2 ^ 320 = (U : ℝ) / 2 ^ 223 * Qt := by
    have e : Real.logb 2 (1 + u) = u * Qt / 2 ^ 255 := by
      rw [hQt, Mathri.Real.logb2_eq]; field_simp
    rw [e, abs_div, abs_mul, hau, abs_of_pos hQ0,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 255)]
    ring
  rw [hlog, hq]
  set M := U * q1 / 2 ^ 223 with hMd
  have hM1 : (M : ℝ) ≤ (U : ℝ) * q1 / 2 ^ 223 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (U * q1) (2 ^ 223)
  have hM2 : (U : ℝ) * q1 / 2 ^ 223 < M + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have := Nat.lt_div_mul_add (a := U * q1) (show 0 < 2 ^ 223 by positivity)
    rw [← hMd] at this
    have h : U * q1 < (M + 1) * 2 ^ 223 := by rw [add_mul, one_mul]; exact this
    exact_mod_cast h
  have hx0 : (0 : ℝ) ≤ (U : ℝ) / 2 ^ 223 := by positivity
  have hd : |(U : ℝ) * q1 / 2 ^ 223 - (U : ℝ) / 2 ^ 223 * Qt| ≤ (U : ℝ) / 2 ^ 223 * 4 := by
    have e : (U : ℝ) * q1 / 2 ^ 223 - (U : ℝ) / 2 ^ 223 * Qt = (U : ℝ) / 2 ^ 223 * (q1 - Qt) := by
      ring
    rw [e, abs_mul, abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_left hq1 hx0
  have d := abs_le.1 hd
  have e4' : 4 * (U : ℝ) / 2 ^ 223 = (U : ℝ) / 2 ^ 223 * 4 := by ring
  rw [e4', abs_le]
  constructor <;> linarith only [hM1, hM2, d.1, d.2]

end Mathri.Compoundn
