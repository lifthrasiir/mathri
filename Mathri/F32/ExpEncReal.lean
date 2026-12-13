/-
The enclosures of `Mathri.F32.ExpEnc`, proved: `expBase_enc` from the Taylor series of `e^x`,
`exp2Base_enc` from squarings, and the soundness of the kernel checks for `e^q` and for
`2^q = e^(log 2·q)` (`expOKQ_sound` and the others take the scale `l` of `e^(l·q)`).
-/
module

public import Mathri.F32.ExpEnc
public import Mathri.F32.GeoReal

@[expose] public section

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed

/-! ## Soundness -/

private theorem expBase_enc :
    (expBaseLo : ℝ) ≤ 2 ^ expQ * Real.exp (1 / 2 ^ 48) ∧
      2 ^ expQ * Real.exp (1 / 2 ^ 48) ≤ ((expBaseLo + 2 : ℕ) : ℝ) := by
  have hx : |(1 / 2 ^ 48 : ℝ)| ≤ 1 := by rw [abs_of_pos (by positivity)]; norm_num
  have h := Real.exp_bound hx (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  rw [abs_le] at h
  norm_num at h
  unfold expBaseLo expQ
  constructor <;> push_cast <;> norm_num <;> nlinarith [h.1, h.2]

private theorem powLo_le {Q : ℕ} :
    ∀ (f n x acc : ℕ) (A β : ℝ), 0 ≤ A → 0 ≤ β → (x : ℝ) ≤ 2 ^ Q * β → (acc : ℝ) ≤ 2 ^ Q * A →
      n < 2 ^ f → (powLo Q f n x acc : ℝ) ≤ 2 ^ Q * (A * β ^ n)
  | 0, n, x, acc, A, β, _, _, _, hacc, hn => by
    obtain rfl : n = 0 := by simpa using hn
    simpa [powLo] using hacc
  | f + 1, n, x, acc, A, β, hA, hβ, hx, hacc, hn => by
    rw [powLo]
    have hx2 : (fl Q x x : ℝ) ≤ 2 ^ Q * β ^ 2 := by
      have := fl_le_mul hβ hx hx; rwa [← sq] at this
    have hn2 : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
    have hsplit : β ^ n = β ^ (n % 2) * (β ^ 2) ^ (n / 2) := (pow_mod_two β n).symm
    split
    · rename_i h1
      have := powLo_le f (n / 2) _ _ (A * β) (β ^ 2) (by positivity) (by positivity) hx2 (fl_le_mul hA hacc hx) hn2
      rw [hsplit, h1]; calc _ ≤ _ := this
        _ = _ := by ring
    · rename_i h1
      have h0 : n % 2 = 0 := by omega
      have := powLo_le f (n / 2) _ _ A (β ^ 2) hA (by positivity) hx2 hacc hn2
      rw [hsplit, h0]; calc _ ≤ _ := this
        _ = _ := by ring

private theorem le_powHi {Q : ℕ} :
    ∀ (f n x acc : ℕ) (A β : ℝ), 0 ≤ A → 0 ≤ β → 2 ^ Q * β ≤ (x : ℝ) → 2 ^ Q * A ≤ (acc : ℝ) →
      n < 2 ^ f → 2 ^ Q * (A * β ^ n) ≤ (powHi Q f n x acc : ℝ)
  | 0, n, x, acc, A, β, _, _, _, hacc, hn => by
    obtain rfl : n = 0 := by simpa using hn
    simpa [powHi] using hacc
  | f + 1, n, x, acc, A, β, hA, hβ, hx, hacc, hn => by
    rw [powHi]
    have hx2 : 2 ^ Q * β ^ 2 ≤ (cl Q x x : ℝ) := by
      have := mul_le_cl hβ hx hx; rwa [← sq] at this
    have hn2 : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
    have hsplit : β ^ n = β ^ (n % 2) * (β ^ 2) ^ (n / 2) := (pow_mod_two β n).symm
    split
    · rename_i h1
      have := le_powHi f (n / 2) _ _ (A * β) (β ^ 2) (by positivity) (by positivity) hx2 (mul_le_cl hβ hacc hx) hn2
      rw [hsplit, h1]; calc _ = _ := by ring
        _ ≤ _ := this
    · rename_i h1
      have h0 : n % 2 = 0 := by omega
      have := le_powHi f (n / 2) _ _ A (β ^ 2) hA (by positivity) hx2 hacc hn2
      rw [hsplit, h0]; calc _ = _ := by ring
        _ ≤ _ := this

/-- The exponent of an enclosure. -/
noncomputable def expArg (neg : Bool) (n : ℕ) : ℝ := (if neg then -1 else 1) * (n / 2 ^ 48)

private theorem exp_pow_base (l : ℝ) (n : ℕ) : Real.exp (l / 2 ^ 48) ^ n = Real.exp (l * (n / 2 ^ 48)) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private theorem expOKQ_sound {l : ℝ} {Q bLo P : ℕ} {neg : Bool} {n kp kn lo hi : ℕ}
    (hb : (bLo : ℝ) ≤ 2 ^ Q * Real.exp (l / 2 ^ 48) ∧
      2 ^ Q * Real.exp (l / 2 ^ 48) ≤ ((bLo + 2 : ℕ) : ℝ))
    (h : expOKQ Q bLo P neg n kp kn lo hi = true) :
    (lo : ℝ) ≤ 2 ^ P * Real.exp (l * expArg neg n) * 2 ^ kn / 2 ^ kp ∧
      2 ^ P * Real.exp (l * expArg neg n) * 2 ^ kn / 2 ^ kp ≤ (hi : ℝ) := by
  simp only [expOKQ, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨hn, -⟩, hc⟩ := h
  set L0 := powLo Q 64 n bLo (2 ^ Q)
  set U0 := powHi Q 64 n (bLo + 2) (2 ^ Q)
  set X := Real.exp (l * (n / 2 ^ 48))
  have hX : 0 < X := Real.exp_pos _
  have hβ : 0 ≤ Real.exp (l / 2 ^ 48) := (Real.exp_pos _).le
  have eL : (L0 : ℝ) ≤ 2 ^ Q * X := by
    have := powLo_le 64 n bLo (2 ^ Q) 1 _ zero_le_one hβ hb.1 (by push_cast; simp) hn
    rwa [one_mul, exp_pow_base] at this
  have eU : 2 ^ Q * X ≤ (U0 : ℝ) := by
    have := le_powHi 64 n (bLo + 2) (2 ^ Q) 1 _ zero_le_one hβ hb.2 (by push_cast; simp) hn
    rwa [one_mul, exp_pow_base] at this
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hp : (0 : ℝ) < 2 ^ kp := by positivity
  have hPQ : (2 : ℝ) ^ (P + Q) = 2 ^ P * 2 ^ Q := pow_add _ _ _
  cases neg with
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨h1, h2⟩ := hc
    have h1' : (lo : ℝ) * U0 * 2 ^ kp ≤ 2 ^ (P + Q) * 2 ^ kn := by exact_mod_cast h1
    have h2' : (2 : ℝ) ^ (P + Q) * 2 ^ kn ≤ hi * L0 * 2 ^ kp := by exact_mod_cast h2
    have eY : Real.exp (l * expArg true n) = X⁻¹ := by
      simp only [expArg, ↓reduceIte, neg_one_mul, mul_neg, Real.exp_neg]; rfl
    rw [eY, hPQ] at *
    constructor
    · rw [le_div_iff₀ hp]
      have : (lo : ℝ) * 2 ^ kp * (2 ^ Q * X) ≤ 2 ^ P * 2 ^ Q * 2 ^ kn :=
        le_trans (by gcongr) (by linarith only [h1'] : (lo : ℝ) * 2 ^ kp * U0 ≤ _)
      have e : 2 ^ P * X⁻¹ * 2 ^ kn = (2 ^ P * 2 ^ Q * 2 ^ kn) / (2 ^ Q * X) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]; linarith only [this]
    · rw [div_le_iff₀ hp]
      have : 2 ^ P * 2 ^ Q * 2 ^ kn ≤ (hi : ℝ) * 2 ^ kp * (2 ^ Q * X) :=
        le_trans (by linarith only [h2'] : _ ≤ (hi : ℝ) * 2 ^ kp * L0) (by gcongr)
      have e : 2 ^ P * X⁻¹ * 2 ^ kn = (2 ^ P * 2 ^ Q * 2 ^ kn) / (2 ^ Q * X) := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]; linarith only [this]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨h1, h2⟩ := hc
    have eY : Real.exp (l * expArg false n) = X := by simp [expArg, X]
    rw [eY]
    constructor
    · have h1' : (lo : ℝ) * 2 ^ Q * 2 ^ kp ≤ L0 * 2 ^ P * 2 ^ kn := by exact_mod_cast h1
      rw [le_div_iff₀ hp]
      have : (lo : ℝ) * 2 ^ kp * 2 ^ Q ≤ 2 ^ P * X * 2 ^ kn * 2 ^ Q := by
        calc (lo : ℝ) * 2 ^ kp * 2 ^ Q = lo * 2 ^ Q * 2 ^ kp := by ring
          _ ≤ L0 * 2 ^ P * 2 ^ kn := h1'
          _ ≤ 2 ^ Q * X * 2 ^ P * 2 ^ kn := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right this hQ
    · have h2' : (U0 : ℝ) * 2 ^ P * 2 ^ kn ≤ hi * 2 ^ Q * 2 ^ kp := by exact_mod_cast h2
      rw [div_le_iff₀ hp]
      have : 2 ^ P * X * 2 ^ kn * 2 ^ Q ≤ (hi : ℝ) * 2 ^ kp * 2 ^ Q := by
        calc 2 ^ P * X * 2 ^ kn * 2 ^ Q = 2 ^ Q * X * 2 ^ P * 2 ^ kn := by ring
          _ ≤ U0 * 2 ^ P * 2 ^ kn := by gcongr
          _ ≤ hi * 2 ^ Q * 2 ^ kp := h2'
          _ = _ := by ring
      exact le_of_mul_le_mul_right this hQ

/-- The enclosure `L ≤ 2^Q·e^(l·n·2^-48) ≤ U` that `expLtQ` and `expGtQ` compute. -/
private theorem pow_enc {l : ℝ} {Q bLo n : ℕ}
    (hb : (bLo : ℝ) ≤ 2 ^ Q * Real.exp (l / 2 ^ 48) ∧
      2 ^ Q * Real.exp (l / 2 ^ 48) ≤ ((bLo + 2 : ℕ) : ℝ)) (hn : n < 2 ^ 64) :
    (powLo Q 64 n bLo (2 ^ Q) : ℝ) ≤ 2 ^ Q * Real.exp (l * (n / 2 ^ 48)) ∧
      2 ^ Q * Real.exp (l * (n / 2 ^ 48)) ≤ (powHi Q 64 n (bLo + 2) (2 ^ Q) : ℝ) := by
  have hβ : 0 ≤ Real.exp (l / 2 ^ 48) := (Real.exp_pos _).le
  constructor
  · have := powLo_le 64 n bLo (2 ^ Q) 1 _ zero_le_one hβ hb.1 (by push_cast; simp) hn
    rwa [one_mul, exp_pow_base] at this
  · have := le_powHi 64 n (bLo + 2) (2 ^ Q) 1 _ zero_le_one hβ hb.2 (by push_cast; simp) hn
    rwa [one_mul, exp_pow_base] at this

private theorem expLtQ_sound {l : ℝ} {Q bLo : ℕ} {neg : Bool} {n p q : ℕ}
    (hb : (bLo : ℝ) ≤ 2 ^ Q * Real.exp (l / 2 ^ 48) ∧
      2 ^ Q * Real.exp (l / 2 ^ 48) ≤ ((bLo + 2 : ℕ) : ℝ))
    (h : expLtQ Q bLo neg n p q = true) : Real.exp (l * expArg neg n) < p / q := by
  simp only [expLtQ, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hn, hq⟩, hc⟩ := h
  obtain ⟨eL, eU⟩ := pow_enc hb hn
  set X := Real.exp (l * (n / 2 ^ 48))
  have hX : 0 < X := Real.exp_pos _
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  cases neg with
  | true =>
    simp only [↓reduceIte, Nat.blt_eq] at hc
    have hc' : (q : ℝ) * 2 ^ Q < p * powLo Q 64 n bLo (2 ^ Q) := by exact_mod_cast hc
    have eY : Real.exp (l * expArg true n) = X⁻¹ := by
      simp only [expArg, ↓reduceIte, neg_one_mul, mul_neg, Real.exp_neg]; rfl
    rw [eY, lt_div_iff₀ hq', inv_mul_lt_iff₀ hX]
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have : (q : ℝ) * 2 ^ Q < X * p * 2 ^ Q := by
      calc (q : ℝ) * 2 ^ Q < p * powLo Q 64 n bLo (2 ^ Q) := hc'
        _ ≤ p * (2 ^ Q * X) := by gcongr
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right this hQ.le
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.blt_eq] at hc
    have hc' : (powHi Q 64 n (bLo + 2) (2 ^ Q) : ℝ) * q < p * 2 ^ Q := by exact_mod_cast hc
    have eY : Real.exp (l * expArg false n) = X := by simp [expArg, X]
    rw [eY, lt_div_iff₀ hq']
    have : X * q * 2 ^ Q < p * 2 ^ Q := by
      calc X * q * 2 ^ Q = 2 ^ Q * X * q := by ring
        _ ≤ powHi Q 64 n (bLo + 2) (2 ^ Q) * q := by gcongr
        _ < _ := hc'
    exact lt_of_mul_lt_mul_right this hQ.le

private theorem expGtQ_sound {l : ℝ} {Q bLo : ℕ} {neg : Bool} {n p q : ℕ}
    (hb : (bLo : ℝ) ≤ 2 ^ Q * Real.exp (l / 2 ^ 48) ∧
      2 ^ Q * Real.exp (l / 2 ^ 48) ≤ ((bLo + 2 : ℕ) : ℝ))
    (h : expGtQ Q bLo neg n p q = true) : (p : ℝ) / q < Real.exp (l * expArg neg n) := by
  simp only [expGtQ, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hn, hq⟩, hc⟩ := h
  obtain ⟨eL, eU⟩ := pow_enc hb hn
  set X := Real.exp (l * (n / 2 ^ 48))
  have hX : 0 < X := Real.exp_pos _
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  cases neg with
  | true =>
    simp only [↓reduceIte, Nat.blt_eq] at hc
    have hc' : (p : ℝ) * powHi Q 64 n (bLo + 2) (2 ^ Q) < q * 2 ^ Q := by exact_mod_cast hc
    have eY : Real.exp (l * expArg true n) = X⁻¹ := by
      simp only [expArg, ↓reduceIte, neg_one_mul, mul_neg, Real.exp_neg]; rfl
    rw [eY, div_lt_iff₀ hq', ← div_eq_inv_mul, lt_div_iff₀ hX]
    have : (p : ℝ) * X * 2 ^ Q < q * 2 ^ Q := by
      calc (p : ℝ) * X * 2 ^ Q = p * (2 ^ Q * X) := by ring
        _ ≤ p * powHi Q 64 n (bLo + 2) (2 ^ Q) := by gcongr
        _ < _ := hc'
    exact lt_of_mul_lt_mul_right this hQ.le
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.blt_eq] at hc
    have hc' : (p : ℝ) * 2 ^ Q < powLo Q 64 n bLo (2 ^ Q) * q := by exact_mod_cast hc
    have eY : Real.exp (l * expArg false n) = X := by simp [expArg, X]
    rw [eY, div_lt_iff₀ hq']
    have : (p : ℝ) * 2 ^ Q < X * q * 2 ^ Q := by
      calc (p : ℝ) * 2 ^ Q < powLo Q 64 n bLo (2 ^ Q) * q := hc'
        _ ≤ 2 ^ Q * X * q := by gcongr
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right this hQ.le

/-- **A passing `expLt`**. -/
theorem expLt_sound {neg : Bool} {n p q : ℕ} (h : expLt neg n p q = true) :
    Real.exp (expArg neg n) < p / q := by
  simpa using expLtQ_sound (l := 1) expBase_enc h

/-- **A passing `expGt`**. -/
theorem expGt_sound {neg : Bool} {n p q : ℕ} (h : expGt neg n p q = true) :
    (p : ℝ) / q < Real.exp (expArg neg n) := by
  simpa using expGtQ_sound (l := 1) expBase_enc h

/-- **A passing `expOK`**. -/
theorem expOK_sound {P : ℕ} {neg : Bool} {n kp kn lo hi : ℕ} (h : expOK P neg n kp kn lo hi = true) :
    (lo : ℝ) ≤ 2 ^ P * Real.exp (expArg neg n) * 2 ^ kn / 2 ^ kp ∧
      2 ^ P * Real.exp (expArg neg n) * 2 ^ kn / 2 ^ kp ≤ (hi : ℝ) := by
  simpa using expOKQ_sound (l := 1) expBase_enc h

theorem expListOK_sound {P : ℕ} : ∀ (n : ℕ) (cs ds : List ℕ), expListOK P n cs ds = true →
    cs.length = ds.length ∧ ∀ i (h : i < cs.length) (h' : i < ds.length),
      (cs[i] : ℝ) ≤ 2 ^ P * Real.exp (n / 2 ^ 48) ^ 2 ^ i ∧
      2 ^ P * Real.exp (n / 2 ^ 48) ^ 2 ^ i ≤ (ds[i] : ℝ)
  | n, c :: cs, d :: ds, h => by
    simp only [expListOK, Bool.and_eq_true] at h
    obtain ⟨he, hr⟩ := h
    obtain ⟨hl, hrest⟩ := expListOK_sound (2 * n) cs ds hr
    refine ⟨by simp [hl], fun i h h' => ?_⟩
    cases i with
    | zero =>
      have := expOK_sound he
      simpa [expArg] using this
    | succ i =>
      simp only [List.getElem_cons_succ]
      have := hrest i (by simpa using h) (by simpa using h')
      have e : Real.exp ((2 * n : ℕ) / 2 ^ 48) ^ 2 ^ i = Real.exp (n / 2 ^ 48) ^ 2 ^ (i + 1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rwa [e] at this
  | _, [], [], _ => ⟨rfl, fun i h => absurd h (by simp)⟩
  | _, [], _ :: _, h => by simp [expListOK] at h
  | _, _ :: _, [], h => by simp [expListOK] at h

theorem expNListOK_sound {P : ℕ} : ∀ (n : ℕ) (cs ds : List ℕ), expNListOK P n cs ds = true →
    cs.length = ds.length ∧ ∀ i (h : i < cs.length) (h' : i < ds.length),
      (cs[i] : ℝ) ≤ 2 ^ P * Real.exp (-(n / 2 ^ 48)) ^ 2 ^ i ∧
      2 ^ P * Real.exp (-(n / 2 ^ 48)) ^ 2 ^ i ≤ (ds[i] : ℝ)
  | n, c :: cs, d :: ds, h => by
    simp only [expNListOK, Bool.and_eq_true] at h
    obtain ⟨he, hr⟩ := h
    obtain ⟨hl, hrest⟩ := expNListOK_sound (2 * n) cs ds hr
    refine ⟨by simp [hl], fun i h h' => ?_⟩
    cases i with
    | zero =>
      have := expOK_sound he
      simpa [expArg] using this
    | succ i =>
      simp only [List.getElem_cons_succ]
      have := hrest i (by simpa using h) (by simpa using h')
      have e : Real.exp (-((2 * n : ℕ) / 2 ^ 48)) ^ 2 ^ i =
          Real.exp (-(n / 2 ^ 48)) ^ 2 ^ (i + 1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rwa [e] at this
  | _, [], [], _ => ⟨rfl, fun i h => absurd h (by simp)⟩
  | _, [], _ :: _, h => by simp [expNListOK] at h
  | _, _ :: _, [], h => by simp [expNListOK] at h


/-! ## Base 2 -/

private theorem exp2Base_enc :
    (exp2BaseLo : ℝ) ≤ 2 ^ expQ * Real.exp (Real.log 2 / 2 ^ 48) ∧
      2 ^ expQ * Real.exp (Real.log 2 / 2 ^ 48) ≤ ((exp2BaseLo + 2 : ℕ) : ℝ) := by
  have h := encOK_sound exp2Base_ok
  have e : encBase true ^ ((1 : ℝ) / 2 ^ 48) = Real.exp (Real.log 2 / 2 ^ 48) := by
    rw [Real.rpow_def_of_pos (encBase_pos true)]; unfold encBase; simp only [↓reduceIte]
    congr 1; ring
  rw [e] at h; unfold expQ; exact h

/-- `e^(log 2·q) = 2^q`. -/
theorem exp_log2_mul (q : ℝ) : Real.exp (Real.log 2 * q) = (2 : ℝ) ^ q := by
  rw [Real.rpow_def_of_pos (by norm_num)]

/-- **A passing `exp2Lt`**. -/
theorem exp2Lt_sound {neg : Bool} {n p q : ℕ} (h : exp2Lt neg n p q = true) :
    Real.exp (Real.log 2 * expArg neg n) < p / q := expLtQ_sound exp2Base_enc h

/-- **A passing `exp2Gt`**. -/
theorem exp2Gt_sound {neg : Bool} {n p q : ℕ} (h : exp2Gt neg n p q = true) :
    (p : ℝ) / q < Real.exp (Real.log 2 * expArg neg n) := expGtQ_sound exp2Base_enc h

/-- **A passing `exp2OK`**. -/
theorem exp2OK_sound {P : ℕ} {neg : Bool} {n kp kn lo hi : ℕ}
    (h : exp2OK P neg n kp kn lo hi = true) :
    (lo : ℝ) ≤ 2 ^ P * Real.exp (Real.log 2 * expArg neg n) * 2 ^ kn / 2 ^ kp ∧
      2 ^ P * Real.exp (Real.log 2 * expArg neg n) * 2 ^ kn / 2 ^ kp ≤ (hi : ℝ) :=
  expOKQ_sound exp2Base_enc h

theorem exp2ListOK_sound {P : ℕ} : ∀ (n : ℕ) (cs ds : List ℕ), exp2ListOK P n cs ds = true →
    cs.length = ds.length ∧ ∀ i (h : i < cs.length) (h' : i < ds.length),
      (cs[i] : ℝ) ≤ 2 ^ P * Real.exp (Real.log 2 * (n / 2 ^ 48)) ^ 2 ^ i ∧
      2 ^ P * Real.exp (Real.log 2 * (n / 2 ^ 48)) ^ 2 ^ i ≤ (ds[i] : ℝ)
  | n, c :: cs, d :: ds, h => by
    simp only [exp2ListOK, Bool.and_eq_true] at h
    obtain ⟨he, hr⟩ := h
    obtain ⟨hl, hrest⟩ := exp2ListOK_sound (2 * n) cs ds hr
    refine ⟨by simp [hl], fun i h h' => ?_⟩
    cases i with
    | zero =>
      have := exp2OK_sound he
      simpa [expArg] using this
    | succ i =>
      simp only [List.getElem_cons_succ]
      have := hrest i (by simpa using h) (by simpa using h')
      have e : Real.exp (Real.log 2 * ((2 * n : ℕ) / 2 ^ 48)) ^ 2 ^ i = Real.exp (Real.log 2 * (n / 2 ^ 48)) ^ 2 ^ (i + 1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rwa [e] at this
  | _, [], [], _ => ⟨rfl, fun i h => absurd h (by simp)⟩
  | _, [], _ :: _, h => by simp [exp2ListOK] at h
  | _, _ :: _, [], h => by simp [exp2ListOK] at h

end Mathri.F32
