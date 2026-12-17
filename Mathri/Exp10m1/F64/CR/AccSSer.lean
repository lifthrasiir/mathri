/-
The series of the accurate path of the correctly rounded binary64 `exp10m1` on `|x| < 1/32`:
`e^w - 1 = w·(1 + w²·he9(w²) + w·ho9(w²))` within `|w|·2^-132` for `|w| ≤ 0.0725`, with
`he9(s) = Σ_{k<9} s^k/(2k+3)!` and `ho9(s) = Σ_{k<9} s^k/(2k+2)!` (`exp_split`); the two sums are
monotone and Lipschitz on `[0, 1/190]` (`he9_lip`, `ho9_lip`); and Horner's scheme `a64Hor` with
coefficients at most two units below their targets is within four units below the polynomial
(`hor_bound`, a copy of `Mathri.Exp2`'s private `a64Hor_bound`: merge candidate).
-/
module

public import Mathri.Exp2.F64.CR.Acc
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathri.Exp2.F64.CR.AccKernel

@[expose] public section

namespace Mathri.Exp10m1

open Finset Mathri.Exp2

/-- `Σ_{k<9} s^k/(2k+3)!`. -/
noncomputable def he9 (s : ℝ) : ℝ := ∑ k ∈ range 9, s ^ k / ((2 * k + 3).factorial : ℝ)

/-- `Σ_{k<9} s^k/(2k+2)!`. -/
noncomputable def ho9 (s : ℝ) : ℝ := ∑ k ∈ range 9, s ^ k / ((2 * k + 2).factorial : ℝ)

/-- The Taylor polynomial of degree 19, split by parity. -/
theorem exp_split (w : ℝ) :
    ∑ i ∈ range 20, w ^ i / (i.factorial : ℝ) = 1 + w * (1 + w ^ 2 * he9 (w ^ 2) + w * ho9 (w ^ 2)) := by
  simp only [he9, ho9, sum_range_succ, sum_range_zero, Nat.factorial]
  push_cast
  ring

/-- **The series**: within `|w|·2^-132` of `e^w - 1`. -/
theorem exp_close {w : ℝ} (hw : |w| ≤ 29 / 400) :
    |Real.exp w - 1 - w * (1 + w ^ 2 * he9 (w ^ 2) + w * ho9 (w ^ 2))| ≤ |w| / 2 ^ 132 := by
  have hb := Real.exp_bound (x := w) (by linarith only [hw]) (n := 20) (by norm_num)
  rw [exp_split] at hb
  have hc : ((Nat.succ 20 : ℕ) : ℝ) / ((Nat.factorial 20 : ℕ) * (20 : ℕ)) = 21 / 48658040163532800000 := by
    norm_num [Nat.factorial]
  rw [hc] at hb
  have h0 := abs_nonneg w
  have h19 : |w| ^ 19 ≤ (29 / 400) ^ 19 := pow_le_pow_left₀ h0 hw 19
  have hk : ((29 : ℝ) / 400) ^ 19 * (21 / 48658040163532800000) ≤ 1 / 2 ^ 132 := by norm_num
  have e : Real.exp w - 1 - w * (1 + w ^ 2 * he9 (w ^ 2) + w * ho9 (w ^ 2)) =
      Real.exp w - (1 + w * (1 + w ^ 2 * he9 (w ^ 2) + w * ho9 (w ^ 2))) := by ring
  rw [e]
  refine hb.trans ?_
  have : |w| ^ 20 * (21 / 48658040163532800000) ≤ |w| * ((29 / 400) ^ 19 * (21 / 48658040163532800000)) := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left h19 h0
    nlinarith only [this, h0]
  calc |w| ^ 20 * (21 / 48658040163532800000) ≤ |w| * ((29 / 400) ^ 19 * (21 / 48658040163532800000)) := this
    _ ≤ |w| * (1 / 2 ^ 132) := mul_le_mul_of_nonneg_left hk h0
    _ = |w| / 2 ^ 132 := by ring

/-! ## Monotone and Lipschitz -/

private theorem pow_sub_le {a b r : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (har : a ≤ r) :
    ∀ k : ℕ, 0 ≤ a ^ k - b ^ k ∧ a ^ k - b ^ k ≤ k * r ^ (k - 1) * (a - b)
  | 0 => by simp
  | k + 1 => by
    obtain ⟨i1, i2⟩ := pow_sub_le hb hab har k
    have ha : 0 ≤ a := hb.trans hab
    have hbk : b ^ k ≤ r ^ k := pow_le_pow_left₀ hb (hab.trans har) k
    have hr : 0 ≤ r := ha.trans har
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by ring
    rw [e]
    have hbk0 : 0 ≤ b ^ k := pow_nonneg hb k
    refine ⟨by nlinarith only [i1, ha, hbk0, hab], ?_⟩
    have h1 : a * (a ^ k - b ^ k) ≤ r * (k * r ^ (k - 1) * (a - b)) := by
      have := mul_le_mul har i2 i1 hr
      nlinarith only [this]
    have h2 : b ^ k * (a - b) ≤ r ^ k * (a - b) := mul_le_mul_of_nonneg_right hbk (by linarith only [hab])
    have h3 : r * (k * r ^ (k - 1) * (a - b)) + r ^ k * (a - b) = ((k + 1 : ℕ) : ℝ) * r ^ (k + 1 - 1) * (a - b) := by
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring
    linarith only [h1, h2, h3]

/-- A sum with nonnegative coefficients is monotone and Lipschitz on `[0, r]`. -/
theorem sum_lip (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (n : ℕ) {a b r : ℝ} (hb : 0 ≤ b) (hab : b ≤ a)
    (har : a ≤ r) :
    0 ≤ ∑ k ∈ range n, c k * a ^ k - ∑ k ∈ range n, c k * b ^ k ∧
      ∑ k ∈ range n, c k * a ^ k - ∑ k ∈ range n, c k * b ^ k ≤
        (a - b) * ∑ k ∈ range n, c k * (k * r ^ (k - 1)) := by
  rw [← sum_sub_distrib, mul_sum]
  constructor
  · refine sum_nonneg fun k _ => ?_
    have := (pow_sub_le hb hab har k).1
    rw [← mul_sub]; exact mul_nonneg (hc k) this
  · refine sum_le_sum fun k _ => ?_
    have := (pow_sub_le hb hab har k).2
    rw [← mul_sub]
    have := mul_le_mul_of_nonneg_left this (hc k)
    linarith only [this]

theorem he9_lip {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (har : a ≤ 1 / 190) :
    he9 b ≤ he9 a ∧ he9 a - he9 b ≤ (a - b) / 100 := by
  obtain ⟨h1, h2⟩ := sum_lip (fun k => 1 / ((2 * k + 3).factorial : ℝ)) (fun k => by positivity) 9 hb hab har
  have e : ∀ s : ℝ, he9 s = ∑ k ∈ range 9, 1 / ((2 * k + 3).factorial : ℝ) * s ^ k := fun s => by
    unfold he9; exact sum_congr rfl fun k _ => by ring
  have hn : ∑ k ∈ range 9, 1 / ((2 * k + 3).factorial : ℝ) * (k * (1 / 190 : ℝ) ^ (k - 1)) ≤ 1 / 100 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  rw [← e, ← e] at h1 h2
  refine ⟨by linarith only [h1], ?_⟩
  have := mul_le_mul_of_nonneg_left hn (by linarith only [hab] : (0 : ℝ) ≤ a - b)
  linarith only [this, h2]

theorem ho9_lip {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (har : a ≤ 1 / 190) :
    ho9 b ≤ ho9 a ∧ ho9 a - ho9 b ≤ (a - b) / 20 := by
  obtain ⟨h1, h2⟩ := sum_lip (fun k => 1 / ((2 * k + 2).factorial : ℝ)) (fun k => by positivity) 9 hb hab har
  have e : ∀ s : ℝ, ho9 s = ∑ k ∈ range 9, 1 / ((2 * k + 2).factorial : ℝ) * s ^ k := fun s => by
    unfold ho9; exact sum_congr rfl fun k _ => by ring
  have hn : ∑ k ∈ range 9, 1 / ((2 * k + 2).factorial : ℝ) * (k * (1 / 190 : ℝ) ^ (k - 1)) ≤ 1 / 20 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  rw [← e, ← e] at h1 h2
  refine ⟨by linarith only [h1], ?_⟩
  have := mul_le_mul_of_nonneg_left hn (by linarith only [hab] : (0 : ℝ) ≤ a - b)
  linarith only [this, h2]

theorem he9_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 190) : 1 / 6 ≤ he9 s ∧ he9 s ≤ 1 / 6 + 1 / 1000 := by
  obtain ⟨l1, l2⟩ := he9_lip h0 le_rfl h1
  obtain ⟨m1, m2⟩ := he9_lip le_rfl h0 h1
  have e0 : he9 0 = 1 / 6 := by simp [he9, sum_range_succ, Nat.factorial]; norm_num
  have e1 : he9 (1 / 190) ≤ 1 / 6 + 1 / 1000 := by
    simp only [he9, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  obtain ⟨k1, -⟩ := he9_lip h0 h1 le_rfl
  constructor <;> linarith only [m1, e0, k1, e1]

theorem ho9_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 190) : 1 / 2 ≤ ho9 s ∧ ho9 s ≤ 1 / 2 + 1 / 1000 := by
  obtain ⟨m1, -⟩ := ho9_lip le_rfl h0 h1
  have e0 : ho9 0 = 1 / 2 := by simp [ho9, sum_range_succ, Nat.factorial]; norm_num
  have e1 : ho9 (1 / 190) ≤ 1 / 2 + 1 / 1000 := by
    simp only [ho9, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  obtain ⟨k1, -⟩ := ho9_lip h0 h1 le_rfl
  constructor <;> linarith only [m1, e0, k1, e1]

/-! ## Horner's scheme -/

private theorem a64Hor_cons' (U c : ℕ) (cs : List ℕ) : a64Hor U (c :: cs) = c + a64Mul U (a64Hor U cs) := by
  cases cs with
  | nil => simp [a64Hor, a64Mul]
  | cons => rfl

/-- **Horner, from below** (copy of `Mathri.Exp2.a64Hor_bound`). -/
theorem hor_bound {U : ℕ} (hU : (U : ℝ) / 2 ^ 128 ≤ 1 / 4) (γ : ℕ → ℝ) :
    ∀ (cs : List ℕ) (j0 : ℕ), (∀ i < cs.length, (cs.getD i 0 : ℝ) ≤ γ (j0 + i) ∧ γ (j0 + i) ≤ (cs.getD i 0 : ℝ) + 2) →
      (a64Hor U cs : ℝ) ≤ ∑ i ∈ range cs.length, γ (j0 + i) * ((U : ℝ) / 2 ^ 128) ^ i ∧
        ∑ i ∈ range cs.length, γ (j0 + i) * ((U : ℝ) / 2 ^ 128) ^ i ≤ (a64Hor U cs : ℝ) + 4
  | [], _, _ => by simp [a64Hor]
  | c :: cs, j0, h => by
    obtain ⟨ih1, ih2⟩ := hor_bound hU γ cs (j0 + 1) (fun i hi => by
      have := h (i + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.getD_cons_succ, show j0 + (i + 1) = j0 + 1 + i by omega] using this)
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero, add_zero] at h0
    set u : ℝ := (U : ℝ) / 2 ^ 128 with hu
    have hsum : ∑ i ∈ range cs.length, γ (j0 + (i + 1)) * u ^ (i + 1) =
        u * ∑ i ∈ range cs.length, γ (j0 + 1 + i) * u ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show j0 + (i + 1) = j0 + 1 + i by omega, pow_succ]; ring
    rw [a64Hor_cons', List.length_cons, sum_range_succ', hsum, pow_zero, mul_one, add_zero]
    have hm1 := a64Mul_le U (a64Hor U cs)
    have hm2 := a64Mul_gt U (a64Hor U cs)
    have e : (U : ℝ) * (a64Hor U cs) / 2 ^ 128 = u * a64Hor U cs := by rw [hu]; ring
    rw [e] at hm1 hm2
    have hu0 : 0 ≤ u := by positivity
    push_cast
    constructor
    · have := mul_le_mul_of_nonneg_left ih1 hu0
      linarith only [this, hm1, h0.1]
    · have := mul_le_mul_of_nonneg_left ih2 hu0
      have e2 : u * ((a64Hor U cs : ℝ) + 4) = u * a64Hor U cs + 4 * u := by ring
      linarith only [this, hm2, h0.2, e2, hU]

/-- `e^z - 1` against the series, both signs, for `0 ≤ z ≤ 0.0725`. -/
theorem as_exp {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 29 / 400) :
    let s := z ^ 2
    (z * (1 + s * he9 s + z * ho9 s) ≤ |Real.exp z - 1| ∧
      |Real.exp z - 1| ≤ z * (1 + s * he9 s + z * ho9 s) + z / 2 ^ 132) ∧
    (z * (1 + s * he9 s - z * ho9 s) - z / 2 ^ 132 ≤ |Real.exp (-z) - 1| ∧
      |Real.exp (-z) - 1| ≤ z * (1 + s * he9 s - z * ho9 s) + z / 2 ^ 132) := by
  intro s
  have hz : |z| = z := abs_of_nonneg h0
  have c1 := exp_close (w := z) (by rw [hz]; exact h1)
  have c2 := exp_close (w := -z) (by rw [abs_neg, hz]; exact h1)
  rw [hz] at c1
  rw [abs_neg, hz, neg_sq] at c2
  have hp : 0 ≤ Real.exp z - 1 := by have := Real.add_one_le_exp z; linarith only [this, h0]
  have hn : Real.exp (-z) - 1 ≤ 0 := by
    have : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
    linarith only [this]
  rw [abs_of_nonneg hp, abs_of_nonpos hn]
  have lo := Real.sum_le_exp_of_nonneg h0 20
  rw [exp_split] at lo
  obtain ⟨a1, a2⟩ := abs_le.1 c1
  obtain ⟨b1, b2⟩ := abs_le.1 c2
  refine ⟨⟨by linarith only [lo], by linarith only [a2]⟩, ⟨by linarith only [b2], by linarith only [b1]⟩⟩

end Mathri.Exp10m1
