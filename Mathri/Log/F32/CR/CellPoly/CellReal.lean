/-
What the checks of `Mathri.Log.F32.CR.CellPoly.Cell` say about real numbers, and the output side of
the CellPoly axioms of `log` and `log2` (`Mathri.TMD.logf_cell`, `Mathri.TMD.log2f_cell`).

* `gcellOK_sound`: an input checked by `gcellOK` has `|f(x)| ± t` strictly inside the cell
  `(N·2^(kk-48), (N+1)·2^(kk-48))`, which is the cell `cellN N kk` of `g25` (`g25_cellN`,
  `gcellOK_cell`).
* `pt_of_not_cell`: if no cell of the 25-bit grid holds `V ± b`, a point of the grid lies within `b`
  of `V`.
* `margin_cell`: then `x` lies within the margin `logKC k/2^(82-k)` of the lanes of that point.
* `farOne_sound`: `farOne` keeps `x` at least `1/32` away from `1`.
-/
module

public import Mathri.Log.F32.CR.CellPoly.Cell
public import Mathri.Log.F32.CR.TMDCell
public import Mathri.F32.Cell
import Mathri.F32.CellReal

@[expose] public section

namespace Mathri.Log.F32.CR.CellPoly

open Mathri.F32 Mathri.Log.F32.CR

private theorem lam_pos' (two : Bool) : 0 < lam two := by
  unfold lam; split
  · exact Real.log_pos one_lt_two
  · exact one_pos

/-- **The enclosures of `e^lo` and `e^hi`** (or `2^lo`, `2^hi`) put `log x ± t` (or `log2 x ± t`),
`0 ≤ lam·t ≤ bn/bd`, strictly between `lo` and `hi` (`Mathri.Log.F32.CR.bounds_sound` with the room
`lam·t` in place of `t`). -/
theorem bounds_sound' {two neg : Bool} {lo hi xn xd bn bd : ℕ} (hb : 2 * bn ≤ bd) (hxd : 0 < xd)
    (hlt : (if two then exp2Lt else expLt) neg lo (xn * (bd * bd))
      (xd * (bd * bd + bn * bd + bn * bn)) = true)
    (hgt : (if two then exp2Gt else expGt) neg hi (xn * bd) (xd * (bd - bn)) = true)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : lam two * t ≤ (bn : ℝ) / bd) :
    expArg neg lo < Real.log ((xn : ℝ) / xd) / lam two - t ∧
      Real.log ((xn : ℝ) / xd) / lam two + t < expArg neg hi := by
  set lo' := expArg neg lo
  set hi' := expArg neg hi
  have hl0 := lam_pos' two
  have l : Real.exp (lam two * lo') <
      ((xn * (bd * bd) : ℕ) : ℝ) / ((xd * (bd * bd + bn * bd + bn * bn) : ℕ) : ℝ) := by
    cases two
    · simpa [lam] using expLt_sound hlt
    · simpa [lam] using exp2Lt_sound hlt
  have g : ((xn * bd : ℕ) : ℝ) / ((xd * (bd - bn) : ℕ) : ℝ) < Real.exp (lam two * hi') := by
    cases two
    · simpa [lam] using expGt_sound hgt
    · simpa [lam] using exp2Gt_sound hgt
  suffices hs : lam two * lo' < Real.log ((xn : ℝ) / xd) - lam two * t ∧
      Real.log ((xn : ℝ) / xd) + lam two * t < lam two * hi' by
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hl0]; linarith only [hs.1]
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hl0]; linarith only [hs.2]
  have ht0' : 0 ≤ lam two * t := mul_nonneg hl0.le ht0
  generalize lam two * t = t' at ht ht0' ⊢
  set lo := lam two * lo'
  set hi := lam two * hi'
  set x : ℝ := (xn : ℝ) / xd
  have hxd' : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hb' : 2 * (bn : ℝ) ≤ bd := by exact_mod_cast hb
  have hbn : (0 : ℝ) ≤ bn := Nat.cast_nonneg _
  have hbd : (0 : ℝ) < bd := by
    have : 0 < bd := by
      rcases Nat.eq_zero_or_pos bd with h0 | h0
      · subst h0
        have : bn = 0 := by omega
        subst this
        have := lt_trans (Real.exp_pos _) l
        simp at this
      · exact h0
    exact_mod_cast this
  set B := (bn : ℝ) / bd
  have hB : 2 * B ≤ 1 := by
    simp only [B]; rw [mul_div_assoc', div_le_one hbd]; exact hb'
  have hB0 : 0 ≤ B := div_nonneg hbn hbd.le
  have eq1 : ((xn * (bd * bd) : ℕ) : ℝ) / ((xd * (bd * bd + bn * bd + bn * bn) : ℕ) : ℝ) =
      x / (1 + B + B ^ 2) := by
    simp only [x, B]; push_cast; field_simp
  have eq2 : ((xn * bd : ℕ) : ℝ) / ((xd * (bd - bn) : ℕ) : ℝ) = x / (1 - B) := by
    simp only [x, B]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    have : (bd : ℝ) - bn ≠ 0 := by linarith only [hb', hbn, hbd]
    field_simp
  rw [eq1] at l; rw [eq2] at g
  have h1B : 0 < 1 - B := by linarith only [hB, hB0]
  have hB2 : (0 : ℝ) < 1 + B + B ^ 2 := by positivity
  have hx : 0 < x := by
    have := mul_pos (Real.exp_pos lo) hB2
    rw [lt_div_iff₀ hB2] at l; linarith only [l, this]
  constructor
  · rw [lt_sub_iff_add_lt, Real.lt_log_iff_exp_lt hx, Real.exp_add]
    rw [lt_div_iff₀ hB2] at l
    calc Real.exp lo * Real.exp t' ≤ Real.exp lo * (1 + t' + t' ^ 2) := by
          gcongr; exact exp_le_sq t' ht0' (by linarith only [ht, hB])
      _ ≤ Real.exp lo * (1 + B + B ^ 2) := by gcongr
      _ < x := l
  · rw [← lt_sub_iff_add_lt, Real.log_lt_iff_lt_exp hx, sub_eq_add_neg, Real.exp_add]
    rw [div_lt_iff₀ h1B] at g
    calc x < Real.exp hi * (1 - B) := g
      _ ≤ Real.exp hi * (1 - t') := by gcongr
      _ ≤ Real.exp hi * Real.exp (-t') := by
          gcongr; linarith only [Real.add_one_le_exp (-t')]

/-- **The direct check of one input**: `|log x| ± t` (or `|log2 x| ± t`), `0 ≤ lam·t ≤ bn/bd`, lie
strictly between `N·2^(kk-48)` and `(N+1)·2^(kk-48)`. -/
theorem gcellOK_sound {two neg : Bool} {N kk xn xd bn bd : ℕ}
    (h : gcellOK two neg N kk xn xd bn bd = true) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : lam two * t ≤ (bn : ℝ) / bd) :
    (N : ℝ) * (2 ^ kk / 2 ^ 48) < |Real.log ((xn : ℝ) / xd) / lam two| - t ∧
      |Real.log ((xn : ℝ) / xd) / lam two| + t < ((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48) := by
  simp only [gcellOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, hb⟩, hxd⟩, hlt⟩, hgt⟩ := h
  have hc := bounds_sound' hb hxd hlt hgt ht0 ht
  set y := Real.log ((xn : ℝ) / xd) / lam two
  have hN : (0 : ℝ) ≤ (N : ℝ) * (2 ^ kk / 2 ^ 48) := by positivity
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, expArg, one_mul] at hc
    push_cast at hc
    have e1 : (N : ℝ) * 2 ^ kk / 2 ^ 48 = (N : ℝ) * (2 ^ kk / 2 ^ 48) := by ring
    have e2 : ((N : ℝ) + 1) * 2 ^ kk / 2 ^ 48 = ((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48) := by ring
    rw [e1] at hc; rw [e2] at hc
    rw [abs_of_pos (by linarith only [hc.1, hN, ht0])]
    exact hc
  | true =>
    simp only [↓reduceIte, expArg, neg_one_mul] at hc
    push_cast at hc
    have e1 : (N : ℝ) * 2 ^ kk / 2 ^ 48 = (N : ℝ) * (2 ^ kk / 2 ^ 48) := by ring
    have e2 : ((N : ℝ) + 1) * 2 ^ kk / 2 ^ 48 = ((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48) := by ring
    rw [e1] at hc; rw [e2] at hc
    rw [abs_of_neg (by linarith only [hc.2, hN, ht0])]
    constructor <;> linarith only [hc.1, hc.2]

/-- **The cell `cellN N kk`** of the 25-bit grid is `(N·2^(kk-48), (N+1)·2^(kk-48))`. -/
theorem g25_cellN {N kk : ℕ} (h1 : 2 ^ 24 ≤ N) (h2 : N < 2 ^ 25) :
    g25 (cellN N kk) = (N : ℝ) * (2 ^ kk / 2 ^ 48) ∧
      g25 (cellN N kk + 1) = ((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48) := by
  have e : cellN N kk = cellIdx ((kk : ℤ) - 48) N := by
    unfold cellN cellIdx; rw [ite_eq_left (by omega)]
    have : ((kk : ℤ) - 48 + 150).toNat = kk + 102 := by omega
    rw [this]
  have hz : (2 : ℝ) ^ ((kk : ℤ) - 48) = 2 ^ kk / 2 ^ 48 := by
    rw [zpow_sub₀ (by norm_num)]; norm_cast
  obtain ⟨a, b⟩ := g25_cellIdx (K := (kk : ℤ) - 48) (N := N) (by omega) h2 (Or.inr h1)
  rw [e, a, b, hz]; exact ⟨rfl, rfl⟩

/-- **An input checked by `gcellOK`**: `|log x| ± t` (or `|log2 x| ± t`), `0 ≤ lam·t ≤ bn/bd`, lie
in the cell `cellN N kk` of the 25-bit grid. -/
theorem gcellOK_cell {two neg : Bool} {N kk xn xd bn bd : ℕ}
    (h : gcellOK two neg N kk xn xd bn bd = true) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : lam two * t ≤ (bn : ℝ) / bd) :
    g25 (cellN N kk) < |Real.log ((xn : ℝ) / xd) / lam two| - t ∧
      |Real.log ((xn : ℝ) / xd) / lam two| + t < g25 (cellN N kk + 1) := by
  have hN := h
  simp only [gcellOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hN
  obtain ⟨g1, g2⟩ := g25_cellN (kk := kk) hN.1.1.1.1.1 hN.1.1.1.1.2
  rw [g1, g2]; exact gcellOK_sound h ht0 ht

/-- **If no cell of the 25-bit grid holds `V ± b`**, for `V` in the binade `2^(k-24)`, a point
`q·2^(k-48)`, `2^24 ≤ q ≤ 2^25`, lies within `b` of `V`. -/
theorem pt_of_not_cell {k : ℕ} {V b : ℝ} (h1 : 2 ^ 24 * (2 ^ k / 2 ^ 48) ≤ V)
    (h2 : V < 2 ^ 25 * (2 ^ k / 2 ^ 48))
    (hno : ¬ ∃ n : ℕ, g25 n < V - b ∧ V + b < g25 (n + 1)) :
    ∃ q : ℕ, 2 ^ 24 ≤ q ∧ q ≤ 2 ^ 25 ∧ |V - q * (2 ^ k / 2 ^ 48)| ≤ b := by
  set u : ℝ := 2 ^ k / 2 ^ 48 with hu
  have hu0 : 0 < u := by positivity
  have hV0 : 0 ≤ V / u := div_nonneg (le_trans (by positivity) h1) hu0.le
  set N := ⌊V / u⌋₊
  have hNu1 : N * u ≤ V := (le_div_iff₀ hu0).1 (Nat.floor_le hV0)
  have hNu2 : V < (N + 1) * u := (div_lt_iff₀ hu0).1 (Nat.lt_floor_add_one _)
  have hNlo : 2 ^ 24 ≤ N := by
    have : (2 : ℝ) ^ 24 < N + 1 := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc hu0.le
      linarith only [this, h1, hNu2]
    have : 2 ^ 24 < N + 1 := by exact_mod_cast this
    omega
  have hNhi : N < 2 ^ 25 := by
    have : (N : ℝ) < 2 ^ 25 := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc hu0.le
      linarith only [this, h2, hNu1]
    exact_mod_cast this
  obtain ⟨g1, g2⟩ := g25_cellN (kk := k) hNlo hNhi
  by_cases hA : N * u < V - b
  · by_cases hB : V + b < (N + 1) * u
    · exact absurd ⟨cellN N k, by rw [g1]; exact hA, by rw [g2]; exact hB⟩ hno
    · refine ⟨N + 1, by omega, by omega, ?_⟩
      push Not at hB
      rw [abs_le]; push_cast; constructor <;> linarith only [hB, hNu2]
  · push Not at hA
    refine ⟨N, hNlo, by omega, ?_⟩
    rw [abs_le]; constructor <;> linarith only [hA, hNu1]

/-- **The margin of the lanes**: `b + b² ≤ logKC k/2^(82-k)` for `b ≤ c·2^-53·V`, `V` below the
binade `2^(k-24)`'s top, `c = 32` up to `k = 20` and `8` above. -/
theorem margin_cell {k : ℕ} (hk : k ≤ 31) {V b : ℝ} (hV : V < 2 ^ 25 * (2 ^ k / 2 ^ 48))
    (hb0 : 0 ≤ b) (hb : b ≤ (if k ≤ 20 then 32 else 8) / 2 ^ 53 * V) :
    b + b ^ 2 ≤ (logKC k : ℝ) / 2 ^ (82 - k) := by
  set c : ℝ := if k ≤ 20 then 32 else 8 with hc
  have hc0 : 0 < c := by rw [hc]; split_ifs <;> norm_num
  have hc32 : c ≤ 32 := by rw [hc]; split_ifs <;> norm_num
  have hK : (logKC k : ℝ) = 64 * c + 1 := by
    unfold logKC; rw [hc]; split_ifs <;> norm_num
  set w : ℝ := 2 ^ k / 2 ^ 48 with hw
  have hw0 : 0 < w := by positivity
  have hw31 : w ≤ 2 ^ 31 / 2 ^ 48 := by
    rw [hw]; exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  have e : (logKC k : ℝ) / 2 ^ (82 - k) = (64 * c + 1) * (w / 2 ^ 34) := by
    rw [hK, hw, div_div, ← pow_add]
    have : (2 : ℝ) ^ (48 + 34) = 2 ^ (82 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  have hbw : b ≤ c * w / 2 ^ 28 := by
    calc b ≤ c / 2 ^ 53 * V := hb
      _ ≤ c / 2 ^ 53 * (2 ^ 25 * w) := by gcongr
      _ = c * w / 2 ^ 28 := by ring
  have hcw : c * w ≤ 32 * (2 ^ 31 / 2 ^ 48) := mul_le_mul hc32 hw31 hw0.le (by norm_num)
  have hsmall : b ≤ 1 / 2 ^ 40 := by
    have : c * w / 2 ^ 28 ≤ 1 / 2 ^ 40 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; norm_num at hcw ⊢; linarith only [hcw]
    linarith only [hbw, this]
  have hsq : b ^ 2 ≤ b * (1 / 2 ^ 40) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hsmall hb0
  rw [e]
  have hcw0 : 0 ≤ c * w := by positivity
  have : b * (1 + 1 / 2 ^ 40) ≤ c * w / 2 ^ 28 * (1 + 1 / 2 ^ 40) := by gcongr
  have key : c * w / 2 ^ 28 * (1 + 1 / 2 ^ 40) ≤ (64 * c + 1) * (w / 2 ^ 34) := by
    have : c * w * 64 ≤ 2 ^ 40 * w := by nlinarith only [hc32, hw0]
    rw [show c * w / 2 ^ 28 * (1 + 1 / 2 ^ 40) = 64 * c * (w / 2 ^ 34) + c * w * 64 / 2 ^ 74 by ring]
    rw [show (64 * c + 1) * (w / 2 ^ 34) = 64 * c * (w / 2 ^ 34) + 2 ^ 40 * w / 2 ^ 74 by ring]
    gcongr
  linarith only [hsq, this, key]

/-- **`farOne`**: `xn/xd` lies at least `1/32` away from `1`. -/
theorem farOne_sound {xn xd : ℕ} (h : farOne xn xd = true) (hxd : 0 < xd) :
    ¬ |(xn : ℝ) / xd - 1| < 1 / 32 := by
  have hd : (0 : ℝ) < xd := by exact_mod_cast hxd
  simp only [farOne, Bool.or_eq_true, Nat.ble_eq] at h
  intro hlt
  rw [abs_lt] at hlt
  rcases h with h | h
  · have h' : (33 : ℝ) * xd ≤ 32 * xn := by exact_mod_cast h
    have : (33 : ℝ) / 32 ≤ xn / xd := by rw [div_le_div_iff₀ (by norm_num) hd]; linarith only [h']
    linarith only [this, hlt.2]
  · have h' : (32 : ℝ) * xn ≤ 31 * xd := by exact_mod_cast h
    have : (xn : ℝ) / xd ≤ 31 / 32 := by rw [div_le_div_iff₀ hd (by norm_num)]; linarith only [h']
    linarith only [this, hlt.1]

end Mathri.Log.F32.CR.CellPoly
