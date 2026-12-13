/-
The table-maker's dilemma of the binary32 `log` for one input, checked directly: `log x` lies in one
rounding cell of the output.

* `Good v`: `log v - b(v)` and `log v + b(v)` round alike (the claim of `Mathri.TMD.LogfTMD`).
* `round_cell`: everything between the two midpoints around a binary32 number rounds to it.
* `cellOK_sound`: what `Mathri.Log.F32.CR.cellOK` says about `log x`.
* `hard_cell`, `good_cell`: a hard case rounds to its listed word; any other input checked by
  `goodCellOK` is `Good`.
-/
module

public import Mathri.F32.ScaleReal
public import Mathri.F32.ExpEncReal
public import Mathri.Log.F32.CR.Cell

@[expose] public section

namespace Mathri.Log.F32.CR

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The claim of `Mathri.TMD.LogfTMD` for an input `v` outside the hard cases. -/
def Good (v : ℝ) : Prop :=
  Model.roundAt fmt (Real.log v - logfB v) = Model.roundAt fmt (Real.log v + logfB v)

/-! ## One cell -/

private theorem two_pow_kk (kk : ℕ) : (2 : ℝ) ^ kk / 2 ^ 48 = 2 ^ ((kk : ℤ) - 47) / 2 := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast]; ring

/-- Between the midpoints around `Ng·2^(kk-47)`, everything rounds to it. -/
theorem round_cell {Ng kk : ℕ} (h1 : 2 ^ 23 ≤ Ng) (h2 : Ng < 2 ^ 24) (hk : 1 ≤ kk) {z : ℝ}
    (hlo : (cellLo Ng kk : ℝ) / 2 ^ 48 < z) (hhi : z < (cellHi Ng kk : ℝ) / 2 ^ 48) :
    Model.roundAt fmt z = Ng * 2 ^ ((kk : ℤ) - 47) := by
  set KB : ℤ := (kk : ℤ) - 24
  set u : ℝ := 2 ^ ((kk : ℤ) - 47) with hu
  have hu0 : 0 < u := two_zpow_pos' _
  have hU : ulpE KB = (kk : ℤ) - 47 := by unfold ulpE; omega
  have hKB : (2 : ℝ) ^ KB = 2 ^ 23 * u := by
    rw [hu, show KB = 23 + ((kk : ℤ) - 47) by omega, zpow_add₀ (by norm_num)]; norm_num
  have hKB1 : (2 : ℝ) ^ (KB + 1) = 2 ^ 24 * u := by
    rw [zpow_add_one₀ (by norm_num), hKB]; ring
  have hKB2 : (2 : ℝ) ^ (KB + 2) = 2 ^ 25 * u := by
    rw [show KB + 2 = KB + 1 + 1 by ring, zpow_add_one₀ (by norm_num), hKB1]; ring
  have eHi : (cellHi Ng kk : ℝ) / 2 ^ 48 = Ng * u + u / 2 := by
    unfold cellHi; push_cast; rw [mul_div_assoc, two_pow_kk]; ring
  have hNg : (2 : ℝ) ^ 23 ≤ Ng := by exact_mod_cast h1
  have hNg2 : (Ng : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast h2
  rw [eHi] at hhi
  by_cases hN : Ng = 2 ^ 23
  · subst hN
    have eLo : (cellLo (2 ^ 23) kk : ℝ) / 2 ^ 48 = 2 ^ 23 * u - u / 4 := by
      unfold cellLo; simp only [↓reduceIte]
      have : (2 : ℝ) ^ (kk - 1) = 2 ^ kk / 2 := by
        rw [← pow_sub_one_mul (by omega : kk ≠ 0) (2 : ℝ)] ; ring
      push_cast; rw [this]
      have e := two_pow_kk kk; rw [← hu] at e
      rw [show (33554431 : ℝ) * (2 ^ kk / 2) / 2 ^ 48 = 33554431 * (2 ^ kk / 2 ^ 48) / 2 by ring, e]
      ring
    rw [eLo] at hlo
    have e2 : ((2 ^ 23 : ℕ) : ℝ) * u = 2 ^ KB := by rw [hKB]; push_cast; ring
    rw [e2]
    by_cases hz : (2 : ℝ) ^ KB ≤ z
    · apply roundAt_eq_pow (K := ulpE KB) (by rw [hU]; omega) (by rw [hU]; omega)
      · exact roundAt_mul_ulp (by rw [hKB2]; push_cast at hhi; linarith only [hhi, hu0])
          (Or.inl hz)
      · rw [hU, abs_lt]; constructor <;> push_cast at hhi <;> linarith only [hz, hhi, hKB, hu0]
    · have hU1 : ulpE (KB - 1) = (kk : ℤ) - 48 := by unfold ulpE; omega
      have hu1 : (2 : ℝ) ^ ((kk : ℤ) - 48) = u / 2 := by
        rw [hu, show (kk : ℤ) - 48 = (kk : ℤ) - 47 - 1 by ring, zpow_sub_one₀ (by norm_num)]; ring
      apply roundAt_eq_pow (K := ulpE (KB - 1)) (by rw [hU1]; omega) (by rw [hU1]; omega)
      · apply roundAt_mul_ulp (by rw [show KB - 1 + 2 = KB + 1 by ring, hKB1]; linarith only [hz, hKB, hu0])
        left
        have : (2 : ℝ) ^ (KB - 1) = 2 ^ KB / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
        rw [this]; linarith only [hlo, hKB, hu0]
      · rw [hU1, hu1, abs_lt]; constructor <;> linarith only [hz, hlo, hKB, hu0]
  · have h1' : 2 ^ 23 + 1 ≤ Ng := by omega
    have hNg1 : (2 : ℝ) ^ 23 + 1 ≤ Ng := by exact_mod_cast h1'
    have eLo : (cellLo Ng kk : ℝ) / 2 ^ 48 = Ng * u - u / 2 := by
      unfold cellLo; simp only [hN, ↓reduceIte]
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rw [mul_div_assoc, two_pow_kk]; ring
    rw [eLo] at hlo
    have hmul := roundAt_mul_ulp (z := z) (KB := KB)
      (by rw [hKB2]; nlinarith only [hhi, hNg2, hu0]) (Or.inl (by rw [hKB]; nlinarith only [hlo, hNg1, hu0]))
    rw [hU] at hmul
    have hg : OnGrid (((Ng : ℤ) : ℝ) * 2 ^ ((kk : ℤ) - 47)) := by
      apply onGrid_of_int_le _ _ _ (by omega)
      rw [Int.abs_natCast]; omega
    have := roundAt_eq_of_near hmul hg (by
      push_cast; rw [← hu, abs_lt]; constructor <;> linarith only [hlo, hhi, hu0])
    simpa using this

/-- `e^t ≤ 1 + t + t²` for `0 ≤ t ≤ 1`. -/
theorem exp_le_sq (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp t ≤ 1 + t + t ^ 2 := by
  have := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_of_nonneg h0]; exact h1))
  linarith only [this.2]

/-- The scale of the logarithm of a cell check: `log x / lam two` is `log x` or `log2 x`. -/
noncomputable def lam (two : Bool) : ℝ := if two then Real.log 2 else 1

private theorem lam_pos (two : Bool) : 0 < lam two := by
  unfold lam; split
  · exact Real.log_pos one_lt_two
  · exact one_pos

private theorem lam_le_one (two : Bool) : lam two ≤ 1 := by
  unfold lam; split
  · have := Real.log_two_lt_d9; linarith only [this]
  · exact le_rfl

/-- **The enclosures of `e^lo` and `e^hi`** (or `2^lo`, `2^hi`) put `log x ± t` (or `log2 x ± t`),
`0 ≤ t ≤ bn/bd`, strictly between `lo` and `hi`. -/
theorem bounds_sound {two neg : Bool} {lo hi xn xd bn bd : ℕ} (hb : 2 * bn ≤ bd) (hxd : 0 < xd)
    (hlt : (if two then exp2Lt else expLt) neg lo (xn * (bd * bd))
      (xd * (bd * bd + bn * bd + bn * bn)) = true)
    (hgt : (if two then exp2Gt else expGt) neg hi (xn * bd) (xd * (bd - bn)) = true)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (bn : ℝ) / bd) :
    expArg neg lo < Real.log ((xn : ℝ) / xd) / lam two - t ∧
      Real.log ((xn : ℝ) / xd) / lam two + t < expArg neg hi := by
  set lo' := expArg neg lo
  set hi' := expArg neg hi
  have hl0 := lam_pos two
  have hl1 := lam_le_one two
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
  have ht' : lam two * t ≤ t := by nlinarith only [ht0, hl1]
  have ht0' : 0 ≤ lam two * t := by positivity
  generalize lam two * t = t' at ht' ht0' ⊢
  set lo := lam two * lo'
  set hi := lam two * hi'
  set x : ℝ := (xn : ℝ) / xd
  have hxd' : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hb' : 2 * (bn : ℝ) ≤ bd := by exact_mod_cast hb
  have hbn : (0 : ℝ) ≤ bn := Nat.cast_nonneg _
  have hbd : (0 : ℝ) < bd := by
    have : 0 < xd * (bd * bd + bn * bd + bn * bn) := by
      have := lt_trans (Real.exp_pos _) l
      rcases Nat.eq_zero_or_pos (xd * (bd * bd + bn * bd + bn * bn)) with h0 | h0
      · rw [h0] at this; simp at this
      · exact h0
    have : 0 < bd := by
      rcases Nat.eq_zero_or_pos bd with h0 | h0
      · subst h0; have : bn = 0 := by omega
        subst this; simp at this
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
          gcongr; exact exp_le_sq t' ht0' (by linarith only [ht, ht', hB, hB0])
      _ ≤ Real.exp lo * (1 + B + B ^ 2) := by gcongr <;> linarith only [ht, ht']
      _ < x := l
  · rw [← lt_sub_iff_add_lt, Real.log_lt_iff_lt_exp hx, sub_eq_add_neg, Real.exp_add]
    rw [div_lt_iff₀ h1B] at g
    calc x < Real.exp hi * (1 - B) := g
      _ ≤ Real.exp hi * (1 - t') := by gcongr; linarith only [ht, ht']
      _ ≤ Real.exp hi * Real.exp (-t') := by
          gcongr; linarith only [Real.add_one_le_exp (-t')]

/-- **The direct check of one input**: `log x ± t` (or `log2 x ± t`), `0 ≤ t ≤ bn/bd`, lie strictly
between the midpoints of its cell. -/
theorem cellOK_sound {two neg : Bool} {Ng kk xn xd bn bd : ℕ}
    (h : cellOK two neg Ng kk xn xd bn bd = true) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (bn : ℝ) / bd) :
    expArg neg (if neg then cellHi Ng kk else cellLo Ng kk) <
        Real.log ((xn : ℝ) / xd) / lam two - t ∧
      Real.log ((xn : ℝ) / xd) / lam two + t <
        expArg neg (if neg then cellLo Ng kk else cellHi Ng kk) := by
  simp only [cellOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hb⟩, hxd⟩, hlt⟩, hgt⟩ := h
  exact bounds_sound hb hxd hlt hgt ht0 ht

/-- `log x` lies in the cell of `±Ng·2^(kk-47)`, with room `t`: both ends round to it. -/
theorem round_of_cell {two neg : Bool} {Ng kk xn xd bn bd : ℕ}
    (h : cellOK two neg Ng kk xn xd bn bd = true) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (bn : ℝ) / bd)
    {z : ℝ} (hz : z = Real.log ((xn : ℝ) / xd) / lam two - t ∨
      z = Real.log ((xn : ℝ) / xd) / lam two + t) :
    Model.roundAt fmt z = (if neg then -1 else 1) * (Ng * 2 ^ ((kk : ℤ) - 47)) := by
  have hc := cellOK_sound h ht0 ht
  have h' := h
  simp only [cellOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, hk⟩, -⟩, -⟩, -⟩, -⟩ := h'
  have hlo : expArg neg (if neg then cellHi Ng kk else cellLo Ng kk) < z := by
    rcases hz with rfl | rfl <;> linarith only [hc.1, ht0]
  have hhi : z < expArg neg (if neg then cellLo Ng kk else cellHi Ng kk) := by
    rcases hz with rfl | rfl <;> linarith only [hc.2, ht0]
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, expArg, one_mul] at hlo hhi ⊢
    exact round_cell h1 h2 hk hlo hhi
  | true =>
    simp only [↓reduceIte, expArg, neg_one_mul] at hlo hhi ⊢
    rw [← neg_neg z, Model.roundAt_neg_nearest,
      round_cell h1 h2 hk (z := -z) (by linarith only [hhi]) (by linarith only [hlo])]

/-- The value of a word checked by `wordOK`. -/
theorem val_wordOK {w : ℕ} (h : wordOK w = true) :
    Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits w : Binary32) = ((wordQ w).1 : ℝ) / (wordQ w).2 := by
  simp only [wordOK, Bool.and_eq_true] at h
  have := Mathri.F32.of_decodes h.1
  refine ⟨this.1, ?_⟩; rw [this.2]; push_cast; rfl

/-- **A hard case**, checked directly: `RN(log x)` is the listed word. -/
theorem hard_cell {c : ℕ × Bool × ℕ × ℕ} (h : hardCellOK c = true) {y : ℕ}
    (hy : logfHard.lookup c.1 = some y) :
    Model.roundAt fmt (Real.log (val (ExecFloat.Binary.ofNatBits c.1 : Binary32))) =
      val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  obtain ⟨w, neg, Ng, kk⟩ := c
  simp only [hardCellOK, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hw, hc⟩, hl⟩, hd⟩, hk⟩ := h
  have hy' : y = cellWord neg Ng kk := Option.some.inj (hy.symm.trans hl)
  rw [hy', (val_wordOK hw).2, (Mathri.F32.of_decodes hd).2,
    round_of_cell hc le_rfl (by simp) (Or.inl (by simp [lam]))]
  unfold cellQ; push_cast
  rw [zpow_sub₀ (by norm_num), zpow_natCast]; split_ifs <;> ring

/-- `|v - 1| < 1/32` only for `|log v| < 1/31`. -/
theorem abs_log_lt {v : ℝ} (hv : 0 < v) (h : |v - 1| < 1 / 32) : |Real.log v| < 1 / 31 := by
  have h' := abs_lt.1 h
  rw [abs_lt]; constructor
  · have := Real.one_sub_inv_le_log_of_pos hv
    have : v⁻¹ < 32 / 31 := by
      rw [inv_lt_comm₀ hv (by norm_num)]; linarith only [h'.1]
    linarith
  · have := Real.log_le_sub_one_of_pos hv; linarith only [this, h'.2]

/-- `b(v) ≤ c·2^-53·|log v|`, with `c = 4` far from 1. -/
theorem logfB_le {v : ℝ} (hv : 0 < v) {c : ℝ} (hc : c = 9 ∨ (c = 4 ∧ 1 / 31 ≤ |Real.log v|)) :
    logfB v ≤ c / 2 ^ 53 * |Real.log v| := by
  unfold logfB
  have ha := abs_nonneg (Real.log v)
  split_ifs with h1
  · rcases hc with rfl | ⟨rfl, h⟩
    · exact le_rfl
    · exact absurd (abs_log_lt hv h1) (not_lt.2 h)
  · rcases hc with rfl | ⟨rfl, h⟩
    · gcongr; norm_num
    · exact le_rfl

/-- `|log x|` lies between the cell's midpoints. -/
theorem abs_log_cell {neg : Bool} {Ng kk : ℕ} {y : ℝ}
    (h : expArg neg (if neg then cellHi Ng kk else cellLo Ng kk) < y ∧
      y < expArg neg (if neg then cellLo Ng kk else cellHi Ng kk)) :
    (cellLo Ng kk : ℝ) / 2 ^ 48 < |y| ∧ |y| < (cellHi Ng kk : ℝ) / 2 ^ 48 := by
  have h0 : (0 : ℝ) ≤ (cellLo Ng kk : ℝ) / 2 ^ 48 := by positivity
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, expArg, one_mul] at h
    rw [abs_of_pos (by linarith only [h.1, h0])]; exact h
  | true =>
    simp only [↓reduceIte, expArg, neg_one_mul] at h
    rw [abs_of_neg (by linarith only [h.2, h0])]; constructor <;> linarith only [h.1, h.2]

theorem wordQ_pos {w : ℕ} (h : wordOK w = true) : 0 < (wordQ w).1 ∧ 0 < (wordQ w).2 := by
  simp only [wordOK, Bool.and_eq_true, Nat.blt_eq] at h
  refine ⟨h.2, ?_⟩
  unfold wordQ; split_ifs <;> positivity

/-- **Any other input near an excepted lane**, checked directly. -/
theorem good_cell {c : ℕ × Bool × ℕ × ℕ × ℕ} (h : goodCellOK c = true) :
    Good (val (ExecFloat.Binary.ofNatBits c.1 : Binary32)) := by
  obtain ⟨w, neg, Ng, kk, cc⟩ := c
  simp only [goodCellOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hw, hk30⟩, hcc⟩, hc⟩ := h
  rw [Good, (val_wordOK hw).2]
  set x : ℝ := ((wordQ w).1 : ℝ) / (wordQ w).2
  have hx : 0 < x := by
    obtain ⟨a, b⟩ := wordQ_pos hw
    exact div_pos (by exact_mod_cast a) (by exact_mod_cast b)
  have h0 := cellOK_sound hc le_rfl (by positivity)
  simp only [sub_zero, add_zero, lam, Bool.false_eq_true, ↓reduceIte, div_one] at h0
  obtain ⟨hA1, hA2⟩ := abs_log_cell h0
  have h' := hc
  simp only [cellOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, hk⟩, -⟩, -⟩, -⟩, -⟩ := h'
  -- `b(x) ≤ c·(Ng + 1)·2^(kk-100)`
  have hb : logfB x ≤ ((cc * (Ng + 1) : ℕ) : ℝ) / ((2 ^ (100 - kk) : ℕ) : ℝ) := by
    have hc' : (cc : ℝ) = 9 ∨ ((cc : ℝ) = 4 ∧ 1 / 31 ≤ |Real.log x|) := by
      rcases hcc with rfl | ⟨rfl, h20⟩
      · left; norm_num
      · right; refine ⟨by norm_num, le_trans ?_ hA1.le⟩
        unfold cellLo
        have e2 : (2 : ℝ) ^ 19 ≤ 2 ^ (kk - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have e3 : (2 : ℝ) ^ 20 ≤ 2 ^ kk := pow_le_pow_right₀ (by norm_num) (by omega)
        have hNg : (2 : ℝ) ^ 23 ≤ Ng := by exact_mod_cast h1
        split_ifs
        · push_cast; rw [le_div_iff₀ (by norm_num)]; nlinarith only [e2]
        · rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast
          rw [le_div_iff₀ (by norm_num)]; nlinarith only [e3, hNg]
    refine (logfB_le hx hc').trans ?_
    have hH : (cellHi Ng kk : ℝ) / 2 ^ 48 ≤ 2 * ((Ng : ℝ) + 1) * 2 ^ kk / 2 ^ 48 := by
      unfold cellHi; push_cast; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      have : (0 : ℝ) < 2 ^ kk := by positivity
      nlinarith only [this]
    have e : ((2 ^ (100 - kk) : ℕ) : ℝ) * 2 ^ kk = 2 ^ 100 := by
      push_cast; rw [← pow_add]; congr 1; omega
    have hcc0 : (0 : ℝ) ≤ cc := Nat.cast_nonneg _
    calc (cc : ℝ) / 2 ^ 53 * |Real.log x|
        ≤ cc / 2 ^ 53 * (2 * ((Ng : ℝ) + 1) * 2 ^ kk / 2 ^ 48) := by
          gcongr; exact hA2.le.trans hH
      _ = (cc * ((Ng : ℝ) + 1)) * 2 ^ kk / 2 ^ 100 := by ring
      _ = _ := by
          rw [← e]; push_cast; field_simp
  have hb0 : 0 ≤ logfB x := by unfold logfB; positivity
  rw [round_of_cell hc hb0 hb (Or.inl (by simp [lam, x])), round_of_cell hc hb0 hb (Or.inr (by simp [lam, x]))]

end Mathri.Log.F32.CR
