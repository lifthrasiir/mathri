/-
The tiny path of `atanpi` and `asinpi` (`Mathri.Atanpi.LinTiny`) rounds correctly: for a finite
`x` with `0 < |x| < 2^-60` and a real `G (val x)` within `2^-121` (relative) of `val x / π`,

* `tiny_rn`: the word `tpOut false` is `G (val x)` rounded to nearest, given the table-maker's
  axiom of `G` at `2^-k`, `k ≤ 119`;
* `tiny_in`: the word `tpOut true` gives the ends (`endsSF`) enclosing `G (val x)`, given that no
  binary64 lies within `2^-k·|G (val x)|` of it, for `|x| ≥ 4·2^-1074`.

The approximant `tpV w = (2·K·IP + 1)·2^(e₀-193)` lies strictly inside the cell `tpN w`
(`tp_cell`) and within `2^-189` (relative) of `|x|/π` (`tp_err`).
-/
module

public import Mathri.Atanpi.F64.LinTiny
public import Mathri.Atanpi.F64.TinyCell
public import Mathri.F64.Exact
import Mathri.F64.CellRound
import Mathri.F64.Bits
import Mathri.Real.PiBounds
import Mathri.Real.ArcTiny

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Atan _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The exponent `e₀` of `|x| = K·2^(e₀)`. -/
def tpE0 (w : ℕ) : ℤ := if arcE w < 3 then -1074 else (arcE w : ℤ) - 1075

/-- The approximant of `|x|/π`, inside the cell `tpN w`. -/
noncomputable def tpV (w : ℕ) : ℝ := (2 * ((tpK w * tpIP : ℕ) : ℝ) + 1) * 2 ^ (tpE0 w - 193)

theorem tpIP_ge : 2 ^ 190 ≤ tpIP := by unfold tpIP; norm_num

/-- The value of a positive word. -/
theorem tp_val {w : ℕ} (hw : w < 2 ^ 63) (hE : arcE w ≤ 1000) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w : Binary64) = (tpK w : ℝ) * 2 ^ tpE0 w := by
  have hEw : arcE w = w / 2 ^ 52 := by unfold arcE; rw [Nat.mod_eq_of_lt hw]
  unfold tpK tpE0
  by_cases h0 : arcE w = 0
  · obtain ⟨f, v⟩ := val_sub_word (n := w) (by omega)
    refine ⟨f, ?_⟩
    simp only [h0, ↓reduceIte, Nat.ofNat_pos]
    rw [v, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨f, v⟩ := val_ofNatBits_normal false (arcE w) (w % 2 ^ 52) (by omega) (by omega)
      (Nat.mod_lt _ (by norm_num))
    have hw' : (if false = true then 2 ^ 63 else 0) + arcE w * 2 ^ 52 + w % 2 ^ 52 = w := by
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    rw [hw'] at f v
    refine ⟨f, ?_⟩
    rw [v]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, h0]
    unfold arcM
    by_cases h2 : arcE w = 2
    · simp only [h2, ↓reduceIte, Nat.reduceLT]
      push_cast
      rw [show (-1073 : ℤ) = -1074 + 1 by norm_num, zpow_add₀ (by norm_num)]
      ring
    · simp only [h2, ↓reduceIte]
      by_cases h1 : arcE w < 3
      · have h1' : arcE w = 1 := by omega
        simp only [h1']
        norm_num
      · simp only [h1, ↓reduceIte]

private theorem cell_nat {P A s : ℕ} {t G : ℤ} (h1 : A * 2 ^ s ≤ P) (h2 : P < (A + 1) * 2 ^ s)
    (hG : G = t + (s + 1)) :
    (A : ℝ) * 2 ^ G < (2 * (P : ℝ) + 1) * 2 ^ t ∧ (2 * (P : ℝ) + 1) * 2 ^ t < ((A : ℝ) + 1) * 2 ^ G := by
  have e : (2 : ℝ) ^ G = 2 ^ (s + 1) * 2 ^ t := by
    rw [hG, zpow_add₀ (by norm_num), mul_comm]; norm_cast
  have ht : (0 : ℝ) < 2 ^ t := zpow_pos (by norm_num) t
  rw [add_mul, one_mul] at h2
  have n1 : A * 2 ^ (s + 1) < 2 * P + 1 := by
    rw [pow_succ, ← Nat.mul_assoc]; generalize A * 2 ^ s = Q at *; omega
  have n2 : 2 * P + 1 < (A + 1) * 2 ^ (s + 1) := by
    rw [pow_succ, ← Nat.mul_assoc, add_mul, one_mul]
    generalize A * 2 ^ s = Q at *; generalize 2 ^ s = S at *; omega
  have c1 : (A : ℝ) * 2 ^ (s + 1) < 2 * (P : ℝ) + 1 := by exact_mod_cast n1
  have c2 : 2 * (P : ℝ) + 1 < ((A : ℝ) + 1) * 2 ^ (s + 1) := by exact_mod_cast n2
  rw [e, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_lt_mul_of_pos_right c1 ht, mul_lt_mul_of_pos_right c2 ht⟩

private theorem idx_eq {E T : ℕ} (k : ℕ) (hE : k + 1 ≤ E) (hT : 2 ^ 53 ≤ T) (j : ℕ) :
    (E - (k + 1)) * 2 ^ 53 + T + j = (E - k) * 2 ^ 53 + (T + j - 2 ^ 53) := by
  have : E - k = E - (k + 1) + 1 := by omega
  rw [this, add_mul, one_mul]
  generalize (E - (k + 1)) * 2 ^ 53 = Q
  omega

private theorem div_bounds (P s : ℕ) : P / 2 ^ s * 2 ^ s ≤ P ∧ P < (P / 2 ^ s + 1) * 2 ^ s :=
  ⟨Nat.div_mul_le_self _ _, by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)⟩

/-- The cell index above `2^53·(E - 2)`: `(E - 3)·2^53 + T` with `2^53 ≤ T`. -/
private theorem idx_eq' {E T : ℕ} (a b : ℕ) (hab : a = b + 1) (hE : a ≤ E) (hT : 2 ^ 53 ≤ T) (j : ℕ) :
    (E - a) * 2 ^ 53 + T + j = (E - b) * 2 ^ 53 + (T + j - 2 ^ 53) := by
  subst hab
  exact idx_eq b hE hT j

/-- The cell index for `E ≥ 3`. -/
private theorem tpN_hi {w : ℕ} (h3 : ¬arcE w < 3) :
    tpN w = (arcE w + tpT0 w / 2 ^ 54 - 3) * 2 ^ 53 + tpT0 w / 2 ^ (tpT0 w / 2 ^ 54) := by
  unfold tpN; simp only [h3, ↓reduceIte]

/-- **The approximant lies strictly inside the cell `tpN w`.** -/
theorem tp_cell {w : ℕ} (hE : arcE w ≤ 1000) :
    g54 (tpN w) < tpV w ∧ tpV w < g54 (tpN w + 1) := by
  have hIPl := tpIP_lt
  have hIPg := tpIP_ge
  have hKl := tpK_lt w
  unfold tpV tpE0
  have hT0 : tpT0 w = tpK w * tpIP / 2 ^ 189 := rfl
  generalize hP : tpK w * tpIP = P at hT0 ⊢
  by_cases h3 : arcE w < 3
  · simp only [h3, ↓reduceIte]
    have hN : tpN w = P / 2 ^ 191 := by
      unfold tpN; simp only [h3, ↓reduceIte]; rw [hT0, Nat.div_div_eq_div_mul]; norm_num
    have hPl : P < (2 ^ 54 - 1) * 2 ^ 191 := by
      rw [← hP]
      calc tpK w * tpIP ≤ (2 ^ 54 - 1) * tpIP := Nat.mul_le_mul_right _ (by omega)
        _ < (2 ^ 54 - 1) * 2 ^ 191 := Nat.mul_lt_mul_of_pos_left hIPl (by norm_num)
    have hn : P / 2 ^ 191 < 2 ^ 54 - 1 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact hPl
    rw [hN, g54_lo (n := P / 2 ^ 191) (by omega), g54_lo (n := P / 2 ^ 191 + 1) (by omega)]
    obtain ⟨d1, d2⟩ := div_bounds P 191
    have := cell_nat (G := -1075) (t := -1074 - 193) d1 d2 (by norm_num)
    push_cast
    exact this
  · simp only [h3, ↓reduceIte]
    have hK : tpK w = arcM w := by
      unfold tpK; simp only [show arcE w ≠ 0 by omega, show arcE w ≠ 2 by omega, ↓reduceIte]
    have hM := arcM_lt w
    have hMg : 2 ^ 52 ≤ arcM w := by unfold arcM; omega
    have hPg : 2 ^ 242 ≤ P := by
      rw [← hP, hK]
      calc 2 ^ 242 = 2 ^ 52 * 2 ^ 190 := by norm_num
        _ ≤ arcM w * tpIP := Nat.mul_le_mul hMg hIPg
    have hPl : P < 2 ^ 244 := by
      rw [← hP, hK]
      calc arcM w * tpIP < 2 ^ 53 * 2 ^ 191 := Nat.mul_lt_mul_of_lt_of_le hM hIPl.le (by positivity)
        _ = 2 ^ 244 := by norm_num
    have hTg : 2 ^ 53 ≤ P / 2 ^ 189 := by rw [Nat.le_div_iff_mul_le (by positivity)]; omega
    have hTl : P / 2 ^ 189 < 2 ^ 55 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    have hNd := tpN_hi h3
    rw [hT0] at hNd
    by_cases hb : P / 2 ^ 189 < 2 ^ 54
    · have hb0 : P / 2 ^ 189 / 2 ^ 54 = 0 := Nat.div_eq_of_lt hb
      rw [hb0, pow_zero, Nat.div_one, Nat.add_zero] at hNd
      have hN : tpN w = (arcE w - 2) * 2 ^ 53 + (P / 2 ^ 189 + 0 - 2 ^ 53) := by
        rw [hNd, ← idx_eq' 3 2 rfl (by omega) hTg 0, Nat.add_zero]
      have hN1 : tpN w + 1 = (arcE w - 2) * 2 ^ 53 + (P / 2 ^ 189 + 1 - 2 ^ 53) := by
        rw [hNd, idx_eq' 3 2 rfl (by omega) hTg 1]
      rw [Nat.add_zero] at hN
      rw [hN1, hN, g54_pt (K := arcE w - 2) (b := P / 2 ^ 189) (by omega) hTg hb.le,
        g54_pt (K := arcE w - 2) (b := P / 2 ^ 189 + 1) (by omega) (by omega) (by omega)]
      obtain ⟨d1, d2⟩ := div_bounds P 189
      have := cell_nat (G := ((arcE w - 2 : ℕ) : ℤ) - 1076) (t := (arcE w : ℤ) - 1075 - 193) d1 d2
        (by push_cast [show 2 ≤ arcE w by omega]; ring)
      push_cast at this ⊢
      exact this
    · have hb1 : P / 2 ^ 189 / 2 ^ 54 = 1 := by
        rw [Nat.div_eq_iff (by positivity)]; omega
      have hTg' : 2 ^ 53 ≤ P / 2 ^ 190 := by rw [Nat.le_div_iff_mul_le (by positivity)]; omega
      have hTl' : P / 2 ^ 190 < 2 ^ 54 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
      have h190 : P / 2 ^ 189 / 2 ^ 1 = P / 2 ^ 190 := by rw [Nat.div_div_eq_div_mul]; norm_num
      rw [hb1, h190, show arcE w + 1 - 3 = arcE w - 2 by omega] at hNd
      have hN : tpN w = (arcE w - 1) * 2 ^ 53 + (P / 2 ^ 190 + 0 - 2 ^ 53) := by
        rw [hNd, ← idx_eq' 2 1 rfl (by omega) hTg' 0, Nat.add_zero]
      have hN1 : tpN w + 1 = (arcE w - 1) * 2 ^ 53 + (P / 2 ^ 190 + 1 - 2 ^ 53) := by
        rw [hNd, idx_eq' 2 1 rfl (by omega) hTg' 1]
      rw [Nat.add_zero] at hN
      rw [hN1, hN, g54_pt (K := arcE w - 1) (b := P / 2 ^ 190) (by omega) hTg' hTl'.le,
        g54_pt (K := arcE w - 1) (b := P / 2 ^ 190 + 1) (by omega) (by omega) (by omega)]
      obtain ⟨d1, d2⟩ := div_bounds P 190
      have := cell_nat (G := ((arcE w - 1 : ℕ) : ℤ) - 1076) (t := (arcE w : ℤ) - 1075 - 193) d1 d2
        (by push_cast [show 1 ≤ arcE w by omega]; ring)
      push_cast at this ⊢
      exact this

/-- `IP/2^192 ≤ 1/π < (IP + 1)/2^192`. -/
theorem tpIP_pi : (tpIP : ℝ) / 2 ^ 192 ≤ 1 / π ∧ 1 / π < ((tpIP : ℝ) + 1) / 2 ^ 192 := by
  have hlo := Mathri.Real.piLo_lt
  have hhi := Mathri.Real.lt_piHi
  have hp := pi_pos
  have a1 : (tpIP : ℝ) * (Mathri.Real.piHi : ℝ) ≤ 2 ^ 192 := by
    unfold Mathri.Real.piHi tpIP; push_cast; norm_num
  have a2 : (2 : ℝ) ^ 192 ≤ ((tpIP : ℝ) + 1) * (Mathri.Real.piLo : ℝ) := by
    unfold Mathri.Real.piLo tpIP; push_cast; norm_num
  have hI : (0 : ℝ) ≤ tpIP := Nat.cast_nonneg _
  constructor
  · rw [div_le_div_iff₀ (by positivity) hp, one_mul]
    nlinarith only [a1, hhi, hI]
  · rw [div_lt_div_iff₀ hp (by positivity), one_mul]
    nlinarith only [a2, hlo, hI]

/-- **The approximant is within `2^-189` of `|x|/π`.** -/
theorem tp_err (w : ℕ) (hK : 1 ≤ tpK w) :
    |tpV w - (tpK w : ℝ) * 2 ^ tpE0 w / π| ≤ (tpK w : ℝ) * 2 ^ tpE0 w / π / 2 ^ 189 := by
  obtain ⟨q1, q2⟩ := tpIP_pi
  have hp := pi_pos
  have hu : 1 / 4 < 1 / π := by
    rw [div_lt_div_iff₀ (by norm_num) hp]; linarith only [pi_lt_four]
  have hZ : (0 : ℝ) < 2 ^ tpE0 w := zpow_pos (by norm_num) _
  have hK' : (1 : ℝ) ≤ tpK w := by exact_mod_cast hK
  set X : ℝ := (tpK w : ℝ) * 2 ^ tpE0 w with hX
  set Z : ℝ := 2 ^ tpE0 w with hZd
  have hXZ : Z ≤ X := by rw [hX]; nlinarith only [hK', hZ]
  have hV : tpV w = X * ((tpIP : ℝ) / 2 ^ 192) + Z / 2 ^ 193 := by
    unfold tpV; rw [zpow_sub₀ (by norm_num)]; push_cast; ring
  have hXp : X / π = X * (1 / π) := by ring
  rw [hV, hXp]
  set q := (tpIP : ℝ) / 2 ^ 192
  set u := 1 / π
  have hX0 : 0 ≤ X := by linarith only [hXZ, hZ]
  have m1 : X * q ≤ X * u := mul_le_mul_of_nonneg_left q1 hX0
  have q2' : u < q + 1 / 2 ^ 192 := by rw [show q + 1 / 2 ^ 192 = ((tpIP : ℝ) + 1) / 2 ^ 192 by ring]; exact q2
  have m2 : X * u ≤ X * q + X / 2 ^ 192 := by
    have := mul_le_mul_of_nonneg_left q2'.le hX0; linarith only [this]
  have m3 : X / 4 ≤ X * u := by
    have := mul_le_mul_of_nonneg_left hu.le hX0; linarith only [this]
  rw [abs_le]
  constructor <;> linarith only [m1, m2, m3, hXZ, hZ]

/-- Which words are tiny: the word below `2^-60` has exponent field at most `962`. -/
theorem tp_small {w : ℕ} (hw : w < 2 ^ 63) (hs : w < 0x3c30000000000000) :
    arcE w ≤ 962 ∧ (tpK w : ℝ) * 2 ^ tpE0 w < 1 / 2 ^ 60 := by
  have hE : arcE w ≤ 962 := by unfold arcE; rw [Nat.mod_eq_of_lt hw]; omega
  refine ⟨hE, ?_⟩
  have hKl : (tpK w : ℝ) < 2 ^ 54 := by exact_mod_cast tpK_lt w
  unfold tpE0
  split_ifs with h
  · calc (tpK w : ℝ) * 2 ^ (-1074 : ℤ) < 2 ^ 54 * 2 ^ (-1074 : ℤ) :=
          mul_lt_mul_of_pos_right hKl (zpow_pos (by norm_num) _)
      _ ≤ 1 / 2 ^ 60 := by norm_num
  · have hKm : tpK w = arcM w := by unfold tpK; simp only [show arcE w ≠ 0 by omega, show arcE w ≠ 2 by omega, ↓reduceIte]
    have hM : (tpK w : ℝ) < 2 ^ 53 := by rw [hKm]; exact_mod_cast arcM_lt w
    calc (tpK w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075) < 2 ^ 53 * 2 ^ ((arcE w : ℤ) - 1075) :=
          mul_lt_mul_of_pos_right hM (zpow_pos (by norm_num) _)
      _ ≤ 2 ^ 53 * 2 ^ (-113 : ℤ) := by gcongr; norm_num; omega
      _ = 1 / 2 ^ 60 := by norm_num

/-- The cell facts on a positive tiny word: the approximant `tpV w` within `B` of `G`. -/
theorem tp_near {w : ℕ} (hw : w < 2 ^ 63) (hs : w < 0x3c30000000000000) (hw0 : 0 < w) {F : ℝ}
    {k : ℕ} (hk : k ≤ 119)
    (hF : |F - (tpK w : ℝ) * 2 ^ tpE0 w / π| ≤ (tpK w : ℝ) * 2 ^ tpE0 w / π / 2 ^ 121) :
    0 < F ∧ |tpV w - F| ≤ |F| / 2 ^ k := by
  have hE := (tp_small hw hs).1
  have hK : 1 ≤ tpK w := by
    unfold tpK arcM
    have : arcE w = w / 2 ^ 52 := by unfold arcE; rw [Nat.mod_eq_of_lt hw]
    split_ifs <;> omega
  have herr := tp_err w hK
  have hK' : (1 : ℝ) ≤ tpK w := by exact_mod_cast hK
  set Y : ℝ := (tpK w : ℝ) * 2 ^ tpE0 w / π with hY
  have hY0 : 0 < Y := by rw [hY]; have := zpow_pos (two_pos (α := ℝ)) (tpE0 w); positivity
  obtain ⟨f1, f2⟩ := abs_le.1 hF
  have hF0 : 0 < F := by linarith only [f1, hY0]
  refine ⟨hF0, ?_⟩
  rw [abs_of_pos hF0]
  have hkk : F / 2 ^ 119 ≤ F / 2 ^ k :=
    div_le_div_of_nonneg_left hF0.le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have t1 := abs_sub_le (tpV w) Y F
  rw [abs_sub_comm Y F] at t1
  linarith only [t1, herr, hF, hkk, f1, hY0]

/-- **Rounding to nearest, positive words.** -/
theorem tiny_pos_rn {w : ℕ} (hw : w < 2 ^ 63) (hs : w < 0x3c30000000000000) (hw0 : 0 < w) {F : ℝ}
    {k : ℕ} (hk : k ≤ 119)
    (hF : |F - (tpK w : ℝ) * 2 ^ tpE0 w / π| ≤ (tpK w : ℝ) * 2 ^ tpE0 w / π / 2 ^ 121)
    (htmd : Model.roundAt fmt (F - |F| / 2 ^ k) = Model.roundAt fmt (F + |F| / 2 ^ k)) :
    Fin64 (ExecFloat.Binary.ofNatBits (tpOut false w) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (tpOut false w) : Binary64) = Model.roundAt fmt F := by
  have hE := (tp_small hw hs).1
  obtain ⟨-, hV⟩ := tp_near hw hs hw0 hk hF
  have hr := round_eq_of_tmd64 (by positivity) htmd hV
  obtain ⟨c1, c2⟩ := tp_cell (w := w) (by omega)
  have hn := tpN_lt w (by omega)
  have ho : tpOut false w = (tpN w + 1) / 2 := by
    unfold tpOut; simp only [Bool.false_eq_true, ↓reduceIte, arcS, decide_eq_true_eq, not_le.2 hw]
    rfl
  rw [ho, ← hr]
  exact rn_cell (by omega) c1 c2

/-- **The ends, positive words.** -/
theorem tiny_pos_cell {w : ℕ} (hw : w < 2 ^ 63) (hs : w < 0x3c30000000000000) (hw4 : 4 ≤ w) :
    let c : Binary64 := ExecFloat.Binary.ofNatBits (tpOut true w)
    tpOut true w < 2 ^ 63 ∧ Fin64 c ∧ 0 < val c ∧
      Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary64) ∧
      val c < tpV w ∧
      tpV w < val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary64) := by
  intro c
  have hE := (tp_small hw hs).1
  obtain ⟨c1, c2⟩ := tp_cell (w := w) (by omega)
  have hn := tpN_lt w (by omega)
  have ho : tpOut true w = tpN w / 2 := by
    unfold tpOut; simp only [↓reduceIte, arcS, decide_eq_true_eq, not_le.2 hw, Nat.add_zero]
  have hj : tpOut true w < 2 ^ 63 := by omega
  have hb : ExecFloat.Binary.toNatBits c = tpOut true w := toNatBits_ofNatBits64 _ (by omega)
  rw [hb]
  obtain ⟨f0, v0⟩ := word_g54 (j := tpOut true w) (by omega)
  obtain ⟨f1, v1⟩ := word_g54 (j := tpOut true w + 1) (by omega)
  obtain ⟨b1, b2⟩ := g54_bracket (tpN w)
  have e0 : 2 * tpOut true w = tpN w - tpN w % 2 := by omega
  have e1 : 2 * (tpOut true w + 1) = tpN w - tpN w % 2 + 2 := by omega
  rw [e0] at v0
  rw [e1] at v1
  -- the cell is not the first: `tpV w > 2^-1074`
  have hK4 : 4 ≤ tpK w := by
    unfold tpK arcM
    have : arcE w = w / 2 ^ 52 := by unfold arcE; rw [Nat.mod_eq_of_lt hw]
    split_ifs <;> omega
  have hn2 : 2 ≤ tpN w := by
    by_contra hlt
    have hK : 1 ≤ tpK w := by omega
    have herr := tp_err w hK
    have hK' : (4 : ℝ) ≤ tpK w := by exact_mod_cast hK4
    have he : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ tpE0 w := by
      unfold tpE0; split_ifs
      · exact le_rfl
      · exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hcell : g54 (tpN w + 1) ≤ 2 ^ (-1074 : ℤ) := by
      rw [g54_lo (by omega)]
      have : ((tpN w + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show tpN w + 1 ≤ 2 by omega)
      calc ((tpN w + 1 : ℕ) : ℝ) * 2 ^ (-1075 : ℤ) ≤ 2 * 2 ^ (-1075 : ℤ) := by gcongr
        _ = 2 ^ (-1074 : ℤ) := by norm_num
    have hp := pi_lt_four
    have hp0 := pi_pos
    have hX : 4 * 2 ^ (-1074 : ℤ) ≤ (tpK w : ℝ) * 2 ^ tpE0 w :=
      mul_le_mul hK' he (by positivity) (by linarith only [hK'])
    have hY : 2 ^ (-1074 : ℤ) * (1 + 1 / 2 ^ 188) ≤ (tpK w : ℝ) * 2 ^ tpE0 w / π := by
      rw [le_div_iff₀ hp0]
      have h2 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
      have hq : (1 + 1 / 2 ^ 188) * π ≤ 4 := by
        have := pi_lt_d2; norm_num at this ⊢; linarith only [this]
      calc 2 ^ (-1074 : ℤ) * (1 + 1 / 2 ^ 188) * π = 2 ^ (-1074 : ℤ) * ((1 + 1 / 2 ^ 188) * π) := by ring
        _ ≤ 2 ^ (-1074 : ℤ) * 4 := mul_le_mul_of_nonneg_left hq h2.le
        _ ≤ _ := by linarith only [hX]
    have hY0 : 0 ≤ (tpK w : ℝ) * 2 ^ tpE0 w / π := by positivity
    have := neg_abs_le (tpV w - (tpK w : ℝ) * 2 ^ tpE0 w / π)
    have hA : (0 : ℝ) < 2 ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
    set Y := (tpK w : ℝ) * 2 ^ tpE0 w / π
    have t1 : Y - Y / 2 ^ 189 ≤ tpV w := by linarith only [this, herr]
    have t2 : (2 : ℝ) ^ (-1074 : ℤ) < Y - Y / 2 ^ 189 := by
      have : (2 : ℝ) ^ (-1074 : ℤ) * (1 + 1 / 2 ^ 188) * (1 - 1 / 2 ^ 189) ≤ Y * (1 - 1 / 2 ^ 189) :=
        mul_le_mul_of_nonneg_right hY (by norm_num)
      linarith only [this, hA]
    exact lt_irrefl _ (((t2.trans_le t1).trans c2).trans_le hcell)
  have hpos : 0 < g54 (tpN w - tpN w % 2) := g54_pos (by omega)
  refine ⟨hj, f0, by rw [v0]; exact hpos, f1, ?_, ?_⟩
  · rw [v0]; exact lt_of_le_of_lt b1 c1
  · rw [v1]; exact lt_of_lt_of_le c2 b2

/-- The words of a negative input: those of `|x|` with the sign bit. -/
theorem tpOut_neg (z : Bool) {w : ℕ} (h1 : 2 ^ 63 ≤ w) (h2 : w < 2 ^ 64) :
    tpOut z w = tpOut z (w - 2 ^ 63) + 2 ^ 63 := by
  have e1 : (w - 2 ^ 63) % 2 ^ 63 = w % 2 ^ 63 := by omega
  have e2 : (w - 2 ^ 63) % 2 ^ 52 = w % 2 ^ 52 := by omega
  unfold tpOut tpN tpT0 tpK arcM arcE arcS
  rw [e1, e2]
  simp only [decide_eq_true_eq, h1, ↓reduceIte, show ¬ 2 ^ 63 ≤ w - 2 ^ 63 by omega]
  rfl

/-! ## On the input -/

/-- The input's word: `x` is the binary64 of its word below the sign, negated by the sign bit. -/
private theorem tp_input {x : Binary64} (fx : Fin64 x)
    (hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000)
    (h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0) :
    let w := ExecFloat.Binary.toNatBits x % 2 ^ 63
    0 < (tpK w : ℝ) * 2 ^ tpE0 w ∧ (tpK w : ℝ) * 2 ^ tpE0 w < 1 / 2 ^ 60 ∧
      val x = (if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x then -1 else 1) * ((tpK w : ℝ) * 2 ^ tpE0 w) := by
  intro w
  have hw : w < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  have hW := toNatBits_lt64 x
  obtain ⟨hE, hX⟩ := tp_small hw hs
  obtain ⟨fw, vw⟩ := tp_val hw (by omega)
  have hK : 1 ≤ tpK w := by
    unfold tpK arcM
    have : arcE w = w / 2 ^ 52 := by unfold arcE; rw [Nat.mod_eq_of_lt hw]
    split_ifs <;> omega
  have hK' : (1 : ℝ) ≤ tpK w := by exact_mod_cast hK
  refine ⟨by have := zpow_pos (two_pos (α := ℝ)) (tpE0 w); positivity, hX, ?_⟩
  have hx : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  by_cases hsg : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
  · have hww : ExecFloat.Binary.toNatBits x - 2 ^ 63 = w := by omega
    obtain ⟨-, n2⟩ := neg_word hsg hW
    rw [hww] at n2
    rw [ite_eq_left hsg, hx, n2 (by rw [← hx]; exact fx), vw]
    ring
  · have hww : ExecFloat.Binary.toNatBits x = w := by omega
    rw [ite_eq_right hsg, hx, hww, vw, one_mul]

/-- **The tiny path rounds to nearest**: for `0 < |x| < 2^-60` and `G` within `2^-121` of `t/π`
on `(0, 2^-60)`, odd, with the table-maker's axiom at `2^-k`, `k ≤ 119`. -/
theorem tiny_rn {x : Binary64} (fx : Fin64 x)
    (hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000)
    (h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0) {G : ℝ → ℝ}
    (hG : ∀ t, 0 < t → t < 1 / 2 ^ 60 → |G t - t / π| ≤ t / π / 2 ^ 121)
    (hodd : ∀ t, G (-t) = -G t) {k : ℕ} (hk : k ≤ 119)
    (htmd : Model.roundAt fmt (G (val x) - |G (val x)| / 2 ^ k) =
      Model.roundAt fmt (G (val x) + |G (val x)| / 2 ^ k)) :
    Fin64 (ExecFloat.Binary.ofNatBits (tpOut false (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (tpOut false (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (G (val x)) := by
  obtain ⟨hX0, hX1, hv⟩ := tp_input fx hs h0
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hwd
  set X := (tpK w : ℝ) * 2 ^ tpE0 w
  have hw : w < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  have hW := toNatBits_lt64 x
  have hF := hG X hX0 hX1
  by_cases hsg : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
  · rw [ite_eq_left hsg, neg_one_mul] at hv
    rw [hv, hodd] at htmd ⊢
    rw [abs_neg] at htmd
    have htmd' : Model.roundAt fmt (G X - |G X| / 2 ^ k) = Model.roundAt fmt (G X + |G X| / 2 ^ k) := by
      rw [show -G X - |G X| / 2 ^ k = -(G X + |G X| / 2 ^ k) by ring,
        show -G X + |G X| / 2 ^ k = -(G X - |G X| / 2 ^ k) by ring,
        Model.roundAt_neg_nearest, Model.roundAt_neg_nearest, neg_inj] at htmd
      exact htmd.symm
    obtain ⟨f1, v1⟩ := tiny_pos_rn hw hs (by omega) hk hF htmd'
    have hww : ExecFloat.Binary.toNatBits x = w + 2 ^ 63 := by omega
    have hj : tpOut false w < 2 ^ 63 := by
      have := tpN_lt w (by have := (tp_small hw hs).1; omega)
      unfold tpOut; simp only [Bool.false_eq_true, ↓reduceIte, arcS, decide_eq_true_eq, not_le.2 hw]
      omega
    rw [hww, tpOut_neg false (by omega) (by omega), Nat.add_sub_cancel]
    obtain ⟨n1, n2⟩ := neg_word (w := tpOut false w + 2 ^ 63) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at n1 n2
    exact ⟨n1.2 f1, by rw [n2 (n1.2 f1), v1, Model.roundAt_neg_nearest]⟩
  · rw [ite_eq_right hsg, one_mul] at hv
    rw [hv] at htmd ⊢
    have hww : ExecFloat.Binary.toNatBits x = w := by omega
    rw [hww]
    exact tiny_pos_rn hw hs (by omega) hk hF htmd

/-- **The tiny path encloses**: for `4·2^-1074 ≤ |x| < 2^-60`, `G` as in `tiny_rn` and no binary64
within `2^-k·|G x|` of `G x`, the word `tpOut true` is finite and its ends enclose `G x`. -/
theorem tiny_in {x : Binary64} (fx : Fin64 x)
    (hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000)
    (h4 : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) {G : ℝ → ℝ}
    (hG : ∀ t, 0 < t → t < 1 / 2 ^ 60 → |G t - t / π| ≤ t / π / 2 ^ 121)
    (hodd : ∀ t, G (-t) = -G t) {k : ℕ} (hk : k ≤ 119)
    (hax : ∀ f : Binary64, Fin64 f → |G (val x)| / 2 ^ k < |val f - G (val x)|) :
    Fin64 (ExecFloat.Binary.ofNatBits (tpOut true (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
    Encl (endsSF (ExecFloat.Binary.ofNatBits (tpOut true (ExecFloat.Binary.toNatBits x)))
        (BitVec.ofNat 64 (tpOut true (ExecFloat.Binary.toNatBits x)))).1
      (endsSF (ExecFloat.Binary.ofNatBits (tpOut true (ExecFloat.Binary.toNatBits x)))
        (BitVec.ofNat 64 (tpOut true (ExecFloat.Binary.toNatBits x)))).2 (G (val x)) := by
  obtain ⟨hX0, hX1, hv⟩ := tp_input fx hs (by omega)
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hwd
  set X := (tpK w : ℝ) * 2 ^ tpE0 w
  have hw : w < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  have hW := toNatBits_lt64 x
  have hF := hG X hX0 hX1
  obtain ⟨-, hV⟩ := tp_near hw hs (by omega) hk hF
  obtain ⟨hj, fc, c0, fu, h1, h2⟩ := tiny_pos_cell hw hs h4
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (tpOut true w) : Binary64) =
      tpOut true w := toNatBits_ofNatBits64 _ (by omega)
  by_cases hsg : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
  · rw [ite_eq_left hsg, neg_one_mul] at hv
    rw [hv, hodd] at hax ⊢
    have hww : ExecFloat.Binary.toNatBits x = w + 2 ^ 63 := by omega
    rw [hww, tpOut_neg true (by omega) (by omega), Nat.add_sub_cancel]
    obtain ⟨n1, n2⟩ := neg_word (w := tpOut true w + 2 ^ 63) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at n1 n2
    have hb' : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (tpOut true w + 2 ^ 63) : Binary64) =
        tpOut true w + 2 ^ 63 := toNatBits_ofNatBits64 _ (by omega)
    have := between_encl_neg (Y := -G X) (B := |-G X| / 2 ^ k) fc c0 (n1.2 fc) (n2 (n1.2 fc)) fu h1 h2
      (by rw [neg_neg, abs_neg]; exact hV) hax
    rw [hb'] at this
    exact ⟨n1.2 fc, this⟩
  · rw [ite_eq_right hsg, one_mul] at hv
    rw [hv] at hax ⊢
    have hww : ExecFloat.Binary.toNatBits x = w := by omega
    rw [hww]
    have := between_encl (Y := G X) (B := |G X| / 2 ^ k) fc c0 fu h1 h2 hV hax
    rw [hb] at this
    exact ⟨fc, this⟩

/-- `arctan t/π` is within `2^-121` of `t/π` on `(0, 2^-60)`. -/
theorem atanpi_tiny (t : ℝ) (h0 : 0 < t) (h1 : t < 1 / 2 ^ 60) :
    |arctan t / π - t / π| ≤ t / π / 2 ^ 121 := by
  obtain ⟨a1, a2⟩ := Mathri.Real.arctan_tiny h0 (by linarith only [h1])
  have hp := pi_pos
  have ht2 : t ^ 2 ≤ 1 / 2 ^ 120 := by
    have : t ^ 2 < (1 / 2 ^ 60) ^ 2 := by gcongr
    linarith only [this, show ((1 : ℝ) / 2 ^ 60) ^ 2 = 1 / 2 ^ 120 by norm_num]
  have hd : |arctan t - t| ≤ t / 2 ^ 121 := by
    rw [abs_sub_comm, abs_of_pos (by linarith only [a2])]
    have : t ^ 3 / 2 ≤ t / 2 ^ 121 := by
      rw [show t ^ 3 / 2 = t * t ^ 2 / 2 by ring]
      have := mul_le_mul_of_nonneg_left ht2 h0.le
      linarith only [this]
    linarith only [a1, this]
  rw [← sub_div, abs_div, abs_of_pos hp, div_div, mul_comm π, ← div_div]
  exact div_le_div_of_nonneg_right hd hp.le

/-- `arcsin t/π` is within `2^-121` of `t/π` on `(0, 2^-60)`. -/
theorem asinpi_tiny (t : ℝ) (h0 : 0 < t) (h1 : t < 1 / 2 ^ 60) :
    |arcsin t / π - t / π| ≤ t / π / 2 ^ 121 := by
  obtain ⟨a1, a2⟩ := Mathri.Real.arcsin_tiny h0 (by linarith only [h1])
  have hp := pi_pos
  have ht2 : t ^ 2 ≤ 1 / 2 ^ 120 := by
    have : t ^ 2 < (1 / 2 ^ 60) ^ 2 := by gcongr
    linarith only [this, show ((1 : ℝ) / 2 ^ 60) ^ 2 = 1 / 2 ^ 120 by norm_num]
  have hd : |arcsin t - t| ≤ t / 2 ^ 121 := by
    rw [abs_of_pos (by linarith only [a1])]
    have : t ^ 3 / 2 ≤ t / 2 ^ 121 := by
      rw [show t ^ 3 / 2 = t * t ^ 2 / 2 by ring]
      have := mul_le_mul_of_nonneg_left ht2 h0.le
      linarith only [this]
    linarith only [a2, this]
  rw [← sub_div, abs_div, abs_of_pos hp, div_div, mul_comm π, ← div_div]
  exact div_le_div_of_nonneg_right hd hp.le

end Mathri.Atanpi
