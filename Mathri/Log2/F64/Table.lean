/-
The obligations of the binary64 `log2` fast path on its tables and coefficients, decided by the
kernel, and what they give on real numbers.

* The entries (`l64EntryOK`): the family's obligations (`Mathri.Log2.l2EntryOKG`) with `Lh` a
  multiple of `2^-42`, `|Ll| ≤ 2^-43` and `Lh + Ll` within `2^-94` of `-log2 R`. With `|k| ≤ 1074`,
  `k + Lh` is then exact, and a multiple of `2^-42`.
* The polynomial (`l64PolyOK`): Horner's bound `Σ (1/256)^(j-1)·|cⱼ - (-1)^(j+1)/(j·L)|` on the
  coefficients `c₁ … c₉` is at most `2^-70` for `L` in the enclosure of `log 2`. With the series'
  remainder, `w·P(w)` is within `|w|/2^69` of `log2(1 + w)` (`l64Approx`).
-/
import Mathri.Log2.Table
import Mathri.Log2.F64.Red

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The tables -/

/-- The obligations of the `i`-th entry. -/
abbrev l64EntryOK (i : ℕ) (r lh ll : ℚ) : Bool := l2EntryOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 94) 41 i r lh ll

/-- The three tables. -/
abbrev l64TabOK (R Lh Ll : List (BitVec 64)) : Bool := l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 94) 41 R Lh Ll

/-! ## The polynomial -/

/-- Horner's scheme over the reals: `c₀ + w·(c₁ + w·(…))`. -/
def hornR : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, w => c + w * hornR cs w

/-- The `m` coefficients `(-1)^(n+i)/((n+i+1)·L)` of the series of `log2(1 + w)/w` from the
`n`-th on. -/
noncomputable def logCoefs (L : ℝ) (n : ℕ) : ℕ → List ℝ
  | 0 => []
  | m + 1 => ((-1) ^ n / ((n + 1) * L)) :: logCoefs L (n + 1) m

/-- Horner's bound of the coefficient errors from the `n`-th on, over `|w| ≤ 1/256`. -/
def l64PolyD : ℕ → List ℚ → ℚ
  | _, [] => 0
  | n, c :: cs => l2D c (n + 1) ((-1) ^ n) + 1 / 256 * l64PolyD (n + 1) cs

/-- The obligation on the coefficients of the fast path. -/
def l64PolyOK (cs : List ℚ) : Bool := decide (l64PolyD 0 cs ≤ 1 / 2 ^ 70)

theorem l2D_nonneg (c : ℚ) (j : ℕ) (s : ℚ) : 0 ≤ l2D c j s :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem l64PolyD_nonneg : ∀ (n : ℕ) (cs : List ℚ), 0 ≤ l64PolyD n cs
  | _, [] => le_rfl
  | n, c :: cs => by
      unfold l64PolyD
      have := l64PolyD_nonneg (n + 1) cs
      have := l2D_nonneg c (n + 1) ((-1) ^ n)
      positivity

theorem l64PolyD_spec {L : ℝ} (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) {w : ℝ}
    (hw : |w| ≤ 1 / 256) : ∀ (n : ℕ) (cs : List ℚ),
      |hornR (cs.map (fun c : ℚ => (c : ℝ))) w - hornR (logCoefs L n cs.length) w| ≤ l64PolyD n cs
  | _, [] => by simp [hornR, logCoefs, l64PolyD]
  | n, c :: cs => by
      simp only [List.map_cons, List.length_cons, logCoefs, hornR, l64PolyD]
      have ih := l64PolyD_spec hL hw (n + 1) cs
      have hc := l2D_spec c (n + 1) (by omega) ((-1) ^ n) hL
      push_cast at hc ih ⊢
      have e : (c : ℝ) + w * hornR (cs.map (fun c : ℚ => (c : ℝ))) w -
          ((-1) ^ n / ((n + 1) * L) + w * hornR (logCoefs L (n + 1) cs.length) w) =
          ((c : ℝ) - (-1) ^ n / ((n + 1) * L)) +
            w * (hornR (cs.map (fun c : ℚ => (c : ℝ))) w - hornR (logCoefs L (n + 1) cs.length) w) := by
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have hD := l64PolyD_nonneg (n + 1) cs
      have hm : |w| * |hornR (cs.map (fun c : ℚ => (c : ℝ))) w - hornR (logCoefs L (n + 1) cs.length) w| ≤
          1 / 256 * (l64PolyD (n + 1) cs : ℝ) :=
        mul_le_mul hw ih (abs_nonneg _) (by norm_num)
      linarith

/-- The series' coefficients evaluated by Horner: the partial sum of `log2(1 + w)`. -/
theorem hornR_logCoefs (L w : ℝ) : ∀ (m n : ℕ),
    w ^ (n + 1) * hornR (logCoefs L n m) w =
      ∑ i ∈ Finset.range m, (-1) ^ (n + i) * w ^ (n + i + 1) / ((n + i + 1) * L)
  | 0, n => by simp [logCoefs, hornR]
  | m + 1, n => by
      rw [Finset.sum_range_succ', logCoefs, hornR, mul_add]
      have ih := hornR_logCoefs L w m (n + 1)
      have e : w ^ (n + 1) * (w * hornR (logCoefs L (n + 1) m) w) =
          w ^ (n + 1 + 1) * hornR (logCoefs L (n + 1) m) w := by ring
      rw [e, ih, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring_nf
      · ring

/-- **The polynomial against `log2 (1 + w)`**, for 9 coefficients under `l64PolyOK`. -/
theorem l64Approx {cs : List ℚ} (hl : cs.length = 9) (h : l64PolyOK cs = true) {w : ℝ}
    (hw : |w| ≤ 1 / 256) :
    |w * hornR (cs.map (fun c : ℚ => (c : ℝ))) w - Real.logb 2 (1 + w)| ≤ |w| / 2 ^ 69 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hL1 : 69 / 100 ≤ L := by have := Mathri.Real.log2_gt; linarith
  have hD := l64PolyD_spec ⟨h1, h2⟩ hw 0 cs
  rw [hl] at hD
  have hD' : (l64PolyD 0 cs : ℝ) ≤ 1 / 2 ^ 70 := by
    have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h); push_cast at this; exact this
  have hS := hornR_logCoefs L w 9 0
  simp only [zero_add, pow_one] at hS
  have hT := Mathri.Real.log_one_add_taylor (w := w) (hw.trans_lt (by norm_num)) 9
  set S := ∑ i ∈ Finset.range 9, (-1 : ℝ) ^ i * w ^ (i + 1) / (i + 1) with hSd
  have hSL : w * hornR (logCoefs L 0 9) w = S / L := by
    rw [hS, hSd, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.cast_zero, zero_add]
    field_simp
  have hw0 := abs_nonneg w
  -- the Taylor remainder, relative to `|w|`
  have hR : |w| ^ 10 / (1 - |w|) / L ≤ |w| / 2 ^ 70 := by
    have h9 : |w| ^ 9 ≤ (1 / 256) ^ 9 := pow_le_pow_left₀ hw0 hw 9
    have hd : (255 / 256 : ℝ) ≤ 1 - |w| := by linarith
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have e : |w| ^ 10 = |w| * |w| ^ 9 := by ring
    rw [e]
    have h3 : |w| * |w| ^ 9 * 2 ^ 70 ≤ |w| * ((1 / 256) ^ 9 * 2 ^ 70) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hw0
    have h4 : |w| * ((1 / 256) ^ 9 * 2 ^ 70) ≤ |w| * ((1 - |w|) * L) := by
      apply mul_le_mul_of_nonneg_left _ hw0
      have : (255 / 256 : ℝ) * (69 / 100) ≤ (1 - |w|) * L :=
        mul_le_mul hd hL1 (by norm_num) (by linarith)
      linarith only [this]
    linarith only [h3, h4]
  have hT' : |(S - Real.log (1 + w)) / L| ≤ |w| / 2 ^ 70 := by
    rw [abs_div, abs_of_pos hL0, abs_sub_comm]
    exact (div_le_div_of_nonneg_right hT hL0.le).trans hR
  have e : w * hornR (cs.map (fun c : ℚ => (c : ℝ))) w - Real.logb 2 (1 + w) =
      w * (hornR (cs.map (fun c : ℚ => (c : ℝ))) w - hornR (logCoefs L 0 9) w) +
        (S - Real.log (1 + w)) / L := by
    rw [Mathri.Real.logb2_eq, mul_sub, hSL]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hm : |w| * |hornR (cs.map (fun c : ℚ => (c : ℝ))) w - hornR (logCoefs L 0 9) w| ≤
      |w| * (1 / 2 ^ 70) := mul_le_mul_of_nonneg_left (hD.trans hD') hw0
  linarith

end Mathri.Log2
