/-
The polynomial of the `p1` kernels of `log2` and `log` against `log(1 + w)/L`, `L = log b`.

The fit `P = hornR cs` is checked by `interval` against the first `N` terms of the series, through
the Horner sum of the coefficient differences (`subCoefs`), so that the check sees their
cancellation: the obligation `|hornR (subCoefs cs (logCoefs L 0 N)) w| ≤ φ` on `[a, b]` gives
`|w·P(w) - log(1 + w)/L| ≤ (φ + W^N/((1 - W)·L))·|w|` for `|w| ≤ W` (`p1Approx`).
-/
module

public import Mathri.Log2.Poly
public import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2

/-- The coefficient differences `a - b`, the shorter list padded with zeros. -/
def subCoefs : List ℝ → List ℝ → List ℝ
  | [], bs => bs.map (fun b => -b)
  | xs, [] => xs
  | a :: xs, b :: bs => (a - b) :: subCoefs xs bs

private theorem hornR_neg (w : ℝ) : ∀ bs : List ℝ, hornR (bs.map (fun b => -b)) w = -hornR bs w
  | [] => by simp [hornR]
  | b :: bs => by simp only [List.map_cons, hornR, hornR_neg w bs]; ring

private theorem hornR_subCoefs (w : ℝ) : ∀ xs bs : List ℝ,
    hornR (subCoefs xs bs) w = hornR xs w - hornR bs w
  | [], bs => by simp only [subCoefs, hornR_neg, hornR]; ring
  | a :: xs, [] => by simp only [subCoefs, hornR]; ring
  | a :: xs, b :: bs => by simp only [subCoefs, hornR, hornR_subCoefs w xs bs]; ring

/-- **The approximation**: from the obligation on `[a, b]`, `w·P(w)` against `log(1 + w)/L`. -/
theorem p1Approx {L a b φ W : ℝ} (hL : 0 < L) {cs : List ℝ} {N : ℕ}
    (hob : ∀ w ∈ Set.Icc a b, |hornR (subCoefs cs (logCoefs L 0 N)) w| ≤ φ) {w : ℝ}
    (hw : w ∈ Set.Icc a b) (hwW : |w| ≤ W) (hW : W < 1) :
    |w * hornR cs w - Real.log (1 + w) / L| ≤ (φ + W ^ N / ((1 - W) * L)) * |w| := by
  have h := hob w hw
  rw [hornR_subCoefs] at h
  have hS := hornR_logCoefs L w N 0
  simp only [zero_add, pow_one, Nat.cast_zero] at hS
  have hT := Mathri.Real.log_one_add_taylor (hwW.trans_lt hW) N
  set S := ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * w ^ (i + 1) / (i + 1) with hSd
  have hSL : w * hornR (logCoefs L 0 N) w = S / L := by
    rw [hS, hSd, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hw0 := abs_nonneg w
  have hW0 : 0 < 1 - W := by linarith only [hW]
  have h1w : 1 - W ≤ 1 - |w| := by linarith only [hwW]
  -- the remainder, relative to `|w|`
  have hR : |w| ^ (N + 1) / (1 - |w|) / L ≤ W ^ N / ((1 - W) * L) * |w| := by
    have hp : |w| ^ N ≤ W ^ N := pow_le_pow_left₀ hw0 hwW N
    rw [div_div, pow_succ]
    have hWw : 0 ≤ W := hw0.trans hwW
    have hd : (1 - W) * L ≤ (1 - |w|) * L := mul_le_mul_of_nonneg_right h1w hL.le
    calc |w| ^ N * |w| / ((1 - |w|) * L) ≤ W ^ N * |w| / ((1 - W) * L) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hp hw0) (by positivity) hd
      _ = W ^ N / ((1 - W) * L) * |w| := by ring
  have hT' : |S / L - Real.log (1 + w) / L| ≤ W ^ N / ((1 - W) * L) * |w| := by
    rw [← sub_div, abs_div, abs_of_pos hL, abs_sub_comm]
    exact (div_le_div_of_nonneg_right hT hL.le).trans hR
  have e : w * hornR cs w - Real.log (1 + w) / L =
      w * (hornR cs w - hornR (logCoefs L 0 N) w) + (S / L - Real.log (1 + w) / L) := by
    rw [← hSL]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_left h hw0
  linarith only [this, hT']

end Mathri.Log2
