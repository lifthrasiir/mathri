/-
What the arguments `X + T` of the fast paths of the binary64 correctly rounded `asinh`, `acosh` and `atanh`
share (`Mathri.Log.F64.CR.FastDD` takes them):

* `FsArg X T Z`: `X` and `T` are finite, `X` between `2^-60` and `2^1010`, `|T|` at most `3.25` units of
  `2^-53·X`, and `X + T` within `2^-99·Z` of `Z`;
* `fsArg_log`: then `log(X + T)` is within `2^-98` of `log Z`;
* `fsSum_spec`: `X = b + s`, `T = fma(n, i, s - (X - b))`, for `Z ≈ b + s + n·i`.
-/
module

public import Mathri.Log.F64.CR.FastErr
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- An argument `X + T` for `log Z`. -/
structure FsArg (X T : Binary64) (Z : ℝ) : Prop where
  fX : Fin64 X
  fT : Fin64 T
  h0 : 1 / 2 ^ 60 ≤ val X
  h1 : val X ≤ 2 ^ (1010 : ℤ)
  hT : |val T| ≤ 13 / 4 / 2 ^ 53 * val X
  hZ : |val X + val T - Z| ≤ Z / 2 ^ 99

/-- `log(X + T)` against `log Z`. -/
theorem fsArg_log {X T : Binary64} {Z : ℝ} (h : FsArg X T Z) (hZ0 : 0 < Z) :
    |Real.log (val X + val T) - Real.log Z| ≤ 1 / 2 ^ 98 := by
  obtain ⟨z1, z2⟩ := abs_le.1 h.hZ
  have hp : 0 < val X + val T := by linarith only [z1, hZ0]
  rw [← Real.log_div hp.ne' hZ0.ne']
  obtain ⟨lo, hi⟩ := Mathri.Real.log_bounds (div_pos hp hZ0)
  have e1 : (val X + val T) / Z ≤ 1 + 1 / 2 ^ 99 := by
    rw [div_le_iff₀ hZ0]; linarith only [z2]
  have e2 : 1 / ((val X + val T) / Z) ≤ 1 + 1 / 2 ^ 98 := by
    rw [one_div_div, div_le_iff₀ hp]; linarith only [z1, hZ0]
  rw [abs_le]; constructor <;> linarith only [lo, hi, e1, e2]

/-- `1/(2A)` for a large `A`. -/
theorem fs_inv {A : ℝ} (hA : 2 ^ 25 ≤ A) : 1 / 2 / A ≤ 1 / 2 ^ 26 := by
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hA)]; linarith only [hA]

/-- **The sum** `b + s + n·i` as `X + T`. -/
theorem fsSum_spec {b s n i : Binary64} (fb : Fin64 b) (fs : Fin64 s) (fn : Fin64 n) (fi : Fin64 i) {Z : ℝ}
    (hs0 : 0 ≤ val s) (hsb : val s ≤ val b) (hZ1 : 1 ≤ Z) (hZ2 : Z ≤ 2 ^ 40)
    (hZ : |val b + val s + val n * val i - Z| ≤ 1 / 2 ^ 100 * Z) (hrl : |val n * val i| ≤ 206 / 100 / 2 ^ 53 * Z) :
    FsArg (b + s) (ExecFloat.Binary.fma n i (s - ((b + s) - b))) Z := by
  obtain ⟨z1, z2⟩ := abs_le.1 hZ
  obtain ⟨l1, l2⟩ := abs_le.1 hrl
  have hbs : |val b + val s| ≤ 2 ^ 41 := by
    rw [abs_of_nonneg (by linarith only [hs0, hsb])]; linarith only [z2, l1, hZ2, hZ1]
  obtain ⟨fX, vX⟩ := add_ok fb fs (hbs.trans (by norm_num))
  have b1 : val b ≤ 2 ^ (1000 : ℤ) := by
    have : val b ≤ 2 ^ (41 : ℤ) := by
      norm_num; linarith only [(abs_le.1 hbs).2, hs0]
    exact this.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f0, v0⟩ := f2s fb fs fX vX hs0 (Or.inl hsb) b1 (hsb.trans b1)
  have eX := rn_err (val b + val s)
  rw [← vX, abs_of_nonneg (by linarith only [hs0, hsb] : 0 ≤ val b + val s)] at eX
  obtain ⟨x1, x2⟩ := abs_le.1 eX
  have bT0 : |val (s - ((b + s) - b))| ≤ 1001 / 1000 / 2 ^ 53 * Z := by
    rw [v0, show val b + val s - val (b + s) = -(val (b + s) - (val b + val s)) by ring, abs_neg]
    linarith only [eX, z2, l1, hZ1]
  have bS : |val (s - ((b + s) - b)) + val n * val i| ≤ 307 / 100 / 2 ^ 53 * Z := by
    have := abs_add_le (val (s - ((b + s) - b))) (val n * val i); linarith only [this, bT0, hrl, hZ1]
  have fT := fma_fin fn fi f0 (big64 (by
    rw [add_comm (val n * val i)]; exact bS.trans (by linarith only [hZ2])))
  have vT := fma_val fT
  rw [add_comm (val n * val i)] at vT
  have eT := rn_err (val (s - ((b + s) - b)) + val n * val i)
  rw [← vT] at eT
  refine ⟨fX, fT, by linarith only [x1, z1, l2, hZ1], ?_, ?_, ?_⟩
  · have : val (b + s) ≤ 2 ^ (50 : ℤ) := by
      norm_num; linarith only [x2, (abs_le.1 hbs).2]
    exact this.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  · have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma n i (s - ((b + s) - b)))) (val (s - ((b + s) - b)) + val n * val i)
    linarith only [this, eT, bS, x1, z1, l2, hZ1]
  · have e : val (b + s) + val (ExecFloat.Binary.fma n i (s - ((b + s) - b))) - Z =
        (val (ExecFloat.Binary.fma n i (s - ((b + s) - b))) - (val (s - ((b + s) - b)) + val n * val i)) +
          (val b + val s + val n * val i - Z) := by rw [v0]; ring
    rw [e]
    have := abs_add_le (val (ExecFloat.Binary.fma n i (s - ((b + s) - b))) - (val (s - ((b + s) - b)) + val n * val i))
      (val b + val s + val n * val i - Z)
    linarith only [this, eT, bS, hZ, hZ1]

end Mathri.Asinh
