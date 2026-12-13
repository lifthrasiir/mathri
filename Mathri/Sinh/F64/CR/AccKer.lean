/-
Two facts of the accurate path of the binary64 `exp2`, as the binary64 `cosh` uses them:

* `chKer_bounds`: on any `Y` at most `2` below `(Z + 2048)·2^128`, the kernel's `N = 2^128 + R`
  scaled by `2^(ie - 128)`, `ie = ⌊Y/2^128⌋ - 2048`, lies within `2^-124·2^Z` below `2^Z`, with
  `R < 2^128` (as in `Mathri.Exp2.a64AccY_spec`).
* `rn_of_halfUp123`: `Mathri.Exp2.rn_of_halfUp` for an approximation within `2^-123·s` below `s`.
-/
module

public import Mathri.Exp2.F64.CR.AccSpec
public import Mathri.Exp2.F64.CR.AccOut
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **The kernel of `exp2` on any `Y`** at most `2` below `(Z + 2048)·2^128`. -/
theorem chKer_bounds {D : A64Data} (hD : A64DataOK D = true) {Y : ℕ} {Z : ℝ}
    (hY1 : (Y : ℝ) ≤ (Z + 2048) * 2 ^ 128) (hY2 : (Z + 2048) * 2 ^ 128 ≤ (Y : ℝ) + 2) :
    (2 : ℝ) ^ Z - (2 : ℝ) ^ Z / 2 ^ 124 ≤
        (2 ^ 128 + ((a64KerY D Y).1 : ℝ)) * 2 ^ (((Y / 2 ^ 128 : ℕ) : ℤ) - 2048 - 128) ∧
      (2 ^ 128 + ((a64KerY D Y).1 : ℝ)) * 2 ^ (((Y / 2 ^ 128 : ℕ) : ℤ) - 2048 - 128) ≤ (2 : ℝ) ^ Z ∧
      (a64KerY D Y).1 < 2 ^ 128 ∧
      ((Y / 2 ^ 128 : ℕ) : ℝ) - 2048 ≤ Z ∧ Z ≤ ((Y / 2 ^ 128 : ℕ) : ℝ) - 2048 + 1 + 1 / 2 ^ 127 := by
  obtain ⟨hK1, hK2⟩ := a64KerY_spec hD Y
  set R := (a64KerY D Y).1
  set ie' := Y / 2 ^ 128
  set f : ℝ := ((Y % 2 ^ 128 : ℕ) : ℝ) / 2 ^ 128 with hf
  have hYd : (Y : ℝ) = (ie' : ℝ) * 2 ^ 128 + (Y % 2 ^ 128 : ℕ) := by
    exact_mod_cast (Nat.div_add_mod' Y (2 ^ 128)).symm
  have hS : (0 : ℝ) < 2 ^ 128 := by positivity
  have hf0 : 0 ≤ f := by positivity
  have hf1 : f < 1 := by
    rw [hf, div_lt_one hS]
    exact_mod_cast Nat.mod_lt Y (by positivity)
  set ie : ℤ := (ie' : ℤ) - 2048 with hiedef
  set ε : ℝ := Z - ie - f with hεd
  have hε : ε * 2 ^ 128 = (Z + 2048) * 2 ^ 128 - Y := by
    rw [hεd, hYd, hf, hiedef]; push_cast; field_simp; ring
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ ε * 2 ^ 128 := by rw [hε]; linarith only [hY1]
    exact nonneg_of_mul_nonneg_left this hS
  have hε1 : ε ≤ 1 / 2 ^ 127 := by
    have : ε * 2 ^ 128 ≤ 2 := by rw [hε]; linarith only [hY2]
    rw [show (1 : ℝ) / 2 ^ 127 = 2 / 2 ^ 128 by norm_num, le_div_iff₀ hS]; exact this
  have hxf : Z = (ie : ℝ) + f + ε := by rw [hεd]; ring
  have hier : (ie : ℝ) = (ie' : ℝ) - 2048 := by rw [hiedef]; push_cast; ring
  set P := (2 : ℝ) ^ f with hP
  have hP1 : 1 ≤ P := by
    have := Mathri.Real.two_rpow_le hf0; rwa [Real.rpow_zero] at this
  have hP2 : P < 2 := by
    have := Mathri.Real.two_rpow_lt hf1; rwa [Real.rpow_one] at this
  set Qe := (2 : ℝ) ^ ε with hQe
  have hQ1 : 1 ≤ Qe := by
    have := Mathri.Real.two_rpow_le hε0; rwa [Real.rpow_zero] at this
  have hQ2 : Qe ≤ 1 + 1 / 2 ^ 126 := two_rpow_eps hε0 hε1
  have hce : ((ie' : ℕ) : ℤ) - 2048 - 128 = ie - 128 := by rw [hiedef]
  rw [hce]
  set c : ℝ := (2 : ℝ) ^ (ie - 128) with hc
  have hc0 : 0 < c := by positivity
  have hie2c : (2 : ℝ) ^ ie = 2 ^ 128 * c := by
    rw [hc, show (2 : ℝ) ^ 128 = 2 ^ (128 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hs : (2 : ℝ) ^ Z = 2 ^ 128 * c * P * Qe := by
    rw [hxf, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int, hie2c]
  set s := (2 : ℝ) ^ Z
  have hcP : 0 < c * P := by positivity
  have hR : R < 2 ^ 128 := by
    have : (R : ℝ) < 2 ^ 128 := by
      have := mul_lt_mul_of_pos_left hP2 hS
      linarith only [this, hK2]
    exact_mod_cast this
  refine ⟨?_, ?_, hR, by rw [hxf, hier]; linarith only [hf0, hε0],
    by rw [hxf, hier]; linarith only [hf1, hε1]⟩
  · have h1 : (2 ^ 128 * P - 11) * c ≤ (2 ^ 128 + (R : ℝ)) * c :=
      mul_le_mul_of_nonneg_right (by linarith only [hK1]) hc0.le
    have h2 : s ≤ 2 ^ 128 * (c * P) + 4 * (c * P) := by
      rw [hs]
      have := mul_le_mul_of_nonneg_left hQ2 (show (0 : ℝ) ≤ 2 ^ 128 * c * P by positivity)
      linarith only [this]
    have h3 : 16 * (c * P) ≤ s / 2 ^ 124 := by
      rw [hs, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hQ1 (show (0 : ℝ) ≤ 2 ^ 128 * c * P by positivity)
      linarith only [this]
    have hcP1 : c ≤ c * P := le_mul_of_one_le_right hc0.le hP1
    have e1 : (2 ^ 128 * P - 11) * c = 2 ^ 128 * (c * P) - 11 * c := by ring
    linarith only [h1, h2, h3, hcP1, e1, hc0]
  · rw [hs]
    have h1 : (2 ^ 128 + (R : ℝ)) * c ≤ (2 ^ 128 * P) * c := mul_le_mul_of_nonneg_right hK2 hc0.le
    have h2 : 2 ^ 128 * c * P ≤ 2 ^ 128 * c * P * Qe :=
      le_mul_of_one_le_right (by positivity) hQ1
    linarith only [h1, h2]

/-- **Rounding half up gives `RN`**, as `Mathri.Exp2.rn_of_halfUp`, for `z` within `2^-123·s`
below `s`. -/
theorem rn_of_halfUp123 {s : ℝ} {N k Q : ℕ} {e : ℤ} (hs0 : 0 < s) (hk : 1 ≤ k)
    (hz1 : s - s / 2 ^ 123 ≤ (N : ℝ) * 2 ^ (e - k)) (hz2 : (N : ℝ) * 2 ^ (e - k) ≤ s)
    (hQ : Q = (N + 2 ^ (k - 1)) / 2 ^ k) (hQ53 : Q ≤ 2 ^ 53) (he : -1074 ≤ e)
    (hstep : e = -1074 ∨ (2 : ℝ) ^ (e + 52) ≤ (N : ℝ) * 2 ^ (e - k)) (hsg : s < 2 ^ (e + 54))
    (htmd : Model.roundAt fmt (s - s / 2 ^ 118) = Model.roundAt fmt (s + s / 2 ^ 118)) :
    Model.roundAt fmt s = (Q : ℝ) * 2 ^ e := by
  set z := (N : ℝ) * 2 ^ (e - k) with hz
  set g : ℝ := 2 ^ e with hg
  have hg0 : 0 < g := by positivity
  have hq1 : Q * 2 ^ k ≤ N + 2 ^ (k - 1) := by rw [hQ]; exact Nat.div_mul_le_self _ _
  have hq2 : N + 2 ^ (k - 1) < (Q + 1) * 2 ^ k := by
    rw [hQ, add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hkk : (2 : ℝ) ^ (k - 1) * 2 = 2 ^ k := by rw [← pow_succ]; congr 1; omega
  have hc : (2 : ℝ) ^ (e - k) * 2 ^ k = g := by
    rw [hg, ← zpow_natCast, ← zpow_add₀ (by norm_num), sub_add_cancel]
  have hc0 : (0 : ℝ) < 2 ^ (e - k) := by positivity
  have hq1' : (Q : ℝ) * 2 ^ k ≤ N + 2 ^ (k - 1) := by exact_mod_cast hq1
  have hq2' : (N : ℝ) + 2 ^ (k - 1) < (Q + 1) * 2 ^ k := by exact_mod_cast hq2
  have hd1 : (Q : ℝ) * g - g / 2 ≤ z := by
    have := mul_le_mul_of_nonneg_left hq1' hc0.le
    have e1 : (2 : ℝ) ^ (e - k) * ((Q : ℝ) * 2 ^ k) = Q * g := by rw [← hc]; ring
    have e2 : (2 : ℝ) ^ (e - k) * ((N : ℝ) + 2 ^ (k - 1)) = z + g / 2 := by rw [← hc, ← hkk, hz]; ring
    linarith only [this, e1, e2]
  have hd2 : z < (Q : ℝ) * g + g / 2 := by
    have := mul_lt_mul_of_pos_left hq2' hc0
    have e1 : (2 : ℝ) ^ (e - k) * (((Q : ℝ) + 1) * 2 ^ k) = Q * g + g := by rw [← hc]; ring
    have e2 : (2 : ℝ) ^ (e - k) * ((N : ℝ) + 2 ^ (k - 1)) = z + g / 2 := by rw [← hc, ← hkk, hz]; ring
    linarith only [this, e1, e2]
  have hsg' : s / 2 ^ 120 < g := by
    have : (2 : ℝ) ^ (e + 54) = g * 2 ^ 54 := by rw [hg, zpow_add₀ (by norm_num)]; norm_num
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hsg, this, hg0]
  have hb0 : 0 < s / 2 ^ 120 := by positivity
  obtain ⟨y, hy1, hy2, hyz⟩ : ∃ y : ℝ, |y - Q * g| < g / 2 ∧ |y - s| ≤ s / 2 ^ 118 ∧ z ≤ y := by
    have hB1 : s / 2 ^ 123 ≤ s / 2 ^ 118 := div_le_div_of_nonneg_left hs0.le (by positivity) (by norm_num)
    have hB2 : s / 2 ^ 120 ≤ s / 2 ^ 118 := div_le_div_of_nonneg_left hs0.le (by positivity) (by norm_num)
    by_cases ht : z = Q * g - g / 2
    · refine ⟨z + s / 2 ^ 120, ?_, ?_, by linarith only [hb0]⟩
      · rw [abs_lt]; constructor <;> linarith only [ht, hb0, hsg']
      · rw [abs_le]; constructor <;> linarith only [hz1, hz2, hB1, hB2, hb0]
    · refine ⟨z, ?_, ?_, le_refl z⟩
      · rw [abs_lt]; constructor
        · exact lt_of_le_of_ne (by linarith only [hd1]) (fun h => ht (by linarith only [h]))
        · linarith only [hd2]
      · rw [abs_le]; constructor <;> linarith only [hz1, hz2, hB1]
  have hrs := round_eq_of_tmd64 (by positivity) htmd hy2
  rw [← hrs]
  obtain ⟨n, hn⟩ := roundAt_mul_of_step he (by
    rcases hstep with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans hyz))
  have hgrid : OnGrid ((Q : ℝ) * g) := by
    have := onGrid_of_int_le (Q : ℤ) e (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hQ53) he
    simpa using this
  have hnear := round_nearest hgrid y
  rw [← hg] at hn
  rw [hn] at hnear ⊢
  have hlt : |((n - Q : ℤ) : ℝ)| * g < 1 * g := by
    rw [← abs_of_pos hg0, ← abs_mul, abs_of_pos hg0]
    have e3 : ((n - Q : ℤ) : ℝ) * g = n * g - Q * g := by push_cast; ring
    rw [e3]
    have h4 := abs_sub_le ((n : ℝ) * g) y (Q * g)
    have h5 : |(Q : ℝ) * g - y| = |y - Q * g| := abs_sub_comm _ _
    linarith only [hnear, h4, hy1, h5]
  have h1 : |((n - Q : ℤ) : ℝ)| < 1 := lt_of_mul_lt_mul_right hlt hg0.le
  rw [← Int.cast_abs] at h1
  have h2 : |n - (Q : ℤ)| < 1 := by exact_mod_cast h1
  have h3 : n = Q := by rw [abs_lt] at h2; omega
  rw [h3]
  push_cast
  ring

end Mathri.Sinh
