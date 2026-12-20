/-
The real part of the binary64 `atanpi`'s product by `1/π`: `IPh + IPl` against `1/π`
(`ip_close`) and the error of `(p, s)` away from `(H + L)·ip` (`ap64_mul_rest`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open _root_.Real

set_option exponentiation.threshold 2000

/-- `IPh + IPl` within `2^-66` of `1/π`, and `1/π` between `0.318` and `0.319`. -/
theorem ip_close : |5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 - 1 / π| ≤ 1 / 2 ^ 66 ∧
    318 / 1000 ≤ 1 / π ∧ 1 / π ≤ 319 / 1000 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hp : 0 < π := pi_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor
    · rw [show (5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 - 1 / π : ℝ) =
          ((5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107) * π - 1) / π by field_simp]
      rw [le_div_iff₀ hp]; norm_num at h1 h2 ⊢; linarith only [h1, h2]
    · rw [show (5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 - 1 / π : ℝ) =
          ((5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107) * π - 1) / π by field_simp]
      rw [div_le_iff₀ hp]; norm_num at h1 h2 ⊢; linarith only [h1, h2]
  · rw [le_div_iff₀ hp]; norm_num at h2 ⊢; linarith only [h2]
  · rw [div_le_iff₀ hp]; norm_num at h1 ⊢; linarith only [h1]

/-- The real part of `ap64Mul_spec`: away from `(H + L)·ip`, `p + s` is within `30·2^-60·T·ip`. -/
theorem ap64_mul_rest {H L T ip p e c1 c2 c3 s : ℝ}
    (hT0 : 1 / 2 ^ 60 ≤ T) (hH0 : 0 ≤ H) (hH1 : H ≤ T * (17 / 16 + 1 / 2 ^ 54)) (hL : |L| ≤ T / 16)
    (hpi : |5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 - ip| ≤ 1 / 2 ^ 66)
    (hip0 : 318 / 1000 ≤ ip)
    (hp : |H * (5734161139222659 / 2 ^ 54) - p| ≤ 1 / 2 ^ 23 * (H * (5734161139222659 / 2 ^ 54)))
    (he : |e - (H * (5734161139222659 / 2 ^ 54) - p)| ≤
      1 / 2 ^ 73 * (H * (5734161139222659 / 2 ^ 54)) + 1 / 2 ^ 190)
    (hc1 : |c1 - L * (5734161139222659 / 2 ^ 54)| ≤
      |L * (5734161139222659 / 2 ^ 54)| / 2 ^ 53 + 1 / 2 ^ 200)
    (hc2 : |c2 - H * (-3193047846271019 / 2 ^ 107)| ≤
      |H * (-3193047846271019 / 2 ^ 107)| / 2 ^ 53 + 1 / 2 ^ 200)
    (hc3 : |c3 - (c1 + c2)| ≤ |c1 + c2| / 2 ^ 53 + 1 / 2 ^ 200)
    (hs : |s - (e + c3)| ≤ |e + c3| / 2 ^ 53 + 1 / 2 ^ 200) :
    |p + s - (H + L) * ip| ≤ 30 / 2 ^ 60 * (T * ip) := by
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) hT0
  -- the magnitudes, as linear bounds
  have aL : |L * (5734161139222659 / 2 ^ 54)| = |L| * (5734161139222659 / 2 ^ 54) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 2 ^ 54)]
  have aH : |H * (-3193047846271019 / 2 ^ 107)| = H * (3193047846271019 / 2 ^ 107) := by
    rw [abs_mul, abs_of_nonneg hH0, abs_of_neg (by norm_num : (-3193047846271019 / 2 ^ 107 : ℝ) < 0)]
    ring
  rw [aL] at hc1
  rw [aH] at hc2
  have c1' := abs_le.1 hc1
  have c2' := abs_le.1 hc2
  have L' := abs_le.1 hL
  have bc1 : |c1| ≤ T / 16 * (5734161139222659 / 2 ^ 54) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    rw [abs_le]; constructor <;> linarith only [c1'.1, c1'.2, L'.1, L'.2, hL]
  have bc2 : |c2| ≤ H * (3193047846271019 / 2 ^ 107) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    rw [abs_le]; constructor <;> linarith only [c2'.1, c2'.2, hH0]
  have g12 := abs_add_le c1 c2
  have c3' := abs_le.1 hc3
  have bc3 : |c3| ≤ (|c1| + |c2|) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le.1 g12
    rw [abs_le]; constructor <;>
      linarith only [c3'.1, c3'.2, g12, abs_nonneg (c1 + c2), neg_abs_le (c1 + c2), le_abs_self (c1 + c2)]
  have p' := abs_le.1 hp
  have e' := abs_le.1 he
  have be : |e| ≤ (1 / 2 ^ 23 + 1 / 2 ^ 73) * (H * (5734161139222659 / 2 ^ 54)) + 1 / 2 ^ 190 := by
    rw [abs_le]; constructor <;> linarith only [p'.1, p'.2, e'.1, e'.2]
  have gec := abs_add_le e c3
  have s' := abs_le.1 hs
  have bs : |s - (e + c3)| ≤ (|e| + |c3|) / 2 ^ 53 + 1 / 2 ^ 200 := by
    linarith only [hs, gec]
  have bs' := abs_le.1 bs
  have g3 := abs_le.1 hc3
  have bc3' : |c3 - (c1 + c2)| ≤ (|c1| + |c2|) / 2 ^ 53 + 1 / 2 ^ 200 := by
    linarith only [hc3, g12]
  have bc3'' := abs_le.1 bc3'
  -- the constant: `H·(IH + IL - ip) + L·(IH + IL - ip) - L·IL`
  have pi' := abs_le.1 hpi
  have hHd : |H * (5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 - ip)| ≤ H / 2 ^ 66 := by
    rw [abs_mul, abs_of_nonneg hH0]
    have := mul_le_mul_of_nonneg_left hpi hH0; linarith only [this]
  have hLd : |L * (5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 - ip)| ≤ T / 16 / 2 ^ 66 := by
    rw [abs_mul]
    have := mul_le_mul hL hpi (abs_nonneg _) (by positivity); linarith only [this]
  have Hd' := abs_le.1 hHd
  have Ld' := abs_le.1 hLd
  have hTip : 318 / 1000 * T ≤ T * ip := by
    have := mul_le_mul_of_nonneg_left hip0 hT.le; linarith only [this]
  have e1 : p + s - (H + L) * ip =
      (e - (H * (5734161139222659 / 2 ^ 54) - p)) +
        (s - (e + c3)) + (c3 - (c1 + c2)) + (c1 - L * (5734161139222659 / 2 ^ 54)) +
        (c2 - H * (-3193047846271019 / 2 ^ 107)) +
        H * (5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 - ip) +
        L * (5734161139222659 / 2 ^ 54 + -3193047846271019 / 2 ^ 107 - ip) -
        L * (-3193047846271019 / 2 ^ 107) := by ring
  -- the bound, linear in `T` and `H`
  have bL : |L * (-3193047846271019 / 2 ^ 107)| ≤ T / 16 * (3193047846271019 / 2 ^ 107) := by
    rw [abs_mul, abs_of_neg (by norm_num : (-3193047846271019 / 2 ^ 107 : ℝ) < 0)]
    have := mul_le_mul_of_nonneg_right hL (by norm_num : (0 : ℝ) ≤ -(-3193047846271019 / 2 ^ 107))
    linarith only [this]
  have bL' := abs_le.1 bL
  rw [e1, abs_le]
  constructor <;>
    linarith only [p'.1, p'.2, e'.1, e'.2, bs'.1, bs'.2, bc3''.1, bc3''.2, c1'.1, c1'.2, c2'.1, c2'.2,
      Hd'.1, Hd'.2, Ld'.1, Ld'.2, bL'.1, bL'.2, bc1, bc2, be, bc3, hTip, hT0, hH0, hH1, hL]

end Mathri.Atanpi
