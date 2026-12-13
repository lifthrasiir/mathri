/-
The quadrants of the binary64 `atan2` accurate path: from `θ' ≈ t·2^d·F`, `t = arctan Q`, the value
`a2N` rounds is within `bErr` of `a2G xpos inv t·2^(254+e)` and in `[2^252, 2^256)` (`b_quad`).
The first octant keeps `θ'` and its scale `2^d`; the others take `⌊θ'/2^d⌋` (within `2^18 + 126`
of `t·F`) next to `π/2·F` or `π·F`.
-/
module

public import Mathri.Atan2.F64.CR.AccTheta
public import Mathri.Atan2.F64.CR.AccOut
public import Mathri.Atan2.F64.Gen
import Mathri.Atan.F64.CR.AccThetaJ

@[expose] public section

namespace Mathri.Atan2

open Mathri.Atan (nd_le2 nd_gt2)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `⌊θ'/2^d⌋` within `2^18 + 126` of `t·F`. -/
private theorem b_quad_q {th d : ℕ} {t : ℝ} (hth : |(th : ℝ) - t * 2 ^ d * 2 ^ 254| ≤ 2 ^ 18 + 125) :
    |((th / 2 ^ d : ℕ) : ℝ) - t * 2 ^ 254| ≤ 2 ^ 18 + 126 := by
  have hl := nd_le2 th d
  have hh := nd_gt2 th d
  have hs : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hs0 : (0 : ℝ) < 2 ^ d := by positivity
  generalize ((th / 2 ^ d : ℕ) : ℝ) = q at hl hh ⊢
  generalize (2 : ℝ) ^ d = s at hl hh hs hs0 hth
  have h := abs_le.1 hth
  have e1 : (q - t * 2 ^ 254) * s ≤ (2 ^ 18 + 126) * s := by nlinarith only [h.1, h.2, hl, hs]
  have e2 : -((2 ^ 18 + 126) * s) ≤ (q - t * 2 ^ 254) * s := by nlinarith only [h.1, h.2, hh, hs]
  rw [abs_le]
  constructor
  · by_contra hn
    push Not at hn
    nlinarith only [e2, hn, hs0]
  · exact le_of_mul_le_mul_right e1 hs0

/-- **The quadrants**: the value `a2N` rounds, its extra exponent, and its error. -/
theorem b_quad {D : A2AccData} (hD : A2AccInst D) {th d : ℕ} {t : ℝ}
    (ht1 : t ≤ Real.pi / 4) (hts : 1 / 3 ≤ t * 2 ^ d) (hts2 : t * 2 ^ d < 2)
    (hth : |(th : ℝ) - t * 2 ^ d * 2 ^ 254| ≤ t * 2 ^ d * 2 ^ 254 / 2 ^ 237 + 125)
    (xpos inv : Bool) :
    let N : ℕ × ℕ := if xpos then (if inv then (D.PI2 - th / 2 ^ d, 0) else (th, d))
      else (if inv then (D.PI2 + th / 2 ^ d, 0) else (2 * D.PI2 - th / 2 ^ d, 0))
    2 ^ 252 ≤ N.1 ∧ N.1 < 2 ^ 256 ∧ N.2 ≤ d ∧
      |(N.1 : ℝ) - a2G xpos inv t * 2 ^ (254 + N.2)| ≤ bErr := by
  intro N
  have hT : t * 2 ^ d * 2 ^ 254 / 2 ^ 237 ≤ 2 ^ 18 := by
    rw [div_le_iff₀ (by positivity)]
    have : t * 2 ^ d * 2 ^ 254 ≤ 2 * 2 ^ 254 := by nlinarith only [hts2]
    linarith only [this]
  have hth' : |(th : ℝ) - t * 2 ^ d * 2 ^ 254| ≤ 2 ^ 18 + 125 :=
    hth.trans (add_le_add hT le_rfl)
  have hq := abs_le.1 (b_quad_q hth')
  have hpi := abs_le.1 hD.pi
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_d2
  have hE : (bErr : ℝ) = 2 ^ 24 := by norm_num [bErr]
  rw [hE]
  have hth2 := abs_le.1 hth'
  -- `t·F ≤ π/4·F` and `θ'/2^d ≤ PI2`
  have htF : t * 2 ^ 254 ≤ Real.pi / 4 * 2 ^ 254 := by nlinarith only [ht1]
  have hqP : th / 2 ^ d ≤ D.PI2 := by
    have : ((th / 2 ^ d : ℕ) : ℝ) ≤ D.PI2 := by nlinarith only [hq.2, htF, hpi.1, p3]
    exact_mod_cast this
  cases xpos <;> cases inv
  · -- `π - t`
    have hle : th / 2 ^ d ≤ 2 * D.PI2 := by omega
    have hv : ((N.1 : ℕ) : ℝ) = 2 * (D.PI2 : ℝ) - ((th / 2 ^ d : ℕ) : ℝ) := by
      show (((2 * D.PI2 - th / 2 ^ d : ℕ)) : ℝ) = _
      rw [Nat.cast_sub hle]; push_cast; ring
    refine ⟨?_, ?_, by simp [N], ?_⟩
    · have : (2 : ℝ) ^ 252 ≤ N.1 := by
        rw [hv]; nlinarith only [hv, hq.2, htF, hpi.1, p3]
      exact_mod_cast this
    · have : (N.1 : ℝ) < 2 ^ 256 := by
        rw [hv]; nlinarith only [hq.1, hpi.2, p4]
      exact_mod_cast this
    · show |(N.1 : ℝ) - (Real.pi - t) * 2 ^ (254 + 0)| ≤ 2 ^ 24
      rw [hv, abs_le]; constructor <;> nlinarith only [hq.1, hq.2, hpi.1, hpi.2]
  · -- `π/2 + t`
    have hv : ((N.1 : ℕ) : ℝ) = (D.PI2 : ℝ) + ((th / 2 ^ d : ℕ) : ℝ) := by
      show (((D.PI2 + th / 2 ^ d : ℕ)) : ℝ) = _
      push_cast; ring
    refine ⟨?_, ?_, by simp [N], ?_⟩
    · have : (2 : ℝ) ^ 252 ≤ N.1 := by
        rw [hv]; nlinarith only [hq.1, hpi.1, p3]
      exact_mod_cast this
    · have : (N.1 : ℝ) < 2 ^ 256 := by
        rw [hv]; nlinarith only [hq.2, htF, hpi.2, p4]
      exact_mod_cast this
    · show |(N.1 : ℝ) - (Real.pi / 2 + t) * 2 ^ (254 + 0)| ≤ 2 ^ 24
      rw [hv, abs_le]; constructor <;> nlinarith only [hq.1, hq.2, hpi.1, hpi.2]
  · -- `t`, scaled
    have hv : ((N.1 : ℕ) : ℝ) = th := rfl
    have hp : (2 : ℝ) ^ (254 + d) = 2 ^ d * 2 ^ 254 := by rw [pow_add]; ring
    refine ⟨?_, ?_, by simp [N], ?_⟩
    · have : (2 : ℝ) ^ 252 ≤ N.1 := by
        rw [hv]; nlinarith only [hth2.1, hts]
      exact_mod_cast this
    · have : (N.1 : ℝ) < 2 ^ 256 := by
        rw [hv]; nlinarith only [hth2.2, hts2]
      exact_mod_cast this
    · show |(N.1 : ℝ) - t * 2 ^ (254 + d)| ≤ 2 ^ 24
      rw [hv, hp, ← mul_assoc, abs_le]; constructor <;> linarith only [hth2.1, hth2.2]
  · -- `π/2 - t`
    have hv : ((N.1 : ℕ) : ℝ) = (D.PI2 : ℝ) - ((th / 2 ^ d : ℕ) : ℝ) := by
      show (((D.PI2 - th / 2 ^ d : ℕ)) : ℝ) = _
      rw [Nat.cast_sub hqP]
    refine ⟨?_, ?_, by simp [N], ?_⟩
    · have : (2 : ℝ) ^ 252 ≤ N.1 := by
        rw [hv]; nlinarith only [hq.2, htF, hpi.1, p3]
      exact_mod_cast this
    · have : (N.1 : ℝ) < 2 ^ 256 := by
        rw [hv]; nlinarith only [hq.1, hpi.2, p4]
      exact_mod_cast this
    · show |(N.1 : ℝ) - (Real.pi / 2 - t) * 2 ^ (254 + 0)| ≤ 2 ^ 24
      rw [hv, abs_le]; constructor <;> nlinarith only [hq.1, hq.2, hpi.1, hpi.2]

end Mathri.Atan2
