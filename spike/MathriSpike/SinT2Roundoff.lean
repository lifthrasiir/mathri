/-
Phase 0.5, item 2: roundoff of an f32 T2 sin kernel (mod π, degree 7, FMA Horner).

    r2 = r * r
    p  = fma(r2, c7, c5)
    p  = fma(r2, p,  c3)
    r3 = r2 * r
    y  = fma(r3, p, r)          -- y ≈ r + r³(c3 + c5 r² + c7 r⁴)

Coefficients: relative-error Remez on [-π/2, π/2] (`tools/remez_sin_odd.py 1.5707963 3 f32`),
rounded to nearest binary32.
-/
import FloatLib
import FloatLib.Tactic.Roundoff
import FloatLib.Tactic.Interval
import MathriSpike.SinT2Approx

namespace MathriSpike.SinT2

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

def c3 : Binary32 := .ofNatBits 0xBE2AA889
def c5 : Binary32 := .ofNatBits 0x3C083899
def c7 : Binary32 := .ofNatBits 0xB9426DE7

/-- The kernel exactly as the C code would compute it (`-ffp-contract=off`, explicit `fmaf`). -/
def kernelWith (c3 c5 c7 r : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (r * r * r)
    (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma (r * r) c7 c5) c3) r

roundoff closed theorem kernel_closed :=
  fun (c3 c5 c7 r : Binary32) => ExecFloat.Binary.toReal (kernelWith c3 c5 c7 r)

roundoff mixed theorem kernel_mixed :=
  fun (c3 c5 c7 r : Binary32) => ExecFloat.Binary.toReal (kernelWith c3 c5 c7 r)


def kernel (r : Binary32) : Binary32 := kernelWith c3 c5 c7 r

theorem c3_val : ExecFloat.Binary.toReal c3 = ((-11184265 / 67108864 : ℚ) : ℝ) :=
  ExecFloat.Binary.toReal_of_toRat?_eq_some (by decide +kernel)
theorem c5_val : ExecFloat.Binary.toReal c5 = ((8927385 / 1073741824 : ℚ) : ℝ) :=
  ExecFloat.Binary.toReal_of_toRat?_eq_some (by decide +kernel)
theorem c7_val : ExecFloat.Binary.toReal c7 = ((-12742119 / 68719476736 : ℚ) : ℝ) :=
  ExecFloat.Binary.toReal_of_toRat?_eq_some (by decide +kernel)

roundoff mixed theorem inner_mixed :=
  fun (c5 c7 r : Binary32) => ExecFloat.Binary.toReal (ExecFloat.Binary.fma (r * r) c7 c5)
roundoff mixed theorem middle_mixed :=
  fun (c3 c5 c7 r : Binary32) => ExecFloat.Binary.toReal
    (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma (r * r) c7 c5) c3)
roundoff mixed theorem cube_mixed :=
  fun (r : Binary32) => ExecFloat.Binary.toReal (r * r * r)
roundoff mixed theorem square_mixed :=
  fun (r : Binary32) => ExecFloat.Binary.toReal (r * r)

theorem posMax32 : (Model.posMaxFinite FloatFormat.binary32).toReal = (16777215 : ℝ) * 2 ^ (104 : ℤ) :=
  Model.toReal_posMaxFinite_of_eq .binary32 (by decide) (by decide)

theorem f3 : ExecFloat.Binary.isFinite c3 = true := by decide +kernel
theorem f5 : ExecFloat.Binary.isFinite c5 = true := by decide +kernel
theorem f7 : ExecFloat.Binary.isFinite c7 = true := by decide +kernel

/-- Normalize a generated statement: decode the coefficients and the binary32 constants. -/
macro "norm32" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| (
  simp only [c3_val, c5_val, c7_val, Model.unitRoundoffAt_eq, Model.underflowErrorAt_eq,
    f3, f5, f7, true_and] $[$loc]?;
  norm_num only [FloatFormat.minSubnormalExponent, FloatFormat.minNormalExponent,
    FloatFormat.Encoding.defaultBias, FloatFormat.ieeeBias, FloatFormat.binary32] $[$loc]?))

/-- Range premises of a generated theorem: every real condition is far below `Ω`. -/
macro "range32" : tactic => `(tactic| (
  have hΩ : (100 : ℝ) ≤ (Model.posMaxFinite FloatFormat.binary32).toReal := by
    rw [posMax32]; norm_num
  repeat' apply And.intro
  all_goals first | done | assumption | (refine le_trans ?_ hΩ; interval (depth := 0))))

/-- Box bound on a computed intermediate, from its mixed theorem: `|y| ≤ (1+r)|y₀| + a`. -/
theorem abs_le_of_mixed {y y₀ r a c : ℝ} (h : MixedError y y₀ r a) (hc : (1 + r) * |y₀| + a ≤ c) :
    |y| ≤ c := by
  have := h.bound
  have := abs_sub_abs_le_abs_sub y y₀
  nlinarith [abs_nonneg y₀]

set_option maxRecDepth 10000 in
/-- The facts about the computation that the numeric bound needs, all from real range
conditions on `x = toReal r`. -/
theorem facts (r : Binary32) (hr : ExecFloat.Binary.isFinite r = true)
    (hx : ExecFloat.Binary.toReal r ∈ Set.Icc (-1.5708 : ℝ) 1.5708) :
    (ExecFloat.Binary.isFinite (kernelWith c3 c5 c7 r) = true ∧
      (r * r * r).isFinite = true ∧
      ExecFloat.Binary.isFinite (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma (r * r) c7 c5) c3) = true ∧
      ExecFloat.Binary.isFinite (ExecFloat.Binary.fma (r * r) c7 c5) = true) ∧
    |ExecFloat.Binary.toReal (r * r)| ≤ 3 ∧ |ExecFloat.Binary.toReal (r * r * r)| ≤ 4 ∧
    |ExecFloat.Binary.toReal (ExecFloat.Binary.fma (r * r) c7 c5)| ≤ 1 ∧
    |ExecFloat.Binary.toReal (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma (r * r) c7 c5) c3)| ≤ 1 := by
  generalize hxr : ExecFloat.Binary.toReal r = x at hx
  have hk := kernel_mixed c3 c5 c7 r
  have hm := middle_mixed c3 c5 c7 r
  have hi := inner_mixed c5 c7 r
  have hc := cube_mixed r
  have hs := square_mixed r
  norm32 at hk hm hi hc hs
  simp only [hxr, hr, true_and] at hk hm hi hc hs
  obtain ⟨fk, -⟩ := hk (by range32)
  obtain ⟨fm, em⟩ := hm (by range32)
  obtain ⟨fi, ei⟩ := hi (by range32)
  obtain ⟨fc, ec⟩ := hc (by range32)
  obtain ⟨-, es⟩ := hs (by range32)
  refine ⟨⟨fk, fc, fm, fi⟩, abs_le_of_mixed es ?_, abs_le_of_mixed ec ?_, abs_le_of_mixed ei ?_,
    abs_le_of_mixed em ?_⟩ <;> interval (depth := 0)

/-- **Item 2.** Rounding error of the binary32 kernel against its real polynomial `P`
(`SinT2Approx.P`), for `2^-60 ≤ |x| ≤ 1.5708`: at most `4u·|x|`, `u = 2^-24`. -/
theorem roundoff_error (r : Binary32) (hr : ExecFloat.Binary.isFinite r = true)
    (hx : |ExecFloat.Binary.toReal r| ≤ 1.5708) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |ExecFloat.Binary.toReal r|) :
    |ExecFloat.Binary.toReal (kernel r) - P (ExecFloat.Binary.toReal r)| ≤
      4 / 2 ^ 24 * |ExecFloat.Binary.toReal r| := by
  have hx' : ExecFloat.Binary.toReal r ∈ Set.Icc (-1.5708 : ℝ) 1.5708 := abs_le.mp hx
  obtain ⟨fin, b2, b3, bi, bm⟩ := facts r hr hx'
  have hc := kernel_closed c3 c5 c7 r fin
  norm32 at hc
  rw [abs_le] at b2 b3 bi bm
  unfold kernel
  generalize ExecFloat.Binary.toReal (kernelWith c3 c5 c7 r) = y at hc ⊢
  generalize ExecFloat.Binary.toReal (r * r) = s2 at hc b2
  generalize ExecFloat.Binary.toReal (r * r * r) = s3 at hc b3
  generalize ExecFloat.Binary.toReal (ExecFloat.Binary.fma (r * r) c7 c5) = si at hc bi
  generalize ExecFloat.Binary.toReal
    (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma (r * r) c7 c5) c3) = sm at hc bm
  generalize ExecFloat.Binary.toReal r = x at hc hx hlo ⊢
  have hP : P x = x * x * x * (x * x * (x * x * -(12742119 / 68719476736) + 8927385 / 1073741824) +
      -(11184265 / 67108864)) + x := by
    simp [P, C, Finset.sum_range_succ]; ring
  rw [hP]
  refine hc.trans ?_
  have b2' : s2 ∈ Set.Icc (-3 : ℝ) 3 := b2
  have b3' : s3 ∈ Set.Icc (-4 : ℝ) 4 := b3
  have bi' : si ∈ Set.Icc (-1 : ℝ) 1 := bi
  have bm' : sm ∈ Set.Icc (-1 : ℝ) 1 := bm
  -- the budget is `main + underflow`: split it so that only `x` is ever subdivided
  refine (add_le_add (?_ : _ ≤ 3.99 / 2 ^ 24 * |x|) (?_ : _ ≤ 0.01 / 2 ^ 24 * |x|)).trans
    (by linarith [abs_nonneg x])
  all_goals
    rcases le_or_gt 0 x with h0 | h0
    · have : x ∈ Set.Icc ((2 : ℝ) ^ (-60 : ℤ)) 1.5708 :=
        ⟨by rwa [abs_of_nonneg h0] at hlo, by linarith [(abs_le.mp hx).2]⟩
      clear hx hlo hc h0 b2 b3 bi bm
      interval (depth := 80) (precision := 200)
    · have : x ∈ Set.Icc (-1.5708 : ℝ) (-(2 : ℝ) ^ (-60 : ℤ)) :=
        ⟨by linarith [(abs_le.mp hx).1], by rw [abs_of_neg h0] at hlo; linarith⟩
      clear hx hlo hc h0 b2 b3 bi bm
      interval (depth := 80) (precision := 200)

/-- End to end: approximation (`SinT2Approx.approx_error`) plus rounding (`roundoff_error`).
`1.3e-6 ≈ 2^-19.55`, i.e. `≈ 22u·|x|`. -/
theorem total_error (r : Binary32) (hr : ExecFloat.Binary.isFinite r = true)
    (hx : |ExecFloat.Binary.toReal r| ≤ Real.pi / 2)
    (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |ExecFloat.Binary.toReal r|) :
    |ExecFloat.Binary.toReal (kernel r) - Real.sin (ExecFloat.Binary.toReal r)| ≤
      1.3e-6 * |ExecFloat.Binary.toReal r| := by
  have h1 := roundoff_error r hr (by linarith [Real.pi_lt_d4]) hlo
  have h2 := approx_error _ hx
  calc _ ≤ |ExecFloat.Binary.toReal (kernel r) - P (ExecFloat.Binary.toReal r)| +
        |P (ExecFloat.Binary.toReal r) - Real.sin (ExecFloat.Binary.toReal r)| := abs_sub_le _ _ _
    _ ≤ _ := by nlinarith [abs_nonneg (ExecFloat.Binary.toReal r)]

end MathriSpike.SinT2

#print axioms MathriSpike.SinT2.roundoff_error
#print axioms MathriSpike.SinT2.total_error
