/-
What the three binary32 kernels (`atanKerF`, `asinKerF`, `acosKerF`) share: the binary64 value of
`|x|` from its word, the constants `RN(π/2)` and `RN(π)`, the core on any `q ∈ [0, 1]`, and the
margin `atB` of the axioms.
-/
module

public import Mathri.Atan.F32.Core
public import Mathri.Atan.F32.OutErr
public import Mathri.Atan.F32.Fn
public import Mathri.F64.Cvt
public import Mathri.F32.Bits
public import Mathri.Sin.F32.Fn

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ofW of_decodes wordOf word_abs_toNat)

/-- The margin of the axioms: every kernel is within `12·2^-53` of its function, relatively. -/
noncomputable def atB (F : ℝ) : ℝ := 12 / 2 ^ 53 * F

/-- The binary32 of the word of `x` with the sign bit cleared is `|x|`. -/
theorem ofNatBits_abs32 (x : Binary32) :
    (ExecFloat.Binary.ofNatBits (wordOf x &&& 0x7fffffff#32).toNat : Binary32) =
      ExecFloat.Binary.abs x := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [word_abs_toNat _ hw, ← F32.toNatBits_abs32, ExecFloat.Binary.ofNatBits_toNatBits]

/-- `a = |x|` in binary64. -/
theorem ofW_spec {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (ofW (wordOf x &&& 0x7fffffff#32)) ∧
      val (ofW (wordOf x &&& 0x7fffffff#32)) = |F32.val x| := by
  unfold ofW; rw [ofNatBits_abs32]
  obtain ⟨f, v⟩ := ext_spec (F32.abs_fin hx)
  exact ⟨f, v.trans (F32.val_abs hx)⟩

theorem wPI2_spec : Fin64 (f64w wPI2) ∧ |val (f64w wPI2) - Real.pi / 2| ≤ Real.pi / 2 / 2 ^ 54 := by
  obtain ⟨f, v⟩ := of_decodes (w := wPI2) (q := 7074237752028440 / 4503599627370496)
    (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [v]; push_cast
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem wPI_spec : Fin64 (f64w wPI) ∧ |val (f64w wPI) - Real.pi| ≤ Real.pi / 2 ^ 54 := by
  obtain ⟨f, v⟩ := of_decodes (w := wPI) (q := 7074237752028440 / 2251799813685248)
    (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [v]; push_cast
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- **The core on any `q ∈ [0, 1]`** that is `0` or not too small. -/
theorem atK_q {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) {q : Binary64}
    (hq : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1) (hη : val q = 0 ∨ η ≤ val q / 2 ^ 800) :
    Fin64 (atKF W q) ∧ |val (atKF W q) - Real.arctan (val q)| ≤ 7 * u * Real.arctan (val q) := by
  rcases hη with hz | hη
  · obtain ⟨f, v⟩ := atK_zero hI hq hz
    refine ⟨f, ?_⟩
    rw [v, hz, Real.arctan_zero]; simp
  · have hpos : 0 < val q := by
      rcases eq_or_lt_of_le h0 with h | h
      · rw [← h, zero_div] at hη; exact absurd hη (not_le.2 (by unfold η; positivity))
      · exact h
    exact atK_spec hI hq hpos h1 hη

end Mathri.Atan
