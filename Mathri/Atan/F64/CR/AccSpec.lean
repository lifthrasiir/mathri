/-
**The accurate path of the correctly rounded binary64 `atan`, `asin` and `acos` rounds right**
(axioms `Mathri.TMD.atan_tmd`, `asin_tmd`, `acos_tmd`): on a finite `x` of the path's domain, the
word `atanAcc D w` (`asinAcc`, `acosAcc`) on the word `w` of `x` is that of `RN(f x)`, for data `D`
that passes `ArcAccInst`.

With `a = |x|` and `φ` the angle of the branch (`arctan a` or `arctan (1/a)` for `atan`,
`arcsin a` or `arccos a` for `asin` and `acos`, `0 ≤ φ ≤ π/4`), `θ` is within `2^-139·φ·F + 8` of
`φ·F`; the result `V = θ`, `PI2 - θ`, `PI2 + θ` or `2·PI2 - θ` is then within `2^-130·f·F` of
`f·F` for `f = ±f x` (`arc_out_id`, `arc_out_sub`, `arc_out_add`), well inside the axioms'
`2^-122` and `2^-117`.
-/
module

public import Mathri.Atan.F64.CR.AccOut
public import Mathri.Atan.F64.CR.AccSpecSin
import Mathri.Atan.F64.CR.TMD
import Mathri.Atan.F64.CR.AccSpecErr
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The three shapes of the result -/

/-- `V = θ`. -/
theorem arc_out_id {θ : ℕ} {φ g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 130) (hφ0 : 1 / 2 ^ 28 ≤ φ)
    (hφ1 : φ ≤ π / 4) (hθ : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8)
    (hg : g = (if s then -1 else 1) * φ)
    (hT : Model.roundAt fmt (g - |g| / 2 ^ k) = Model.roundAt fmt (g + |g| / 2 ^ k)) :
    Fin64 (ExecFloat.Binary.ofNatBits (arcOut θ s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (arcOut θ s) : Binary64) = Model.roundAt fmt g := by
  have hpi := pi_lt_d2
  exact arcOut_round hk (le_trans (by norm_num) hφ0) (by linarith only [hφ1, hpi]) (arc_comb_id hφ0 hθ) hg hT

/-- `V = P - θ`, `P` within `2` of `c·F`. -/
private theorem arc_out_sub {θ P : ℕ} {φ c g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 130) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ π / 4) (hc0 : π / 2 ≤ c) (hc1 : c ≤ π)
    (hθ : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8) (hP : |(P : ℝ) - c * 2 ^ 190| ≤ 2)
    (hg : g = (if s then -1 else 1) * (c - φ))
    (hT : Model.roundAt fmt (g - |g| / 2 ^ k) = Model.roundAt fmt (g + |g| / 2 ^ k)) :
    Fin64 (ExecFloat.Binary.ofNatBits (arcOut (P - θ) s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (arcOut (P - θ) s) : Binary64) = Model.roundAt fmt g := by
  have hpi := pi_lt_d2
  have hpi3 := pi_gt_three
  obtain ⟨hle, hV⟩ := arc_comb_sub hφ1 hc0 hθ hP
  have hle' : θ ≤ P := by exact_mod_cast hle
  rw [← Nat.cast_sub hle'] at hV
  exact arcOut_round hk (by linarith only [hφ1, hc0, hpi3]) (by linarith only [hc1, hφ0, hpi]) hV hg hT

/-- `V = P + θ`, `P` within `2` of `(π/2)·F`. -/
private theorem arc_out_add {θ P : ℕ} {φ g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 130) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ π / 4) (hθ : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8)
    (hP : |(P : ℝ) - π / 2 * 2 ^ 190| ≤ 2) (hg : g = (if s then -1 else 1) * (π / 2 + φ))
    (hT : Model.roundAt fmt (g - |g| / 2 ^ k) = Model.roundAt fmt (g + |g| / 2 ^ k)) :
    Fin64 (ExecFloat.Binary.ofNatBits (arcOut (P + θ) s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (arcOut (P + θ) s) : Binary64) = Model.roundAt fmt g := by
  have hpi := pi_lt_d2
  have hpi3 := pi_gt_three
  have hV := arc_comb_add hφ0 le_rfl hθ hP
  rw [← Nat.cast_add] at hV
  exact arcOut_round hk (by linarith only [hφ0, hpi3]) (by linarith only [hφ1, hpi]) hV hg hT

/-- `PI2` and `2·PI2` within `2` of `(π/2)·F` and `π·F`. -/
theorem arc_pi {D : ArcAccData} (hD : ArcAccInst D) :
    |(D.PI2 : ℝ) - π / 2 * 2 ^ 190| ≤ 2 ∧ |((2 * D.PI2 : ℕ) : ℝ) - π * 2 ^ 190| ≤ 2 := by
  have h := abs_le.1 hD.pi
  push_cast
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h.1, h.2]

/-- An odd `g` on `x = ±a`. -/
theorem arc_odd {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {v a : ℝ} {s : Bool}
    (h : v = (if s then -1 else 1) * a) : g v = (if s then -1 else 1) * g a := by
  cases s <;> simp_all

/-- The input of `asin` and `acos`: decoded, with `a ≤ 1 - 2^-53`. -/
theorem arc_word_sin {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 55 ≤ |val x|) (hhi : |val x| < 1) :
    (arcA (ExecFloat.Binary.toNatBits x) : ℝ) = |val x| * 2 ^ 190 ∧
      val x = (if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * |val x| ∧
      |val x| ≤ 1 - 1 / 2 ^ 53 := by
  obtain ⟨hn, -, -, -, hA, hsgn⟩ := arc_word hx hlo
  exact ⟨hA, hsgn, arc_word_lt1 hx hhi hn⟩

/-! ## `atan` -/

/-- **`atan`, accurate path** (axiom `Mathri.TMD.atan_tmd`): for `2^-27 ≤ |x| < 2^54`, the word
`atanAcc D w` is that of `RN(atan x)`. -/
theorem atanAcc_spec {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 54) :
    Fin64 (ExecFloat.Binary.ofNatBits (atanAcc D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (atanAcc D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.arctan (val x)) := by
  obtain ⟨-, hE1, -, hM, hA, hsgn⟩ := arc_word hx (le_trans (by norm_num) hlo)
  obtain ⟨hw1, hw2⟩ := arc_word_one hx
  have hT := Mathri.TMD.atan_tmd x hx trivial
  have hapos : 0 < |val x| := lt_of_lt_of_le (by norm_num) hlo
  unfold atanAcc
  split_ifs with h
  · have ha1 := hw1 h
    have hA0 : 0 < arcA (ExecFloat.Binary.toNatBits x) := by
      have : (0 : ℝ) < arcA (ExecFloat.Binary.toNatBits x) := by rw [hA]; positivity
      exact_mod_cast this
    have hAF : arcA (ExecFloat.Binary.toNatBits x) ≤ aF := by
      have : (arcA (ExecFloat.Binary.toNatBits x) : ℝ) ≤ 2 ^ 190 := by rw [hA]; nlinarith only [ha1]
      unfold aF; exact_mod_cast this
    have ht : (arcA (ExecFloat.Binary.toNatBits x) : ℝ) / (aF : ℕ) = |val x| := by
      rw [hA]; push_cast; field_simp
    have hθ := arc_theta_gen hD le_rfl (by unfold aF; norm_num) hA0 hAF ht hapos ha1
      (by rw [sub_self, abs_zero]; positivity)
    exact arc_out_id (by norm_num) (arc_atan_lb hlo) (Mathri.Real.arctan_le_pi_div_four ha1)
      (by linarith only [hθ]) (arc_odd arctan_neg hsgn) hT
  · have ha1 := hw2 h
    obtain ⟨hX, hX2, hY, hYX, ht⟩ := arc_word_big hE1 hM ha1 hhi
    have hi0 : 0 < |val x|⁻¹ := inv_pos.2 hapos
    have hi1 : |val x|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1.le
    have hθ := arc_theta_gen hD hX hX2 hY hYX ht hi0 hi1 (by rw [sub_self, abs_zero]; positivity)
    have e := arctan_inv_of_pos hapos
    refine arc_out_sub (by norm_num) (arctan_nonneg.2 hi0.le) (Mathri.Real.arctan_le_pi_div_four hi1)
      le_rfl (by linarith only [pi_pos]) (by linarith only [hθ]) (arc_pi hD).1 ?_ hT
    rw [arc_odd arctan_neg hsgn, e]; ring

/-! ## `asin` -/

/-- **`asin`, accurate path** (axiom `Mathri.TMD.asin_tmd`): for `2^-26 ≤ |x| < 1`, the word
`asinAcc D w` is that of `RN(asin x)`. -/
theorem asinAcc_spec {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 26 ≤ |val x|) (hhi : |val x| < 1) :
    Fin64 (ExecFloat.Binary.ofNatBits (asinAcc D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (asinAcc D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.arcsin (val x)) := by
  obtain ⟨hA, hsgn, ha1⟩ := arc_word_sin hx (le_trans (by norm_num) hlo) hhi
  obtain ⟨hw1, hw2⟩ := arc_word_isq hx
  have hT := Mathri.TMD.asin_tmd x hx hhi.le
  have hg := arc_odd arcsin_neg hsgn
  unfold asinAcc arcSinTheta
  split_ifs with h
  · obtain ⟨hθ, -, h2, h3⟩ := arcSinTheta_lo hD hA (le_trans (by norm_num) hlo) (hw1 h)
    exact arc_out_id (by norm_num) (h3 (le_trans (by norm_num) hlo)) h2 hθ hg hT
  · obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    refine arc_out_sub (by norm_num) (le_trans (by norm_num) h1) h2 le_rfl
      (by linarith only [pi_pos]) hθ (arc_pi hD).1 ?_ hT
    rw [hg, arccos_eq_pi_div_two_sub_arcsin]; ring

/-! ## `acos` -/

/-- **`acos`, accurate path** (axiom `Mathri.TMD.acos_tmd`): for `2^-55 ≤ |x| < 1`, the word
`acosAcc D w` is that of `RN(acos x)`. -/
theorem acosAcc_spec {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 55 ≤ |val x|) (hhi : |val x| < 1) :
    Fin64 (ExecFloat.Binary.ofNatBits (acosAcc D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (acosAcc D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.arccos (val x)) := by
  obtain ⟨hA, hsgn, ha1⟩ := arc_word_sin hx hlo hhi
  obtain ⟨hw1, hw2⟩ := arc_word_isq hx
  have hT := Mathri.TMD.acos_tmd x hx hhi.le
  have hpi := arc_pi hD
  have e1 := arccos_eq_pi_div_two_sub_arcsin |val x|
  unfold acosAcc arcSinTheta
  split_ifs with hs h h
  · -- `x < 0`, below `RN(1/√2)`: `π/2 + arcsin a`
    obtain ⟨hθ, h0, h2, -⟩ := arcSinTheta_lo hD hA hlo (hw1 h)
    refine arc_out_add (s := false) (by norm_num) h0 h2 hθ hpi.1 ?_ hT
    rw [hsgn, hs, ite_eq_left rfl, neg_one_mul, arccos_neg, e1]; simp; ring
  · -- `x < 0`, from `RN(1/√2)` up: `π - arccos a`
    obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    refine arc_out_sub (s := false) (by norm_num) (le_trans (by norm_num) h1) h2
      (by linarith only [pi_pos]) le_rfl hθ hpi.2 ?_ hT
    rw [hsgn, hs, ite_eq_left rfl, neg_one_mul, arccos_neg]; simp
  · -- `x ≥ 0`, below `RN(1/√2)`: `π/2 - arcsin a`
    obtain ⟨hθ, h0, h2, -⟩ := arcSinTheta_lo hD hA hlo (hw1 h)
    refine arc_out_sub (s := false) (by norm_num) h0 h2 le_rfl (by linarith only [pi_pos]) hθ hpi.1 ?_ hT
    rw [hsgn, ite_eq_right hs, one_mul, e1]; simp
  · -- `x ≥ 0`, from `RN(1/√2)` up: `arccos a`
    obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    refine arc_out_id (s := false) (by norm_num) h1 h2 hθ ?_ hT
    rw [hsgn, ite_eq_right hs, one_mul]; simp

end Mathri.Atan

