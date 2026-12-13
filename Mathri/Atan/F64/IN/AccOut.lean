/-
The accurate path of the binary64 `acos_in`, as a model on natural numbers: `cr`'s value `V`
(`Mathri.Atan.acosV`), within `2^-130·acos x·F` of `acos x·F`, with the truncating output
`arcOutZ` in place of `arcOut`:

    c = RZ(V/F)      (Mathri.Log2.c64BitsZ on V·2^33 or V·2^34, as arcOut on Mathri.F64.c64Bits)

`acosAccIn_encl`: under the axiom `Mathri.TMD.acos_in_tmd`, `c` is nonzero with no binary64 between
it and `acos x`, and `endsSF c (bits c)` encloses `acos x` (`arcOutZ_encl`, by
`Mathri.Log2.outZ_case` on `T = V·2^66`).
-/
import Mathri.Atan.F64.CR.AccSpec
import Mathri.Atan.F64.CR.LinDec
import Mathri.Log2.F64.IN.AccOut
import Mathri.Atan.F64.IN.TMD

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The word of `±RZ(V/F)` (`s` the sign), for `2^134 ≤ V < 2^192`. -/
def arcOutZ (V : ℕ) (s : Bool) : ℕ :=
  if 2 * aF ≤ V then Mathri.Log2.c64BitsZ (V * 2 ^ 33) s + 2 ^ 52
  else Mathri.Log2.c64BitsZ (V * 2 ^ 34) s

/-- **The output encloses `g`**: if `V` is within `2^-130·f·F` of `f·F`, `2^-50 ≤ f ≤ 3.9`,
`g = ±f`, and no binary64 lies within `2^-119·|g|` of `g`. -/
theorem arcOutZ_encl {V : ℕ} {f g : ℝ} {s : Bool} (hf0 : 1 / 2 ^ 50 ≤ f) (hf1 : f ≤ 39 / 10)
    (hV : |(V : ℝ) - f * 2 ^ 190| ≤ f * 2 ^ 190 / 2 ^ 130)
    (hg : g = (if s then -1 else 1) * f)
    (hax : ∀ y : Binary64, Fin64 y → |g| / 2 ^ 119 < |val y - g|) :
    arcOutZ V s < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (arcOutZ V s) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ V s)) (BitVec.ofNat 64 (arcOutZ V s))).1
        (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ V s)) (BitVec.ofNat 64 (arcOutZ V s))).2 g := by
  have hV' := abs_le.1 hV
  have hlo : 2 ^ 134 ≤ V := by
    have : (2 : ℝ) ^ 134 ≤ V := by linarith only [hV'.1, hf0]
    exact_mod_cast this
  have hhi : V < 2 ^ 192 := by
    have : (V : ℝ) < 2 ^ 192 := by linarith only [hV'.2, hf1]
    exact_mod_cast this
  have h1 : |(if s then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hf : 0 ≤ f := by linarith only [hf0]
  have hga : |g| = f := by rw [hg, abs_mul, h1, one_mul, abs_of_nonneg hf]
  have hzY : |(if s then -1 else 1) * (((V * 2 ^ 66 : ℕ) : ℝ) / 2 ^ 256) - g| ≤ |g| / 2 ^ 119 := by
    rw [hga, hg, ← mul_sub, abs_mul, h1, one_mul]
    have e : ((V * 2 ^ 66 : ℕ) : ℝ) / 2 ^ 256 - f = ((V : ℝ) - f * 2 ^ 190) / 2 ^ 190 := by
      push_cast; field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 190), div_le_iff₀ (by positivity)]
    refine hV.trans (le_of_eq_of_le (by ring : f * 2 ^ 190 / 2 ^ 130 = f * 2 ^ 60) ?_)
    rw [show f / 2 ^ 119 * 2 ^ 190 = f * 2 ^ 71 by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) hf
  unfold arcOutZ
  split_ifs with hb
  · have := Mathri.Log2.outZ_case (T := V * 2 ^ 66) (N := V * 2 ^ 33) (j := 33) (k := 1) (s := s)
      rfl (by norm_num)
      (by rw [show V * 2 ^ 66 = V * 2 ^ 33 * 2 ^ 33 by ring, Nat.mul_div_cancel _ (by positivity)])
      (by norm_num at hlo ⊢; omega) (by norm_num at hhi ⊢; omega) hzY hax
    simpa only [one_mul] using this
  · have := Mathri.Log2.outZ_case (T := V * 2 ^ 66) (N := V * 2 ^ 34) (j := 32) (k := 0) (s := s)
      rfl (by norm_num)
      (by rw [show V * 2 ^ 66 = V * 2 ^ 34 * 2 ^ 32 by ring, Nat.mul_div_cancel _ (by positivity)])
      (by norm_num at hlo ⊢; omega) (by norm_num [aF] at hb ⊢; omega) hzY hax
    simpa only [zero_mul, add_zero] using this

/-! ## The three shapes of the result (`Mathri.Atan.arc_out_id` …, truncating) -/

/-- `V = θ`. -/
theorem arcZ_id {θ : ℕ} {φ g : ℝ} {s : Bool} (hφ0 : 1 / 2 ^ 28 ≤ φ) (hφ1 : φ ≤ π / 4)
    (hθ : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8)
    (hg : g = (if s then -1 else 1) * φ)
    (hax : ∀ y : Binary64, Fin64 y → |g| / 2 ^ 119 < |val y - g|) :
    arcOutZ θ s < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (arcOutZ θ s) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ θ s)) (BitVec.ofNat 64 (arcOutZ θ s))).1
        (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ θ s)) (BitVec.ofNat 64 (arcOutZ θ s))).2 g := by
  have hpi := pi_lt_d2
  exact arcOutZ_encl (le_trans (by norm_num) hφ0) (by linarith only [hφ1, hpi]) (arc_comb_id hφ0 hθ)
    hg hax

/-- `V = P - θ`, `P` within `2` of `c·F`. -/
theorem arcZ_sub {θ P : ℕ} {φ c g : ℝ} {s : Bool} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ π / 4) (hc0 : π / 2 ≤ c)
    (hc1 : c ≤ π) (hθ : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8)
    (hP : |(P : ℝ) - c * 2 ^ 190| ≤ 2) (hg : g = (if s then -1 else 1) * (c - φ))
    (hax : ∀ y : Binary64, Fin64 y → |g| / 2 ^ 119 < |val y - g|) :
    arcOutZ (P - θ) s < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (arcOutZ (P - θ) s) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ (P - θ) s))
          (BitVec.ofNat 64 (arcOutZ (P - θ) s))).1
        (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ (P - θ) s))
          (BitVec.ofNat 64 (arcOutZ (P - θ) s))).2 g := by
  have hpi := pi_lt_d2
  have hpi3 := pi_gt_three
  obtain ⟨hle, hV⟩ := arc_comb_sub hφ1 hc0 hθ hP
  have hle' : θ ≤ P := by exact_mod_cast hle
  rw [← Nat.cast_sub hle'] at hV
  exact arcOutZ_encl (by linarith only [hφ1, hc0, hpi3]) (by linarith only [hc1, hφ0, hpi]) hV hg hax

/-- `V = P + θ`, `P` within `2` of `(π/2)·F`. -/
theorem arcZ_add {θ P : ℕ} {φ g : ℝ} {s : Bool} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ π / 4)
    (hθ : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8)
    (hP : |(P : ℝ) - π / 2 * 2 ^ 190| ≤ 2) (hg : g = (if s then -1 else 1) * (π / 2 + φ))
    (hax : ∀ y : Binary64, Fin64 y → |g| / 2 ^ 119 < |val y - g|) :
    arcOutZ (P + θ) s < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (arcOutZ (P + θ) s) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ (P + θ) s))
          (BitVec.ofNat 64 (arcOutZ (P + θ) s))).1
        (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ (P + θ) s))
          (BitVec.ofNat 64 (arcOutZ (P + θ) s))).2 g := by
  have hpi := pi_lt_d2
  have hpi3 := pi_gt_three
  have hV := arc_comb_add hφ0 le_rfl hθ hP
  rw [← Nat.cast_add] at hV
  exact arcOutZ_encl (by linarith only [hφ0, hpi3]) (by linarith only [hφ1, hpi]) hV hg hax

/-! ## `acos` -/

/-- **The accurate path of `acos_in`** on the word `w`: the word of `RZ(acos x)`. -/
def acosAccIn (D : ArcAccData) (w : ℕ) : ℕ := arcOutZ (acosV D w) false

/-- **The accurate path of `acos_in` encloses `acos x`** (axiom `Mathri.TMD.acos_in_tmd`), for
`2^-55 ≤ |x| < 1`. -/
theorem acosAccIn_encl {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 55 ≤ |val x|) (hhi : |val x| < 1) :
    acosAccIn D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (acosAccIn D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (acosAccIn D (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (acosAccIn D (ExecFloat.Binary.toNatBits x)))).1
        (endsSF (ExecFloat.Binary.ofNatBits (acosAccIn D (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (acosAccIn D (ExecFloat.Binary.toNatBits x)))).2
        (Real.arccos (val x)) := by
  obtain ⟨hA, hsgn, ha1⟩ := arc_word_sin hx hlo hhi
  obtain ⟨hw1, hw2⟩ := arc_word_isq hx
  have hT := Mathri.TMD.acos_in_tmd x hx hhi.le (fun h => by
    rw [h, abs_one] at hhi; exact lt_irrefl _ hhi)
  have hpi := arc_pi hD
  have e1 := arccos_eq_pi_div_two_sub_arcsin |val x|
  unfold acosAccIn acosV arcSinTheta
  split_ifs with hs h h
  · -- `x < 0`, below `RN(1/√2)`: `π/2 + arcsin a`
    obtain ⟨hθ, h0, h2, -⟩ := arcSinTheta_lo hD hA hlo (hw1 h)
    refine arcZ_add (s := false) h0 h2 hθ hpi.1 ?_ hT
    rw [hsgn, hs, ite_eq_left rfl, neg_one_mul, arccos_neg, e1]; simp; ring
  · -- `x < 0`, from `RN(1/√2)` up: `π - arccos a`
    obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    refine arcZ_sub (s := false) (le_trans (by norm_num) h1) h2
      (by linarith only [pi_pos]) le_rfl hθ hpi.2 ?_ hT
    rw [hsgn, hs, ite_eq_left rfl, neg_one_mul, arccos_neg]; simp
  · -- `x ≥ 0`, below `RN(1/√2)`: `π/2 - arcsin a`
    obtain ⟨hθ, h0, h2, -⟩ := arcSinTheta_lo hD hA hlo (hw1 h)
    refine arcZ_sub (s := false) h0 h2 le_rfl (by linarith only [pi_pos]) hθ hpi.1 ?_ hT
    rw [hsgn, ite_eq_right hs, one_mul, e1]; simp
  · -- `x ≥ 0`, from `RN(1/√2)` up: `arccos a`
    obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    refine arcZ_id (s := false) h1 h2 hθ ?_ hT
    rw [hsgn, ite_eq_right hs, one_mul]; simp

end Mathri.Atan
