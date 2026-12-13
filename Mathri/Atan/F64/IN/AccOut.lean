/-
The accurate paths of the binary64 `acos_in`, `atan_in` and `asin_in`, as models on natural
numbers: `cr`'s value `V` (`Mathri.Atan.acosV`, `atanV`, `asinV`) with the truncating output
`arcOutZ` in place of `arcOut`:

    c = RZ(V/F)      (Mathri.Log2.c64BitsZ on V·2^33 or V·2^34, as arcOut on Mathri.F64.c64Bits)

`V` is within `2^-133·|f|·F` of `|f|·F` (`arc_comb_id133` and the like: `θ` is within `2^-139`,
the bound `2^-130` of `cr` is loose). Under an axiom that no binary64 lies within `2^-k·|f|` of `f`,
`k ≤ 133`, `c` is nonzero with no binary64 between it and `f`, and `endsSF c (bits c)` encloses `f`
(`arcOutZ_encl`, by `Mathri.Log2.outZ_case` on `T = V·2^66`): `acosAccIn_encl` (axiom
`Mathri.TMD.acos_in_tmd`, `k = 119`), `atanAccIn_encl` and `asinAccIn_encl` (`atan_in_tmd`,
`asin_in_tmd`, `k = 132`).
-/
module

public import Mathri.Atan.F64.CR.AccSpec
public import Mathri.Atan.F64.CR.LinDec
public import Mathri.Log2.F64.IN.AccOut
import Mathri.Atan.F64.IN.TMD
import Mathri.Atan.F64.CR.AccSpecErr
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The word of `±RZ(V/F)` (`s` the sign), for `2^134 ≤ V < 2^192`. -/
def arcOutZ (V : ℕ) (s : Bool) : ℕ :=
  if 2 * aF ≤ V then Mathri.Log2.c64BitsZ (V * 2 ^ 33) s + 2 ^ 52
  else Mathri.Log2.c64BitsZ (V * 2 ^ 34) s

/-- **The output encloses `g`**: if `V` is within `2^-n·f·F` of `f·F` (`n ≥ 10`),
`2^-50 ≤ f ≤ 3.9`, `g = ±f`, and no binary64 lies within `2^-k·|g|` of `g` for some `k ≤ n`. -/
private theorem arcOutZ_encl {V : ℕ} {f g : ℝ} {s : Bool} {n k : ℕ} (hkn : k ≤ n) (hn : 10 ≤ n)
    (hf0 : 1 / 2 ^ 50 ≤ f) (hf1 : f ≤ 39 / 10)
    (hV : |(V : ℝ) - f * 2 ^ 190| ≤ f * 2 ^ 190 / 2 ^ n)
    (hg : g = (if s then -1 else 1) * f)
    (hax : ∀ y : Binary64, Fin64 y → |g| / 2 ^ k < |val y - g|) :
    arcOutZ V s < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (arcOutZ V s) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ V s)) (BitVec.ofNat 64 (arcOutZ V s))).1
        (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ V s)) (BitVec.ofNat 64 (arcOutZ V s))).2 g := by
  have hV' := abs_le.1 hV
  have hf : 0 ≤ f := by linarith only [hf0]
  have hF : 0 ≤ f * 2 ^ 190 := mul_nonneg hf (by positivity)
  have hq : f * 2 ^ 190 / 2 ^ n ≤ f * 2 ^ 190 / 2 ^ 10 :=
    div_le_div_of_nonneg_left hF (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  have hlo : 2 ^ 134 ≤ V := by
    have : (2 : ℝ) ^ 134 ≤ V := by linarith only [hV'.1, hq, hf0]
    exact_mod_cast this
  have hhi : V < 2 ^ 192 := by
    have : (V : ℝ) < 2 ^ 192 := by linarith only [hV'.2, hq, hf1]
    exact_mod_cast this
  have h1 : |(if s then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hga : |g| = f := by rw [hg, abs_mul, h1, one_mul, abs_of_nonneg hf]
  have hzY : |(if s then -1 else 1) * (((V * 2 ^ 66 : ℕ) : ℝ) / 2 ^ 256) - g| ≤ |g| / 2 ^ k := by
    rw [hga, hg, ← mul_sub, abs_mul, h1, one_mul]
    have e : ((V * 2 ^ 66 : ℕ) : ℝ) / 2 ^ 256 - f = ((V : ℝ) - f * 2 ^ 190) / 2 ^ 190 := by
      push_cast; field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 190), div_le_iff₀ (by positivity)]
    refine hV.trans (le_of_le_of_eq (div_le_div_of_nonneg_left hF (by positivity)
      (pow_le_pow_right₀ (by norm_num) hkn)) (by ring))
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

/-- `V = θ`, `f = φ ≥ 2^-28`: within `2^-133`. -/
private theorem arc_comb_id133 {θ φ : ℝ} (hφ : 1 / 2 ^ 28 ≤ φ)
    (hθ : |θ - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8) :
    |θ - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 133 := by
  rw [abs_le] at *
  constructor <;> linarith only [hθ.1, hθ.2, hφ]

/-- `V = P - θ`, `f = c - φ`, `c ≥ π/2`, `φ ≤ π/4`: `θ ≤ P` and within `2^-133`. -/
private theorem arc_comb_sub133 {θ φ P c : ℝ} (hφ1 : φ ≤ π / 4) (hc0 : π / 2 ≤ c)
    (hθ : |θ - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8) (hP : |P - c * 2 ^ 190| ≤ 2) :
    θ ≤ P ∧ |(P - θ) - (c - φ) * 2 ^ 190| ≤ (c - φ) * 2 ^ 190 / 2 ^ 133 := by
  have hpi := pi_gt_three
  rw [abs_le] at hθ hP
  refine ⟨by linarith only [hθ.2, hP.1, hφ1, hc0, hpi], ?_⟩
  rw [abs_le]
  constructor <;> linarith only [hθ.1, hθ.2, hP.1, hP.2, hφ1, hc0, hpi]

/-- `V = P + θ`, `f = c + φ`, `c ≥ π/2`, `0 ≤ φ`: within `2^-133`. -/
private theorem arc_comb_add133 {θ φ P c : ℝ} (hφ0 : 0 ≤ φ) (hc0 : π / 2 ≤ c)
    (hθ : |θ - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8) (hP : |P - c * 2 ^ 190| ≤ 2) :
    |(P + θ) - (c + φ) * 2 ^ 190| ≤ (c + φ) * 2 ^ 190 / 2 ^ 133 := by
  have hpi := pi_gt_three
  rw [abs_le] at hθ hP ⊢
  constructor <;> linarith only [hθ.1, hθ.2, hP.1, hP.2, hφ0, hc0, hpi]

/-- `V = θ`. -/
private theorem arcZ_id {θ : ℕ} {φ g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 133) (hφ0 : 1 / 2 ^ 28 ≤ φ)
    (hφ1 : φ ≤ π / 4) (hθ : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8)
    (hg : g = (if s then -1 else 1) * φ)
    (hax : ∀ y : Binary64, Fin64 y → |g| / 2 ^ k < |val y - g|) :
    arcOutZ θ s < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (arcOutZ θ s) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ θ s)) (BitVec.ofNat 64 (arcOutZ θ s))).1
        (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ θ s)) (BitVec.ofNat 64 (arcOutZ θ s))).2 g := by
  have hpi := pi_lt_d2
  exact arcOutZ_encl hk (by norm_num) (le_trans (by norm_num) hφ0) (by linarith only [hφ1, hpi])
    (arc_comb_id133 hφ0 hθ) hg hax

/-- `V = P - θ`, `P` within `2` of `c·F`. -/
private theorem arcZ_sub {θ P : ℕ} {φ c g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 133) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ π / 4) (hc0 : π / 2 ≤ c) (hc1 : c ≤ π)
    (hθ : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8)
    (hP : |(P : ℝ) - c * 2 ^ 190| ≤ 2) (hg : g = (if s then -1 else 1) * (c - φ))
    (hax : ∀ y : Binary64, Fin64 y → |g| / 2 ^ k < |val y - g|) :
    arcOutZ (P - θ) s < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (arcOutZ (P - θ) s) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ (P - θ) s))
          (BitVec.ofNat 64 (arcOutZ (P - θ) s))).1
        (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ (P - θ) s))
          (BitVec.ofNat 64 (arcOutZ (P - θ) s))).2 g := by
  have hpi := pi_lt_d2
  have hpi3 := pi_gt_three
  obtain ⟨hle, hV⟩ := arc_comb_sub133 hφ1 hc0 hθ hP
  have hle' : θ ≤ P := by exact_mod_cast hle
  rw [← Nat.cast_sub hle'] at hV
  exact arcOutZ_encl hk (by norm_num) (by linarith only [hφ1, hc0, hpi3])
    (by linarith only [hc1, hφ0, hpi]) hV hg hax

/-- `V = P + θ`, `P` within `2` of `(π/2)·F`. -/
private theorem arcZ_add {θ P : ℕ} {φ g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 133) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ π / 4) (hθ : |(θ : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8)
    (hP : |(P : ℝ) - π / 2 * 2 ^ 190| ≤ 2) (hg : g = (if s then -1 else 1) * (π / 2 + φ))
    (hax : ∀ y : Binary64, Fin64 y → |g| / 2 ^ k < |val y - g|) :
    arcOutZ (P + θ) s < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (arcOutZ (P + θ) s) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ (P + θ) s))
          (BitVec.ofNat 64 (arcOutZ (P + θ) s))).1
        (endsSF (ExecFloat.Binary.ofNatBits (arcOutZ (P + θ) s))
          (BitVec.ofNat 64 (arcOutZ (P + θ) s))).2 g := by
  have hpi := pi_lt_d2
  have hpi3 := pi_gt_three
  have hV := arc_comb_add133 hφ0 le_rfl hθ hP
  rw [← Nat.cast_add] at hV
  exact arcOutZ_encl hk (by norm_num) (by linarith only [hφ0, hpi3]) (by linarith only [hφ1, hpi])
    hV hg hax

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
    refine arcZ_add (s := false) (by norm_num) h0 h2 hθ hpi.1 ?_ hT
    rw [hsgn, hs, ite_eq_left rfl, neg_one_mul, arccos_neg, e1]; simp; ring
  · -- `x < 0`, from `RN(1/√2)` up: `π - arccos a`
    obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    refine arcZ_sub (s := false) (by norm_num) (le_trans (by norm_num) h1) h2
      (by linarith only [pi_pos]) le_rfl hθ hpi.2 ?_ hT
    rw [hsgn, hs, ite_eq_left rfl, neg_one_mul, arccos_neg]; simp
  · -- `x ≥ 0`, below `RN(1/√2)`: `π/2 - arcsin a`
    obtain ⟨hθ, h0, h2, -⟩ := arcSinTheta_lo hD hA hlo (hw1 h)
    refine arcZ_sub (s := false) (by norm_num) h0 h2 le_rfl (by linarith only [pi_pos]) hθ hpi.1 ?_ hT
    rw [hsgn, ite_eq_right hs, one_mul, e1]; simp
  · -- `x ≥ 0`, from `RN(1/√2)` up: `arccos a`
    obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    refine arcZ_id (s := false) (by norm_num) h1 h2 hθ ?_ hT
    rw [hsgn, ite_eq_right hs, one_mul]; simp

/-! ## `atan` -/

/-- **The accurate path of `atan_in`** on the word `w`: the word of `RZ(atan x)`. -/
def atanAccIn (D : ArcAccData) (w : ℕ) : ℕ := arcOutZ (atanV D w) (arcS w)

/-- **The accurate path of `atan_in` encloses `atan x`** (axiom `Mathri.TMD.atan_in_tmd`), for
`2^-27 ≤ |x| < 2^54`. -/
theorem atanAccIn_encl {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 54) :
    atanAccIn D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (atanAccIn D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (atanAccIn D (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (atanAccIn D (ExecFloat.Binary.toNatBits x)))).1
        (endsSF (ExecFloat.Binary.ofNatBits (atanAccIn D (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (atanAccIn D (ExecFloat.Binary.toNatBits x)))).2
        (Real.arctan (val x)) := by
  obtain ⟨-, hE1, -, hM, hA, hsgn⟩ := arc_word hx (le_trans (by norm_num) hlo)
  obtain ⟨hw1, hw2⟩ := arc_word_one hx
  have hT := Mathri.TMD.atan_in_tmd x hx hlo hhi
  have hapos : 0 < |val x| := lt_of_lt_of_le (by norm_num) hlo
  unfold atanAccIn atanV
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
    exact arcZ_id (by norm_num) (arc_atan_lb hlo) (Mathri.Real.arctan_le_pi_div_four ha1)
      (by linarith only [hθ]) (arc_odd arctan_neg hsgn) hT
  · have ha1 := hw2 h
    obtain ⟨hX, hX2, hY, hYX, ht⟩ := arc_word_big hE1 hM ha1 hhi
    have hi0 : 0 < |val x|⁻¹ := inv_pos.2 hapos
    have hi1 : |val x|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1.le
    have hθ := arc_theta_gen hD hX hX2 hY hYX ht hi0 hi1 (by rw [sub_self, abs_zero]; positivity)
    have e := arctan_inv_of_pos hapos
    refine arcZ_sub (by norm_num) (arctan_nonneg.2 hi0.le) (Mathri.Real.arctan_le_pi_div_four hi1)
      le_rfl (by linarith only [pi_pos]) (by linarith only [hθ]) (arc_pi hD).1 ?_ hT
    rw [arc_odd arctan_neg hsgn, e]; ring

/-! ## `asin` -/

/-- **The accurate path of `asin_in`** on the word `w`: the word of `RZ(asin x)`. -/
def asinAccIn (D : ArcAccData) (w : ℕ) : ℕ := arcOutZ (asinV D w) (arcS w)

/-- **The accurate path of `asin_in` encloses `asin x`** (axiom `Mathri.TMD.asin_in_tmd`), for
`2^-26 ≤ |x| < 1`. -/
theorem asinAccIn_encl {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 26 ≤ |val x|) (hhi : |val x| < 1) :
    asinAccIn D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (asinAccIn D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (asinAccIn D (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (asinAccIn D (ExecFloat.Binary.toNatBits x)))).1
        (endsSF (ExecFloat.Binary.ofNatBits (asinAccIn D (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (asinAccIn D (ExecFloat.Binary.toNatBits x)))).2
        (Real.arcsin (val x)) := by
  obtain ⟨hA, hsgn, ha1⟩ := arc_word_sin hx (le_trans (by norm_num) hlo) hhi
  obtain ⟨hw1, hw2⟩ := arc_word_isq hx
  have hT := Mathri.TMD.asin_in_tmd x hx hlo hhi
  have hg := arc_odd arcsin_neg hsgn
  unfold asinAccIn asinV arcSinTheta
  split_ifs with h
  · obtain ⟨hθ, -, h2, h3⟩ := arcSinTheta_lo hD hA (le_trans (by norm_num) hlo) (hw1 h)
    exact arcZ_id (by norm_num) (h3 (le_trans (by norm_num) hlo)) h2 hθ hg hT
  · obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    refine arcZ_sub (by norm_num) (le_trans (by norm_num) h1) h2 le_rfl
      (by linarith only [pi_pos]) hθ (arc_pi hD).1 ?_ hT
    rw [hg, arccos_eq_pi_div_two_sub_arcsin]; ring

end Mathri.Atan
