/-
The imaginary part of the binary64 complex logarithms: `atan2` correctly rounded, times `RN(1/L)`
(`scF`). `scF_close`: within 8 ulp of `θ/L` for a result of `atan2` that is `θ` to within
`4.01·2^-53` of itself and half a subnormal; `at_near64`, `scF_word`: the results of `atan2`, the
argument `1 + x` rounded once.
-/
module

public import Mathri.Complex.Log.F32.Arg
public import Mathri.F64.Err
public import Mathri.Complex.Log.F64.Sum5
import Mathri.Complex.Log.Real
import Mathri.F64.Sign
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.F64 (Fin64 val d64)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- What the word of the scale `1/L`, and that of `600 log 2/L`, have to be for binary64. -/
structure ScaleOK64 (sc : Option Nat) (kw : Nat) (L : ℝ) : Prop where
  lo : 69 / 100 ≤ L
  hi : L ≤ 4
  one : sc = none → L = 1
  near : ∀ c, sc = some c → Rel (d64 c) (1 / L) (3 / 2 * (1 / 2 ^ 53))
  zero : scF sc (d64 0) = ExecFloat.Binary.ofNatBits 0 ∧
    scF sc (d64 0x8000000000000000) = ExecFloat.Binary.ofNatBits 0x8000000000000000
  pole : d64 0x3fe0000000000000 * F64.ninf64 + -d64 kw = F64.ninf64
  shift : Rel (d64 kw) (600 * Real.log 2 / L) (2 * (1 / 2 ^ 53))

theorem ScaleOK64.inv {sc : Option Nat} {kw : Nat} {L : ℝ} (hs : ScaleOK64 sc kw L) :
    0 < L ∧ 0 < 1 / L ∧ 1 / L ≤ 29 / 20 := by
  have hL : 0 < L := by linarith only [hs.lo]
  refine ⟨hL, one_div_pos.2 hL, ?_⟩
  rw [div_le_iff₀ hL]; linarith only [hs.lo]

theorem scF_close {sc : Option Nat} {kw : Nat} {L : ℝ} (hs : ScaleOK64 sc kw L) {r : Binary64}
    {θ : ℝ} (fr : Fin64 r) (h : |val r - θ| ≤ 401 / 100 * (1 / 2 ^ 53) * |θ| + halfSub)
    (h1 : |θ| ≤ 4) : F64.Close64 (scF sc r) (θ / L) 3 := by
  obtain ⟨hL, hi0, hi1⟩ := hs.inv
  have hη : 0 < halfSub := halfSub_facts.1
  have e74 := halfSub_facts.2.2
  cases sc with
  | none =>
    rw [hs.one rfl, div_one]
    refine close64_of_rel (k := 401 / 100 * (1 / 2 ^ 53)) (j := 1) fr (by positivity) zero_le_one
      ?_ (by norm_num)
    change |val r - θ| ≤ _
    rw [e74]; linarith only [h, hη]
  | some c =>
    obtain ⟨fc, vc⟩ := hs.near c rfl
    rw [abs_of_pos hi0] at vc
    have hθ := abs_nonneg θ
    have t0 := mul_nonneg hθ hi0.le
    set i := 1 / L with hi
    have ev : θ / L = θ * i := by rw [hi, mul_one_div]
    have av : |θ * i| = |θ| * i := by rw [abs_mul, abs_of_pos hi0]
    -- the product
    have hc : |val (d64 c)| ≤ (1 + 1 / 2 ^ 52) * i := by
      have := abs_sub_abs_le_abs_sub (val (d64 c)) i
      rw [abs_of_pos hi0] at this
      linarith only [this, vc, hi0]
    have hz : |val r * val (d64 c) - θ * i| ≤
        552 / 100 * (1 / 2 ^ 53) * (|θ| * i) + 3 / 2 * halfSub := by
      have e : val r * val (d64 c) - θ * i = (val r - θ) * val (d64 c) + θ * (val (d64 c) - i) := by
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a1 := mul_le_mul h hc (abs_nonneg _) (by positivity)
      have a2 := mul_le_mul_of_nonneg_left vc hθ
      have a3 := mul_le_mul_of_nonneg_left hi1 hη.le
      linarith only [a1, a2, a3, t0, hη]
    have hz1 : |val r * val (d64 c)| ≤ 2 ^ (1023 : ℤ) := by
      have a := abs_sub_abs_le_abs_sub (val r * val (d64 c)) (θ * i)
      rw [av] at a
      have b := mul_le_mul h1 hi1 hi0.le (by norm_num)
      have c : halfSub ≤ 1 := halfSub_facts.2.1.trans (by norm_num)
      have d : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [a, b, c, d, hz]
    have fz := F64.mul_fin fr fc hz1
    have r1 := rn_err (val r * val (d64 c))
    rw [← F64.mul_val fz] at r1
    rw [ev]
    refine close64_of_rel (k := 654 / 100 * (1 / 2 ^ 53)) (j := 13 / 10) fz (by positivity)
      (by norm_num) ?_ (by norm_num)
    have a := abs_sub_abs_le_abs_sub (val r * val (d64 c)) (θ * i)
    have b := abs_sub_le (val (r * d64 c)) (val r * val (d64 c)) (θ * i)
    rw [e74]
    rw [av] at a ⊢
    change |val (r * d64 c) - _| ≤ _
    linarith only [a, b, hz, r1, t0, hη]

/-! ## The results of `atan2` -/

/-- Off the axes: `atan2(Y, U)` for `U` within `2^-53` of `u`, relatively. -/
theorem at_near64 {a : Binary64 → Binary64 → Binary64} (ha : Atan2.Atan2Spec64CR a)
    {Y U : Binary64} {u : ℝ} (fY : Fin64 Y) (fU : Fin64 U) (hY : val Y ≠ 0) (hu : u ≠ 0)
    (hU : |val U - u| ≤ 1 / 2 ^ 53 * |u|) :
    Fin64 (a Y U) ∧ |val (a Y U) - atan2R (val Y) u| ≤
      401 / 100 * (1 / 2 ^ 53) * |atan2R (val Y) u| + halfSub := by
  obtain ⟨hU0, hp⟩ := atan2R_pert3 hY hu (by positivity) (by norm_num) hU
  obtain ⟨f, v⟩ := ha.1 Y U fY fU hY hU0
  refine ⟨f, ?_⟩
  have r1 := rn_err (atan2R (val Y) (val U))
  rw [← v] at r1
  have b := abs_sub_abs_le_abs_sub (atan2R (val Y) (val U)) (atan2R (val Y) u)
  have c := abs_sub_le (val (a Y U)) (atan2R (val Y) (val U)) (atan2R (val Y) u)
  linarith only [r1, b, c, hp, abs_nonneg (atan2R (val Y) u)]

private theorem sgW_val64 (w : ℕ) (q : ℚ) (θ : ℝ) (hw : F64.decodes w q = true)
    (hw' : F64.decodes (w + 0x8000000000000000) (-q) = true) (hq : |(q : ℝ) - θ| ≤ 1 / 2 ^ 53 * |θ|)
    (s : Bool) : Rel (sgW s w) ((if s then -1 else 1) * θ) (1 / 2 ^ 53) := by
  cases s
  · obtain ⟨f, v⟩ := F64.of_decodes hw
    refine ⟨f, ?_⟩
    simp only [sgW, Bool.false_eq_true, ite_false, one_mul]
    rw [v]; exact hq
  · obtain ⟨f, v⟩ := F64.of_decodes hw'
    refine ⟨f, ?_⟩
    simp only [sgW, ite_true]
    rw [v]; push_cast
    rw [neg_one_mul, abs_neg, show -(q : ℝ) - -θ = -(q - θ) by ring, abs_neg]; exact hq

private theorem pi_near64 (q : ℚ) (k : ℝ) (hk : 0 < k)
    (h : |(q : ℝ) - k * 3.14159265358979323846| ≤ k * (3 / 2 ^ 53)) :
    |(q : ℝ) - k * Real.pi| ≤ 1 / 2 ^ 53 * |k * Real.pi| := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_of_pos (mul_pos hk Real.pi_pos)]
  have h3 := mul_lt_mul_of_pos_left h1 hk
  have h4 := mul_lt_mul_of_pos_left h2 hk
  rw [abs_le] at h ⊢
  norm_num at h h3 h4 ⊢
  constructor <;> linarith only [h.1, h.2, h3, h4, hk]

set_option maxRecDepth 100000 in
/-- The four multiples of `π/4` that `atan2` gives on the axes and at infinity. -/
theorem at_word64 (s : Bool) :
    (∀ w θ, (w = Atan2.a2w64.pi ∧ θ = Real.pi) ∨ (w = Atan2.a2w64.pi2 ∧ θ = Real.pi / 2) ∨
        (w = Atan2.a2w64.pi4 ∧ θ = Real.pi / 4) ∨ (w = Atan2.a2w64.pi34 ∧ θ = 3 * Real.pi / 4) →
      Rel (sgW s w) ((if s then -1 else 1) * θ) (1 / 2 ^ 53)) := by
  rintro w θ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · refine sgW_val64 _ (884279719003555 / 281474976710656) _ (by decide +kernel) (by decide +kernel)
      ?_ s
    have := pi_near64 (884279719003555 / 281474976710656) 1 one_pos (by norm_num [abs_le])
    rwa [one_mul] at this
  · refine sgW_val64 _ (884279719003555 / 562949953421312) _ (by decide +kernel) (by decide +kernel)
      ?_ s
    have := pi_near64 (884279719003555 / 562949953421312) (1 / 2) (by norm_num)
      (by norm_num [abs_le])
    rwa [show 1 / 2 * Real.pi = Real.pi / 2 by ring] at this
  · refine sgW_val64 _ (884279719003555 / 1125899906842624) _ (by decide +kernel)
      (by decide +kernel) ?_ s
    have := pi_near64 (884279719003555 / 1125899906842624) (1 / 4) (by norm_num)
      (by norm_num [abs_le])
    rwa [show 1 / 4 * Real.pi = Real.pi / 4 by ring] at this
  · refine sgW_val64 _ (2652839157010665 / 1125899906842624) _ (by decide +kernel)
      (by decide +kernel) ?_ s
    have := pi_near64 (2652839157010665 / 1125899906842624) (3 / 4) (by norm_num)
      (by norm_num [abs_le])
    rwa [show 3 / 4 * Real.pi = 3 * Real.pi / 4 by ring] at this

/-- The imaginary part for a multiple of `π/4`. -/
theorem scF_word {sc : Option Nat} {kw : Nat} {L : ℝ} (hs : ScaleOK64 sc kw L) (s : Bool) {w : ℕ}
    {θ : ℝ} (h : (w = Atan2.a2w64.pi ∧ θ = Real.pi) ∨ (w = Atan2.a2w64.pi2 ∧ θ = Real.pi / 2) ∨
        (w = Atan2.a2w64.pi4 ∧ θ = Real.pi / 4) ∨ (w = Atan2.a2w64.pi34 ∧ θ = 3 * Real.pi / 4)) :
    F64.Close64 (scF sc (sgW s w)) ((if s then -1 else 1) * (θ / L)) 3 := by
  have f := at_word64 s w θ h
  have hsg : |(if s then (-1 : ℝ) else 1) * θ| ≤ 4 := by
    have h2 := Real.pi_lt_four
    have h3 := Real.pi_pos
    have : |θ| ≤ 4 := by
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rw [abs_le] <;>
        constructor <;> linarith only [h2, h3]
    rw [abs_mul]; cases s <;> simpa using this
  have := scF_close hs f.1 (f.2.trans (by
    have := abs_nonneg ((if s then (-1 : ℝ) else 1) * θ)
    have := halfSub_facts.1
    linarith)) hsg
  rwa [mul_div_assoc] at this

end Mathri.Complex.Log
