/-
The imaginary part of the binary32 complex logarithms, in binary64: `atan2` correctly rounded, times
`RN(1/L)`, rounded once to binary32. `imF_close`: within 1 ulp of `θ/L` for a result of `atan2` that
is `θ` to within `2^-40` of itself; `at_rel`, `at_word`: the results of `atan2`.
-/
module

public import Mathri.Complex.Log.Spec
public import Mathri.Complex.Err
public import Mathri.Atan2.Spec
import Mathri.Complex.Log.Real
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.F64 (Fin64 val d64 rndF extF)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- A real between `2^-500` and `2^500` is far inside the normal range. -/
theorem nml_of {v : ℝ} (h0 : 1 / 2 ^ 500 ≤ |v|) (h1 : |v| ≤ 2 ^ 500) : Nml v :=
  ⟨le_trans (by norm_num) h0, h1.trans (by norm_num)⟩

/-! ## The scale `1/L` -/

/-- The scale: `1/L` as a binary64 word, `none` for `L = 1`. -/
def scF (sc : Option Nat) (v : Binary64) : Binary64 :=
  match sc with
  | none => v
  | some c => v * d64 c

/-- `scF` as an expression. -/
def scE {Γ : List Ty} (sc : Option Nat) (e : Exp Γ .f64) : Exp Γ .f64 :=
  match sc with
  | none => e
  | some c => .mul64 e (.f64 c)

theorem scE_eval {Γ : List Ty} (sc : Option Nat) (e : Exp Γ .f64) (ρ : Env Γ) :
    (scE sc e).eval ρ = scF sc (e.eval ρ) := by cases sc <;> rfl

/-- What the word of the scale has to be. -/
structure ScaleOK (sc : Option Nat) (L : ℝ) : Prop where
  lo : 1 / 2 ≤ L
  hi : L ≤ 4
  one : sc = none → L = 1
  near : ∀ c, sc = some c → Rel (d64 c) (1 / L) (2 ^ (-28 : ℤ))
  zero : rndF (scF sc (d64 0)) = ExecFloat.Binary.ofNatBits 0 ∧
    rndF (scF sc (d64 0x8000000000000000)) = ExecFloat.Binary.ofNatBits 0x80000000

/-- The imaginary part from the `atan2` of the parts. -/
def imF (sc : Option Nat) (r : Binary64) : Binary32 := rndF (scF sc r)

theorem imF_close {sc : Option Nat} {L : ℝ} (hs : ScaleOK sc L) {r : Binary64} {θ : ℝ}
    (h : Rel r θ (2 ^ (-40 : ℤ))) (h0 : 1 / 2 ^ 400 ≤ |θ|) (h1 : |θ| ≤ 4) :
    Close32 (imF sc r) (θ / L) 0 := by
  have hL : 0 < L := by linarith only [hs.lo]
  unfold imF
  cases sc with
  | none => rw [hs.one rfl, div_one]; exact h.close32 (by norm_num)
  | some c =>
    have hva : |θ * (1 / L)| = |θ| / L := by
      rw [abs_mul, abs_of_pos (one_div_pos.2 hL), mul_one_div]
    have hn : Nml (θ * (1 / L)) := by
      refine nml_of ?_ ?_ <;> rw [hva]
      · rw [le_div_iff₀ hL]
        have a : (1 : ℝ) / 2 ^ 500 * 4 ≤ 1 / 2 ^ 400 := by norm_num
        have b := mul_le_mul_of_nonneg_left hs.hi (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 500)
        linarith only [a, b, h0]
      · have : |θ| / L ≤ 8 := by rw [div_le_iff₀ hL]; linarith only [h1, hs.lo]
        exact this.trans (by norm_num)
    rw [← mul_one_div]
    exact (h.mul (l := 2 ^ (-26 : ℤ)) (hs.near c rfl) (by norm_num) (by norm_num) (.inr hn)
      (by norm_num)).close32 le_rfl

/-! ## The results of `atan2` -/

/-- Off the axes: `atan2` to within `2^-53` of itself. -/
theorem at_rel {a : Binary64 → Binary64 → Binary64} (ha : Atan2.Atan2Spec64CR a) {Y U : Binary64}
    (fY : Fin64 Y) (fU : Fin64 U) (hY : val Y ≠ 0) (hU : val U ≠ 0)
    (h1 : 1 / 2 ^ 149 ≤ |val Y|) (h2 : |val U| ≤ 2 ^ 130) :
    1 / 2 ^ 300 ≤ |atan2R (val Y) (val U)| ∧
      Rel (a Y U) (atan2R (val Y) (val U)) (2 ^ (-53 : ℤ)) := by
  have hl := atan2R_lower (m := 1 / 2 ^ 279) hY hU (by positivity) (by norm_num) (by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 279)
    refine this.trans (le_trans (le_of_eq ?_) h1); norm_num)
  exact ⟨le_trans (by norm_num) hl, .of_rn (ha.1 Y U fY fU hY hU) (.inr (le_trans (by norm_num) hl))⟩

/-- The word `w`, with the sign bit for `s`. -/
def sgW (s : Bool) (w : ℕ) : Binary64 :=
  ExecFloat.Binary.ofNatBits (if s then w + 0x8000000000000000 else w)

private theorem sgW_val (w : ℕ) (q : ℚ) (θ : ℝ) (hw : F64.decodes w q = true)
    (hw' : F64.decodes (w + 0x8000000000000000) (-q) = true) (hq : |(q : ℝ) - θ| ≤ 1 / 2 ^ 40 * |θ|)
    (s : Bool) :
    Rel (sgW s w) ((if s then -1 else 1) * θ) (2 ^ (-40 : ℤ)) := by
  rw [show (1 : ℝ) / 2 ^ 40 = 2 ^ (-40 : ℤ) by norm_num] at hq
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

private theorem pi_near (q : ℚ) (k : ℝ) (hk : 0 < k)
    (h : |(q : ℝ) - k * 3.14159265358979323846| ≤ k / 2 ^ 41) :
    |(q : ℝ) - k * Real.pi| ≤ 1 / 2 ^ 40 * |k * Real.pi| := by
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
theorem at_word (s : Bool) :
    (∀ w θ, (w = Atan2.a2w64.pi ∧ θ = Real.pi) ∨ (w = Atan2.a2w64.pi2 ∧ θ = Real.pi / 2) ∨
        (w = Atan2.a2w64.pi4 ∧ θ = Real.pi / 4) ∨ (w = Atan2.a2w64.pi34 ∧ θ = 3 * Real.pi / 4) →
      Rel (sgW s w) ((if s then -1 else 1) * θ) (2 ^ (-40 : ℤ))) := by
  rintro w θ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · refine sgW_val _ (884279719003555 / 281474976710656) _ (by decide +kernel) (by decide +kernel)
      ?_ s
    have := pi_near (884279719003555 / 281474976710656) 1 one_pos (by norm_num [abs_le])
    rwa [one_mul] at this
  · refine sgW_val _ (884279719003555 / 562949953421312) _ (by decide +kernel) (by decide +kernel)
      ?_ s
    have := pi_near (884279719003555 / 562949953421312) (1 / 2) (by norm_num) (by norm_num [abs_le])
    rwa [show 1 / 2 * Real.pi = Real.pi / 2 by ring] at this
  · refine sgW_val _ (884279719003555 / 1125899906842624) _ (by decide +kernel)
      (by decide +kernel) ?_ s
    have := pi_near (884279719003555 / 1125899906842624) (1 / 4) (by norm_num) (by norm_num [abs_le])
    rwa [show 1 / 4 * Real.pi = Real.pi / 4 by ring] at this
  · refine sgW_val _ (2652839157010665 / 1125899906842624) _ (by decide +kernel)
      (by decide +kernel) ?_ s
    have := pi_near (2652839157010665 / 1125899906842624) (3 / 4) (by norm_num) (by norm_num [abs_le])
    rwa [show 3 / 4 * Real.pi = 3 * Real.pi / 4 by ring] at this

/-- The imaginary part for a multiple of `π/4`. -/
theorem imF_word {sc : Option Nat} {L : ℝ} (hs : ScaleOK sc L) (s : Bool) {w : ℕ} {θ : ℝ}
    (h : (w = Atan2.a2w64.pi ∧ θ = Real.pi) ∨ (w = Atan2.a2w64.pi2 ∧ θ = Real.pi / 2) ∨
        (w = Atan2.a2w64.pi4 ∧ θ = Real.pi / 4) ∨ (w = Atan2.a2w64.pi34 ∧ θ = 3 * Real.pi / 4)) :
    Close32 (imF sc (sgW s w)) ((if s then -1 else 1) * (θ / L)) 0 := by
  have f := at_word s w θ h
  have hsg : |(if s then (-1 : ℝ) else 1) * θ| = θ := by
    have : 0 ≤ θ := by
      have := Real.pi_pos
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith only [this]
    rw [abs_mul, abs_of_nonneg this]; cases s <;> simp
  have hb : 1 / 2 ≤ θ ∧ θ ≤ 4 := by
    have h1 := Real.pi_gt_three
    have h2 := Real.pi_lt_four
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      constructor <;> linarith only [h1, h2]
  have := imF_close hs f (by rw [hsg]; exact le_trans (by norm_num) hb.1) (by rw [hsg]; exact hb.2)
  rwa [mul_div_assoc] at this

end Mathri.Complex.Log
