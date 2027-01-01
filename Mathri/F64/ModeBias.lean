/-
A double-double `h + l > 0` near `v` ends faithful in round-down, round-up and round-toward-zero with one
rounded sum, when its error is on the side of `v` that the mode rounds away from: `h + (l + h·κ)` with

    κ = (1/2 - (1/2 + 2^-900)) + 2^-54

in the caller's mode: `2^-54` where a positive number is rounded down, as `1/2 + 2^-900` is `1/2` there, and
`-2^-54` where it is rounded up (`biasM_val`). For `h + l` within `h/2^55·11/10` of `v`, the biased sum is then
at most an ulp above `v` and never below it, or the reverse, so its rounding is at most one grid point off
(`biasDD_faithful`). `κ` depends on nothing but the mode, and the sum `h + l` waits for one operation more
where `Mathri.F64.fixDD` takes four after it.
-/
module

public import Mathri.F64.Mode
public import Mathri.F64.EFT
public import Mathri.IR
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The words of `1/2`, `2^-900` and `2^-54`. -/
def wBiasA : Nat := 0x3fe0000000000000
def wBiasT : Nat := 0x07b0000000000000
def wBiasK : Nat := 0x3c90000000000000

/-- `κ`. -/
noncomputable def biasM (m : Mode) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.sub (d64 wBiasA) (ExecFloat.Binary.add (d64 wBiasA) (d64 wBiasT) m) m)
    (d64 wBiasK) m

/-- `h + (l + h·κ)`. -/
noncomputable def biasDD (m : Mode) (h l : Binary64) : Binary64 :=
  ExecFloat.Binary.add h (ExecFloat.Binary.fma h (biasM m) l m) m

/-- `biasDD` on `[l, h]`. The barrier keeps the compiler from folding the sum in round-to-nearest. -/
def biasDDIR {Γ : List Mathri.IR.Ty} : Mathri.IR.Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "h + l within an ulp of the result in every directed mode: bias = 2^-54, or -2^-54 where the \
      mode rounds up, moves the sum to the side that the last rounding comes back from") <|
  .let_ "bias" (.add64 (.sub64 (.f64 wBiasA) (.add64 (.f64 wBiasA) (.opq64 (.f64 wBiasT)))) (.f64 wBiasK))
    (.add64 (v# 2) (.fma64 (v# 2) (v# 0) (v# 1)))

theorem biasDDIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Mathri.IR.Ty} (h l : Binary64)
    (ρ : Mathri.IR.Env Γ) : biasDDIR.evalM m pool (.cons l (.cons h ρ)) = biasDD m h l := rfl

private theorem half_up : Model.roundAt fmt (1 / 2 + (2 : ℝ) ^ (-900 : ℤ)) .up = 1 / 2 + 1 / 2 ^ 53 := by
  have g1 : OnGrid (1 / 2 + 1 / 2 ^ 53 : ℝ) := ⟨2 ^ 52 + 1, -53, by norm_num, by norm_num, by norm_num⟩
  have hs : (0 : ℝ) < 2 ^ (-900 : ℤ) := two_zpow_pos _
  have hb : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 53 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-900 : ℤ) ≤ -53)
    rwa [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  have P := round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) (1 / 2 + (2 : ℝ) ^ (-900 : ℤ))
  refine le_antisymm (P.2.2 _ ((onGrid_iff _).2 g1) (by linarith only [hb])) ?_
  -- no grid point between
  have l1 : 1 / 2 + (2 : ℝ) ^ (-900 : ℤ) ≤ Model.roundAt fmt (1 / 2 + (2 : ℝ) ^ (-900 : ℤ)) .up := P.2.1
  have g : OnGrid (Model.roundAt fmt (1 / 2 + (2 : ℝ) ^ (-900 : ℤ)) .up) := onGrid_roundAtM .up _
  set G := Model.roundAt fmt (1 / 2 + (2 : ℝ) ^ (-900 : ℤ)) .up
  obtain ⟨n, hn⟩ := exists_int_of_le g (-1) (by
    rw [abs_of_pos (by linarith only [l1, hs])]; norm_num; linarith only [l1, hs])
  rw [show (-1 : ℤ) - 52 = -53 by norm_num, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hn
  have h1 : (2 ^ 52 : ℝ) < n := by
    have : (1 : ℝ) / 2 < n * (1 / 2 ^ 53) := by rw [← hn]; linarith only [l1, hs]
    linarith only [this]
  have h2 : (2 ^ 52 : ℤ) + 1 ≤ n := by exact_mod_cast h1
  have h3 : ((2 ^ 52 : ℤ) + 1 : ℝ) ≤ n := by exact_mod_cast h2
  push_cast at h3
  rw [hn]; linarith only [h3]

private theorem half_down : Model.roundAt fmt (1 / 2 + (2 : ℝ) ^ (-900 : ℤ)) .down = 1 / 2 := by
  have g1 : OnGrid (1 / 2 : ℝ) := ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
  have g2 : OnGrid (1 / 2 + 1 / 2 ^ 53 : ℝ) := ⟨2 ^ 52 + 1, -53, by norm_num, by norm_num, by norm_num⟩
  have hs : (0 : ℝ) < 2 ^ (-900 : ℤ) := two_zpow_pos _
  have hb : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 54 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-900 : ℤ) ≤ -54)
    rwa [show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num] at this
  have P := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) (1 / 2 + (2 : ℝ) ^ (-900 : ℤ))
  refine le_antisymm ?_ (P.2.2 _ ((onGrid_iff _).2 g1) (by linarith only [hs]))
  have l1 : Model.roundAt fmt (1 / 2 + (2 : ℝ) ^ (-900 : ℤ)) .down ≤ 1 / 2 + (2 : ℝ) ^ (-900 : ℤ) := P.2.1
  have l2 : 1 / 2 ≤ Model.roundAt fmt (1 / 2 + (2 : ℝ) ^ (-900 : ℤ)) .down :=
    P.2.2 _ ((onGrid_iff _).2 g1) (by linarith only [hs])
  have g : OnGrid (Model.roundAt fmt (1 / 2 + (2 : ℝ) ^ (-900 : ℤ)) .down) := onGrid_roundAtM .down _
  set G := Model.roundAt fmt (1 / 2 + (2 : ℝ) ^ (-900 : ℤ)) .down
  obtain ⟨n, hn⟩ := exists_int_of_le g (-1) (by
    rw [abs_of_pos (by linarith only [l2])]; norm_num; linarith only [l2])
  rw [show (-1 : ℤ) - 52 = -53 by norm_num, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hn
  have h1 : (n : ℝ) < 2 ^ 52 + 1 := by
    have : n * (1 / 2 ^ 53 : ℝ) ≤ 1 / 2 + 1 / 2 ^ 54 := by rw [← hn]; linarith only [l1, hb]
    linarith only [this]
  have h2 : n < (2 ^ 52 : ℤ) + 1 := by exact_mod_cast h1
  have h3 : n ≤ (2 ^ 52 : ℤ) := by omega
  have h4 : (n : ℝ) ≤ 2 ^ 52 := by exact_mod_cast h3
  rw [hn]; linarith only [h4]

/-- Toward zero is down on the nonnegative reals. -/
private theorem tz_down {z : ℝ} (hz : 0 ≤ z) :
    Model.roundAt fmt z .towardZero = Model.roundAt fmt z .down := by
  have h1 := (round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1 hz
  have h2 := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z
  rw [show Model.roundAt fmt z .towardZero =
    round (β := binaryRadix) (fexp := Model.fexpOf fmt) truncRound z from rfl]
  exact le_antisymm (h2.2.2 _ h1.1 h1.2.1) (h1.2.2 _ h2.1 h2.2.1)

/-- **`κ`**: `2^-54` where a positive number is rounded down, `-2^-54` where it is rounded up. -/
theorem biasM_val {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Fin64 (biasM m) ∧ val (biasM m) = if m = .up then -(1 / 2 ^ 54) else 1 / 2 ^ 54 := by
  obtain ⟨fA, vA⟩ := of_decodes (w := wBiasA) (q := 1 / 2) (by decide +kernel)
  obtain ⟨fT, vT⟩ := of_decodes (w := wBiasT) (q := 1 / 2 ^ 900) (by decide +kernel)
  obtain ⟨fK, vK⟩ := of_decodes (w := wBiasK) (q := 1 / 2 ^ 54) (by decide +kernel)
  have eT : ((1 / 2 ^ 900 : ℚ) : ℝ) = 2 ^ (-900 : ℤ) := by
    rw [zpow_neg, show (900 : ℤ) = ((900 : ℕ) : ℤ) from rfl, zpow_natCast]; push_cast; rw [one_div]
  rw [eT] at vT
  push_cast at vA vK
  have hs : (0 : ℝ) < 2 ^ (-900 : ℤ) := two_zpow_pos _
  have hb : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have big : ∀ {z : ℝ}, |z| ≤ 2 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => big64 (h.trans (by norm_num))
  obtain ⟨fq, vq⟩ := addM_spec m fA fT (big (by
    rw [vA, vT, abs_of_pos (by linarith only [hs])]; linarith only [hb]))
  rw [vA, vT] at vq
  have vq' : val (ExecFloat.Binary.add (d64 wBiasA) (d64 wBiasT) m) =
      if m = .up then 1 / 2 + 1 / 2 ^ 53 else 1 / 2 := by
    rw [vq]
    rcases hm with rfl | rfl | rfl
    · simpa using half_down
    · simpa using half_up
    · rw [tz_down (by linarith only [hs])]; simpa using half_down
  obtain ⟨fd, vd⟩ := subM_exact m fA fq (big (by rw [vA, vq']; split_ifs <;> norm_num [abs_le])) (by
    rw [vA, vq']
    split_ifs
    · exact ⟨-1, -53, by norm_num, by norm_num, by norm_num⟩
    · rw [sub_self]; exact onGrid_zero)
  rw [vA, vq'] at vd
  obtain ⟨fk, vk⟩ := addM_exact m fd fK (big (by rw [vd, vK]; split_ifs <;> norm_num [abs_le])) (by
    rw [vd, vK]
    split_ifs
    · exact ⟨-1, -54, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, -54, by norm_num, by norm_num, by norm_num⟩)
  refine ⟨fk, vk.trans ?_⟩
  rw [vd, vK]; split_ifs <;> norm_num

private theorem round_ulp (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ ulp z := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ z

/-- A rounding of a `z` off `v > 0` by at most an ulp, on the side that the mode rounds away from. -/
private theorem side {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {v z : ℝ} (hv : 0 < v)
    (h : if m = .up then v - ulp v ≤ z ∧ z ≤ v else v ≤ z ∧ z ≤ v + ulp v) :
    |Model.roundAt fmt z m - v| ≤ ulp v := by
  have dn : v ≤ z ∧ z ≤ v + ulp v → |Model.roundAt fmt z .down - v| ≤ ulp v := fun ⟨h1, h2⟩ => by
    have P := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z
    have l1 : Model.roundAt fmt z .down ≤ z := P.2.1
    have l2 : Model.roundAt fmt v .down ≤ Model.roundAt fmt z .down :=
      P.2.2 _ ((onGrid_iff _).2 (onGrid_roundAtM .down v))
        ((round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v).2.1.trans h1)
    have l3 := (abs_le.1 (round_ulp .down v)).1
    rw [abs_le]; constructor <;> linarith only [l1, l2, l3, h2]
  rcases hm with rfl | rfl | rfl
  · exact dn (by simpa using h)
  · obtain ⟨h1, h2⟩ : v - ulp v ≤ z ∧ z ≤ v := by simpa using h
    have P := round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z
    have l1 : z ≤ Model.roundAt fmt z .up := P.2.1
    have l2 : Model.roundAt fmt z .up ≤ Model.roundAt fmt v .up :=
      P.2.2 _ ((onGrid_iff _).2 (onGrid_roundAtM .up v))
        (h2.trans (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v).2.1)
    have l3 := (abs_le.1 (round_ulp .up v)).2
    rw [abs_le]; constructor <;> linarith only [l1, l2, l3, h1]
  · have h' : v ≤ z ∧ z ≤ v + ulp v := by simpa using h
    rw [tz_down (hv.le.trans h'.1)]; exact dn h'

/-- **A double-double close to `v > 0` ends faithful** in round-down, round-up and round-toward-zero. -/
theorem biasDD_faithful {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h l : Binary64}
    (fh : Fin64 h) (fl : Fin64 l) (hh0 : 1 / 2 ^ 60 ≤ val h) (hh1 : val h ≤ 2 ^ 60)
    (hl : |val l| ≤ val h / 50) {v : ℝ} (hv : |val h + val l - v| ≤ 11 / 10 / 2 ^ 55 * val h) :
    Fin64 (biasDD m h l) ∧ |val (biasDD m h l) - v| ≤ ulp v := by
  obtain ⟨fk, vk⟩ := biasM_val hm
  have hh : 0 < val h := lt_of_lt_of_le (by positivity) hh0
  have hη : 2 * η ≤ val h / 2 ^ 100 := by linarith only [η_le, hh0]
  have hkb : |val (biasM m)| ≤ 1 / 2 ^ 54 := by rw [vk]; split_ifs <;> norm_num [abs_le]
  -- `l + h·κ`
  have bm : |val h * val (biasM m) + val l| ≤ val h / 49 := by
    have a := abs_add_le (val h * val (biasM m)) (val l)
    rw [abs_mul, abs_of_pos hh] at a
    have := mul_le_mul_of_nonneg_left hkb hh.le
    linarith only [a, this, hl, hh]
  obtain ⟨fg, vg⟩ := fmaM_val m fh fk fl (big64 (bm.trans (by linarith only [hh1, hh])))
  have eg := roundAtM_err m (val h * val (biasM m) + val l)
  rw [← vg, u_val] at eg
  set g := ExecFloat.Binary.fma h (biasM m) l m
  have eg' : |val g - (val h * val (biasM m) + val l)| ≤ 3 / 100 / 2 ^ 52 * val h := by
    linarith only [eg, bm, hη, hh]
  obtain ⟨fy, vy⟩ := addM_spec m fh fg (big64 (by
    have a := abs_add_le (val h) (val g)
    have b := abs_sub_abs_le_abs_sub (val g) (val h * val (biasM m) + val l)
    rw [abs_of_pos hh] at a
    linarith only [a, b, eg', bm, hh1, hh]))
  refine ⟨fy, ?_⟩
  change |val (ExecFloat.Binary.add h g m) - v| ≤ _
  rw [vy]
  obtain ⟨g1, g2⟩ := abs_le.1 eg'
  obtain ⟨w1, w2⟩ := abs_le.1 hv
  obtain ⟨b1, b2⟩ := abs_le.1 hl
  have hv0 : 97 / 100 * val h ≤ v := by linarith only [w1, w2, b1, hh]
  have hu := ulp_ge v
  rw [abs_of_pos (by linarith only [hv0, hh] : 0 < v), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  refine side hm (by linarith only [hv0, hh]) ?_
  by_cases hup : m = .up
  · rw [ite_eq_left hup] at vk ⊢
    rw [vk] at g1 g2
    constructor <;> linarith only [g1, g2, w1, w2, hu, hv0, hh]
  · rw [ite_eq_right hup] at vk ⊢
    rw [vk] at g1 g2
    constructor <;> linarith only [g1, g2, w1, w2, hu, hv0, hh]

end Mathri.F64
