/-
The last rounding of a negative binary32 result from binary64 in any rounding mode, by the conversion itself
(`F64.rndM`) in place of a rounding on the words. A conversion in a directed mode of a value `2^-27` off may
end an ulp and a bit away. `tiltM m` is `1 + 2^-26` in the modes that round a negative value up, and in
round-to-nearest, and `1 - 2^-26` in those that round it down: three operations on constants, in the caller's mode.
The product by it puts the value on the side of the exact one that the conversion then crosses (`negRnd_faithful`).
-/
module

public import Mathri.F32.CellIn
public import Mathri.F64.Mode
public import Mathri.IR.Mode
public import Mathri.F32.EFT
import Mathri.F32.RoundUlp
import Mathri.F32.Grid
import Mathri.F64.Bits
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Special.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics FloatLib.Floats.Formats.Flocq

set_option exponentiation.threshold 2000

/-- The modes in which a negative value rounds to a greater magnitude. -/
def Outward (m : Mode) : Prop := m = .down ∨ m = .away

/-- `1 - 2^-26` in the modes of `Outward`, `1 + 2^-26` in the others. -/
def tiltM (m : Mode) : Binary64 :=
  ExecFloat.Binary.fma
    (ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits 0xbff0000000000000)
      (ExecFloat.Binary.ofNatBits 0x3c30000000000000) m) (ExecFloat.Binary.ofNatBits 0xbff0000000000000) m)
    (ExecFloat.Binary.ofNatBits 0x41a0000000000000) (ExecFloat.Binary.ofNatBits 0x3ff0000004000000) m

/-- `tiltM`, in any context. -/
def tiltIR {Γ : List Ty} : Exp Γ .f64 :=
  .fma64 (.sub64 (.sub64 (.f64 0xbff0000000000000) (.f64 0x3c30000000000000)) (.f64 0xbff0000000000000))
    (.f64 0x41a0000000000000) (.f64 0x3ff0000004000000)

theorem tiltIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) :
    (tiltIR (Γ := Γ)).evalM m pool ρ = tiltM m := by
  simp only [tiltIR, Exp.evalM]; rfl

private theorem of_bits {z : Binary64} {w : ℕ} {q : ℚ} (h : ExecFloat.Binary.toNatBits z = w)
    (hd : decodes w q = true) : Fin64 z ∧ val z = q := by
  have := of_decodes hd
  rwa [← h, ExecFloat.Binary.ofNatBits_toNatBits] at this

theorem tiltM_out {m : Mode} (h : Outward m) : Fin64 (tiltM m) ∧ val (tiltM m) = 1 - 1 / 2 ^ 26 := by
  have := of_bits (z := tiltM m) (w := 0x3feffffff8000000) (q := 1 - 1 / 2 ^ 26)
    (by rcases h with rfl | rfl <;> decide +kernel) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by push_cast; norm_num)⟩

theorem tiltM_in {m : Mode} (h : ¬ Outward m) : Fin64 (tiltM m) ∧ val (tiltM m) = 1 + 1 / 2 ^ 26 := by
  have := of_bits (z := tiltM m) (w := 0x3ff0000004000000) (q := 1 + 1 / 2 ^ 26)
    (by cases m <;> first | decide +kernel | exact absurd (.inl rfl) h | exact absurd (.inr rfl) h)
    (by decide +kernel)
  exact ⟨this.1, this.2.trans (by push_cast; norm_num)⟩

/-- **The rounding**: a real `S < 0` within `2^-25` of `F`, above it in the modes that round down and below it in
those that round up, rounds to within an ulp of `F`. -/
private theorem round_neg {m : Mode} {S F : ℝ} (hS : S ≤ 0) (h : |S - F| ≤ 1 / 2 ^ 25 * |F|)
    (ho : Outward m → F ≤ S) (hi : ¬ Outward m → S ≤ F) :
    |Model.roundAt F32.fmt S m - F| ≤ F32.ulp F := by
  have hu := F32.half_ulp_rel F
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at hu
  have h' := h.trans hu
  have hm := F32.roundAt_err_ulp m F
  obtain ⟨h1, h2⟩ := abs_le.1 h'
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  have u0 : 0 ≤ F32.ulp F := (abs_nonneg _).trans hm
  -- rounded down, or up
  have dn : F ≤ S → Model.roundAt F32.fmt S m ≤ S → |Model.roundAt F32.fmt S m - F| ≤ F32.ulp F := fun a b => by
    have := Model.roundAt_mono F32.fmt a m
    rw [abs_le]; constructor <;> linarith only [this, b, m1, h2, u0]
  have up : S ≤ F → S ≤ Model.roundAt F32.fmt S m → |Model.roundAt F32.fmt S m - F| ≤ F32.ulp F := fun a b => by
    have := Model.roundAt_mono F32.fmt a m
    rw [abs_le]; constructor <;> linarith only [this, b, m2, h1, u0]
  have near : ∀ (rnd : ℝ → ℤ) [ValidRndToNearest rnd],
      |round (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) rnd S - F| ≤ F32.ulp F := fun rnd _ =>
    F32.faithful_of_le (round_toNearest_error_le rnd nearestEven S) h'
  cases m with
  | nearest => exact F32.faithful_of_le le_rfl h'
  | nearestAway =>
    rw [Model.roundAt_eq_round]
    exact near (nearestChoice nearestAwayChoice)
  | down => exact dn (ho (.inl rfl)) (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) S).2.1
  | up =>
    refine up (hi (by rintro (h | h) <;> cases h)) ?_
    exact (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) S).2.1
  | towardZero =>
    refine up (hi (by rintro (h | h) <;> cases h)) ?_
    exact ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) S).2 hS).2.1
  | away =>
    refine dn (ho (.inr rfl)) ?_
    exact ((round_away_point (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) S).2 hS).2.1

/-- `y · tiltM m`, converted to binary32. -/
def negRndM (m : Mode) (y : Binary64) : Binary32 := rndM m (ExecFloat.Binary.mul y (tiltM m) m)

/-- `negRndM` of variable 0. -/
def negRndIR {Γ : List Ty} : Exp (.f64 :: Γ) .f32 :=
  .note (.rem "The conversion to float rounds in the current mode. t = 1 +- 2^-26, by the mode, first moves") <|
  .note (.rem "the negative value to the side from which that ends within an ulp of the exact result.") <|
  .let_ "t" tiltIR (.rnd (.mul64 (v# 1) (v# 0)))

theorem negRndIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (y : Binary64) (ρ : Env Γ) :
    (negRndIR (Γ := Γ)).evalM m pool (.cons y ρ) = negRndM m y := by
  simp only [negRndIR, Exp.evalM, tiltIR_evalM, Env.get]; rfl

/-- **Within an ulp in every mode**, from a value within `2^-27` of `F < 0`. -/
theorem negRnd_faithful (m : Mode) {y : Binary64} {F : ℝ} (hy : Fin64 y) (hF : F < 0) (h0 : 1 / 2 ^ 500 ≤ |F|)
    (h1 : |F| ≤ 2 ^ 126 + 2 ^ 26) (h : |val y - F| ≤ 1 / 2 ^ 27 * |F|) :
    F32.Fin32 (negRndM m y) ∧ |F32.val (negRndM m y) - F| ≤ F32.ulp F := by
  rw [abs_of_neg hF] at h h0 h1
  obtain ⟨a1, a2⟩ := abs_le.1 h
  norm_num at a1 a2
  have big : (2 : ℝ) ^ 130 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 130 = 2 ^ (130 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have tt : Fin64 (tiltM m) ∧ 1 - 1 / 2 ^ 26 ≤ val (tiltM m) ∧ val (tiltM m) ≤ 1 + 1 / 2 ^ 26 := by
    by_cases o : Outward m
    · obtain ⟨f, v⟩ := tiltM_out o; rw [v]; exact ⟨f, le_rfl, by norm_num⟩
    · obtain ⟨f, v⟩ := tiltM_in o; rw [v]; exact ⟨f, by norm_num, le_rfl⟩
  obtain ⟨ft, t1, t2⟩ := tt
  have yneg : val y < 0 := by linarith only [a2, hF]
  -- the product
  have p1 := mul_le_mul_of_nonneg_left t1 (neg_nonneg.2 yneg.le)
  have p2 := mul_le_mul_of_nonneg_left t2 (neg_nonneg.2 yneg.le)
  norm_num at p1 p2 t1 t2
  have pn : val y * val (tiltM m) < 0 := by linarith only [p1, yneg]
  have b1023 : |val y * val (tiltM m)| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_neg pn]
    refine le_trans ?_ big
    linarith only [p2, a1, h1, yneg, hF, show (2 : ℝ) ^ 126 + 2 ^ 10 ≤ 2 ^ 127 by norm_num,
      show (2 : ℝ) ^ 130 = 8 * 2 ^ 127 by norm_num]
  obtain ⟨fp, vp⟩ := mulM_spec m hy ft b1023
  have rp := roundAtM_relErr m (z := val y * val (tiltM m)) (by
    rw [abs_of_neg pn]
    have l : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 501 := by
      rw [show (1 : ℝ) / 2 ^ 501 = 2 ^ (-501 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have e : (1 : ℝ) / 2 ^ 500 = 2 * (1 / 2 ^ 501) := by rw [pow_succ]; field_simp
    rw [e] at h0
    refine l.trans ?_
    generalize (1 : ℝ) / 2 ^ 501 = q at h0
    linarith only [h0, p1, a2, yneg, hF])
  rw [← vp, show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num, abs_of_neg pn] at rp
  set S := val (ExecFloat.Binary.mul y (tiltM m) m) with hS
  obtain ⟨r1, r2⟩ := abs_le.1 rp
  norm_num at r1 r2
  have hc : |S - F| ≤ 1 / 2 ^ 25 * |F| := by
    rw [abs_of_neg hF, abs_le]; norm_num
    constructor <;> linarith only [r1, r2, p1, p2, a1, a2, hF, yneg]
  have Sneg : S ≤ 0 := by linarith only [r2, pn]
  have key := round_neg (m := m) Sneg hc (fun o => by
      have v := (tiltM_out o).2
      rw [v] at r1 r2
      norm_num at r1 r2
      linarith only [r1, r2, a1, a2, hF, yneg])
    (fun o => by
      have v := (tiltM_in o).2
      rw [v] at r1 r2
      norm_num at r1 r2
      linarith only [r1, r2, a1, a2, hF, yneg])
  have hr : |S| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq, abs_of_nonpos Sneg]
    linarith only [r1, p2, a1, h1, yneg, hF, show (2 : ℝ) ^ 126 + 2 ^ 10 ≤ 2 ^ 126 * (5 / 4) by norm_num,
      show (16777215 : ℝ) * 2 ^ (104 : ℤ) = 2 ^ 126 * 4 - 2 ^ 104 by norm_num,
      show (2 : ℝ) ^ 104 ≤ 2 ^ 126 by norm_num]
  obtain ⟨ff, vf⟩ := F32.rndM_roundAt m fp hr
  exact ⟨ff, by unfold negRndM; rw [vf]; exact key⟩

end Mathri.Special.F32
