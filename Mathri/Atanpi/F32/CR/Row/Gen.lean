/-
`mathri_atanpif_cr` (docs/atanpif.md, "Rows"): in round-to-nearest the program of `mathri_atanf_cr`
(`Mathri.Atan.Row.ir`) on the rows of `arctan(·)/π`, and the program of `Mathri.Atanpi.F32.CR.Gen`
outside `2^-5 ≤ |x| < 4` and in the other rounding modes, called as a cold function. Correctly
rounded in every rounding mode under `Mathri.TMD.atanpif_cell` (`spec`).
-/
module

public import Mathri.Atanpi.F32.CR.Row.Rows
public import Mathri.Atanpi.F32.CR.Gen
import Mathri.F32.Class
import Mathri.F32.Dual
import Mathri.F32.Decode
import Mathri.F32.Interval
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Atanpi.F32.CR.Row.Gen

open Mathri.IR Mathri.F64 Mathri.Atanpi Mathri.Atan.Row FloatLib.Floats

/-- `mathri_atanpif_cr`. -/
def fn : Fn1 :=
  Fn1.fastRn "mathri_atanpif_cr" "atanpif_cr_slow"
    (ir Data.T (CR.Gen.fn.cold "atanpif_cr_slow" (v# 1))) CR.Gen.fn

theorem fn_run (x : Binary32) : fn.run x = model Data.T CR.Gen.fn.run x := by
  unfold fn
  rw [Fn1.fastRn_run]
  exact ir_eval (by decide +kernel) _ _ (fun _ _ => rfl) x

private theorem k0_ok : |1 / Real.pi * 2 ^ 256 - Data.k0| ≤ ((2 ^ 130 : ℕ) : ℝ) := by
  obtain ⟨h1, h2⟩ := FloatLib.Numerics.Enclosure.contains_piQuarter 80
  have c : ((Data.k0 : ℚ) - 2 ^ 130) * (4 * (FloatLib.Numerics.Enclosure.piQuarter 80).hi) ≤ 2 ^ 256 ∧
      2 ^ 256 ≤ ((Data.k0 : ℚ) + 2 ^ 130) * (4 * (FloatLib.Numerics.Enclosure.piQuarter 80).lo) ∧
      0 ≤ (Data.k0 : ℚ) - 2 ^ 130 := by decide +kernel
  obtain ⟨c1, c2, c3⟩ := c
  have c1' : ((Data.k0 : ℝ) - 2 ^ 130) * (4 * (FloatLib.Numerics.Enclosure.piQuarter 80).hi) ≤ 2 ^ 256 := by
    exact_mod_cast c1
  have c2' : (2 : ℝ) ^ 256 ≤ ((Data.k0 : ℝ) + 2 ^ 130) * (4 * (FloatLib.Numerics.Enclosure.piQuarter 80).lo) := by
    exact_mod_cast c2
  have c3' : 0 ≤ (Data.k0 : ℝ) - 2 ^ 130 := by exact_mod_cast c3
  have hp := Real.pi_pos
  have d1 := mul_le_mul_of_nonneg_left (by linarith only [h2] :
    Real.pi ≤ 4 * (FloatLib.Numerics.Enclosure.piQuarter 80).hi) c3'
  have d2 := mul_le_mul_of_nonneg_left (by linarith only [h1] :
    4 * (FloatLib.Numerics.Enclosure.piQuarter 80).lo ≤ Real.pi)
    (by linarith only [c3', (by positivity : (0 : ℝ) ≤ 2 ^ 130)] : 0 ≤ (Data.k0 : ℝ) + 2 ^ 130)
  push_cast
  rw [one_div_mul_eq_div, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith only [c1', c2', d1, d2]

/-- At `±1` the kernel's value rounds to `±1/4`. -/
private theorem at_one :
    model Data.T id (ExecFloat.Binary.ofNatBits 0x3f800000) = ExecFloat.Binary.ofNatBits 0x3e800000 ∧
    model Data.T id (ExecFloat.Binary.ofNatBits 0xbf800000) = ExecFloat.Binary.ofNatBits 0xbe800000 := by
  decide +kernel

private theorem onGrid_quarter (s : ℤ) (hs : |s| = 1) :
    Formats.BinaryInterchange.Model.roundAt F32.fmt ((s : ℝ) * 2 ^ (-2 : ℤ)) .nearest = s * 2 ^ (-2 : ℤ) :=
  Formats.BinaryInterchange.Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨s, -2, rfl, by rw [hs]; norm_num, by norm_num⟩) _

private theorem one {x : Binary32} (hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) :
    F32.IsRound .nearest (atanpiR (F32.val x)) (model Data.T CR.Gen.fn.run x) := by
  have h32 := F32.bits32_lt x
  have hx := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  have e : ∀ y : Binary32, ExecFloat.Binary.toNatBits y % 2 ^ 31 = 0x3f800000 →
      model Data.T CR.Gen.fn.run y = model Data.T id y := fun y hy => by
    unfold model
    dsimp only
    rw [ite_eq_left ((range_iff _).2 (by rw [F32.ax_toNat, hy]; norm_num)),
      ite_eq_left ((range_iff _).2 (by rw [F32.ax_toNat, hy]; norm_num))]
  have q : Real.arctan 1 / Real.pi = 1 / 4 := by
    rw [Real.arctan_one]; field_simp
  rw [e x hw]
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0x3f800000 ∨
    ExecFloat.Binary.toNatBits x = 0xbf800000) with h | h
  · rw [h] at hx
    obtain ⟨-, v⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
    obtain ⟨f', v'⟩ := F32.of_decodes (w := 0x3e800000) (q := 1 / 4) (by decide +kernel)
    have g := onGrid_quarter 1 (by norm_num)
    rw [hx, at_one.1, v, atanpiR, Rat.cast_one, q]
    refine F32.isRound_nearest_of_rn f' ?_ (by norm_num)
    rw [v', show (1 / 4 : ℝ) = ((1 : ℤ) : ℝ) * 2 ^ (-2 : ℤ) by norm_num, g]; norm_num
  · rw [h] at hx
    obtain ⟨-, v⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
    obtain ⟨f', v'⟩ := F32.of_decodes (w := 0xbe800000) (q := -1 / 4) (by decide +kernel)
    have g := onGrid_quarter (-1) (by norm_num)
    rw [hx, at_one.2, v, atanpiR, Rat.cast_neg, Rat.cast_one, Real.arctan_neg, neg_div, q]
    refine F32.isRound_nearest_of_rn f' ?_ (by norm_num)
    rw [v', show (-(1 / 4) : ℝ) = ((-1 : ℤ) : ℝ) * 2 ^ (-2 : ℤ) by norm_num, g]; norm_num

private theorem fast {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0x3f800000) :
    F32.IsRound .nearest (atanpiR (F32.val x)) (model Data.T CR.Gen.fn.run x) := by
  have p1 := Real.pi_gt_three
  have p2 := Real.pi_lt_four
  have h4 : 1 / 4 ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos p2.le
  have h := model_isRound (T := Data.T) (κ := 1 / Real.pi) (by positivity) CR.Gen.fn.run hx (fun w hw => by
    rw [hw] at hw0 hw1 hw2
    refine inCell_of_near rows k0_ok (by norm_num) h4
      ((div_le_one Real.pi_pos).2 (by linarith only [p1])) near hw0 hw1 ?_
    obtain ⟨f, v, b⟩ := abs32_word hw0 hw1
    have h2 := abs32_ge hw0
    have h3 := abs32_lt hw1
    have := Mathri.TMD.atanpif_cell _ f (by rw [v]; exact lt_of_lt_of_le (by norm_num) h2)
      (by rw [v]; exact h3.trans (by norm_num)) (by rw [b]; exact hw2)
    rw [b] at this
    unfold Mathri.TMD.atanpifCellB at this
    rw [v] at this
    simp only [one_div_mul_eq_div]
    simp only [one_div_mul_eq_div] at this
    exact this) hw0 hw1
  rwa [one_div_mul_eq_div] at h

/-- **`mathri_atanpif_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.atanpif_cell`. -/
theorem spec (m : Mode) : AtanpiSpec32RM m (fn.runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have e : fn.runM .nearest = model Data.T CR.Gen.fn.run :=
      funext fun x => (fn.runM_nearest x).trans (fn_run x)
    have e' : CR.Gen.fn.runM .nearest = CR.Gen.fn.run := funext CR.Gen.fn.runM_nearest
    have hs := CR.Gen.spec .nearest
    rw [e'] at hs
    rw [e]
    refine ⟨fun x hx h0 => ?_, ?_⟩
    · by_cases h : 0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000
      · by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000
        · exact one h1
        · exact fast hx h.1 h.2 h1
      · rw [model_slow _ _ h]; exact hs.1 x hx h0
    · obtain ⟨-, s1, s2, s3, s4⟩ := hs
      refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
      · have hn := F32.nan_ax hx
        rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
        rw [model_slow _ _ (by omega)]; exact s1 x hx
      · rw [model_slow _ _ (by decide)]; exact s2
      · rw [model_slow _ _ (by decide)]; exact s3
      · rw [model_slow _ _ (by have := F32.word_zero hx h0; omega)]; exact s4 x hx h0
  · rw [show fn.runM m = CR.Gen.fn.runM m from funext (Fn1.fastRn_runM _ _ hm _ _)]
    exact CR.Gen.spec m

/-- `mathri_atanpif_cr` in round-to-nearest, as the family promises (`Mathri.Atanpi.atanpif`). -/
def cr : CertifiedAtanpifCR where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.CR.Row.Gen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸
    atanpiSpec32CR_of_RM (spec .nearest)

end Mathri.Atanpi.F32.CR.Row.Gen
