/-
`asmT` in every mode (`asmT_spec`): `th + tl` within `2^-94` of `a + √(1 + a²)`, relatively.
-/
module

public import Mathri.Asinh.F64.AnyMode.AsinhFn
import Mathri.Asinh.F64.AnyMode.AsinhErr
import Mathri.Asinh.F64.AnyMode.AsinhSpec
import Mathri.Asinh.F64.Core
import Mathri.Asinh.F64.Spec
import Mathri.Atan.F64.SpecWord
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Exp2 Mathri.Atan FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem b1023'' {x : ℝ} (h : |x| ≤ 2 ^ 200) : |x| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

private theorem w52'' : (1 : ℝ) / 4503599627370496 = 1 / 2 ^ 52 := by norm_num

set_option maxHeartbeats 1000000 in
/-- **The reduction** in the mode `m`: `th + tl` within `T/2^94` of `T = a + √(1 + a²)`. -/
theorem asmT_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a)
    (ha1 : val a ≤ 2 ^ 25) :
    Fin64 (asmT m a).1 ∧ Fin64 (asmT m a).2 ∧
      |val (asmT m a).2| ≤ val (asmT m a).1 / 2 ^ 47 ∧
      |val (asmT m a).1 + val (asmT m a).2 - (val a + √(1 + val a ^ 2))| ≤
        (val a + √(1 + val a ^ 2)) / 2 ^ 94 := by
  obtain ⟨fr, frl, hRA, hRq, hnew, hrl⟩ := asmR_spec m fa ha0 ha1
  rw [asmT_eq]
  set A := val a with hAd
  set R := val (asmR m a).1 with hRd
  set q := √(1 + A ^ 2) with hqd
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) ha0
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by nlinarith only [hA])
  have hqA : q ≤ 1 + A := by
    rw [hqd, Real.sqrt_le_left (by linarith only [hA])]; nlinarith only [hA]
  obtain ⟨r1, r2⟩ := abs_le.1 hRq
  have hR26 : R ≤ 2 ^ 26 := by linarith only [r2, hqA, ha1, hq1]
  have hR0 : 0 < R := by linarith only [hRA, hA]
  -- `th`, `th - r`
  obtain ⟨fth, vth⟩ := addM_spec m fr fa (b1023'' (by
    rw [abs_of_pos (by linarith only [hR0, hA])]; linarith only [hR26, ha1]))
  have eth := weakM (show |val (ExecFloat.Binary.add (asmR m a).1 a m) - (R + A)| ≤
    2 * u * |R + A| + 2 * η by rw [vth]; exact roundAtM_err m _)
  rw [w52''] at eth
  have g := onGrid_neg (f2s_first_onGrid m (onGrid_val fr) (onGrid_val fa)
    (by rw [abs_of_pos hA, abs_of_pos hR0]; exact hRA)
    (by rw [abs_of_pos hR0]; exact le_trans (by norm_num) (ha0.trans hRA)))
  rw [← vth, neg_sub] at g
  have bth : |val (ExecFloat.Binary.add (asmR m a).1 a m)| ≤ 2 ^ 28 := by
    have := abs_le_of_sub eth
    rw [abs_of_pos (by linarith only [hR0, hA] : (0 : ℝ) < R + A)] at this
    linarith only [this, hR26, ha1]
  obtain ⟨fd, vd⟩ := subM_exact m fth fr (b1023'' (by
    have := abs_sub (val (ExecFloat.Binary.add (asmR m a).1 a m)) R
    rw [abs_of_pos hR0] at this; linarith only [this, bth, hR26])) g
  -- `tl0`, `tl`
  have bd : |A - (val (ExecFloat.Binary.add (asmR m a).1 a m) - R)| ≤ 2 ^ 30 := by
    have k1 := abs_sub A (val (ExecFloat.Binary.add (asmR m a).1 a m) - R)
    have k2 := abs_sub (val (ExecFloat.Binary.add (asmR m a).1 a m)) R
    rw [abs_of_pos hA] at k1; rw [abs_of_pos hR0] at k2
    linarith only [k1, k2, bth, hR26, ha1]
  obtain ⟨ft0, et0⟩ := subM_err m fa fd (b1023'' (by rw [vd]; exact bd.trans (by norm_num)))
  have et0' := weakM et0
  rw [w52'', vd] at et0'
  have bt0 : |val (ExecFloat.Binary.sub a
      (ExecFloat.Binary.sub (ExecFloat.Binary.add (asmR m a).1 a m) (asmR m a).1 m) m)| ≤ 2 ^ 31 :=
    by have := abs_le_of_sub et0'; linarith only [this, bd]
  have brl : |val (asmR m a).2| ≤ 1 := by linarith only [hrl, hq1, hqA, ha1]
  obtain ⟨ftl, etl⟩ := addM_err m ft0 frl (b1023'' (by
    have := abs_add_le (val (ExecFloat.Binary.sub a
      (ExecFloat.Binary.sub (ExecFloat.Binary.add (asmR m a).1 a m) (asmR m a).1 m) m))
      (val (asmR m a).2)
    linarith only [this, bt0, brl]))
  have etl' := weakM etl
  rw [w52''] at etl'
  obtain ⟨k1, k2, -⟩ := asm_t hA.le hq1 hRq hnew hrl eth et0' etl' le_rfl
  exact ⟨fth, ftl, k2, k1⟩

end Mathri.Asinh
