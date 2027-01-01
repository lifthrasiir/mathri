/-
`acmT` in every mode (`acmT_spec`): `th + tl` within `2^-94` of `x + √(x² - 1)`, relatively.
-/
module

public import Mathri.Asinh.F64.AnyMode.AcoshFn
import Mathri.Asinh.F64.AnyMode.AcoshErr
import Mathri.Asinh.F64.AnyMode.AcoshSpec
import Mathri.Asinh.F64.AcoshRedSpec
import Mathri.Asinh.F64.AcoshSpec
import Mathri.Asinh.F64.RedSpec
import Mathri.Asinh.F64.Shell
import Mathri.Asinh.F64.Spec
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Exp2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem b1023'' {x : ℝ} (h : |x| ≤ 2 ^ 200) : |x| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

private theorem w52'' : (1 : ℝ) / 4503599627370496 = 1 / 2 ^ 52 := by norm_num

set_option maxHeartbeats 1000000 in
/-- **The reduction** in the mode `m`: `th + tl` within `T/2^94` of `T = x + √(x² - 1)`. -/
theorem acmT_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (hx0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (hx1 : val x ≤ 2 ^ 25) :
    Fin64 (acmT m x).1 ∧ Fin64 (acmT m x).2 ∧
      |val (acmT m x).2| ≤ val (acmT m x).1 / 2 ^ 47 ∧
      |val (acmT m x).1 + val (acmT m x).2 - (val x + √(val x ^ 2 - 1))| ≤
        (val x + √(val x ^ 2 - 1)) / 2 ^ 94 := by
  obtain ⟨f1, v1⟩ := w1_spec
  set X := val x with hXd
  have hX1 : 1 ≤ X := by linarith only [hx0]
  obtain ⟨fu, vu⟩ := subM_exact m fx f1 (b1023'' (by
    rw [v1, abs_of_nonneg (by linarith only [hX1])]; linarith only [hx1]))
    (by rw [v1]; exact sub1_exact fx hX1 (by linarith only [hx1]))
  rw [v1] at vu
  obtain ⟨fr, frl, hRX, hRq, hnew, hrl⟩ := acmU_spec m fu (by rw [vu]; linarith only [hx0])
    (by rw [vu]; linarith only [hx1]) (by rw [vu, sub_add_cancel]; exact onGrid_val fx)
  rw [vu, sub_add_cancel] at hRX
  have eq : √(2 * val (ExecFloat.Binary.sub x (d64 wOne64) m) +
      val (ExecFloat.Binary.sub x (d64 wOne64) m) ^ 2) = √(X ^ 2 - 1) := by
    rw [vu]; congr 1; ring
  rw [eq] at hRq hnew hrl
  unfold acmT
  rw [acmR_eq]
  dsimp only
  set R := val (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 with hRd
  set q := √(X ^ 2 - 1) with hqd
  have hq : 1 / 2 ^ 26 ≤ q := by
    rw [hqd]; apply Real.le_sqrt_of_sq_le
    nlinarith only [hx0]
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  obtain ⟨r1, r2⟩ := abs_le.1 hRq
  have hR0 : 0 < R := by linarith only [r1, hq0]
  -- `th`, `th - x`
  obtain ⟨fth, vth⟩ := addM_spec m fx fr (b1023'' (by
    rw [abs_of_pos (by linarith only [hR0, hX1])]; linarith only [hRX, hx1]))
  have eth := weakM (show |val (ExecFloat.Binary.add x
      (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m) - (X + R)| ≤
    2 * u * |X + R| + 2 * η by rw [vth]; exact roundAtM_err m _)
  rw [w52''] at eth
  have g := onGrid_neg (f2s_first_onGrid m (onGrid_val fx) (onGrid_val fr)
    (by rw [abs_of_pos hR0, abs_of_pos (by linarith only [hX1])]; exact hRX)
    (by rw [abs_of_pos (by linarith only [hX1])]; exact le_trans (by norm_num) hX1))
  rw [← vth, neg_sub] at g
  have bth : |val (ExecFloat.Binary.add x (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m)|
      ≤ 2 ^ 28 := by
    have := abs_le_of_sub eth
    rw [abs_of_pos (by linarith only [hR0, hX1] : (0 : ℝ) < X + R)] at this
    linarith only [this, hRX, hx1]
  obtain ⟨fd, vd⟩ := subM_exact m fth fx (b1023'' (by
    have := abs_sub (val (ExecFloat.Binary.add x
      (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m)) X
    rw [abs_of_pos (by linarith only [hX1] : (0 : ℝ) < X)] at this
    linarith only [this, bth, hx1])) g
  -- `tl0`, `tl`
  have bd : |R - (val (ExecFloat.Binary.add x
      (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m) - X)| ≤ 2 ^ 30 := by
    have k1 := abs_sub R (val (ExecFloat.Binary.add x
      (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m) - X)
    have k2 := abs_sub (val (ExecFloat.Binary.add x
      (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m)) X
    rw [abs_of_pos hR0] at k1; rw [abs_of_pos (by linarith only [hX1] : (0 : ℝ) < X)] at k2
    linarith only [k1, k2, bth, hRX, hx1]
  obtain ⟨ft0, et0⟩ := subM_err m fr fd (b1023'' (by rw [vd]; exact bd.trans (by norm_num)))
  have et0' := weakM et0
  rw [w52'', vd] at et0'
  have bt0 : |val (ExecFloat.Binary.sub (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1
      (ExecFloat.Binary.sub (ExecFloat.Binary.add x
        (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m) x m) m)| ≤ 2 ^ 31 :=
    by have := abs_le_of_sub et0'; linarith only [this, bd]
  have hqx : q ≤ X := by
    rw [hqd, Real.sqrt_le_left (by linarith only [hX1])]; linarith only []
  have brl : |val (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).2| ≤ 1 := by
    linarith only [hrl, hqx, hx1]
  obtain ⟨ftl, etl⟩ := addM_err m ft0 frl (b1023'' (by
    have := abs_add_le (val (ExecFloat.Binary.sub (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1
      (ExecFloat.Binary.sub (ExecFloat.Binary.add x
        (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m) x m) m))
      (val (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).2)
    linarith only [this, bt0, brl]))
  have etl' := weakM etl
  rw [w52''] at etl'
  obtain ⟨k1, k2⟩ := acm_t hX1 hq0 hRq hnew hrl eth et0' etl' le_rfl
  exact ⟨fth, ftl, k2, k1⟩

end Mathri.Asinh
