/-
The reduction of the kernel of `p1` of the binary64 `exp` and `exp10` with FMA in every rounding mode
(`Mathri.Exp2.Deg4`): `n` next to `x/Λ` from the shifted argument, and `z = x - n·H` for `H ≈ Λ`.
-/
module

public import Mathri.Exp.F64.CR.AnyFn
public import Mathri.IR.Mode64
import Mathri.Exp.F64.CR.AnyRed
import Mathri.Exp.F64.Inst
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeZiv

@[expose] public section

namespace Mathri.Exp2.Deg4

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `s = fma(x, INV, SH)` in the mode `m`. -/
noncomputable def sM (m : Mode) (inv : Nat) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma x (d64 inv) (d64 Mathri.Exp.wSH52) m

/-- `k = s - SH`. -/
noncomputable def kM (m : Mode) (inv : Nat) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (sM m inv x) (d64 Mathri.Exp.wSH52) m

/-- `z = fma(-k, H, x)`. -/
noncomputable def zM (m : Mode) (inv wH : Nat) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-(kM m inv x)) (d64 wH) x m

set_option maxHeartbeats 1000000 in
/-- **The reduction** by multiples of a step `Λ ≈ H`, for a multiplier `C ≈ 1/Λ`. -/
theorem deg4_red (m : Mode) {inv wH : Nat} {x : Binary64} {C H Lam : ℝ} (hx : Fin64 x) (fc : Fin64 (d64 inv))
    (vc : val (d64 inv) = C) (fh : Fin64 (d64 wH)) (vh : val (d64 wH) = H) (hXC : |val x * C| ≤ 518000)
    (hL0 : 0 < Lam) (hL1 : Lam ≤ 136 / 100000) (hCL : |val x * C * Lam - val x| ≤ 1 / 10 ^ 8)
    (hHL : |H - Lam| ≤ 5 / 10 ^ 20) :
    ∃ n : ℤ, -518400 ≤ n ∧ n ≤ 518400 ∧ |(n : ℝ)| ≤ 518400 ∧ Fin64 (kM m inv x) ∧ val (kM m inv x) = n ∧
      (ExecFloat.Binary.toNatBits (sM m inv x) : ℤ) % 4503599627370496 = 2251799813685248 + n ∧
      Fin64 (zM m inv wH x) ∧ |val (zM m inv wH x) - (val x - n * H)| ≤ 1 / 10 ^ 18 ∧
      |val (zM m inv wH x) - (val x - n * Lam)| ≤ 3 / 10 ^ 14 ∧ |val x - n * Lam| ≤ Lam + 1 / 10 ^ 8 := by
  obtain ⟨n, -, hnp, fk, vk, hmod⟩ := Mathri.Exp.ac_s m
    (E := { Mathri.Exp.F64.Inst.E with wInv := inv }) hx fc vc (hXC.trans (by norm_num))
  change Fin64 (kM m inv x) at fk
  change val (kM m inv x) = n at vk
  change (ExecFloat.Binary.toNatBits (sM m inv x) : ℤ) % 4503599627370496 = _ at hmod
  have hna : |(n : ℝ)| ≤ 518001 := by
    have := abs_le_of_sub hnp; linarith only [this, hXC]
  obtain ⟨n1, n2⟩ := abs_le.1 hna
  have hz0 : |val x - n * Lam| ≤ Lam + 1 / 10 ^ 8 := by
    have e : val x - n * Lam = -((n - val x * C) * Lam) - (val x * C * Lam - val x) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hL0]
    have := mul_le_mul_of_nonneg_right hnp hL0.le
    linarith only [this, hCL]
  have hd : |(val x - n * H) - (val x - n * Lam)| ≤ 26 / 10 ^ 15 := by
    rw [show (val x - n * H) - (val x - n * Lam) = -(n * (H - Lam)) by ring, abs_neg, abs_mul]
    refine (mul_le_mul hna hHL (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hzH : |val x - n * H| ≤ 2 / 1000 := by
    have := abs_le_of_sub hd; norm_num at this hz0 ⊢; linarith only [this, hz0, hL1]
  have vnk : val (-(kM m inv x)) = -n := by rw [val_neg fk, vk]
  have fnk : Fin64 (-(kM m inv x)) := neg_fin fk
  have hHa : |val (d64 wH)| ≤ 1 := by
    rw [vh]; have := abs_le_of_sub hHL; rw [abs_of_pos hL0] at this; norm_num at this ⊢
    linarith only [this, hL1]
  have hxa : |val x| ≤ 2000 := by
    have e : val x = (val x - n * Lam) + n * Lam := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hL0]
    have := mul_le_mul hna hL1 hL0.le (by norm_num)
    norm_num at hz0 this ⊢; linarith only [hz0, this, hL1]
  obtain ⟨fz, ez, -⟩ := rm_fma m fnk fh hx (A := 518001) (by rw [vnk, abs_neg]; exact hna) hHa hxa (by norm_num)
  rw [vnk, vh, show -(n : ℝ) * H + val x = val x - n * H by ring] at ez
  have ez' := weakM ez
  have e1 : |val (zM m inv wH x) - (val x - n * H)| ≤ 1 / 10 ^ 18 := by
    change |val (ExecFloat.Binary.fma (-(kM m inv x)) (d64 wH) x m) - _| ≤ _
    norm_num at ez' ⊢; linarith only [ez', hzH]
  refine ⟨n, ?_, ?_, hna.trans (by norm_num), fk, vk, hmod, fz, e1, ?_, hz0⟩
  · have : (-518400 : ℝ) ≤ n := by linarith only [n1]
    exact_mod_cast this
  · have : (n : ℝ) ≤ 518400 := by linarith only [n2]
    exact_mod_cast this
  · refine (abs_sub_le _ (val x - n * H) _).trans ?_
    norm_num at e1 hd ⊢; linarith only [e1, hd]

end Mathri.Exp2.Deg4
