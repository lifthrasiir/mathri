/-
The correctly rounded binary64 `exp` of `Mathri.Exp.F64.Fn` against its promise, from its kernel
(`Ef64Inst`) and the promise of its accurate path (`ExpAccSpec64`).

The main path is the binary64 `exp2`'s on `x/log 2` (`e64CRMainG_spec`); the shell returns `1` for
`|x| < 2^-56`, which is `RN(e^x)` there, and `+0` from `-1075·log 2` down, where `e^x` is at most
half the smallest subnormal.
-/
module

public import Mathri.Exp.F64.Spec
import Mathri.Exp2.F64.CR.Spec
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the accurate path promises. -/
def ExpAccSpec64 (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → -1075 * Real.log 2 < val x → val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2 →
    1 / 2 ^ 56 ≤ |val x| →
    Fin64 (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∧
      val (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) = Model.roundAt fmt (Real.exp (val x))

/-- `RN(e^x) = 1` for `|x| < 2^-56`. -/
theorem roundAt_exp_tiny64 {x : ℝ} (h : |x| < 1 / 2 ^ 56) : Model.roundAt fmt (Real.exp x) = 1 := by
  have ht : |Real.exp x - 1| ≤ 1 / 2 ^ 55 := by
    have := Real.abs_exp_sub_one_le (x := x) (by linarith only [h])
    linarith only [this, h]
  have ht' := abs_le.1 ht
  have d := round_nearest (onGrid_int 1 (by norm_num)) (Real.exp x)
  push_cast at d
  have d1 := abs_le.1 (d.trans (show |1 - Real.exp x| ≤ 1 / 2 ^ 55 by rwa [abs_sub_comm]))
  have := grid_eq_pow (j := 0) (onGrid_roundAt (Real.exp x))
    (by rw [zpow_zero]; linarith only [d1.1, ht'.1])
    (by rw [zpow_zero]; linarith only [d1.2, ht'.2])
  rwa [zpow_zero] at this

/-- **`cr` is correctly rounded**, around any kernel that meets `E64KerOK`. -/
theorem efCRFG_spec {ker : Ker64} (hK : EfKerGood ker) {acc : BitVec 64 → Binary64}
    (hA : ExpAccSpec64 acc) : ExpSpec64CR (e64ShellG wHiE64 wLoE64 (e64CRMainG wSubE64 ker acc)) := by
  refine ⟨fun x hx hhi => ?_, efShell_ends _⟩
  have hL := Mathri.Real.log2_pos
  rcases efShell_fin (e64CRMainG wSubE64 ker acc) hx hhi with
    ⟨hl, he⟩ | ⟨ht, he⟩ | ⟨hl, hX, ht, he⟩
  · rw [he, Mathri.Real.exp_eq_two_rpow,
      roundAt_two_rpow_m1075 (by rw [div_le_iff₀ hL]; exact hl)]
    exact zero64_spec
  · rw [he, roundAt_exp_tiny64 ht]; exact wOne64_spec
  · rw [he]
    have hhi' : val x / Real.log 2 ≤ 1024 - 1 / 2 ^ 45 := by rw [div_le_iff₀ hL]; exact hX
    have hA' := hA x hx hl hX ht
    rw [Mathri.Real.exp_eq_two_rpow] at hA' ⊢
    exact e64CRMainG_spec (hK x hx hl hhi) hhi' (wordE_sub_iff hx ht) hA'

/-- **`cr` is correctly rounded.** -/
private theorem efCRF64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {acc : BitVec 64 → Binary64} (hA : ExpAccSpec64 acc) :
    ExpSpec64CR (efCRF64 E acc) :=
  efCRFG_spec (fun _ hx hl hhi => efKer64_spec hI hx hl hhi) hA

/-- **`cr` as a program is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem efCRFn64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) (hA : ExpAccSpec64 accF) (name : String) :
    ExpSpec64CR (efCRFn64 E acc name).run := by
  rw [show (efCRFn64 E acc name).run = efCRF64 E accF from funext (efCRFn64_run E hacc name)]
  exact efCRF64_spec hI hA

end Mathri.Exp
