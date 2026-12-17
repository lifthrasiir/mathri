/-
The correctly rounded binary64 `exp10` (`mathri_exp10_cr`), with and without FMA: the programs of
`Mathri.Exp10.F64.Fn` and `Mathri.Exp10.F64.NoFma` with the main path of the correctly rounded
binary64 `exp2` (`Mathri.Exp2.e64CRMainIRG`): the kernel's result when its rounding test passes,
else the accurate path. Against its promise from the kernel (`E10Inst64`, `E10nRedInst`) and the
promise of its accurate path (`Exp10AccSpec64`).

The main path is the binary64 `exp2`'s on `x·log2 10` (`e64CRMainG_spec`); the shell returns `1`
for `|x| < 2^-56`, which is `RN(10^x)` there, and `+0` where `x·log2 10 ≤ -1075`, where `10^x` is
at most half the smallest subnormal.
-/
module

public import Mathri.Exp10.F64.NoFma
import Mathri.Exp2.F64.CR.Spec
import Mathri.F64.Exact
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the accurate path promises. -/
def Exp10AccSpec64 (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → -1075 < val x * (Real.log 10 / Real.log 2) →
    val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45 → 1 / 2 ^ 56 ≤ |val x| →
    Fin64 (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∧
      val (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) =
        Model.roundAt fmt ((10 : ℝ) ^ val x)

/-- `cr` with FMA. -/
def e10CRFn64 (E : E10Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1D :=
  ⟨name, e64ShellIRG wHiT64 wLoT64 (e64CRMainIRG wSubT64 (e10Ker64IR E) acc)⟩

/-- `cr` without FMA. -/
def e10nCRFn64 (En : E10nWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1D :=
  ⟨name, e64ShellIRG wHiT64 wLoT64 (e64CRMainIRG wSubT64 (e10nKer64IR En) acc)⟩

/-- `|10^x - 1| ≤ 3·2^-56` for `|x| < 2^-56`. -/
private theorem exp10_tiny64 {x : ℝ} (h : |x| < 1 / 2 ^ 56) : |(10 : ℝ) ^ x - 1| ≤ 3 / 2 ^ 56 := by
  have hL : Real.log 10 ≤ 231 / 100 := by
    have := ln10_mem.2
    have : (ln10Hi : ℝ) ≤ 231 / 100 := by unfold ln10Hi; norm_num
    linarith
  have hy : |x * Real.log 10| ≤ 231 / 100 / 2 ^ 56 := by
    rw [abs_mul, abs_of_pos log10_pos]
    have := mul_le_mul h.le hL log10_pos.le (by norm_num)
    linarith only [this]
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := x * Real.log 10) (by linarith only [hy])
  have h2 : (x * Real.log 10) ^ 2 ≤ (231 / 100 / 2 ^ 56) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h3 := abs_sub_abs_le_abs_sub (Real.exp (x * Real.log 10) - 1) (x * Real.log 10)
  linarith only [h1, h2, h3, hy]

/-- `RN(10^x) = 1` for `|x| < 2^-56`. -/
theorem roundAt_exp10_tiny64 {x : ℝ} (h : |x| < 1 / 2 ^ 56) :
    Model.roundAt fmt ((10 : ℝ) ^ x) = 1 := by
  have ht := abs_le.1 (exp10_tiny64 h)
  have d := round_nearest (onGrid_int 1 (by norm_num)) ((10 : ℝ) ^ x)
  push_cast at d
  have d1 := abs_le.1 (d.trans (show |1 - (10 : ℝ) ^ x| ≤ 3 / 2 ^ 56 by
    rw [abs_sub_comm, abs_le]; exact ht))
  have := grid_eq_pow (j := 0) (onGrid_roundAt ((10 : ℝ) ^ x))
    (by rw [zpow_zero]; linarith only [d1.1, ht.1])
    (by rw [zpow_zero]; linarith only [d1.2, ht.2])
  rwa [zpow_zero] at this

/-- `RN(10^x) = 0` where `x·log2 10 ≤ -1075`. -/
private theorem roundAt_exp10_m1075 {x : ℝ} (h : x * (Real.log 10 / Real.log 2) ≤ -1075) :
    Model.roundAt fmt ((10 : ℝ) ^ x) = 0 := by
  rw [exp10_eq_two_rpow]; exact roundAt_two_rpow_m1075 h

/-- **`cr` is correctly rounded**, around any kernel that meets `E64KerOK`. -/
theorem e10CRFG_spec {ker : Ker64} (hK : E10KerGood ker) {acc : BitVec 64 → Binary64}
    (hA : Exp10AccSpec64 acc) :
    Exp10Spec64CR (e64ShellG wHiT64 wLoT64 (e64CRMainG wSubT64 ker acc)) := by
  refine ⟨fun x hx hhi => ?_, e10Shell_ends _⟩
  have hhi' := mul_log10_lt_iff.1 hhi
  rcases e10Shell_fin (e64CRMainG wSubT64 ker acc) hx hhi' with
    ⟨hl, he⟩ | ⟨ht, he⟩ | ⟨hl, hX, ht, he⟩
  · rw [he, roundAt_exp10_m1075 hl]; exact zero64_spec
  · rw [he, roundAt_exp10_tiny64 ht]; exact wOne64_spec
  · rw [he]
    have hA' := hA x hx hl hX ht
    rw [exp10_eq_two_rpow] at hA' ⊢
    exact e64CRMainG_spec (hK x hx hl hhi') hX (wordT_sub_iff hx ht) hA'

/-- **`cr` with FMA is correctly rounded**, for an accurate path program that computes `accF`. -/
theorem e10CRFn64_spec {E : E10Words} {inv : ℚ} {M : ℕ} {l2l c1 c2 c3 c4 : ℚ}
    (hI : E10Inst64 E inv M l2l c1 c2 c3 c4) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) (hA : Exp10AccSpec64 accF)
    (name : String) : Exp10Spec64CR (e10CRFn64 E acc name).run := by
  rw [show (e10CRFn64 E acc name).run =
      e64ShellG wHiT64 wLoT64 (e64CRMainG wSubT64 (e10Ker64 E) accF) from
    funext fun x => e64ShellIRG_eval wHiT64 wLoT64
      (fun x ax => e64CRMainIRG_eval wSubT64 (e10Ker64IR_Eval E) hacc x ax) x]
  exact e10CRFG_spec (fun _ hx hl hhi => e10Ker64_spec hI hx hl hhi) hA

/-- **`cr` without FMA is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem e10nCRFn64_spec {En : E10nWords} {inv : ℚ} {M : ℕ} {l2l c1 c2 c3 c4 : ℚ} {N : ℕ}
    {l2ln : ℚ} (hI : E10Inst64 En.E inv M l2l c1 c2 c3 c4) (hN : E10nRedInst En N l2ln)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR acc accF) (hA : Exp10AccSpec64 accF) (name : String) :
    Exp10Spec64CR (e10nCRFn64 En acc name).run := by
  rw [show (e10nCRFn64 En acc name).run =
      e64ShellG wHiT64 wLoT64 (e64CRMainG wSubT64 (e10nKer64 En) accF) from
    funext fun x => e64ShellIRG_eval wHiT64 wLoT64
      (fun x ax => e64CRMainIRG_eval wSubT64 (e10nKer64IR_Eval En) hacc x ax) x]
  exact e10CRFG_spec (fun _ hx hl hhi => e10nKer64_spec hI hN hx hl hhi) hA

end Mathri.Exp10
