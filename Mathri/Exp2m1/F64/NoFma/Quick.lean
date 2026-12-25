/-
The fast paths of the binary64 `exp2m1` without FMA, on `Mathri.Exp2m1.kerN2` and the ends of
`Mathri.Expm1.F64.NoFma.M1End`, given a slow program of the same promise: correctly rounded
(`quick2NCR_spec`), faithful (`quick2NP0_spec`) and with strict ends (`quick2NIn_spec`), on the inputs of the
paths with FMA (`Mathri.Exp2m1.F64.Quick`) but for the ends, from `15/256` up in magnitude. They need no axiom.
-/
module

public import Mathri.Exp2m1.F64.NoFma.Ker
public import Mathri.Exp2m1.F64.Quick
public import Mathri.Expm1.F64.NoFma.M1End
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2m1.Real
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.Real.Exp2
public import Mathri.Exp2m1.Spec

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Expm1 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The word of `15/256`. -/
def quick2NLoIn : BitVec 64 := 0x3fae000000000000#64

private theorem quick2N_rngIn : M1Rng quick2NLoIn quick2Hi (15 / 256) (11) := by
  refine ⟨by decide, by decide, by decide, ?_, quick2_rngCR.hHi⟩
  change wordAbs 0x3fae000000000000 = 15 / 256; unfold wordAbs; norm_num

/-- `0x1.25p-61`, the half width of both tests. -/
def quick2DN : Nat := 0x3c22500000000000

variable {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
  (hs : quickShortOK T = true)
include hT hs

/-- **`exp2m1` with the fast path is correctly rounded**, given a correctly rounded slow path. -/
theorem quick2NCR_spec {slow : Fn1D} (hS : Exp2m1Spec64CR slow.run) (slowName name : String) :
    Exp2m1Spec64CR (m1CRnFn (kerN2 T) quick2LoCR quick2Hi quick2DN slow slowName name).run := by
  rw [funext (m1CRnFn_run (kerN2 T) quick2LoCR quick2Hi quick2DN slowName name · slow)]
  refine ⟨fun x hx h1024 => ?_, quick2_ends hS.2 (by norm_num) fun x hx => m1Shell_out quick2_rngCR _ _ hx⟩
  unfold m1CRFN
  rcases m1Shell quick2_rngCR (fun x => m1CREndN quick2DN ((kerN2 T).T x) ((kerN2 T).Q x) (slow.run x)) slow.run x
    with ⟨-, -, hxa, he⟩ | he
  · rw [he]
    exact m1CREndN_spec (d := 293 / 2 ^ 69) (by decide +kernel) (by norm_num) (by norm_num)
      (kerN2_ok hT hs hx hxa) (hS.1 x hx h1024)
  · rw [he]; exact hS.1 x hx h1024

/-- **`exp2m1` on the kernel alone is faithful**, given a faithful slow path. -/
theorem quick2NP0_spec {slow : Fn1D} (hS : Exp2m1Spec64 slow.run 0) (slowName name : String) :
    Exp2m1Spec64 (m1PnFn (kerN2 T) quick2LoP0 quick2Hi slow slowName name).run 0 := by
  rw [funext (m1PnFn_run (kerN2 T) quick2LoP0 quick2Hi slowName name · slow)]
  refine ⟨fun x hx h1024 => ?_, quick2_ends hS.2 (by norm_num) fun x hx => m1Shell_out quick2_rngP0 _ _ hx⟩
  unfold m1PFN
  rcases m1Shell quick2_rngP0 (fun x => ((kerN2 T).T x - d64 wOne64) + (kerN2 T).T x * (kerN2 T).Q x) slow.run x with ⟨-, hxl, hxa, he⟩ | he
  · rw [he, zpow_zero, one_mul]
    have hK := kerN2_ok hT hs hx hxa
    refine m1PN_faithful hK ?_
    have := m1OK_small (a := 317 / 100 / 2 ^ 63 + 6791 / 10 ^ 7 / 2 ^ 53) (b := 1 / 2 ^ 54)
      (c := 3 / 256 * (6931 / 10000) - (3 / 256 * (6931 / 10000)) ^ 2) hK
      (by push_cast; norm_num) (quick2_ge (by norm_num) hxl (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    push_cast; linarith only [this]
  · rw [he]; exact hS.1 x hx h1024

/-- **`exp2m1_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quick2NIn_spec {slow : Fn1DI} (hS : Exp2m1Spec64In slow.run) (slowName name : String) :
    Exp2m1Spec64In (m1InnFn (kerN2 T) quick2NLoIn quick2Hi quick2DN slow slowName name).run := by
  rw [funext (m1InnFn_run (kerN2 T) quick2NLoIn quick2Hi quick2DN slowName name · slow)]
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hout : ∀ x : Binary64, ¬ Fin64 x →
      m1InFN (kerN2 T) quick2NLoIn quick2Hi quick2DN slow.run x = slow.run x :=
    fun x hx => m1Shell_out quick2N_rngIn _ _ fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold m1InFN
    rcases m1Shell quick2N_rngIn (fun x => nbrSelS (m1InEndsN quick2DN ((kerN2 T).T x) ((kerN2 T).Q x)) (slow.run x))
      slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]
      have hK := kerN2_ok hT hs hx hxa
      refine nbrSelS_enclX (fun hn => m1InEndsN_spec (d := 293 / 2 ^ 69) (by decide +kernel)
        (by norm_num) (by norm_num) hK ?_ hn) (hin x hx)
      have h1 := m1OK_small (a := 293 / 2 ^ 69 + 2499 / 10000 / 2 ^ 54 * (7 / 10 ^ 4))
        (b := 2499 / 10000 / 2 ^ 54) (c := 15 / 256 * (6931 / 10000) - (15 / 256 * (6931 / 10000)) ^ 2) hK (by push_cast; norm_num)
        (quick2_ge (by norm_num) hxl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left (m1OK_sub hK (by push_cast; norm_num))
        (by norm_num : (0 : ℝ) ≤ 2499 / 10000 / 2 ^ 54)
      push_cast; linarith only [h1, h2]
    · rw [he]; exact hin x hx
  · rw [hout x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hout inf64 (by decide)]; exact hinf
  · rw [hout ninf64 (by decide)]; exact hninf

end Mathri.Exp2m1
