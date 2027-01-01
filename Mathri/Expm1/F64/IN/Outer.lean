/-
What `expm1_in` runs outside the range of its fast path, with no axiom: the ends at once for a tiny `x` and a huge
one, by selects (`Mathri.F64.outerSFn`), else the earlier program:

    |x| < 2^-54       x and its neighbour above, `[x, x]` at ±0
    x ≥ 712           [largest finite, ∞]
    x ≤ -712          [-1, -1 + 2^-53]
-/
module

public import Mathri.Expm1.Spec
public import Mathri.F64.OuterSgn
import Mathri.Exp2.F64.CR.Quick
import Mathri.Expm1.F64.IN.Spec
import Mathri.Expm1.F64.Tiny
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Sinh.F64.IN.Big

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The words of `2^-54` and `712`. -/
def wOutLoM : ℕ := 0x3c90000000000000
def wOutHiM : ℕ := 0x4086400000000000

def expm1Outer : OuterS :=
  ⟨0x7fefffffffffffff, 0xbfefffffffffffff, some (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))⟩

/-- `expm1_in` outside the fast path. -/
def expm1OuterFn (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  outerSFn expm1Outer wOutLoM wOutHiM slow slowName name

/-- **`expm1OuterFn` encloses strictly**, given a slow path that does. -/
theorem expm1OuterFn_spec {slow : Fn1DI} (hS : Expm1Spec64In slow.run) (slowName name : String) :
    Expm1Spec64In (expm1OuterFn slow slowName name).run := by
  obtain ⟨s1, s2, s3, s4⟩ := hS
  have w1 : wordAbs wOutLoM = 1 / 2 ^ 54 := by unfold wordAbs wOutLoM; norm_num
  have w2 : wordAbs wOutHiM = 712 := by unfold wordAbs wOutHiM; norm_num
  have key := outerSFn_or (o := expm1Outer) (S := wOutLoM) (B := wOutHiM) (by decide) (by decide) (by decide)
    (F := fun t => Real.exp t - 1)
    (fun x hx h => by
      change (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) &&& _ = _
      rw [BitVec.and_assoc, BitVec.and_self]
      refine BitVec.eq_of_toNat_eq ((word64_abs_toNat x).trans ?_)
      by_contra hc
      exact (val_word_sign x hx).2.2.1 hc h)
    (fun x hx h => em_tiny_encl hx (by rwa [w1] at h))
    (fun x hx h => by
      rw [w2] at h
      unfold OuterS.far
      split_ifs with hv
      · rw [abs_of_neg hv] at h
        exact em_lo_trunc (by unfold emLoT; norm_num; linarith only [h])
      · rw [abs_of_nonneg (not_lt.1 hv)] at h
        exact Mathri.Sinh.maxF_truncOK (em_big (by norm_num; linarith only [h]))) slow slowName name
  have hslow (x : Binary64) (h : ¬ Fin64 x) := (key x).resolve_right fun h' => h h'.1
  refine ⟨fun x hx => ?_, fun x hx => ?_, (hslow _ (by decide)).trans s3, (hslow _ (by decide)).trans s4⟩
  · exact (key x).elim (fun e => (congrArg (fun r => EnclX r.1 r.2 _) e).mpr (s1 x hx)) (·.2.1)
  · exact (congrArg (fun r => ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true)
      (hslow x (not_fin_of_nan hx))).mpr (s2 x hx)

end Mathri.Expm1
