/-
Directed exp2m1 and exp10m1 without FMA. Use the outer arm from the
polynomial cutoff to 2048. The two common ends of a log-uniform vector
share a branch. Mask x before the small product to keep large inputs out.
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Slope
public import Mathri.F64.Special
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.Promise

@[expose] public section
namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

def bxLimit : ℕ := 0x40a0000000000000

/-- The only flag for large inputs is overflow for finite positive x. -/
def bxEndsIR (w s : ℕ) (p : ℤ) : Exp [.f64] .f64 :=
  let over : Exp [.f64] .bool := .ult (.isub (.bits64 (v# 0)) (.word 0x40a0000000000000#64))
    (.word 0x3f50000000000000#64)
  .flag .overflow (.ite over (.f64 0x7fe0000000000000) (.f64 0)) <|
    .let_ "a" (.ite (smallE s) (v# 0) (.f64 0)) <|
    .let_ "r" (if p = 0 then raisedIR w else .mul64 (v# 0) (.f64 w)) <|
    .ite (.ult (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64)) (.word (.ofNat 64 s))) (v# 0)
      (.ite (.ult (.bits64 (v# 2)) (.word 0x8000000000000000#64))
        (.ofBits64 (.word 0x7ff0000000000000#64)) (.f64 wMOne))

theorem bxEndsIR_evalM (m : Mode) (pool : ℕ → Binary32) (x : Binary64) (w s : ℕ) (p : ℤ)
    (h : s < 2^63) :
    (bxEndsIR w s p).evalM m pool (.cons x .nil) =
      if ExecFloat.Binary.toNatBits x % 2^63 < s then bxMul m (d64 w) x p
      else if ExecFloat.Binary.toNatBits x < 2^63 then inf64 else d64 wMOne := by
  have hv : s < 2^64 := by omega
  by_cases hp : p = 0 <;>
    simp only [bxEndsIR, bxMul, Exp.evalM, Env.get, smallE, axE, hp, ite_true, ite_false,
      raisedIR_evalM, decide_eq_true_eq, BitVec.toNat_ofNat, word64_abs_toNat,
      Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (toNatBits_lt64 x),
      show (0x8000000000000000#64).toNat = 2^63 from rfl, inf64, d64] <;>
    split_ifs <;> rfl

/-- In the narrow gap from 2^-58 to 2^-56 for exp10m1 at p = 0, keep
the scaled double-double product. Other cases go straight to the polynomial. -/
def bxNearIR (B : BaseNfW) (s : ℕ) : Exp [.u64,.f64] .f64 :=
  let arm : Exp [.u64,.f64] .f64 := .let_ "x" (v# 1) (bxArmNfIR B.toBaseW bxFixIR)
  if s = wTinyB.toNat then arm
  else .ite (.ult (v# 0) (.word wTinyB))
    (.let_ "x" (v# 1) (bxTinyNfIR B.toBaseW)) arm

def bxHighIR (B : BaseNfW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])) :
    Exp [.u64,.f64] .f64 :=
    (.let_ "x" (v# 1)
      (.ite (.ult (.word B.farU) (.bits64 (v# 0))) bxFarNfIR
        (.ite (.expect (.ult (v# 1) (.word B.wSq)) true) (bxKerNfIR kerIR armFixIR)
          (.ite (.ult (.word B.wTop) (.bits64 (v# 0))) emNfOvfIR
            (.note (.rem "Next to overflow: b^x = (b^(x/2))^2.") <|
              .let_ "h" (.mul64 (v# 0) (.f64 wHalfE))
                (.unpack (names := ["th", "fl", "sb"]) kerIR emNfSqIR))))))

def bxWideFn (B : BaseNfW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]))
    (w s : ℕ) (p : ℤ) (name : String) : Fn1D :=
  ⟨name, .ite (.expect (rangeE B.aPoly.toNat bxLimit) true)
    (.let_ "a" axE (bxHighIR B kerIR))
    (.ite (rangeE s B.aPoly.toNat) (.let_ "a" axE (bxNearIR B s)) (bxEndsIR w s p))⟩

theorem bxWideFn_runM {B : BaseNfW} {ker : BaseKer}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    (hk : KerEval ker kerIR) (w s : ℕ) (p : ℤ) (name : String) (m : Mode) (x : Binary64)
    (hs : s ≤ wTinyB.toNat) (ht : wTinyB.toNat < B.aPoly.toNat) (hb : B.aPoly.toNat < bxLimit) :
    (bxWideFn B kerIR w s p name).runM m x =
      if ExecFloat.Binary.toNatBits x % 2^63 < s then bxMul m (d64 w) x p
      else if ExecFloat.Binary.toNatBits x % 2^63 < bxLimit then bxNfF B ker m x
      else if ExecFloat.Binary.toNatBits x < 2^63 then inf64 else d64 wMOne := by
  have hbl : bxLimit < 2^63 := by decide
  have hs' : s < 2^63 := by omega
  let pool : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w
  have a := rangeE_iff m pool x hb hbl
  have b := rangeE_iff m pool x (hs.trans_lt ht) (hb.trans hbl)
  have c := bxEndsIR_evalM m pool x w s p hs'
  unfold bxWideFn Fn1D.runM
  dsimp only [pool] at a b c
  simp only [Exp.evalM, a, b, c]
  let z := ExecFloat.Binary.toNatBits x % 2^63
  by_cases small : z < s
  · have noA : ¬(B.aPoly.toNat ≤ z ∧ z < bxLimit) := by omega
    have noB : ¬(s ≤ z ∧ z < B.aPoly.toNat) := by omega
    rw [ite_eq_right noA, ite_eq_right noB, ite_eq_left small, ite_eq_left small]
  rw [ite_eq_right small, ite_eq_right small]
  by_cases big : z < bxLimit
  · rw [ite_eq_left big, ← bxNfFn_runM hk name]
    by_cases low : z < B.aPoly.toNat
    · have noA : ¬(B.aPoly.toNat ≤ z ∧ z < bxLimit) := by omega
      have yesB : s ≤ z ∧ z < B.aPoly.toNat := by omega
      rw [ite_eq_right noA, ite_eq_left yesB]
      simp only [bxNfFn, Fn1D.runM, bxNfIR, bxNearIR, axE, Exp.evalM, Env.get,
        decide_eq_true_eq, word64_abs_toNat, show ExecFloat.Binary.toNatBits x % 2^63 < B.aPoly.toNat from low]
      rw [ite_true]
      by_cases eq : s = wTinyB.toNat
      · have n : ¬ExecFloat.Binary.toNatBits x % 2^63 < wTinyB.toNat := by change ¬z < _; omega
        simp only [eq, ite_true, n, ite_false, Exp.evalM, Env.get]
      · simp only [eq, ite_false, Exp.evalM, Env.get, decide_eq_true_eq, word64_abs_toNat]
    · have yesA : B.aPoly.toNat ≤ z ∧ z < bxLimit := by omega
      rw [ite_eq_left yesA]
      simp only [bxNfFn, Fn1D.runM, bxNfIR, bxHighIR, axE, Exp.evalM, Env.get,
        decide_eq_true_eq, word64_abs_toNat, show ¬ExecFloat.Binary.toNatBits x % 2^63 < B.aPoly.toNat from low, ite_false]
  · have noA : ¬(B.aPoly.toNat ≤ z ∧ z < bxLimit) := by omega
    have noB : ¬(s ≤ z ∧ z < B.aPoly.toNat) := by omega
    rw [ite_eq_right noA, ite_eq_right noB, ite_eq_right big]

end Mathri.Expm1
