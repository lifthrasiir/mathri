/-
The correctly rounding FMA-free binary64 `cosh` and `sinh` programs of the directed modes, as MathriIR
programs and their Lean models (`Mathri.Sinh.chNfCRF`, `shaNfCRF`): NaN, or the value rounded in the mode.
Each path gives a double-double `h + l` of `f(x)` scaled by `2^(1-ie)`; `nfZEnd` renormalises it, applies
Ziv's test in the mode, and scales back. With `a = |x|`:

    a tiny      x moved away from zero (sinh), 1 moved up (cosh)
    a < 1/16    sinh: the double-double (a, a s q) of the odd Taylor terms
    a <= 22     (e^a ∓ e^-a)/2 from `exp`'s kernel of every mode without FMA on a and -a
    above       e^a/2 from the kernel

`mathri_sinh_cr` and `mathri_cosh_cr` run them on `2^-1020 ≤ |x| < 690` outside round-to-nearest
(`Mathri.AltDir64`).
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.SinhFn
public import Mathri.F64.ModeEnds
public import Mathri.Expm1.F64.AnyMode.Ends

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 zivDDN zivDDNIR zivDDNIR_evalM)
open Mathri.Expm1 (powW armK wNfStep)
open Mathri.Exp (acKerNf acKerNfIR acKerNfIR_evalM)

/-- `2^-59`. -/
def wNfE59 : Nat := 0x3c40000000000000
/-- `2^-60`. -/
def wNfE60 : Nat := 0x3c30000000000000
/-- `2.0`. -/
def wNfTwo : Nat := 0x4000000000000000
/-- `2^-27`: below it `cosh x` is `1` moved up. -/
def wNfZTiny : BitVec 64 := 0x3e40000000000000#64
/-- `2^-10`: below it `cosh` is a polynomial. -/
def wNfZCosh : BitVec 64 := 0x3f50000000000000#64
/-- `1/2`. -/
def wNfZHalf : BitVec 64 := 0x3fe0000000000000#64
/-- The word of the undecided NaN. -/
def wNfZNaN : BitVec 64 := 0x7ff8000000000000#64

/-! ## The end of every path -/

/-- `h + l` renormalised, tested with the width `E`, and multiplied by `two/2`. -/
def nfZEnd (m : Mode) (E h l two : Binary64) : Binary64 :=
  let s := ExecFloat.Binary.add h l m
  let t := ExecFloat.Binary.sub l (ExecFloat.Binary.sub s h m) m
  let z := zivDDN m E s t
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) = wNfZNaN then z
  else ExecFloat.Binary.mul (ExecFloat.Binary.mul z two m) (d64 wHalfC) m

private theorem ite_ite_nan (c : Prop) [Decidable c] (a n : Binary64) (f : Binary64 → Binary64)
    (hn : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits n) = wNfZNaN) :
    (if c then
        (if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) = wNfZNaN then a else f a) else n) =
      if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (if c then a else n)) = wNfZNaN
      then (if c then a else n) else f (if c then a else n) := by
  by_cases h : c
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, ite_eq_left hn]

/-- `nfZEnd` on `[two, E, l, h, …]`. -/
def nfZEndIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Renormalise h + l (Fast2Sum), test it, scale back.") <|
  .let_ "s" (.add64 (v# 3) (v# 2))
  (.let_ "t" (.sub64 (v# 3) (.sub64 (v# 0) (v# 4)))
  (.note (.rem "Rounding test: lb and ub are s + t moved down and up by s E, more than the error. If \
they differ, the result is undecided.") <|
    .let_ "w" (.mul64 (v# 1) (v# 3))
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0)))
    (.let_ "z" (v# 1)
      (.ite (.eq (.bits64 (v# 0)) (.word wNfZNaN)) (v# 0)
        (.mul64 (.mul64 (v# 0) (v# 6)) (.f64 wHalfC))))
    (.ofBits64 (.word wNfZNaN)))))))

theorem nfZEndIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (two E l h : Binary64)
    (ρ : Env Γ) :
    nfZEndIR.evalM m pool (.cons two (.cons E (.cons l (.cons h ρ)))) = nfZEnd m E h l two := by
  unfold nfZEndIR nfZEnd
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  unfold zivDDN Mathri.F64.zivEq Mathri.F64.lbDD Mathri.F64.ubDD
  have hn : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64)) = wNfZNaN := by
    decide +kernel
  exact ite_ite_nan _ (ExecFloat.Binary.add (ExecFloat.Binary.add h l m)
      (ExecFloat.Binary.sub (ExecFloat.Binary.sub l (ExecFloat.Binary.sub
        (ExecFloat.Binary.add h l m) h m) m)
        (ExecFloat.Binary.mul (ExecFloat.Binary.add h l m) E m) m) m) _
    (fun z => ExecFloat.Binary.mul (ExecFloat.Binary.mul z two m) (d64 wHalfC) m) hn

/-! ## `cosh` -/

/-- The double-double of the middle path of `cosh`, from the kernel on `a` and `-a`. -/
noncomputable def chNfMidHL (m : Mode) (k k2 : Binary64 × Binary64 × BitVec 64) :
    Binary64 × Binary64 :=
  let D := chaD k.2.2 k2.2.2
  let N := ExecFloat.Binary.mul k2.1 D m
  let h := ExecFloat.Binary.add k.1 N m
  let e := ExecFloat.Binary.sub N (ExecFloat.Binary.sub h k.1 m) m
  (h, ExecFloat.Binary.add
    (ExecFloat.Binary.add (ExecFloat.Binary.mul k2.2.1 D m) k.2.1 m) e m)

/-- `a²(1/2 + a²/24)`, the low part of `cosh` below `2^-10`. -/
noncomputable def chNfSmallL (m : Mode) (a : Binary64) : Binary64 :=
  let s := ExecFloat.Binary.mul a a m
  ExecFloat.Binary.mul s (ExecFloat.Binary.add (ExecFloat.Binary.mul s (d64 wC24) m)
    (d64 wHalfC) m) m

/-- The correctly rounding `cosh` in the mode `m`. -/
noncomputable def chNfCRF (m : Mode) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& wAbsMask
  if ax.toNat < wNfZTiny.toNat then ExecFloat.Binary.add (d64 wNfOne) (d64 wNfStep) m
  else
    let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
    if ax.toNat < wNfZCosh.toNat then
      nfZEnd m (d64 wNfE60) (d64 wOneC) (chNfSmallL m a) (d64 wNfTwo)
    else
    let k := acKerNf m a
    if (d64 wT22 : Binary64) < a then nfZEnd m (d64 wNfE60) k.1 k.2.1 (powW (armK k.2.2))
    else
      let hl := chNfMidHL m k (acKerNf m (-a))
      nfZEnd m (d64 wNfE60) hl.1 hl.2 (powW (armK k.2.2))

/-- The program of `cosh` on `x` (variable 0). -/
def chNfCRIR : Exp [.f64] .f64 :=
  .note (.rem "cosh x, or NaN when the rounding is not decided. a = |x|.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word wAbsMask))
  (.ite (.ult (v# 0) (.word wNfZTiny))
    (.note (.rem "1 < cosh x < 1 + 2^-55: 1 + 2^-1022 rounds it.") <|
      .add64 (.f64 wNfOne) (.f64 wNfStep))
  (.let_ "a" (.ofBits64 (v# 0))
  (.ite (.ult (v# 1) (.word wNfZCosh))
    (.note (.rem "a < 2^-10: cosh a ~ 1 + s (1/2 + s/24), s = a^2") <|
    .let_ "s" (.mul64 (v# 0) (v# 0))
    (.let_ "p" (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.f64 wC24)) (.f64 wHalfC)))
    (.let_ "h" (.f64 wOneC) (.let_ "l" (v# 1) (.let_ "E" (.f64 wNfE60)
    (.let_ "two" (.f64 wNfTwo) nfZEndIR))))))
  (.unpack (names := ["th", "fl", "sb"]) acKerNfIR
  (.ite (.lt64 (.f64 wT22) (v# 3))
    (.note (.rem "a > 22: e^-a does not count") <|
      .let_ "h" (v# 2) (.let_ "l" (v# 2) (.let_ "E" (.f64 wNfE60)
      (.let_ "two" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (.shl (.shr (v# 3) 12) 52)))
        nfZEndIR))))
  (.let_ "na" (.neg64 (v# 3))
  (.unpack (names := ["th", "fl", "sb"]) acKerNfIR
  (.note (.rem "D = 2^(ie2 - ie), by the exponent field; N = th2 D is exact") <|
  .let_ "D" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64)
      (.isub (.shl (.shr (v# 0) 12) 52) (.shl (.shr (v# 4) 12) 52))))
  (.let_ "N" (.mul64 (v# 3) (v# 0))
  (.let_ "h" (.add64 (v# 8) (v# 0))
  (.let_ "e" (.sub64 (v# 1) (.sub64 (v# 0) (v# 9)))
  (.let_ "l" (.add64 (.add64 (.mul64 (v# 5) (v# 3)) (v# 9)) (v# 0))
  (.let_ "hh" (v# 2) (.let_ "ll" (v# 1) (.let_ "E" (.f64 wNfE60)
  (.let_ "two" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (.shl (.shr (v# 12) 12) 52)))
    nfZEndIR))))))))))))))))

/-- The program of `cosh`, named `name`. -/
def chNfCRFn (name : String) : Fn1D := ⟨name, chNfCRIR⟩

theorem chNfCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (chNfCRFn name).runM m x = chNfCRF m x := by
  unfold chNfCRFn chNfCRF Fn1D.runM chNfCRIR
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, acKerNfIR_evalM, nfZEndIR_evalM,
    decide_eq_true_eq]
  rfl

end Mathri.Sinh
