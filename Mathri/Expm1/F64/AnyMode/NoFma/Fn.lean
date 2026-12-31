/-
The binary64 `expm1` of the directed modes without FMA on every finite `x`, as a MathriIR program and its
Lean model (`Mathri.Expm1.emNfF`), with `exp`'s kernel of every mode without FMA (`Mathri.Exp.acKerNf`):

    |x| ≤ 2^-53       x
    |x| < 1/16        the polynomial path (`Mathri.Expm1.polyArmNf`)
    x ≤ -40           -1 + 40·2^-100, which rounds as -1 + e^x does
    |x| < 708         the exp path (`Mathri.Expm1.expArmNf`)
    x ≤ 1024·log 2    e^x = (e^(x/2))², the square of the kernel's double-double
    otherwise         +∞, raising overflow

each double-double ending in `Mathri.F64.fixDD`, faithful. `mathri_expm1_pN` runs it outside
round-to-nearest (`Mathri.AltMode64`).
-/
module

public import Mathri.Expm1.F64.AnyMode.Fn
public import Mathri.Expm1.F64.AnyMode.NoFma.Poly
public import Mathri.Expm1.F64.AnyMode.NoFma.Arm
public import Mathri.Exp.F64.AnyMode.NoFma.KerFn
public import Mathri.F64.ProdM

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp Mathri.F64 FloatLib.Floats

/-- The word above `2^-53`: below it `expm1 x` is `x`. -/
def wNfTiny : BitVec 64 := 0x3ca0000000000001#64
/-- `-40`. -/
def wM40 : Nat := 0xc044000000000000
/-- The word of `708`. -/
def wNf708 : BitVec 64 := 0x4086200000000000#64
/-- The word of the largest binary64 below `1024·log 2`. -/
def wNfTop : BitVec 64 := 0x40862e42fefa39ef#64
/-- `2^1023`, and the word below the largest finite one. -/
def wNfHuge : Nat := 0x7fe0000000000000
def wNfMax : BitVec 64 := 0x7feffffffffffffe#64
/-- `+∞`. -/
def wNfInf : BitVec 64 := 0x7ff0000000000000#64

/-- The far end. -/
noncomputable def emNfFar (m : Mode) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (d64 wM40) (d64 wNegFar) m) (d64 wMOne) m

/-- The faithful square `y ≈ (th + fl)^2`. -/
noncomputable def sqNfY (m : Mode) (th fl : Binary64) : Binary64 :=
  fixDD m (ExecFloat.Binary.mul th th m)
    (ExecFloat.Binary.add (peM m false th th (ExecFloat.Binary.mul th th m))
      (ExecFloat.Binary.mul fl (ExecFloat.Binary.add (ExecFloat.Binary.add th th m) fl m) m) m)

/-- The end next to overflow, from the kernel's `(th, fl, sb)` on `x/2`. -/
noncomputable def emNfSq (m : Mode) (th fl : Binary64) (sb : BitVec 64) : Binary64 :=
  let p := ExecFloat.Binary.mul th th m
  let e := peM m false th th p
  let l := ExecFloat.Binary.add e
    (ExecFloat.Binary.mul fl (ExecFloat.Binary.add (ExecFloat.Binary.add th th m) fl m) m) m
  ExecFloat.Binary.mul (ExecFloat.Binary.mul (fixDD m p l) (powW (armK sb)) m) (powW (armK sb)) m

/-- Overflow. -/
noncomputable def emNfOvf (m : Mode) : Binary64 :=
  let y := ExecFloat.Binary.mul (d64 wNfHuge) (d64 wNfHuge) m
  if wNfMax.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat then ExecFloat.Binary.ofNatBits wNfInf.toNat else y

/-- The program's model. -/
noncomputable def emNfF (m : Mode) (x : Binary64) : Binary64 :=
  if (ux64 x &&& 0x7fffffffffffffff#64).toNat < wPolyA.toNat then
    if (ux64 x &&& 0x7fffffffffffffff#64).toNat < wNfTiny.toNat then x
    else fixDD m (polyArmNf m x).1 (polyArmNf m x).2.1
  else if wFarE.toNat < (ux64 x).toNat then emNfFar m
  else if (ux64 x &&& 0x7fffffffffffffff#64).toNat < wNf708.toNat then
    let r := acKerNf m x
    let p := expArmNf m x r.1 r.2.1 r.2.2
    ExecFloat.Binary.mul (fixDD m p.1 p.2.1) p.2.2.2 m
  else if wNfTop.toNat < (ux64 x).toNat then emNfOvf m
  else
    let r := acKerNf m (ExecFloat.Binary.mul x (d64 wHalfE) m)
    emNfSq m r.1 r.2.1 r.2.2

/-! ## The programs -/

/-- The kernel on `x` (variable 0), the exp path, then `k`. -/
def kerArmNfIR {Γ : List Ty} {t : Ty} (k : Exp (ArmCtx Γ) t) : Exp (.f64 :: Γ) t :=
  .unpack (names := ["th", "fl", "sb"]) acKerNfIR (armNfIR k)

theorem kerArmNfIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) {t : Ty} (k : Exp (ArmCtx Γ) t) :
    (kerArmNfIR k).evalM m pool (.cons x ρ) =
      k.evalM m pool (armNfEnv m x (acKerNf m x).1 (acKerNf m x).2.1 (acKerNf m x).2.2 ρ) := by
  simp only [kerArmNfIR, Exp.evalM, acKerNfIR_evalM]
  exact armNfIR_evalM m pool x _ _ _ ρ k

/-- The end next to overflow, on the kernel's `[sb, fl, th]` above `Γ`. -/
def emNfSqIR {Γ : List Ty} : Exp (.u64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "p" (.mul64 (v# 2) (v# 2))
  (.let_ "e" (peIR false (v# 3) (v# 3) (v# 0))
  (.let_ "l" (.add64 (v# 0) (.mul64 (v# 3) (.add64 (.add64 (v# 4) (v# 4)) (v# 3))))
  (.let_ "two" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (.shl (.shr (v# 3) 12) 52)))
  (.let_ "y" (.let_ "sh" (v# 3) (.let_ "tl" (v# 2) fixDDIR))
    (.mul64 (.mul64 (v# 0) (v# 1)) (v# 1))))))

theorem emNfSqIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (th fl : Binary64)
    (sb : BitVec 64) (ρ : Env Γ) :
    emNfSqIR.evalM m pool (.cons sb (.cons fl (.cons th ρ))) = emNfSq m th fl sb := by
  unfold emNfSqIR emNfSq powW armK wOneM
  simp only [Exp.evalM, Env.get, peIR_evalM, fixDDIR_evalM]

/-- Half the scaled square, for `cosh` and `sinh`. -/
noncomputable def emNfSqH (m : Mode) (th fl : Binary64) (sb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.mul (sqNfY m th fl) (powW (armK sb)) m)
    (ExecFloat.Binary.mul (powW (armK sb)) (d64 0x3fe0000000000000) m) m

def emNfSqHIR {Γ : List Ty} : Exp (.u64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "p" (.mul64 (v# 2) (v# 2))
  (.let_ "e" (peIR false (v# 3) (v# 3) (v# 0))
  (.let_ "l" (.add64 (v# 0) (.mul64 (v# 3) (.add64 (.add64 (v# 4) (v# 4)) (v# 3))))
  (.let_ "two" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (.shl (.shr (v# 3) 12) 52)))
  (.let_ "y" (.let_ "sh" (v# 3) (.let_ "tl" (v# 2) fixDDIR))
    (.mul64 (.mul64 (v# 0) (v# 1)) (.mul64 (v# 1) (.f64 0x3fe0000000000000)))))))

theorem emNfSqHIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (th fl : Binary64)
    (sb : BitVec 64) (ρ : Env Γ) :
    emNfSqHIR.evalM m pool (.cons sb (.cons fl (.cons th ρ))) = emNfSqH m th fl sb := by
  unfold emNfSqHIR emNfSqH sqNfY powW armK wOneM d64
  simp only [Exp.evalM, Env.get, peIR_evalM, fixDDIR_evalM]

/-- The overflow's result. -/
def emNfOvfIR {Γ : List Ty} : Exp Γ .f64 :=
  .note (.rem "Overflow: +inf in every mode; the product raises the flag.") <|
    .let_ "y" (.mul64 (.f64 wNfHuge) (.f64 wNfHuge))
      (.ite (.ult (.word wNfMax) (.bits64 (v# 0))) (.ofBits64 (.word wNfInf)) (v# 0))

theorem emNfOvfIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) :
    emNfOvfIR.evalM m pool ρ = emNfOvf m := by
  unfold emNfOvfIR emNfOvf d64
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]

/-- The program on `x` (variable 0). -/
def emNfIR : Exp [.f64] .f64 :=
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word wPolyA))
    (.ite (.ult (v# 0) (.word wNfTiny)) (v# 1) (.let_ "x" (v# 1) (polyNfIR polyFixIR)))
    (.let_ "x" (v# 1)
      (.ite (.ult (.word wFarE) (.bits64 (v# 0)))
        (.note (.rem "x <= -40: e^x < 2^-57, so e^x - 1 rounds as -1 + 40*2^-100 does.") <|
          .add64 (.mul64 (.f64 wM40) (.f64 wNegFar)) (.f64 wMOne))
        (.ite (.expect (.ult (v# 1) (.word wNf708)) true) (kerArmNfIR armFixIR)
          (.ite (.ult (.word wNfTop) (.bits64 (v# 0))) emNfOvfIR
            (.note (.rem "Next to overflow: e^x = (e^(x/2))^2.") <|
              .let_ "h" (.mul64 (v# 0) (.f64 wHalfE))
                (.unpack (names := ["th", "fl", "sb"]) acKerNfIR emNfSqIR)))))))

/-- The program, named `name`. -/
def emNfFn (name : String) : Fn1D := ⟨name, emNfIR⟩

theorem emNfFn_runM (name : String) (m : Mode) (x : Binary64) :
    (emNfFn name).runM m x = emNfF m x := by
  simp only [emNfFn, Fn1D.runM, emNfIR, emNfF, emNfFar, ux64, d64, Exp.evalM, Env.get,
    polyNfIR_evalM, polyNfFixIR_evalM, kerArmNfIR_evalM, armNfFixIR_evalM, emNfOvfIR_evalM,
    acKerNfIR_evalM, Env.pushT, List.reverseAux, emNfSqIR_evalM, decide_eq_true_eq]
  rfl

/-! ## The correctly rounding program -/

/-- The word below which the correctly rounding program returns `x + 2^-1074`. -/
def wNfCRTiny : BitVec 64 := 0x3c90000000000000#64
/-- `2^-1022`. -/
def wNfStep : Nat := 0x0010000000000000
/-- The least subnormal. -/
def wTinyStep : Nat := 1

/-- The correctly rounding program's model: NaN, or `e^x - 1` rounded in the mode. -/
noncomputable def emNfCRF (m : Mode) (x : Binary64) : Binary64 :=
  if (ux64 x &&& 0x7fffffffffffffff#64).toNat < wPolyA.toNat then
    if (ux64 x &&& 0x7fffffffffffffff#64).toNat < wNfCRTiny.toNat then
      ExecFloat.Binary.add x (d64 wTinyStep) m
    else zwF m (polyArmNf m x).1 (polyArmNf m x).2.1 (polyArmNf m x).2.2 id
  else if wFarE.toNat < (ux64 x).toNat then emNfFar m
  else if (ux64 x &&& 0x7fffffffffffffff#64).toNat < wNf708.toNat then
    let r := acKerNf m x
    let p := expArmNf m x r.1 r.2.1 r.2.2
    zwF m p.1 p.2.1 p.2.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The program on `x` (variable 0). -/
def emNfCRIR : Exp [.f64] .f64 :=
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word wPolyA))
    (.ite (.ult (v# 0) (.word wNfCRTiny))
      (.note (.rem "e^x - 1 is between x and the next double up: x + 2^-1074 rounds it.") <|
        .add64 (v# 1) (.f64 wTinyStep))
      (.let_ "x" (v# 1) (polyNfIR polyZwIR)))
    (.let_ "x" (v# 1)
      (.ite (.ult (.word wFarE) (.bits64 (v# 0)))
        (.note (.rem "x <= -40: e^x < 2^-57, so e^x - 1 rounds as -1 + 40*2^-100 does.") <|
          .add64 (.mul64 (.f64 wM40) (.f64 wNegFar)) (.f64 wMOne))
        (.ite (.expect (.ult (v# 1) (.word wNf708)) true) (kerArmNfIR armZwIR)
          (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- The correctly rounding program, named `name`. -/
def emNfCRFn (name : String) : Fn1D := ⟨name, emNfCRIR⟩

theorem emNfCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (emNfCRFn name).runM m x = emNfCRF m x := by
  simp only [emNfCRFn, Fn1D.runM, emNfCRIR, emNfCRF, emNfFar, ux64, d64, Exp.evalM, Env.get,
    polyNfIR_evalM, polyNfZwIR_evalM, kerArmNfIR_evalM, armNfZwIR_evalM, decide_eq_true_eq]
  rfl

end Mathri.Expm1
