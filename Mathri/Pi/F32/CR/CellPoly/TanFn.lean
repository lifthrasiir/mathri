/-
The binary32 `tanpi` that is correctly rounded in every rounding mode on the kernels of the
CellPoly `sinpif` (docs/pif.md, "CellPoly"), as a MathriIR program and its Lean model in the mode
`m`. Below `2^24` the reduction is `sinpi`'s and `cospi`'s at once (`Mathri.Pi.pcRS`, `pcRC`):

    a = |x|, s = a + 1.5·2^52, u = a - (s - 1.5·2^52), v = 1/2 - |u|
    rs = 1/2 - |v|, rc = |v|          sin(πa) = ±sin(π·rs), cos(πa) = ±sin(π·rc)
    0 < rs, 0 < rc → rnd(±ker(rs)/ker(rc))    ker(r) = r·P(r²), every operation in the mode
    rs = 0         → the zero with the sign word of `sinpi`   (an integer)
    rc = 0         → the infinity with that sign, raising divide-by-zero   (an odd multiple of 1/2)

The sign of the quotient is the XOR of `sinpi`'s and `cospi`'s sign words, in which the parity of
`K` cancels. At a quarter-integer `rs = rc = 1/4` and the quotient is exactly 1. The other inputs:
`rnd(x·π)` for `0 < |x| < 2^-29`, and from `2^24` up (even integers) the zero of `x`'s sign; NaN
for NaN and the infinities, raising invalid for an infinity (`Exp.flag`).
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Fn

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-! ## The model -/

/-- The quotient of the two kernels in the mode `m`. -/
def ptQuot (m : Mode) (P : PCPoly) (rs rc : Binary64) : Binary64 :=
  ExecFloat.Binary.div (pcKer m (f64w P.c) (P.cs.map f64w) rs)
    (pcKer m (f64w P.c) (P.cs.map f64w) rc) m

/-- A zero (`inf = false`) or an infinity with the sign word `sg`. -/
def ptSpecial (inf : Bool) (sg : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits ((if inf then 0x7f800000#32 ||| sg <<< 31 else sg <<< 31).toNat)

/-- The reduced branch. -/
def ptBranch (m : Mode) (P : PCPoly) (rs rc : Binary64) (sgS sgC : BitVec 32) : Binary32 :=
  if (ExecFloat.Binary.ofNatBits 0 : Binary64) < rs then
    if (ExecFloat.Binary.ofNatBits 0 : Binary64) < rc then
      rndM m (pcSigned (sgS ^^^ sgC) (ptQuot m P rs rc))
    else ptSpecial true sgS
  else ptSpecial false sgS

/-- The model of `tanpi` in the mode `m`, without the exceptions. -/
def ptTanC (m : Mode) (P : PCPoly) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x30ffffff#32).toNat then
    rndM m (mul64M m (extM m x) (f64w wPCPi))
  else if (ux &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat then
    ptBranch m P (pcRS m x) (pcRC m x) (pcSgS m x ux) (pcSgC m x)
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    ptSpecial false (ux >>> 31)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model of `tanpi`: the exceptions `E`, else `ptTanC`. -/
def ptTanF (m : Mode) (P : PCPoly) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ptTanC m P x)

/-! ## The MathriIR -/

/-- The kernel on the variable `k` of the context. -/
def ptKerIR {Γ : List Ty} (P : PCPoly) (r : Exp Γ .f64) (r' : Exp (.f64 :: Γ) .f64) :
    Exp Γ .f64 :=
  .let_ "s" (.mul64 r r) (.mul64 r' (pcHornerIR P.c P.cs))

/-- The reduced branch on `sgC`, `sgS`, `rc`, `rs` (variables 0 to 3). -/
def ptBranchIR {Γ : List Ty} (P : PCPoly) :
    Exp (.u32 :: .u32 :: .f64 :: .f64 :: Γ) .f32 :=
  .note (.rem "\ntan = +-ker(rs)/ker(rc), ker(r) = r*P(r^2). rs = 0: a zero (integer x);") <|
  .note (.rem "rc = 0: an infinity, with divide-by-zero (an odd multiple of 1/2).") <|
  .ite (.lt64 (.f64 0) (v# 3))
    (.ite (.lt64 (.f64 0) (v# 2))
      (.rnd (.let_ "q" (.div64 (ptKerIR P (v# 3) (v# 4)) (ptKerIR P (v# 2) (v# 3)))
        (.ite (.eq (.xor (v# 2) (v# 1)) (.word 1#32)) (.neg64 (v# 0)) (v# 0))))
      (.flag .divByZero (.f32 0) (.ofBits (.or (.word 0x7f800000#32) (.shl (v# 1) 31)))))
    (.ofBits (.shl (v# 1) 31))

/-- The MathriIR of `tanpi` on `ux` and `x`, without the exceptions. -/
def ptTanCIR (P : PCPoly) : Exp [.u32, .f32] .f32 :=
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x30ffffff#32))
      (.note (.rem "0 < |x| < 2^-29: x*pi rounded.") <|
       .rnd (.mul64 (.ext (v# 2)) (.f64 wPCPi)))
      (.ite (.ult (v# 0) (.word 0x4b800000#32))
        (pcRedIR
          (.note (.rem "sin(pi*a) = +-sin(pi*rs), cos(pi*a) = +-sin(pi*rc), from u = a - K.") <|
           .let_ "v" (.sub64 (.f64 wPCHalf) (pcAbsIR (v# 0)))
            (.let_ "rs" (.sub64 (.f64 wPCHalf) (pcAbsIR (v# 0)))
              (.let_ "rc" (pcAbsIR (v# 1))
                (.note (.rem "Signs of sin and cos; the parity of K cancels in the quotient.") <|
                 .let_ "sgS" (.xor (.xor (.shr (v# 7) 31) (.and (.trunc (.bits64 (v# 4))) (.word 1#32)))
                    (.ite (.lt64 (v# 3) (.f64 0)) (.word 1#32) (.word 0#32)))
                  (.let_ "sgC" (.xor (.and (.trunc (.bits64 (v# 5))) (.word 1#32))
                      (.ite (.lt64 (v# 3) (.f64 0)) (.word 1#32) (.word 0#32)))
                    (ptBranchIR P)))))))
        (.ite (.ult (v# 0) (.word 0x7f800000#32))
          (.note (.rem "From 2^24 up x is an even integer: the zero with the sign of x.") <|
           .ofBits (.shl (.shr (v# 1) 31) 31))
          (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))))

/-- The MathriIR of `tanpi`, the exceptions read by the perfect hash `H`. -/
def ptTanIR (P : PCPoly) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "Listed exceptional inputs return a stored value, found by a perfect hash.") <|
  .let_ "ux" (.bits (v# 0)) (cpExcIR H E (ptTanCIR P))

/-- The program. -/
def ptTanFn (P : PCPoly) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, ptTanIR P E H⟩

private theorem ptTanCIR_evalM (m : Mode) (P : PCPoly) (ux : BitVec 32) (x : Binary32)
    (hux : ux = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) :
    (ptTanCIR P).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      ptTanC m P x := by
  subst hux
  unfold ptTanCIR ptTanC pcRedIR ptBranchIR ptBranch ptKerIR ptQuot ptSpecial pcAbsIR
    pcKer pcRS pcRC pcSgS pcSgC pcV pcU pcS pcA pcPar pcSigned pcAbs
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, pcHornerIR_evalM]
  rfl

/-- **`tanpi` in the mode `m` is the model.** -/
theorem ptTanFn_runM (m : Mode) (P : PCPoly) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (ptTanFn P E H name).runM m x = ptTanF m P E x := by
  unfold ptTanFn Fn1.runM ptTanIR ptTanF
  simp only [Exp.evalM, Env.get, cpExcIR_evalM m hok]
  rw [ptTanCIR_evalM m P _ x rfl]

end Mathri.Pi
