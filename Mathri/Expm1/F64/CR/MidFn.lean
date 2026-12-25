/-
The second stage of the correctly rounded binary64 `expm1`, as a MathriIR program and its Lean model:

    if 1/16 ≤ |x| < 8
      (H, L) = the double-double kernel of e^x (`Mathri.Exp.midExp`)
      A, B = H, -1 for x > 0;  -1, H for x < 0       |B| ≤ |A|
      S = A + B;  T = (B - (S - A)) + L              Fast2Sum
      g = H·2^-69
      S + (T - g), if S + (T + g) is the same;  else slow(x)
    else slow(x)

`slow` is a whole correctly rounded `expm1` with an integer path. The first stage calls this one where
its test fails; this one then fails on few of those inputs.
-/
module

public import Mathri.Exp.F64.CR.MidFn
public import Mathri.Exp.F64.CR.QuickFn

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 bits64 wOne64)

/-- The words of `1/16` and `8`. -/
def wMidLoM : BitVec 64 := 0x3fb0000000000000#64
def wMidHiM : BitVec 64 := 0x4020000000000000#64
/-- `-1`. -/
def wMidM1 : Nat := 0xbff0000000000000

/-! ## The Lean model -/

/-- The end of the stage on the operands `A`, `B` and on `H`, `L`; `z` if the test fails. -/
def midMEndF (A B H L z : Binary64) : Binary64 :=
  let S := A + B
  let T := (B - (S - A)) + L
  let g := H * d64 wMidG
  if midTest S T g then S + (T - g) else z

/-- The whole function. -/
def midMF (E : List (BitVec 64)) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF wMidLoM wMidHiM
    (fun x => midMEndF
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then (midExp E wMid1 x).1 else d64 wMidM1)
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then d64 wMidM1 else (midExp E wMid1 x).1)
      (midExp E wMid1 x).1 (midExp E wMid1 x).2 (slow x)) slow

/-! ## The program -/

/-- The program. -/
def midMFn (E : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wMidLoM wMidHiM
    -- [L, H, x]
    (.note (.rem "expm1, second stage (1/16 <= |x| < 8).") <|
     .note (.rem "First e^x = H + L as a double-double.") <|
     .unpack (names := ["H", "L"]) (midExpIR E wMid1)
    -- neg1: [neg1, L, H, x]
    (.let_ "neg1" (.f64 wMidM1)
    -- A: [A, neg1, L, H, x]
    (.note (.rem "e^x - 1 = A + B + L, with {A, B} = {H, -1} ordered so that |B| <= |A|") <|
     .note (.rem "(H first for x >= 0, -1 first for x < 0).") <|
     .let_ "A" (.ite (.ult (.bits64 (v# 3)) (.word 0x8000000000000000#64)) (v# 2) (v# 0))
    -- B: [B, A, neg1, L, H, x]
    (.let_ "B" (.ite (.ult (.bits64 (v# 4)) (.word 0x8000000000000000#64)) (v# 1) (v# 3))
    -- S: [S, B, A, neg1, L, H, x]
    (.note (.rem "Fast2Sum: S + T = A + B + L, S = RN(A + B), T = its error plus L.") <|
     .let_ "S" (.add64 (v# 1) (v# 0))
    -- T: [T, S, B, A, neg1, L, H, x]
    (.let_ "T" (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) (v# 4))
    -- g: [g, T, S, B, A, neg1, L, H, x]
    (.note (.rem "Rounding test with half width g = H*2^-69: S + (T - g) is the result if") <|
     .note (.rem "S + (T + g) rounds to the same; else the integer path of expm1 (cold).") <|
     .let_ "g" (.mul64 (v# 6) (.f64 wMidG))
    -- lo: [lo, g, T, S, B, A, neg1, L, H, x]
    (.let_ "lo" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
      (.ite (.eq (.bits64 (v# 0)) (.bits64 (.add64 (v# 3) (.add64 (v# 2) (v# 1)))))
        (v# 0) (slow.cold slowName (v# 9)))))))))))
    (slow.cold slowName (v# 0))⟩

theorem midMFn_run (E : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (midMFn E slow slowName name).run x = midMF E slow.run x := by
  unfold midMFn quickShellIR midMF quickShellF Fn1D.cold Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, midExpIR_eval, decide_eq_true_eq]
  rfl

end Mathri.Expm1
