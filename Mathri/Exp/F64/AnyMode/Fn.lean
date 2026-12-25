/-
The binary64 `exp` program of every rounding mode (with and without FMA), as MathriIR programs
and their Lean models, every operation rounding in the mode `m`. It runs on `|x| < 690`, which the
C entry checks before it (`Mathri.AltMode64`):

    s  = fma(x, INV, SH)                 INV ≈ 1/log 2, SH = 1.5·2^43: s = SH + n/512
    k  = s - SH                          n/512, exactly
    z  = fma(k, -L2L, fma(k, -L2H, x))   ≈ x - n·log 2/512; L2H has 34 bits
    t, tr                                `exp2`'s program of every mode: 2^(n/512) ≈ t·(1 + tr)
    P  = fma(z², fma(z, C5, C4), fma(z, C3, C2))           C2 = 1/2, Cᵢ ≈ 1/i!
    q  = fma(z², P, z + tr)                                ≈ (e^z - 1) + tr
    y  = fma(t, q, t),  d = t - y,  e = fma(t, q, d),  result fma(2, e, y)

Without FMA: `s = x·INV + SH`, `z = (x + k·(-L2H)) + k·(-L2L)` (`k·L2H` exact: `512k` has 19
bits), `P = (C2 + z·C3) + z²·(C4 + z·C5)`, `q = (z + tr) + z²·P`, and `exp2`'s FMA-free correction.
-/
module

public import Mathri.Exp2.F64.AnyMode.Fn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.Exp2 (wSH43 wTwo anyTF anyTrF fixFma fixNoFma)

/-- The word of `1/log 2`, rounded to nearest. -/
def wInvLn2 : Nat := 0x3ff71547652b82fe
/-- The word of `-L2H`, `log 2` rounded to 34 bits. -/
def wNL2H : Nat := 0xbfe62e42fef80000
/-- The word of `-L2L`, `log 2 - L2H` rounded to nearest. -/
def wNL2L : Nat := 0xbdb1cf79abc9e3b4
/-- The words of `1/2`, `1/6`, `1/24`, `1/120` (the last three rounded to nearest). -/
def wE2 : Nat := 0x3fe0000000000000
def wE3 : Nat := 0x3fc5555555555555
def wE4 : Nat := 0x3fa5555555555555
def wE5 : Nat := 0x3f81111111111111
/-- The word of `690`: the program runs below it. -/
def wExpAny : BitVec 64 := 0x4085900000000000#64

/-! ## The Lean models -/

/-- `s` in the mode `m`, with FMA (`nf = false`) or without. -/
noncomputable def expS (nf : Bool) (m : Mode) (x : Binary64) : Binary64 :=
  if nf then
    ExecFloat.Binary.add (ExecFloat.Binary.mul x (d64 wInvLn2) m) (d64 wSH43) m
  else ExecFloat.Binary.fma x (d64 wInvLn2) (d64 wSH43) m

/-- `k = s - SH`. -/
noncomputable def expK (nf : Bool) (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (expS nf m x) (d64 wSH43) m

/-- The reduced argument `z`. -/
noncomputable def expZ (nf : Bool) (m : Mode) (x : Binary64) : Binary64 :=
  if nf then
    ExecFloat.Binary.add (ExecFloat.Binary.add x (ExecFloat.Binary.mul (expK nf m x) (d64 wNL2H) m) m)
      (ExecFloat.Binary.mul (expK nf m x) (d64 wNL2L) m) m
  else ExecFloat.Binary.fma (expK nf m x) (d64 wNL2L)
    (ExecFloat.Binary.fma (expK nf m x) (d64 wNL2H) x m) m

/-- The word of `s`. -/
noncomputable def expSB (nf : Bool) (m : Mode) (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (expS nf m x))

/-- `q` from `z` and `tr`, with FMA. -/
noncomputable def expQF (m : Mode) (z tr : Binary64) : Binary64 :=
  let z2 := ExecFloat.Binary.mul z z m
  ExecFloat.Binary.fma z2
    (ExecFloat.Binary.fma z2 (ExecFloat.Binary.fma z (d64 wE5) (d64 wE4) m)
      (ExecFloat.Binary.fma z (d64 wE3) (d64 wE2) m) m)
    (ExecFloat.Binary.add z tr m) m

/-- `q` from `z` and `tr`, without FMA. -/
noncomputable def expnQF (m : Mode) (z tr : Binary64) : Binary64 :=
  let z2 := ExecFloat.Binary.mul z z m
  ExecFloat.Binary.add (ExecFloat.Binary.add z tr m)
    (ExecFloat.Binary.mul z2
      (ExecFloat.Binary.add (ExecFloat.Binary.add (d64 wE2) (ExecFloat.Binary.mul z (d64 wE3) m) m)
        (ExecFloat.Binary.mul z2 (ExecFloat.Binary.add (d64 wE4)
          (ExecFloat.Binary.mul z (d64 wE5) m) m) m) m) m) m

/-- `t` and `q` in the mode `m`, before the correction. -/
noncomputable def expTQ (nf : Bool) (T : List (BitVec 64)) (m : Mode) (x : Binary64) :
    Binary64 × Binary64 :=
  let z := expZ nf m x
  let sb := expSB nf m x
  (anyTF T sb, if nf then expnQF m z (anyTrF T sb) else expQF m z (anyTrF T sb))

/-- The program with FMA in the mode `m`. -/
noncomputable def expAny (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  fixFma m (expTQ false T m x).1 (expTQ false T m x).2

/-- The program without FMA in the mode `m`. -/
noncomputable def expnAny (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  fixNoFma m (expTQ true T m x).1 (expTQ true T m x).2

/-! ## The programs -/

/-- `t` and `tr` from the context `[z, k, s, x]`. -/
def expIdxIR (T : List (BitVec 64)) {Γ : List Ty} {t : Ty}
    (k : Exp (.f64 :: .f64 :: .bv 64 :: .u64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t :=
  -- sb: [sb, z, k, s, x]
  .note (.rem "Table lookup: n is in the low bits of s; 2^(n/512) is about t*(1 + tr).") <|
  .let_ "sb" (.bits64 (v# 2))
  -- idx = (sb & 511) << 1: [idx, sb, z, k, s, x]
  (.let_ "idx" (.shl (.and (v# 0) (.word 511#64)) 1)
  -- t: [t, idx, sb, z, k, s, x]
  (.let_ "t" (.ofBits64 (.iadd (.table "" T (.trunc (v# 0))) (.shl (.shr (v# 1) 9) 52)))
  -- tr: [tr, t, idx, sb, z, k, s, x]
  (.let_ "tr" (.ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 1#64))))) k)))

/-- The program with FMA on `x` (variable 0). -/
def expAnyIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "e^x for |x| < 690 in any rounding mode: s = 1.5*2^43 + n/512.") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wInvLn2) (.f64 wSH43))
  -- k: [k, s, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wSH43))
  -- z: [z, k, s, x]
  (.note (.rem "z = x - n*log(2)/512, with the constant in two parts.") <|
    .let_ "z" (.fma64 (v# 0) (.f64 wNL2L) (.fma64 (v# 0) (.f64 wNL2H) (v# 2)))
  (expIdxIR T
  -- z2: [z2, tr, t, idx, sb, z, k, s, x]
  (.note (.rem "Polynomial: q is about e^z - 1 plus the table's tail tr.") <|
    .let_ "z2" (.mul64 (v# 4) (v# 4))
  -- P: [P, z2, tr, t, idx, sb, z, ...]
  (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 wE5) (.f64 wE4)) (.fma64 (v# 5) (.f64 wE3) (.f64 wE2)))
  -- q: [q, P, z2, tr, t, ...]
  (.let_ "q" (.fma64 (v# 1) (v# 0) (.add64 (v# 6) (v# 2)))
  -- y: [y, q, P, z2, tr, t, ...]
  (.note (.rem "Result y = t + t*q, its rounding error recovered so that it rounds in the mode.") <|
    .let_ "y" (.fma64 (v# 4) (v# 0) (v# 4))
    (.fma64 (.f64 wTwo) (.fma64 (v# 5) (v# 1) (.sub64 (v# 5) (v# 0))) (v# 0)))))))))

/-- The program without FMA on `x` (variable 0). -/
def expnAnyIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "e^x for |x| < 690 in any rounding mode: s = 1.5*2^43 + n/512.") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 wInvLn2)) (.f64 wSH43))
  -- k: [k, s, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wSH43))
  -- z: [z, k, s, x]
  (.note (.rem "z = x - n*log(2)/512, with the constant in two parts.") <|
    .let_ "z" (.add64 (.add64 (v# 2) (.mul64 (v# 0) (.f64 wNL2H))) (.mul64 (v# 0) (.f64 wNL2L)))
  (expIdxIR T
  -- z2: [z2, tr, t, idx, sb, z, k, s, x]
  (.note (.rem "Polynomial: q is about e^z - 1 plus the table's tail tr.") <|
    .let_ "z2" (.mul64 (v# 4) (v# 4))
  -- P: [P, z2, tr, t, idx, sb, z, ...]
  (.let_ "P" (.add64 (.add64 (.f64 wE2) (.mul64 (v# 5) (.f64 wE3)))
      (.mul64 (v# 0) (.add64 (.f64 wE4) (.mul64 (v# 5) (.f64 wE5)))))
  -- q: [q, P, z2, tr, t, ...]
  (.let_ "q" (.add64 (.add64 (v# 6) (v# 2)) (.mul64 (v# 1) (v# 0)))
  -- a: [a, q, P, z2, tr, t, ...]
  (.note (.rem "Result y = t + a with a = t*q; e is the error of that sum, added back.") <|
    .let_ "a" (.mul64 (v# 4) (v# 0))
  -- y: [y, a, q, P, z2, tr, t, ...]
  (.let_ "y" (.add64 (v# 5) (v# 0))
  -- e: [e, y, a, q, P, z2, tr, t, ...]
  (.let_ "e" (.add64 (.sub64 (v# 6) (v# 0)) (v# 1))
    (.add64 (v# 1) (.add64 (v# 0) (v# 0))))))))))))

/-- The program with FMA, named `name`. -/
def expAnyFn (T : List (BitVec 64)) (name : String) : Fn1D := ⟨name, expAnyIR T⟩

/-- The program without FMA, named `name`. -/
def expnAnyFn (T : List (BitVec 64)) (name : String) : Fn1D := ⟨name, expnAnyIR T⟩

theorem expAnyFn_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (expAnyFn T name).runM m x = expAny T m x := by
  unfold expAnyFn expAny expTQ expSB expZ expK expS anyTF anyTrF expQF fixFma Fn1D.runM expAnyIR
    expIdxIR
  simp only [Exp.evalM, Env.get, Bool.false_eq_true, ↓reduceIte, d64]

theorem expnAnyFn_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (expnAnyFn T name).runM m x = expnAny T m x := by
  unfold expnAnyFn expnAny expTQ expSB expZ expK expS anyTF anyTrF expnQF fixNoFma Fn1D.runM
    expnAnyIR expIdxIR
  simp only [Exp.evalM, Env.get, ↓reduceIte, d64]

end Mathri.Exp
