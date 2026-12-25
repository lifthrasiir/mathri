/-
The binary64 `exp10` program of every rounding mode (with and without FMA), as MathriIR programs
and their Lean models, every operation rounding in the mode `m`. It runs on `|x| < 300`, which the
C entry checks before it (`Mathri.AltMode64`):

    s  = fma(x, LG, SH)                  LG ≈ log 10/log 2, SH = 1.5·2^43: s = SH + n/512
    k  = s - SH                          n/512, exactly
    z  = fma(k, -L10L, fma(k, -L10H, x))  ≈ x - n·log10 2/512; L10H has 32 bits
    t, tr                                `exp2`'s program of every mode: 2^(n/512) ≈ t·(1 + tr)
    P  = fma(z², fma(z, C5, C4), fma(z, C3, C2))           Cᵢ ≈ (log 10)^i/i!
    q  = fma(z², P, fma(z, C1, tr))                        ≈ (10^z - 1) + tr
    y  = fma(t, q, t),  d = t - y,  e = fma(t, q, d),  result fma(2, e, y)

Without FMA: `s = x·LG + SH`, `z = (x + k·(-L10H)) + k·(-L10L)` (`k·L10H` exact: `512k` has 19
bits), `P = (C2 + z·C3) + z²·(C4 + z·C5)`, `q = (z·C1 + tr) + z²·P`, and `exp2`'s FMA-free
correction.
-/
module

public import Mathri.Exp2.F64.AnyMode.Fn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.Exp2 (wSH43 wTwo anyTF anyTrF fixFma fixNoFma)

/-- The word of `log 10/log 2`, rounded to nearest. -/
def wLg10 : Nat := 0x400a934f0979a371
/-- The word of `-L10H`, `log10 2` rounded to 32 bits. -/
def wNL10H : Nat := 0xbfd3441350a00000
/-- The word of `-L10L`, `log10 2 - L10H` rounded to nearest. -/
def wNL10L : Nat := 0x3d80c0219dc1da99
/-- The words of `(log 10)^i/i!`, rounded to nearest. -/
def wT1 : Nat := 0x40026bb1bbb55516
def wT2 : Nat := 0x40053524c73cea69
def wT3 : Nat := 0x4000470591de2ca4
def wT4 : Nat := 0x3ff2bd7609fd98c4
def wT5 : Nat := 0x3fe1429ffd1d4d76
/-- The word of `300`: the program runs below it. -/
def wExp10Any : BitVec 64 := 0x4072c00000000000#64

/-! ## The Lean models -/

/-- `s` in the mode `m`, with FMA (`nf = false`) or without. -/
noncomputable def e10S (nf : Bool) (m : Mode) (x : Binary64) : Binary64 :=
  if nf then
    ExecFloat.Binary.add (ExecFloat.Binary.mul x (d64 wLg10) m) (d64 wSH43) m
  else ExecFloat.Binary.fma x (d64 wLg10) (d64 wSH43) m

/-- `k = s - SH`. -/
noncomputable def e10K (nf : Bool) (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub (e10S nf m x) (d64 wSH43) m

/-- The reduced argument `z`. -/
noncomputable def e10Z (nf : Bool) (m : Mode) (x : Binary64) : Binary64 :=
  if nf then
    ExecFloat.Binary.add (ExecFloat.Binary.add x (ExecFloat.Binary.mul (e10K nf m x) (d64 wNL10H) m) m)
      (ExecFloat.Binary.mul (e10K nf m x) (d64 wNL10L) m) m
  else ExecFloat.Binary.fma (e10K nf m x) (d64 wNL10L)
    (ExecFloat.Binary.fma (e10K nf m x) (d64 wNL10H) x m) m

/-- The word of `s`. -/
noncomputable def e10SB (nf : Bool) (m : Mode) (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (e10S nf m x))

/-- `q` from `z` and `tr`, with FMA. -/
noncomputable def e10QF (m : Mode) (z tr : Binary64) : Binary64 :=
  let z2 := ExecFloat.Binary.mul z z m
  ExecFloat.Binary.fma z2
    (ExecFloat.Binary.fma z2 (ExecFloat.Binary.fma z (d64 wT5) (d64 wT4) m)
      (ExecFloat.Binary.fma z (d64 wT3) (d64 wT2) m) m)
    (ExecFloat.Binary.fma z (d64 wT1) tr m) m

/-- `q` from `z` and `tr`, without FMA. -/
noncomputable def e10nQF (m : Mode) (z tr : Binary64) : Binary64 :=
  let z2 := ExecFloat.Binary.mul z z m
  ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.mul z (d64 wT1) m) tr m)
    (ExecFloat.Binary.mul z2
      (ExecFloat.Binary.add (ExecFloat.Binary.add (d64 wT2) (ExecFloat.Binary.mul z (d64 wT3) m) m)
        (ExecFloat.Binary.mul z2 (ExecFloat.Binary.add (d64 wT4)
          (ExecFloat.Binary.mul z (d64 wT5) m) m) m) m) m) m

/-- `t` and `q` in the mode `m`, before the correction. -/
noncomputable def e10TQ (nf : Bool) (T : List (BitVec 64)) (m : Mode) (x : Binary64) :
    Binary64 × Binary64 :=
  let z := e10Z nf m x
  let sb := e10SB nf m x
  (anyTF T sb, if nf then e10nQF m z (anyTrF T sb) else e10QF m z (anyTrF T sb))

/-- The program with FMA in the mode `m`. -/
noncomputable def e10Any (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  fixFma m (e10TQ false T m x).1 (e10TQ false T m x).2

/-- The program without FMA in the mode `m`. -/
noncomputable def e10nAny (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  fixNoFma m (e10TQ true T m x).1 (e10TQ true T m x).2

/-! ## The programs -/

/-- `t` and `tr` from the context `[z, k, s, x]`. -/
def e10IdxIR (T : List (BitVec 64)) {Γ : List Ty} {t : Ty}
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
def e10AnyIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "10^x in any rounding mode (|x| small enough): s = 1.5*2^43 + n/512.") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wLg10) (.f64 wSH43))
  -- k: [k, s, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wSH43))
  -- z: [z, k, s, x]
  (.note (.rem "z = x - n*log10(2)/512, with the constant in two parts.") <|
    .let_ "z" (.fma64 (v# 0) (.f64 wNL10L) (.fma64 (v# 0) (.f64 wNL10H) (v# 2)))
  (e10IdxIR T
  -- z2: [z2, tr, t, idx, sb, z, k, s, x]
  (.note (.rem "Polynomial: q is about 10^z - 1 plus the table's tail tr.") <|
    .let_ "z2" (.mul64 (v# 4) (v# 4))
  -- P: [P, z2, tr, t, idx, sb, z, ...]
  (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 wT5) (.f64 wT4)) (.fma64 (v# 5) (.f64 wT3) (.f64 wT2)))
  -- q: [q, P, z2, tr, t, ...]
  (.let_ "q" (.fma64 (v# 1) (v# 0) (.fma64 (v# 6) (.f64 wT1) (v# 2)))
  -- y: [y, q, P, z2, tr, t, ...]
  (.note (.rem "Result y = t + t*q, its rounding error recovered so that it rounds in the mode.") <|
    .let_ "y" (.fma64 (v# 4) (v# 0) (v# 4))
    (.fma64 (.f64 wTwo) (.fma64 (v# 5) (v# 1) (.sub64 (v# 5) (v# 0))) (v# 0)))))))))

/-- The program without FMA on `x` (variable 0). -/
def e10nAnyIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "10^x in any rounding mode (|x| small enough): s = 1.5*2^43 + n/512.") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 wLg10)) (.f64 wSH43))
  -- k: [k, s, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wSH43))
  -- z: [z, k, s, x]
  (.note (.rem "z = x - n*log10(2)/512, with the constant in two parts.") <|
    .let_ "z" (.add64 (.add64 (v# 2) (.mul64 (v# 0) (.f64 wNL10H))) (.mul64 (v# 0) (.f64 wNL10L)))
  (e10IdxIR T
  -- z2: [z2, tr, t, idx, sb, z, k, s, x]
  (.note (.rem "Polynomial: q is about 10^z - 1 plus the table's tail tr.") <|
    .let_ "z2" (.mul64 (v# 4) (v# 4))
  -- P: [P, z2, tr, t, idx, sb, z, ...]
  (.let_ "P" (.add64 (.add64 (.f64 wT2) (.mul64 (v# 5) (.f64 wT3)))
      (.mul64 (v# 0) (.add64 (.f64 wT4) (.mul64 (v# 5) (.f64 wT5)))))
  -- q: [q, P, z2, tr, t, ...]
  (.let_ "q" (.add64 (.add64 (.mul64 (v# 6) (.f64 wT1)) (v# 2)) (.mul64 (v# 1) (v# 0)))
  -- a: [a, q, P, z2, tr, t, ...]
  (.note (.rem "Result y = t + a with a = t*q; e is the error of that sum, added back.") <|
    .let_ "a" (.mul64 (v# 4) (v# 0))
  -- y: [y, a, q, P, z2, tr, t, ...]
  (.let_ "y" (.add64 (v# 5) (v# 0))
  -- e: [e, y, a, q, P, z2, tr, t, ...]
  (.let_ "e" (.add64 (.sub64 (v# 6) (v# 0)) (v# 1))
    (.add64 (v# 1) (.add64 (v# 0) (v# 0))))))))))))

/-- The program with FMA, named `name`. -/
def e10AnyFn (T : List (BitVec 64)) (name : String) : Fn1D := ⟨name, e10AnyIR T⟩

/-- The program without FMA, named `name`. -/
def e10nAnyFn (T : List (BitVec 64)) (name : String) : Fn1D := ⟨name, e10nAnyIR T⟩

theorem e10AnyFn_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (e10AnyFn T name).runM m x = e10Any T m x := by
  unfold e10AnyFn e10Any e10TQ e10SB e10Z e10K e10S anyTF anyTrF e10QF fixFma Fn1D.runM e10AnyIR
    e10IdxIR
  simp only [Exp.evalM, Env.get, Bool.false_eq_true, ↓reduceIte, d64]

theorem e10nAnyFn_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (e10nAnyFn T name).runM m x = e10nAny T m x := by
  unfold e10nAnyFn e10nAny e10TQ e10SB e10Z e10K e10S anyTF anyTrF e10nQF fixNoFma Fn1D.runM
    e10nAnyIR e10IdxIR
  simp only [Exp.evalM, Env.get, ↓reduceIte, d64]

end Mathri.Exp10
