/-
The double-double kernel of the second stage of the correctly rounded binary64 `expm1`, `sinh`,
`cosh` and `tanh`, between their first stage and the programs with an integer path: `e^x`, or half of
it, as a pair `(H, L)`, `L` below `2^-28·H`.

    P = x·I1;  Pe = fma(x, I2, fma(x, I1, -P))      P + Pe ≈ x/log 2
    s = P + 3·2^43;  a = P - (s - 3·2^43)           n = 256·P rounded, in the word of s; a exact
    h, t                                            2^((n mod 256)/256) ≈ h·(1 + t), exp2_p0's table
    hi + l ≈ h·(1 + t)·2^a·(1 + Pe·log 2)           the kernel of pow_cr (`Mathri.Pow.F64.Dd.ddOpsE1`)
    H = hi·c·2^⌊n/256⌋;  L = l·c·2^⌊n/256⌋          c = 1 or 1/2

`midTest S T g` is the rounding test that all four end with: `S + (T - g)` and `S + (T + g)` round to
the same binary64.
-/
module

public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.Pow.F64.CR.DdExp

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 bits64)
open Mathri.Pow.F64.Dd (tabAt ddOpsE1)

/-- `1/log 2` in two parts. -/
def wMidI1 : Nat := 0x3ff71547652b82fe
def wMidI2 : Nat := 0x3c7777d0ffda0d24
/-- `2^-69`, the half width of the test relative to the sum of the exponentials. -/
def wMidG : Nat := 0x3ba0000000000000
/-- The words of `1` and `1/2`. -/
def wMid1 : BitVec 64 := 0x3ff0000000000000#64
def wMidH : BitVec 64 := 0x3fe0000000000000#64

/-! ## The Lean model -/

/-- `P` and `Pe`. -/
def midArg (x : Binary64) : Binary64 × Binary64 :=
  let P := x * d64 wMidI1
  (P, ExecFloat.Binary.fma x (d64 wMidI2) (ExecFloat.Binary.fma x (d64 wMidI1) (-P)))

/-- `c·2^⌊n/256⌋`, from the word of `s` and that of `c`. -/
def midSc (s : Binary64) (c : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (((bits64 s >>> 8) <<< 52) + c).toNat

/-- `(H, L)`, `H + L ≈ c·e^x`. -/
def midExp (E : List (BitVec 64)) (c : BitVec 64) (x : Binary64) : Binary64 × Binary64 :=
  let P := (midArg x).1
  let s := P + d64 wSH44
  let i := (bits64 s &&& 255#64) <<< 1
  let o := SL.run ddOpsE1 [tabAt E (i + 1#64), tabAt E i, P - (s - d64 wSH44), (midArg x).2, (midArg x).2]
  (o.getD 7 (SL.word 0) * midSc s c, o.getD 0 (SL.word 0) * midSc s c)

/-- The rounding test. -/
def midTest (S T g : Binary64) : Prop := bits64 (S + (T - g)) = bits64 (S + (T + g))

instance (S T g : Binary64) : Decidable (midTest S T g) := inferInstanceAs (Decidable (_ = _))

/-! ## The program -/

/-- The kernel on `[a, Pe, i, …]`: the tuple `(hi, l)`. -/
def midKerIR (E : List (BitVec 64)) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  -- w: [w, a, Pe, i, …], unused by the kernel; b: [b, w, a, Pe, i, …]
  .let_ "w" (v# 1)
  (.let_ "b" (v# 2)
  -- a: [a, b, w, a, Pe, i, …]
  (.let_ "a" (v# 2)
  -- h: [h, a, b, w, a, Pe, i, …]; t: [t, h, a, b, w, a, Pe, i, …]
  (.note (.rem "Table pair h, t with 2^(j/256) about h*(1 + t); then the double-double") <|
    .note (.rem "kernel: hi + l is about h*(1 + t) * 2^a * (1 + Pe*log(2)).") <|
    .let_ "h" (.ofBits64 (.table "" E (.trunc (v# 5))))
  (.let_ "t" (.ofBits64 (.table "" E (.trunc (.iadd (v# 6) (.word 1#64)))))
    (SL.compile2 (Γ := .f64 :: .f64 :: .u64 :: Γ) ddOpsE1 5 7 0)))))

/-- `midExp` on `[x, …]`. -/
def midExpIR (E : List (BitVec 64)) (c : BitVec 64) {Γ : List Ty} :
    Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- P: [P, x]
  .note (.rem "(hi, l) with hi + l about c*e^x: P + Pe is about x/log 2.") <|
  .let_ "P" (.mul64 (v# 0) (.f64 wMidI1))
  -- s: [s, P, x]
  (.note (.rem "Adding 3*2^43 rounds P to n/256; n is in the low bits of s.") <|
    .let_ "s" (.add64 (v# 0) (.f64 wSH44))
  -- sb: [sb, s, P, x]
  (.let_ "sb" (.bits64 (v# 0))
  -- i: [i, sb, s, P, x]
  (.let_ "i" (.shl (.and (v# 0) (.word 255#64)) 1)
  -- Pe: [Pe, i, sb, s, P, x]
  (.let_ "Pe" (.fma64 (v# 4) (.f64 wMidI2) (.fma64 (v# 4) (.f64 wMidI1) (.neg64 (v# 3))))
  -- a: [a, Pe, i, sb, s, P, x]
  (.note (.rem "a = P - n/256, exact.") <|
    .let_ "a" (.sub64 (v# 4) (.sub64 (v# 3) (.f64 wSH44)))
  -- [l, hi, a, Pe, i, sb, s, P, x]
  (.unpack (names := ["hi", "l"]) (midKerIR E)
  -- sc: [sc, l, hi, a, Pe, i, sb, s, P, x]
  (.note (.rem "Scale both parts by c * 2^(n/256 rounded down), by adding to the exponent.") <|
    .let_ "sc" (.ofBits64 (.iadd (.shl (.shr (v# 5) 8) 52) (.word c)))
    (.tcons (.mul64 (v# 2) (v# 0)) (.tcons (.mul64 (v# 1) (v# 0)) .tnil)))))))))

-- the kernel stays folded: its values, written out, share nothing
attribute [local irreducible] SL.run

private theorem midKerIR_eval (E : List (BitVec 64)) {pool : Nat → Binary32} {Γ : List Ty}
    (a b : Binary64) (i : BitVec 64) (ρ : Env Γ) :
    (midKerIR E).evalP pool (.cons a (.cons b (.cons i ρ))) =
      ((SL.run ddOpsE1 [tabAt E (i + 1#64), tabAt E i, a, b, b]).getD 7 (SL.word 0),
        (SL.run ddOpsE1 [tabAt E (i + 1#64), tabAt E i, a, b, b]).getD 0 (SL.word 0), ()) := by
  simp only [midKerIR, Exp.evalP, Env.get]
  exact SL.compile2_eval pool ddOpsE1 5 7 0 _

theorem midExpIR_eval (E : List (BitVec 64)) (c : BitVec 64) {pool : Nat → Binary32} {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) :
    (midExpIR E c).evalP pool (.cons x ρ) = ((midExp E c x).1, (midExp E c x).2, ()) := by
  simp only [midExpIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, midKerIR_eval]
  rfl

end Mathri.Exp
