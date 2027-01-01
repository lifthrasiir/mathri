/-
The programs of the binary64 `i0`, `i1`, `i2` (`anyI`) and `i0e`, `i1e` (`anyE`) outside round-to-nearest, in the caller's mode, with FMA
(`Mathri.TryMode`; docs/besselin.md), and their models. As the programs of round-to-nearest, the rows and the root in the mode
(`dirPM`, `farVM`), and at the end

    i0, i1, i2    times e^a (`expEndM`), for 2^-30 ≤ a < 680
    i0e, i1e      the sum of the pair, faithful in every mode (`fixDD`)
    the ends      the first term of the series next to 0, ∞ beyond 716, by selections; NaN, undecided, on the rest
-/
module

public import Mathri.Special.BesselI.F64.FarM
public import Mathri.Special.BesselIn.F64.EndM
public import Mathri.Special.BesselIn.F64.Fn

@[expose] public section

namespace Mathri.Special.BesselIn.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp Mathri.Exp2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.BesselI.F64
  Mathri.Special.BesselIn.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn nm wOne)
open Mathri.Special.Shi.F64 (rowCall)

/-- The words of `680`, `2^-480`, `2^-540`, `2^-54`, NaN and the largest finite number. -/
def w680 : BitVec 64 := 0x4085400000000000#64
def wm480 : BitVec 64 := 0x21f0000000000000#64
def wm540 : BitVec 64 := 0x1e30000000000000#64
def wNaN : BitVec 64 := 0x7ff8000000000000#64
def wMax : BitVec 64 := 0x7fefffffffffffff#64
def wOneB : BitVec 64 := 0x3ff0000000000000#64

/-! ## The models -/

section
variable (m : Mode) (T : List (BitVec 64))

/-- `a^n` times the row's pair. -/
def nearPM (n : ℕ) (a : Binary64) : Binary64 × Binary64 :=
  let P := dirPM m T (ixY 47 0x8010#32 (ExecFloat.Binary.add (d64 w3) a m)) a
  if n = 0 then P else if n = 1 then (ExecFloat.Binary.mul a P.1 m, pmXM m a P.1 P.2)
  else
    let a2 := ExecFloat.Binary.mul a a m
    (ExecFloat.Binary.mul a2 P.1 m, pmXWM m a2 (ExecFloat.Binary.fma a a (-a2) m) P.1 P.2)

/-- `I_n(a)`, `2^-30 ≤ a < 680`. -/
noncomputable def mainM (E : List (BitVec 64)) (n : ℕ) (u : BitVec 64) (a : Binary64) : Binary64 :=
  if u.toNat < w31.toNat then expEndM E m (d64 (wS n)) (nearPM m T n a).1 (nearPM m T n a).2 a
  else
    let r := ExecFloat.Binary.div (d64 wOne) a m
    expEndM E m (d64 wF) (farVM m T 115 a r r).1 (farVM m T 115 a r r).2 a

end

/-- `∞` from 716 on, and NaN. -/
def topW (u : BitVec 64) : BitVec 64 := if (u - wOv).toNat < (wInf - wOv + 1#64).toNat then wInf else wNaN

/-- Where `mainM` does not run. -/
noncomputable def edgeM (m : Mode) (n : ℕ) (x : Binary64) : Binary64 :=
  let u := bw x &&& 0x7fffffffffffffff#64
  if n = 0 then ofW (if u.toNat < wT.toNat then wOneB else topW u)
  else if n = 1 then
    ofW (if u.toNat < wT.toNat then bw (ExecFloat.Binary.mul x (d64 wHalf) m) else topW u ||| (bw x &&& wSgn))
  else
    let X := ExecFloat.Binary.mul x (d64 w8th) m
    let y := ExecFloat.Binary.mul X x m
    let v := fixDD m y (ExecFloat.Binary.fma X x (-y) m)
    ofW (if u.toNat < wT.toNat then
      (if u.toNat < wm540.toNat then 0#64 else if u.toNat < wm480.toNat then wNaN else bw v) else topW u)

/-- `i0`, `i1`, `i2`. -/
noncomputable def iM (m : Mode) (T E : List (BitVec 64)) (n : ℕ) (x : Binary64) : Binary64 :=
  let u := bw x &&& 0x7fffffffffffffff#64
  if (u - wT).toNat < (w680 - wT).toNat then
    let v := mainM m T E n u (ofW u)
    if n = 1 then ofW (bw v ^^^ (bw x &&& wSgn)) else v
  else edgeM m n x

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- `t` and `q` of `Mathri.Exp.expTQ`, `e^x ≈ t + t·q`, on `[x, …]`. -/
def expTQIR (E : List (BitVec 64)) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "e^x is about t + t*q: s = 1.5*2^43 + n/512 with n about x*512/log(2).") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wInvLn2) (.f64 wSH43)) <|
  .let_ "k" (.sub64 (v# 0) (.f64 wSH43)) <|
  .note (.rem "z = x - n*log(2)/512, with the constant in two parts.") <|
  .let_ "z" (.fma64 (v# 0) (.f64 wNL2L) (.fma64 (v# 0) (.f64 wNL2H) (v# 2))) <|
  expIdxIR E <|
  .note (.rem "Polynomial: q is about e^z - 1 plus the table's tail tr.") <|
  .let_ "z2" (.mul64 (v# 4) (v# 4)) <|
  .let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 wE5) (.f64 wE4)) (.fma64 (v# 5) (.f64 wE3) (.f64 wE2))) <|
  .let_ "q" (.fma64 (v# 1) (v# 0) (.add64 (v# 6) (v# 2))) <|
  .tcons (v# 4) (.tcons (v# 0) .tnil)

/-- `expEndM`, on `[x, l, p, c, …]`. -/
def expEndIR (E : List (BitVec 64)) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .unpack (names := ["t", "qe"]) (expTQIR E) <|
  -- [q, t, x, l, p, c, …]
  .note (.rem "h + lo = c*(p + l)*(t + t*q); then h + lo within an ulp in every mode.") <|
  .let_ "tc" (.mul64 (v# 1) (v# 5)) <|
  .let_ "h" (.mul64 (v# 5) (v# 0)) <|
  .let_ "g" (.fma64 (v# 5) (v# 1) (.fma64 (v# 6) (v# 1) (.neg64 (v# 0)))) <|
  .let_ "lo" (.fma64 (.add64 (v# 1) (v# 0)) (v# 3) (v# 0)) <|
  -- [lo, g, h, …]
  .let_ "y" (.add64 (v# 2) (v# 0)) <|
  .let_ "e" (.add64 (.sub64 (v# 3) (v# 0)) (v# 1)) <|
  .add64 (v# 1) (.add64 (v# 0) (v# 0))

/-- The row of `3 + a`, on `[a, …]`. -/
def rowAMIR (pre : String) (T : List (BitVec 64)) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "r" (ixYIR 47 0x8010#32 (.add64 (.f64 w3) (v# 0))) (rowCall pre true T (v# 1) (v# 0))

/-- `a·(p + l)`, on `[l, p, a, …]`. -/
def mul1MIR : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "q" (.mul64 (v# 2) (v# 1)) <|
  .tcons (v# 0) (.tcons (.fma64 (v# 3) (v# 1) (.fma64 (v# 3) (v# 2) (.neg64 (v# 0)))) .tnil)

/-- `a²·(p + l)`, on `[l, p, a, …]`. -/
def mul2MIR : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "a2" (.mul64 (v# 2) (v# 2)) <|
  .let_ "e2" (.fma64 (v# 3) (v# 3) (.neg64 (v# 0))) <|
  -- [e2, a2, l, p, a, …]
  .let_ "q" (.mul64 (v# 1) (v# 3)) <|
  .tcons (v# 0) (.tcons (.add64 (.fma64 (v# 2) (v# 4) (.neg64 (v# 0))) (.fma64 (v# 2) (v# 3) (.mul64 (v# 1) (v# 4)))) .tnil)

/-- `nearPM`, on `[a, …]`. -/
def nearMIR (pre : String) (T : List (BitVec 64)) (n : ℕ) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  if n = 0 then rowAMIR pre T
  else .unpack (names := ["p", "l"]) (rowAMIR pre T) (if n = 1 then mul1MIR else mul2MIR)

/-- `farVM`, on `[u, ra, A, …]`. -/
def farVMIR (pre : String) (T : List (BitVec 64)) (j : ℕ) : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "ub" (.bits64 (v# 0)) <|
  .let_ "r" (.ite (.ult (v# 0) (.word wF1)) (.word (rowS j)) (.ite (.ult (v# 0) (.word wF3)) (.word (rowS (j + 1))) (.word (rowS (j + 2))))) <|
  .unpack (names := ["p", "l"]) (rowCall pre true T (v# 2) (v# 0)) <|
  -- [l, p, r, ub, u, ra, A, …]
  .note (.rem "Over sqrt(a) = s + d, d = (a - s*s)/(2*s).") <|
  .let_ "s" (.sqrt64 (v# 6)) <|
  .let_ "rs" (.mul64 (v# 0) (v# 6)) <|
  .let_ "q" (.mul64 (v# 3) (v# 0)) <|
  -- [q, rs, s, l, p, r, ub, u, ra, A, …]
  .let_ "d" (.mul64 (.mul64 (.fma64 (.neg64 (v# 2)) (v# 2) (v# 9)) (v# 1)) (.f64 wHalf)) <|
  .tcons (v# 1) (.tcons (.mul64 (.fma64 (.neg64 (v# 1)) (v# 0) (.add64 (.fma64 (.neg64 (v# 1)) (v# 3) (v# 5)) (v# 4))) (v# 2)) .tnil)

/-- What `expEndM` takes, on `[a, u, …]`. -/
def argMIR (pre : String) (T : List (BitVec 64)) (n : ℕ) : Exp (.f64 :: .u64 :: Γ) (.tup [.f64, .f64, .f64, .f64]) :=
  .ite (.ult (v# 1) (.word w31))
    (.note (.rem "a < 31: exp(-a)*I(a), over the powers of a that I has, from the row of 3 + a.") <|
     .unpack (names := ["p", "q"]) (nearMIR pre T n) <|
     .tcons (.f64 (wS n)) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 2) .tnil))))
    (.note (.rem "a >= 31: sqrt(a)*exp(-a)*I(a) from the row of 1/a.") <|
     .let_ "ra" (.div64 (.f64 wOne) (v# 0)) <|
     .unpack (names := ["p", "q"]) (.let_ "A" (v# 1) (.let_ "r1" (v# 1) (.let_ "t" (v# 0) (farVMIR pre T 115)))) <|
     .tcons (.f64 wF) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 3) .tnil))))

/-- `mainM`, on `[a, u, …]`. -/
def mainMIR (pre : String) (T E : List (BitVec 64)) (n : ℕ) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .unpack (names := ["c", "p", "q", "y"]) (argMIR pre T n) (expEndIR E)

/-- `topW`, of the word `u`. -/
def topIR (u : Exp Γ .u64) : Exp Γ .u64 :=
  .ite (.ult (.isub u (.word wOv)) (.word (wInf - wOv + 1#64))) (.word wInf) (.word wNaN)

/-- The overflow flag, where the result is `∞` for a finite argument. -/
def ovFlag {t : Ty} (u : Exp Γ .u64) (e : Exp Γ t) : Exp Γ t :=
  .flag .overflow (.ofBits64 (.ite (.ult (.isub u (.word wOv)) (.word (wInf - wOv))) (.word wMax) (.word 0#64))) e

/-- `edgeM`, on `[u, ux, x]`. -/
def edgeMIR (n : ℕ) : Exp [.u64, .u64, .f64] .f64 :=
  ovFlag (v# 0) <|
  if n = 0 then
    .note (.rem "I0(x) = 1 next to 0; infinite from 716 on; NaN, undecided, elsewhere.") <|
    .ofBits64 (.ite (.ult (v# 0) (.word wT)) (.word wOneB) (topIR (v# 0)))
  else if n = 1 then
    .note (.rem "I1(x) = x/2 next to 0; infinite from 716 on; NaN, undecided, elsewhere.") <|
    .let_ "hb" (.bits64 (.mul64 (v# 2) (.f64 wHalf))) <|
    .let_ "tb" (.or (topIR (v# 1)) (.and (v# 2) (.word wSgn))) <|
    .ofBits64 (.ite (.ult (v# 2) (.word wT)) (v# 1) (v# 0))
  else
    .note (.rem "I2(x) = x^2/8 next to 0, faithful from 2^-480 on and 0 below 2^-540; infinite from 716 on; NaN elsewhere.") <|
    .let_ "X" (.mul64 (v# 2) (.f64 w8th)) <|
    .let_ "q" (.mul64 (v# 0) (v# 3)) <|
    .let_ "lo" (.fma64 (v# 1) (v# 4) (.neg64 (v# 0))) <|
    .let_ "y" (.add64 (v# 1) (v# 0)) <|
    .let_ "e" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
    .let_ "vb" (.bits64 (.add64 (v# 1) (.add64 (v# 0) (v# 0)))) <|
    -- [vb, e, y, lo, q, X, u, ux, x]
    .let_ "sb" (.ite (.ult (v# 6) (.word wm540)) (.word 0#64) (.ite (.ult (v# 6) (.word wm480)) (.word wNaN) (v# 0))) <|
    .let_ "tb" (topIR (v# 7)) <|
    .ofBits64 (.ite (.ult (v# 8) (.word wT)) (v# 1) (v# 0))

end

/-- `i0`, `i1`, `i2` in the caller's mode. -/
def anyI (pre : String) (T E : List (BitVec 64)) (n : ℕ) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "u" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word wT)) (.word (w680 - wT))) true)
    (.let_ "a" (.ofBits64 (v# 0)) <|
     .let_ "v" (mainMIR pre T E n) <|
      -- [v, a, u, ux, x]
      if n = 1 then .ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 3) (.word wSgn))) else v# 0)
    (edgeMIR n)⟩

end Mathri.Special.BesselIn.F64.AnyMode
