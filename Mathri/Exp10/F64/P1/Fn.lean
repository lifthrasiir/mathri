/-
The binary64 `exp10_p1` as a MathriIR program, and its Lean model: `exp_p1`
(`Mathri.Exp.efP1Fn`) with the constants of base 10.

    if (bits(x) & 0x7fffffffffffffff) < 0x4073000000000000     -- |x| < 304, also excludes NaN, ±∞
      s  = fma(x, INV, SH)              INV ≈ 256·log2 10, SH = 1.5·2^52: s = SH + n
      n  = s - SH
      zh = fma(-n, L2H, x)              exact; L2H + L2L ≈ log10 2/256
      z  = fma(-n, L2L, zh)             ≈ x - n·log10 2/256, |z| ≤ 0.000588
      t  = ofBits(T[bits(s) mod 256] + ((bits(s) >>> 8) <<< 52))   = 2^k·T[j], n = 256·k + j
      q  = fma(z, fma(z, fma(z, C4, C3), C2), C1)                   ≈ (10^z - 1)/z
      y  = fma(t, z·q, t)
    else
      the faithful `exp10_p0` (`Mathri.Exp10.e10F64`), on the same `x`

`T` is the table of the binary64 `exp2_p1` (`Mathri.Exp2.F64.P1.Data`), `C1 … C4` are `p0`'s
coefficient words (`log^i 10/i!`). The program needs FMA.
-/
module

public import Mathri.Exp10.F64.Fn
public import Mathri.Exp2.F64.P1.Fn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)
open Mathri.Exp (wSH52)

/-- The words of `p1`: `p0`'s (for the coefficients and the slow path), the table and the
reduction's constants. -/
structure E10P1Words where
  E : E10Words
  T : List (BitVec 64)
  wInv : Nat
  wL2H : Nat
  wL2L : Nat

/-- The word of `304`: the fast path runs below it. -/
def wP1T : BitVec 64 := 0x4073000000000000#64

/-! ## The Lean model -/

/-- The polynomial `q ≈ (10^z - 1)/z`. -/
def e10P1Q (E : E10Words) (z : Binary64) : Binary64 :=
  ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3))
    (d64 E.wC2)) (d64 E.wC1)

/-- The reduced argument `z`, for `s = fma(x, INV, SH)`. -/
def e10P1Z (V : E10P1Words) (x s : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 V.wL2L)
    (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 V.wL2H) x)

/-- The fast path. -/
def e10P1Fast (V : E10P1Words) (x : Binary64) : Binary64 :=
  let s := ExecFloat.Binary.fma x (d64 V.wInv) (d64 wSH52)
  let z := e10P1Z V x s
  let t := p1TF V.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
  ExecFloat.Binary.fma t (z * e10P1Q V.E z) t

/-- The whole function: the fast path below `304` in magnitude, `p0` otherwise. -/
def e10P1F (V : E10P1Words) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wP1T.toNat
  then e10P1Fast V x
  else e10F64 V.E x

/-! ## The program -/

/-- The fast path on `x` (variable 0). -/
def e10P1FastIR (V : E10P1Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "10^x for |x| below the range end: s = 1.5*2^52 + n, n = x*256/log10(2) rounded.") <|
  .let_ "s" (.fma64 (v# 0) (.f64 V.wInv) (.f64 wSH52))
  -- n: [n, s, x]
  (.let_ "n" (.sub64 (v# 0) (.f64 wSH52))
  -- zh: [zh, n, s, x]
  (.note (.rem "Reduction: z = x - n*log10(2)/256.") <|
    .let_ "zh" (.fma64 (.neg64 (v# 0)) (.f64 V.wL2H) (v# 2))
  -- z: [z, zh, n, s, x]
  (.let_ "z" (.fma64 (.neg64 (v# 1)) (.f64 V.wL2L) (v# 0))
  -- sb: [sb, z, zh, n, s, x]
  (.let_ "sb" (.bits64 (v# 3))
  -- t: [t, sb, z, zh, n, s, x]
  (.note (.rem "t = 2^(n/256): table entry j = n mod 256, n/256 added to the exponent.") <|
    .let_ "t" (.ofBits64 (.iadd (.table "" V.T (.trunc (v# 0))) (.shl (.shr (v# 0) 8) 52)))
  -- q: [q, t, sb, z, …]
  (.note (.rem "q is about (10^z - 1)/z; the result is t + t*(z*q).") <|
    .let_ "q" (.fma64 (v# 2)
      (.fma64 (v# 2)
        (.fma64 (v# 2) (.f64 V.E.wC4) (.f64 V.E.wC3)) (.f64 V.E.wC2))
      (.f64 V.E.wC1))
    (.fma64 (v# 1) (.mul64 (v# 3) (v# 0))
      (v# 1))))))))

/-- The whole program. -/
def e10P1IR (V : E10P1Words) : Exp [.f64] .f64 :=
  .note (.rem "Fast path for |x| below the range end; else the faithful exp10 program.") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wP1T))
    (e10P1FastIR V) (e10Fn64 V.E "").body

/-- The function an instance names. -/
def e10P1Fn (V : E10P1Words) (name : String) : Fn1D :=
  ⟨name, e10P1IR V⟩

theorem e10P1Fn_run (V : E10P1Words) (name : String) (x : Binary64) :
    (e10P1Fn V name).run x = e10P1F V x := by
  have h0 := e10Fn64_run V.E "" x
  unfold Fn1D.run Exp.eval at h0
  unfold e10P1Fn Fn1D.run Exp.eval e10P1IR e10P1FastIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0]
  rfl

end Mathri.Exp10
