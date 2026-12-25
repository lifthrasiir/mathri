/-
The binary64 `exp_p9` as a MathriIR program, and its Lean model.

    if (bits(x) & 0x7fffffffffffffff) < 0x4085e00000000000     -- |x| < 700, also excludes NaN, ±∞
      s  = fma(x, INV, SH)              INV ≈ 256/log 2, SH = 1.5·2^52: s = SH + n
      n  = s - SH
      z  = fma(-n, L2H, x)              exactly x - n·L2H, L2H ≈ log 2/256
      t  = ofBits(T[bits(s) mod 256] + ((bits(s) >>> 8) <<< 52))   = 2^k·T[j], n = 256·k + j
      q  = fma(z, fma(z, C3, C2), 1)
      y  = fma(t, z·q, t)
    else
      the faithful `exp_p0` (`Mathri.Exp.efF64`), on the same `x`

`exp_p1` (`Mathri.Exp.efP1Fn`) without the second step of the reduction (`L2L`) and with one
degree less: `C3` is `p0`'s word near `1/6`, `C2` is near `1/2 + b·h²/24` (`b ≈ 2(√2 - 1)`,
`h` the bound on `|z|`), which moves the missing `z⁴/24` term onto `z²`. `T` is the table of the
binary64 `exp2_p1`. The program needs FMA.
-/
module

public import Mathri.Exp.F64.P1.Fn
public import Mathri.Exp2.F64.P1.Fn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- The words of `p9`: `p0`'s (for `C3` and the slow path), the table of `exp2_p1`, `INV`, `L2H`
and `C2`. -/
structure Ef64P9Words where
  E : E64eWords
  T : List (BitVec 64)
  wInv : Nat
  wL2H : Nat
  wC2 : Nat

/-! ## The Lean model -/

/-- The polynomial `q ≈ (e^z - 1)/z`. -/
def efP9Q (V : Ef64P9Words) (z : Binary64) : Binary64 :=
  ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 V.E.wC3) (d64 V.wC2)) (d64 wOne64)

/-- The reduced argument `z`, for `s = fma(x, INV, SH)`. -/
def efP9Z (V : Ef64P9Words) (x s : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 V.wL2H) x

/-- The fast path. -/
def efP9Fast (V : Ef64P9Words) (x : Binary64) : Binary64 :=
  let s := ExecFloat.Binary.fma x (d64 V.wInv) (d64 wSH52)
  let z := efP9Z V x s
  let t := p1TF V.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
  ExecFloat.Binary.fma t (z * efP9Q V z) t

/-- The whole function: the fast path below `700` in magnitude, `p0` otherwise. -/
def efP9F (V : Ef64P9Words) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wP1E.toNat
  then efP9Fast V x
  else efF64 V.E x

/-! ## The program -/

/-- The fast path on `x` (variable 0). -/
def efP9FastIR (V : Ef64P9Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "e^x for |x| below the range end: s = 1.5*2^52 + n, n = x*256/log(2) rounded.") <|
  .let_ "s" (.fma64 (v# 0) (.f64 V.wInv) (.f64 wSH52))
  -- n: [n, s, x]
  (.let_ "n" (.sub64 (v# 0) (.f64 wSH52))
  -- z: [z, n, s, x]
  (.note (.rem "Reduction: z = x - n*log(2)/256.") <|
    .let_ "z" (.fma64 (.neg64 (v# 0)) (.f64 V.wL2H) (v# 2))
  -- sb: [sb, z, n, s, x]
  (.let_ "sb" (.bits64 (v# 2))
  -- t: [t, sb, z, n, s, x]
  (.note (.rem "t = 2^(n/256): table entry j = n mod 256, n/256 added to the exponent.") <|
    .let_ "t" (.ofBits64 (.iadd (.table "" V.T (.trunc (v# 0))) (.shl (.shr (v# 0) 8) 52)))
  -- q: [q, t, sb, z, …]
  (.note (.rem "q is about (e^z - 1)/z; the result is t + t*(z*q).") <|
    .let_ "q" (.fma64 (v# 2) (.fma64 (v# 2) (.f64 V.E.wC3) (.f64 V.wC2)) (.f64 wOne64))
    (.fma64 (v# 1) (.mul64 (v# 3) (v# 0))
      (v# 1)))))))

/-- The whole program. -/
def efP9IR (V : Ef64P9Words) : Exp [.f64] .f64 :=
  .note (.rem "Fast path for |x| < 700; else (also NaN, inf) the faithful program.") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wP1E))
    (efP9FastIR V) (e64ShellIRG wHiE64 wLoE64 (e64MainIRG wSubE64 (efKer64IR V.E)))

/-- The function an instance names. -/
def efP9Fn (V : Ef64P9Words) (name : String) : Fn1D :=
  ⟨name, efP9IR V⟩

theorem efP9Fn_run (V : Ef64P9Words) (name : String) (x : Binary64) :
    (efP9Fn V name).run x = efP9F V x := by
  have h0 := efFn64_run V.E name x
  unfold efFn64 Fn1D.run Exp.eval at h0
  unfold efP9Fn Fn1D.run Exp.eval efP9IR efP9FastIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0]
  rfl

end Mathri.Exp
