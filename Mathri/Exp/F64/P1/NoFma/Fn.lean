/-
The binary64 `exp_p1` without FMA as a MathriIR program, and its Lean model.

    if (bits(x) & 0x7fffffffffffffff) < 0x4085e00000000000     -- |x| < 700, also excludes NaN, ±∞
      s  = x·INV + SH                   INV ≈ 256/log 2, SH = 1.5·2^52: s = SH + n
      n  = s - SH
      z  = (x - n·L2H) - n·L2L          the first two operations exact; L2H + L2L ≈ log 2/256
      t  = ofBits(T[bits(s) mod 256] + ((bits(s) >>> 8) <<< 52))   = 2^k·T[j], n = 256·k + j
      z2 = z·z
      p  = z + z2·((C2 + z·C3) + z2·C4)            Estrin's scheme, ≈ e^z - 1
      y  = t + t·p
    else
      the slow program, on the same `x` (`p0` without FMA, `Mathri.Exp.efnFn64`)

`T` is the table of the binary64 `exp2_p1`, `C2 … C4` are `p0`'s coefficient words and `INV` is
`exp_p1`'s. `L2H` has 30 bits, so that `n·L2H` is exact for `|n| < 2^23`.
-/
module

public import Mathri.Exp.F64.P1.Fn
public import Mathri.Exp2.F64.P1.NoFma.Fn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64)

/-! ## The Lean model -/

/-- The reduced argument `z`. -/
def efP1nZ (V : Ef64P1Words) (x : Binary64) : Binary64 :=
  let n := x * d64 V.wInv + d64 wSH52 - d64 wSH52
  (x - n * d64 V.wL2H) - n * d64 V.wL2L

/-- The polynomial `p ≈ e^z - 1`. -/
def efP1nP (E : E64eWords) (z : Binary64) : Binary64 :=
  nfEstrin z z (d64 E.wC2) (d64 E.wC3) (d64 E.wC4)

/-- The fast path. -/
def efP1nFast (V : Ef64P1Words) (x : Binary64) : Binary64 :=
  let s := x * d64 V.wInv + d64 wSH52
  let z := efP1nZ V x
  let t := p1TF V.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
  t + t * efP1nP V.E z

/-- The whole function: the fast path below `700` in magnitude, `g` otherwise. -/
def efP1nF (V : Ef64P1Words) (g : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wP1E.toNat
  then efP1nFast V x
  else g x

/-! ## The program -/

/-- The fast path on `x` (variable 0). -/
def efP1nFastIR (V : Ef64P1Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "e^x for |x| below the range end: s = 1.5*2^52 + n, n = x*256/log(2) rounded.") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 V.wInv)) (.f64 wSH52))
  -- n: [n, s, x]
  (.let_ "n" (.sub64 (v# 0) (.f64 wSH52))
  -- z: [z, n, s, x]
  (.note (.rem "Reduction: z = x - n*log(2)/256.") <|
    .let_ "z" (.sub64 (.sub64 (v# 2) (.mul64 (v# 0) (.f64 V.wL2H))) (.mul64 (v# 0) (.f64 V.wL2L)))
  -- sb: [sb, z, n, s, x]
  (.let_ "sb" (.bits64 (v# 2))
  -- t: [t, sb, z, n, s, x]
  (.note (.rem "t = 2^(n/256): table entry j = n mod 256, n/256 added to the exponent.") <|
    .let_ "t" (.ofBits64 (.iadd (.table "" V.T (.trunc (v# 0))) (.shl (.shr (v# 0) 8) 52)))
  -- z2: [z2, t, sb, z, n, s, x]
  (.let_ "z2" (.mul64 (v# 2) (v# 2))
  -- p: [p, z2, t, sb, z, …]
  (.note (.rem "p is about e^z - 1; the result is t + t*p.") <|
    .let_ "p" (.add64 (v# 3)
      (.mul64 (v# 0) (.add64 (.add64 (.f64 V.E.wC2) (.mul64 (v# 3) (.f64 V.E.wC3)))
        (.mul64 (v# 0) (.f64 V.E.wC4)))))
  (.add64 (v# 2) (.mul64 (v# 2) (v# 0)))))))))

/-- The whole program, with the slow program `slow` on `|x| ≥ 700` and the special inputs. -/
def efP1nFn (V : Ef64P1Words) (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wP1E))
    (efP1nFastIR V) slow.body⟩

theorem efP1nFn_run (V : Ef64P1Words) (slow : Fn1D) (name : String) (x : Binary64) :
    (efP1nFn V slow name).run x = efP1nF V slow.run x := by
  unfold efP1nFn Fn1D.run Exp.eval efP1nFastIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Exp
