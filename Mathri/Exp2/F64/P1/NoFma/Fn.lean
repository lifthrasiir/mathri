/-
The binary64 `exp2_p1` without FMA as a MathriIR program, and its Lean model.

    if (bits(x) & 0x7fffffffffffffff) < 0x408fa00000000000     -- |x| < 1012, also excludes NaN, ±∞
      s, r, t as in `exp2_p1` (`Mathri.Exp2.p1FastIR`)
      r2 = r·r
      p  = r·C1 + r2·((C2 + r·C3) + r2·C4)            Estrin's scheme, ≈ 2^r - 1
      y  = t + t·p
    else
      the slow program, on the same `x` (`p0` without FMA, `Mathri.Exp2.e64nFn`)

`C1 … C4` and `T` are `exp2_p1`'s. `Mathri.Exp.F64.P1.NoFma.Fn` runs the same scheme with `C1 = 1`.
-/
module

public import Mathri.Exp2.F64.P1.Fn

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)

/-! ## The Lean model -/

/-- Estrin's scheme without FMA on `r`, with `m` for the term `r·c1`:
`m + r²·((c2 + r·c3) + r²·c4)`. -/
def nfEstrin (m r c2 c3 c4 : Binary64) : Binary64 :=
  m + r * r * ((c2 + r * c3) + r * r * c4)

/-- The polynomial `p ≈ 2^r - 1`. -/
def p1nP (W : E64Words) (r : Binary64) : Binary64 :=
  nfEstrin (r * d64 W.wC1) r (d64 W.wC2) (d64 W.wC3) (d64 W.wC4)

/-- The fast path. -/
def p1nFast (W : E64Words) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let s := x + d64 wSH44
  let r := x - (s - d64 wSH44)
  let t := p1TF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
  t + t * p1nP W r

/-- The whole function: the fast path below `1012` in magnitude, `g` otherwise. -/
def e64p1nF (W : E64Words) (T : List (BitVec 64)) (g : Binary64 → Binary64) (x : Binary64) :
    Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wP1.toNat
  then p1nFast W T x
  else g x

/-! ## The program -/

/-- The fast path on `x` (variable 0). -/
def p1nFastIR (W : E64Words) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "Fast exp2 without FMA for |x| < 1012. SH = 1.5 * 2^44, so s - SH is x") <|
  .note (.rem "rounded to n/256") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH44))
  -- r: [r, s, x]
  (.note (.rem "r = x - n/256, exact, |r| <= 2^-9") <|
    .let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH44)))
  -- sb: [sb, r, s, x]
  (.let_ "sb" (.bits64 (v# 1))
  -- t: [t, sb, r, s, x]
  (.note (.rem "t = 2^k * T[j] ~ 2^(n/256), with n = 256 k + j: k is added to the exponent") <|
  .note (.rem "field") <|
    .let_ "t" (.ofBits64 (.iadd (.table "" T (.trunc (v# 0))) (.shl (.shr (v# 0) 8) 52)))
  -- r2: [r2, t, sb, r, s, x]
  (.note (.rem "\np ~ 2^r - 1 by Estrin's scheme; 2^x ~ t + t * p") <|
    .let_ "r2" (.mul64 (v# 2) (v# 2))
  -- p: [p, r2, t, sb, r, s, x]
  (.let_ "p" (.add64 (.mul64 (v# 3) (.f64 W.wC1))
      (.mul64 (v# 0) (.add64 (.add64 (.f64 W.wC2) (.mul64 (v# 3) (.f64 W.wC3)))
        (.mul64 (v# 0) (.f64 W.wC4)))))
  (.add64 (v# 2) (.mul64 (v# 2) (v# 0))))))))

/-- The whole program, with the slow program `slow` on `|x| ≥ 1012` and the special inputs. -/
def e64p1nFn (W : E64Words) (T : List (BitVec 64)) (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, .note (.rem "|x| < 1012 takes the fast path; the rest takes the slow program") <|
    .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wP1))
    (p1nFastIR W T) slow.body⟩

theorem e64p1nFn_run (W : E64Words) (T : List (BitVec 64)) (slow : Fn1D) (name : String)
    (x : Binary64) : (e64p1nFn W T slow name).run x = e64p1nF W T slow.run x := by
  unfold e64p1nFn Fn1D.run Exp.eval p1nFastIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Exp2
