/-
The fast path of the binary64 `pow_cr` and `powr_cr` with FMA: the fast path of `pow_p0`
(`Mathri.Pow.F64.Ln`, `pfT`) with Ziv's rounding test on its last step.

On a positive normal `x ≠ 1`, `2^-70 ≤ |y| < 2^64` (`pq64FastW`) and `|th| < 1012`, with
`(th, tl) = pfT`:

    s = th + 3·2^43, r = th - (s - 3·2^43)      the reduction and the table of exp2_p0
    t = 2^k·Th[j], tr = Trel[j]                 (`Mathri.Exp2.p0TF`, `p0TrF`)
    E   = fma(|th|, C1, C0)                     Ziv's width, C1 = 1.125·2^-65, C0 = 1.625·2^-62
    P   = fma(r², fma(r, E5, E4), fma(r, E3, E2))
    c   = fma(fma(tr, r, tl), fma(r, 2·E2, E1), tr)
    lo  = fma(t, fma(r², P, fma(r, E1, c - E)), t)
    hi  = fma(t, fma(r², P, fma(r, E1, c + E)), t)

and the result is `lo` when `lo = hi`. Against `pfE` (the last step of `pow_p0`), `E1·r` comes out of
the polynomial into an FMA of its own, so that no rounding of a value near `log 2` is scaled by `r`,
and `tl` takes the term `tr·r` of `tr·(2^(r+tl) - 1)`: both keep the width small.
-/
module

public import Mathri.Pow.F64.P0.LnFn
import Mathri.Pow.F64.CR.FnEval

@[expose] public section

namespace Mathri.Pow.F64.LnCR

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Pow.F64.Ln
open Mathri.Exp2 (p0TF p0TrF wSH44)

/-- Ziv's width `E = |th|·C1 + C0`: `C1 = 1.125·2^-65`, `C0 = 1.625·2^-62`. -/
def wZC1 : Nat := 0x3be2000000000000
def wZC0 : Nat := 0x3c1a000000000000

/-- **The last step with Ziv's test**: the two roundings `(lo, hi)` of `2^(th + tl)` on
`|th| < 1012`, on the 512-word table `T` of `exp2_p0`. -/
def pzE (T : List (BitVec 64)) (th tl : Binary64) : Binary64 × Binary64 :=
  let s := th + d64 wSH44
  let r := th - (s - d64 wSH44)
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t := p0TF T sb
  let tr := p0TrF T sb
  let E := ExecFloat.Binary.fma (ExecFloat.Binary.abs th) (d64 wZC1) (d64 wZC0)
  let r2 := r * r
  let P := ExecFloat.Binary.fma r2 (ExecFloat.Binary.fma r (d64 wE5) (d64 wE4))
    (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2))
  let c := ExecFloat.Binary.fma (ExecFloat.Binary.fma tr r tl)
    (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) tr
  (ExecFloat.Binary.fma t (ExecFloat.Binary.fma r2 P (ExecFloat.Binary.fma r (d64 wE1) (c - E))) t,
   ExecFloat.Binary.fma t (ExecFloat.Binary.fma r2 P (ExecFloat.Binary.fma r (d64 wE1) (c + E))) t)

/-- `pzE` as a program on `[th, tl, …]`: the tuple `(lo, hi)`. -/
def pzEIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- s: [th, tl]
  .note (.rem "2^(th + tl) with Ziv's rounding test.") <|
  .note (.rem "s = th + 3*2^43 rounds th to a multiple of 1/256") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH44))
  -- r: [s, th, tl]
  (.note (.rem "r = th - n/256, the reduced argument") <|
   .let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH44)))
  -- sb: [r, s, th, tl]
  (.let_ "sb" (.bits64 (v# 1))
  -- idx: [sb, r, s, th, tl]
  (.note (.rem "\nTable: 2^(n/256) = 2^k t[j] with n = 256 k + j;") <|
   .note (.rem "tr is the relative correction of t") <|
   .let_ "idx" (.shl (.and (v# 0) (.word 255#64)) 1)
  -- t: [idx, sb, r, s, th, tl]
  (.let_ "t" (.ofBits64 (.iadd (.table "" T (.trunc (v# 0))) (.shl (.shr (v# 1) 8) 52)))
  -- tr: [t, idx, sb, r, s, th, tl]
  (.let_ "tr" (.ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 1#64)))))
  -- E: [tr, t, idx, sb, r, s, th, tl]
  (.note (.rem "\nWidth of the test: E = |th|*C1 + C0, C1 = 1.125*2^-65, C0 = 1.625*2^-62") <|
   .let_ "E" (.fma64 (.ofBits64 (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64))) (.f64 wZC1)
      (.f64 wZC0))
  -- r2: [E, tr, t, idx, sb, r, s, th, tl]
  (.note (.rem "\nPolynomial of 2^r - 1; the linear term is kept out of P, in an FMA of its own") <|
   .let_ "r2" (.mul64 (v# 5) (v# 5))
  -- P: [r2, E, tr, t, idx, sb, r, s, th, tl]
  (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 6) (.f64 wE5) (.f64 wE4)) (.fma64 (v# 6) (.f64 wE3) (.f64 wE2)))
  -- c: [P, r2, E, tr, t, idx, sb, r, s, th, tl]
  (.note (.rem "c = tr + tl*(1 + tr)*(log 2 + r*(log 2)^2), the low part") <|
   .let_ "c" (.fma64 (.fma64 (v# 3) (v# 7) (v# 10)) (.fma64 (v# 7) (.f64 wE2X2) (.f64 wE1)) (v# 3))
  -- [c, P, r2, E, tr, t, idx, sb, r, s, th, tl]
  (.note (.rem "\nLower and upper ends: the same with c - E and c + E.") <|
   .note (.rem "Equal ends mean a correct rounding") <|
   .tcons (.fma64 (v# 5) (.fma64 (v# 2) (v# 1) (.fma64 (v# 8) (.f64 wE1) (.sub64 (v# 0) (v# 3))))
       (v# 5))
    (.tcons (.fma64 (v# 5) (.fma64 (v# 2) (v# 1) (.fma64 (v# 8) (.f64 wE1) (.add64 (v# 0) (v# 3))))
      (v# 5)) .tnil)))))))))))

set_option maxRecDepth 100000 in
theorem pzEIR_eval (T : List (BitVec 64)) {pool : Nat → Binary32} {Γ : List Ty} (th tl : Binary64)
    (ρ : Env Γ) :
    (pzEIR T).evalP pool (.cons th (.cons tl ρ)) = ((pzE T th tl).1, (pzE T th tl).2, ()) := by
  simp only [pzEIR, Exp.evalP, Env.get, Mathri.Pow.ofBits_abs]
  rfl

end Mathri.Pow.F64.LnCR
