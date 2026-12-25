/-
The kernel of `mathri_rsqrt_cr` and `mathri_rsqrt_in` without FMA, on `y` in `[1/2, 2)`: the root and the
reciprocal beside each other, their product, and two residuals from Dekker's halves (`Mathri.F64.dkP`):

    t  = 1/y                     s  = √y                  p  = s·t
    sg = s² - y                  dl = RN(s·p - 1)
    tl = p·(sg·(t/2) - dl)                                1/√y ≈ p + tl

`s·p - 1` is the error of the whole of `p`, taken with the computed root, and `sg·(t/2)` corrects the root:
two exact products, where the kernel with FMA has three. Only `s` and `p` are split into halves.
`nTl` is the model of `tl`.
-/
module

public import Mathri.Rsqrt.F64.CR.Fast
public import Mathri.Rsqrt.F64.Scale
public import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `sg = s² - y`. -/
def nSg (y : Binary64) : Binary64 := dkP (fS y) (fS y) y
/-- `dl = s·p - 1`. -/
def nDl (y : Binary64) : Binary64 := dkP (fS y) (fP y) (d64 wOne64)
/-- `tl = p·(sg·(t/2) - dl)`. -/
def nTl (y : Binary64) : Binary64 := fP y * (nSg y * (d64 wHalf * fT y) - nDl y)

/-- The high half. -/
def dkHIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.shl (.shr (.iadd (.bits64 a) (.word 0x4000000#64)) 27) 27)

/-- The lets of the kernel on `y` below `k`, down to `tl`. -/
def nKerIR {Γ : List Ty} {τ : Ty}
    (tail : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 ::
      .f64 :: Γ) τ) : Exp (.u64 :: .f64 :: Γ) τ :=
  -- t: [t, k, y]
  .note (.rem "\n1/sqrt(y) = sqrt(y)*(1/y): t = 1/y, s = sqrt(y), p = s*t") <|
  .let_ "t" (.div64 (.f64 wOne64) (v# 1))
  -- s: [s, t, k, y]
  (.let_ "s" (.sqrt64 (v# 2))
  -- p: [p, s, t, k, y]
  (.let_ "p" (.mul64 (v# 0) (v# 1))
  -- sh, sl: [sl, sh, p, s, t, k, y]
  (.note (.rem "s = sh + sl, p = ph + pl: products of the halves are exact") <|
   .let_ "sh" (dkHIR (v# 1))
  (.let_ "sl" (.sub64 (v# 2) (v# 0))
  -- ph, pl: [pl, ph, sl, sh, p, s, t, k, y]
  (.let_ "ph" (dkHIR (v# 2))
  (.let_ "pl" (.sub64 (v# 3) (v# 0))
  -- sg: [sg, pl, ph, sl, sh, p, s, t, k, y]
  (.note (.rem "Correction tl = p*(sg*t/2 - dl), with sg = s^2 - y, dl = s*p - 1") <|
   .let_ "sg" (.add64 (.add64 (.sub64 (.mul64 (v# 3) (v# 3)) (v# 8))
      (.add64 (.mul64 (v# 3) (v# 2)) (.mul64 (v# 2) (v# 3)))) (.mul64 (v# 2) (v# 2)))
  -- dl: [dl, sg, pl, ph, sl, sh, p, s, t, k, y]
  (.let_ "dl" (.add64 (.add64 (.sub64 (.mul64 (v# 4) (v# 2)) (.f64 wOne64))
      (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 2)))) (.mul64 (v# 3) (v# 1)))
  -- tl: [tl, dl, sg, pl, ph, sl, sh, p, s, t, k, y]
  (.let_ "tl" (.mul64 (v# 6) (.sub64 (.mul64 (v# 1) (.mul64 (.f64 wHalf) (v# 8))) (v# 0))) tail)))))))))

/-- The test of the range and the scaling: `yes` on `[k, y, w, x]`, `no` on `[w, x]`. -/
def nScaleIR {τ : Ty} (yes : Exp [.u64, .f64, .u64, .f64] τ) (no : Exp [.u64, .f64] τ) :
    Exp [.f64] τ :=
  -- w: [w, x]
  .let_ "w" (.bits64 (v# 0))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    -- y: [y, w, x]
    (.note (.rem "y = x*4^-i in [1/2, 2); k = -i in the exponent field, added to the result") <|
     .let_ "y" (.ofBits64 (.or (.and (v# 0) (.word 0x001fffffffffffff#64)) (.word 0x3fe0000000000000#64)))
    -- k: [k, y, w, x]
    (.let_ "k" (.isub (.word 0x1ff0000000000000#64) (.shr (.and (v# 1) (.word 0x7fe0000000000000#64)) 1))
      yes))
    no)

end Mathri.Rsqrt.F64
