/-
The shell of the interval binary64 `compoundn_in` (`compoundnIRI`, its model `compoundnGIW`):
`compoundn_p0`'s special values (`Mathri.Compoundn.compoundnIR`, F.10.4.2) as both ends, and around
the core's word the ends `Mathri.Pow.magIR64` (`(1 + x)^n` is positive).
-/
module

public import Mathri.Compoundn.F64.Fn
public import Mathri.Pow.F64.IN.Fn

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow Mathri.IR Mathri.F64 FloatLib.Floats

/-- `compoundn_in(x, n)` around the core `mag x n`, as its program computes it. -/
def compoundnGIW (mag : Binary64 → BitVec 64 → BitVec 64) (x : Binary64) (n : BitVec 64) : Ends64 :=
  let ux := word64 x
  let nneg := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
  if decide (ux.toNat < (0x7ff0000000000000#64 + ((ux >>> 63) <<< 62)).toNat) then
    (if decide (ux &&& 0x7fffffffffffffff#64 = 0#64) then dupE64 (ofW64 0x3ff0000000000000#64)
    else if decide (n = 0#64) then dupE64 (ofW64 0x3ff0000000000000#64)
    else magE64 (mag x n) false)
  else if decide (n = 0#64) then
    (if decide ((ux - 0xbff0000000000001#64).toNat < (0x4000000000000000#64).toNat) then
      dupE64 (ofW64 0x7ff8000000000000#64)
    else dupE64 (ofW64 0x3ff0000000000000#64))
  else if decide (ux = 0xbff0000000000000#64) then
    (if nneg then dupE64 (ofW64 0x7ff0000000000000#64) else dupE64 (ofW64 0#64))
  else if decide (ux = 0x7ff0000000000000#64) then
    (if nneg then dupE64 (ofW64 0#64) else dupE64 (ofW64 0x7ff0000000000000#64))
  else dupE64 (ofW64 0x7ff8000000000000#64)

/-- `compoundn_in`, in the context `[n, x]`, around the core `mag`. -/
def compoundnIRI (mag : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .u64 → Exp Γ .u64) :
    Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Interval compoundn: both ends of (1 + x)^n, with the special cases of C23") <|
  .note (.rem "(Annex F) at both.") <|
  .let_ "ux" (.bits64 (v# 1))
  (.note (.rem "-1 < x < +inf. x = +-0 or n = 0 gives [1, 1].") <|
   .ite (.ult (v# 0) (.iadd (.word 0x7ff0000000000000#64) (.shl (.shr (v# 0) 63) 62)))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0#64))
      (dupIR64 (.ofBits64 (.word 0x3ff0000000000000#64)))
      (.ite (.eq (v# 1) (.word 0#64)) (dupIR64 (.ofBits64 (.word 0x3ff0000000000000#64)))
        (magIR64 (mag (v# 2) (v# 1)) (.bconst false))))
    (.note (.rem "\nn = 0: 1, but NaN (invalid) for x < -1.") <|
     .ite (.eq (v# 1) (.word 0#64))
      (.ite (.ult (.isub (v# 0) (.word 0xbff0000000000001#64)) (.word 0x4000000000000000#64))
        (.flag .invalid (v# 2) (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64))))
        (dupIR64 (.ofBits64 (.word 0x3ff0000000000000#64))))
      (.note (.rem "x = -1: +inf with divide-by-zero for n < 0, +0 for n > 0.") <|
       .ite (.eq (v# 0) (.word 0xbff0000000000000#64))
        (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1))
          (.flag .divByZero (.f64 0) (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64))))
          (dupIR64 (.ofBits64 (.word 0#64))))
        (.note (.rem "x = +inf: +0 for n < 0, +inf for n > 0. Otherwise x < -1 or NaN: NaN") <|
         .note (.rem "(invalid unless x is NaN).") <|
         .ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
          (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1)) (dupIR64 (.ofBits64 (.word 0#64)))
            (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64))))
          (.flag .invalid (v# 2) (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64))))))))

theorem compoundnIRI_eval {mag : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .u64 → Exp Γ .u64}
    {magF : Binary64 → BitVec 64 → BitVec 64} (hm : CnMagOK mag magF) (x : Binary64)
        (n : BitVec 64) :
    (compoundnIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      compoundnGIW magF x n := by
  simp only [compoundnIRI, dupIR64, Exp.evalP, Env.get, hm, magIR64_eval]
  rfl

end Mathri.Compoundn
