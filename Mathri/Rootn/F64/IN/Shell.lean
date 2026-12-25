/-
The shell of the interval binary64 `rootn_in` (`rootnIRI`, its model `rootnGIW`): `rootn_p0`'s
special values (`Mathri.Rootn.rootnIR`, F.10.4.8) as both ends, and around the core's word `m` the
ends `Mathri.Pow.magIR64` (negated and swapped for `x < 0`, odd `n`).
-/
module

public import Mathri.Rootn.F64.Fn
public import Mathri.Pow.F64.IN.Fn

@[expose] public section

namespace Mathri.Rootn

open Mathri.Pow Mathri.IR Mathri.F64 FloatLib.Floats

/-- `rootn_in(x, n)` around the core `mag ax n`, as its program computes it. -/
def rootnGIW (mag : BitVec 64 → BitVec 64 → BitVec 64) (x : Binary64) (n : BitVec 64) : Ends64 :=
  let ux := word64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if decide (n = 0#64) then dupE64 (ofW64 0x7ff8000000000000#64)
  else if decide ((0x7ff0000000000000#64).toNat < ax.toNat) then dupE64
      (ofW64 0x7ff8000000000000#64)
  else
    let nneg := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
    let odd := decide ((n &&& 1#64) = 1#64)
    let sx := ux &&& 0x8000000000000000#64
    let rest := if decide (ax = 0x7ff0000000000000#64) then
        (if nneg then dupE64 (ofW64 sx) else dupE64 x)
      else magE64 (mag ax n) (decide (sx = 0x8000000000000000#64))
    if decide (ax.toNat < (1#64).toNat) then
      (if nneg then (if odd then dupE64 (ofW64 (sx ||| 0x7ff0000000000000#64))
          else dupE64 (ofW64 0x7ff0000000000000#64))
        else (if odd then dupE64 x else dupE64 (ofW64 0#64)))
    else if odd then rest
    else if decide (sx = 0x8000000000000000#64) then dupE64 (ofW64 0x7ff8000000000000#64)
    else rest

/-- The rest of the shell, in the context `[sx, odd, nneg, ax, ux, n, x]`. -/
def rootnRestIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64) :
    Exp [.u64, .bool, .bool, .u64, .u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.eq (v# 3) (.word 0x7ff0000000000000#64))
    (.ite (v# 2) (dupIR64 (.ofBits64 (v# 0))) (dupIR64 (v# 6)))
    (magIR64 (mag (v# 3) (v# 5)) (.eq (v# 1) (.word 0x8000000000000000#64)))

/-- `rootn_in`, in the context `[n, x]`. -/
def rootnIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64) :
    Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  -- ux: [n, x]; ax: [ux, n, x]
  .note (.rem "rootn_in(x, n) with all special cases; the core gives the ends for finite") <|
  .note (.rem "|x| > 0") <|
  .let_ "ux" (.bits64 (v# 1))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.eq (v# 2) (.word 0#64))
    (.flag .invalid (v# 3) (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64))))
  (.ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (dupIR64 (.ofBits64
      (.word 0x7ff8000000000000#64)))
  (.note (.rem "n != 0 and x not a NaN: sign of n, parity of n, sign of x")
  (.let_ "nneg" (.ult (.word 0x7fffffffffffffff#64) (v# 2))
  (.let_ "odd" (.eq (.and (v# 3) (.word 1#64)) (.word 1#64))
  (.let_ "sx" (.and (v# 3) (.word 0x8000000000000000#64))
  (.note (.rem "x = +-0")
  (.ite (.ult (v# 3) (.word 1#64))
    (.ite (v# 2)
      (.flag .divByZero (v# 6)
        (.ite (v# 1) (dupIR64 (.ofBits64 (.or (v# 0) (.word 0x7ff0000000000000#64))))
          (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64)))))
      (.ite (v# 1) (dupIR64 (v# 6)) (dupIR64 (.ofBits64 (.word 0#64)))))
  (.note (.rem "odd n keeps the sign of x (ends negated and swapped); even n rejects x < 0")
  (.ite (v# 1) (rootnRestIRI mag)
  (.ite (.eq (v# 0) (.word 0x8000000000000000#64))
    (.flag .invalid (v# 6) (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64))))
    (rootnRestIRI mag)))))))))))))

theorem rootnIRI_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64}
    {magF : BitVec 64 → BitVec 64 → BitVec 64} (hm : PnMagOK mag magF) (x : Binary64)
        (n : BitVec 64) :
    (rootnIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      rootnGIW magF x n := by
  simp only [rootnIRI, rootnRestIRI, dupIR64, Exp.evalP, Env.get, hm, magIR64_eval]
  rfl

end Mathri.Rootn
