/-
The parts of the cube root that `cbrtf` (`Mathri.Cbrt.F32.Fn`) and `cbrt` (`Mathri.Cbrt.F64.CR.Fn`)
share: the significand `m ∈ [1, 2)` of a binary64 word (`cbSig`), `R[j]` (`cbR`), and the
polynomial `Q(t) ≈ ∛(1 + t)` in the mode `m` (`cbPolyM`) and as MathriIR (`cbPolyIR`).
-/
module

public import Mathri.Cbrt.Data
public import Mathri.F64.Mode
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Cbrt

open Mathri.IR Mathri.F64 FloatLib.Floats

section
variable (m : Mode)

/-- `Q(t)` in the mode `m`. -/
noncomputable def cbPolyM (t : Binary64) : Binary64 :=
  let t2 := mul64M m t t
  add64M m (add64M m (add64M m (f64w wOne64) (mul64M m (f64w Data.wC1) t))
      (mul64M m (f64w Data.wC2) t2))
    (mul64M m (mul64M m t2 t)
      (add64M m (add64M m (f64w Data.wC3) (mul64M m (f64w Data.wC4) t)) (mul64M m (f64w Data.wC5) t2)))

/-- The significand `m ∈ [1, 2)` of the word `wd`. -/
def cbSig (wd : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((wd &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64).toNat

/-- `R[j]` for the word `wd`. -/
def cbR (wd : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (Data.R.getD ((((wd >>> 45) &&& 127#64).setWidth 32).toNat % Data.R.length) 0).toNat

end

/-- `cbPolyM` with `t` in `v# 0`. -/
def cbPolyIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- t2: [t2, t, …]
  .let_ "t2" (.note (.rem "Q(t) ~= cbrt(1 + t) = 1 + c1*t + c2*t^2 + t^3*(c3 + c4*t + c5*t^2).")
      (.mul64 (v# 0) (v# 0)))
  (.add64 (.add64 (.add64 (.f64 wOne64) (.mul64 (.f64 Data.wC1) (v# 1))) (.mul64 (.f64 Data.wC2) (v# 0)))
    (.mul64 (.mul64 (v# 0) (v# 1))
      (.add64 (.add64 (.f64 Data.wC3) (.mul64 (.f64 Data.wC4) (v# 1))) (.mul64 (.f64 Data.wC5) (v# 0)))))

end Mathri.Cbrt
