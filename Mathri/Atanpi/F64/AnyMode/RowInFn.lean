/-
**`mathri_asinpi_in` and `mathri_acospi_in` with FMA in the directed modes**: the table kernel of
`mathri_asinpi_cr` and `mathri_acospi_cr` in the caller's mode (`Mathri.Atanpi.F64.AnyMode.rowRedIR`) and the test of
`Mathri.F64.endsDD` with the width of `Mathri.Atanpi.F64.AnyMode.zivM`, a multiple of `|m|`. The inputs that fail it,
about 2%, and those off the range of the kernel take the FMA-free program of every mode
(`Mathri.Atanpi.F64.AnyMode.NoFma.In`), whose double-double is good to `2^-62`.
-/
module

public import Mathri.Atanpi.F64.AnyMode.RowFn
public import Mathri.Atanpi.F64.AnyMode.NoFma.In

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- The kernel's sum, and the width of the test. -/
noncomputable def rowInK (m : Mode) (c : RowC) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let a := d64 (absW x).toNat
  ((rowHL m CR.RowData.T c a x).1, (rowHL m CR.RowData.T c a x).2,
    ExecFloat.Binary.mul (rowWd c a (rowM m c a x)) (d64 wRowE) m)

/-- The two ends, or those of `rest`. -/
noncomputable def rowInF (m : Mode) (c : RowC) (lo len : BitVec 64) (rest : Binary64 → Binary64 × Binary64)
    (x : Binary64) : Binary64 × Binary64 :=
  if (absW x - lo).toNat < len.toNat then
    let k := rowInK m c x
    if endsOKDD m k.2.2 k.1 k.2.1 then
      endsSF (lbDD m k.2.2 k.1 k.2.1) (bits64 (errDD m (lbDD m k.2.2 k.1 k.2.1) k.1 k.2.1))
    else rest x
  else rest x

/-- The test, on `[w, m, l, h, a, x]`: the ends, or `rest`. -/
def rowTestIR (name : String) (rest : Exp [.f64] (.tup [.f64, .f64])) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "lb" (.add64 (v# 3) (.sub64 (v# 2) (v# 0)))
  (.let_ "ub" (.add64 (v# 4) (.add64 (v# 3) (v# 1)))
  (.note (.rem "If d, what lb lacks of h + l, exceeds w too, its sign tells on which side of lb the \
      result lies. Else the slower program decides.") <|
  -- [d, ub, lb, w, m, l, h, a, x]
  .let_ "d" (.add64 (.sub64 (v# 5) (v# 1)) (v# 4))
  (.ite (.expect (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
      (.ite (.eq (.bits64 (v# 2)) (.bits64 (v# 1)))
        (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64))) true)
    (.let_ "c" (v# 2) (.let_ "e" (.bits64 (v# 1)) endsSIR))
    (.call (ps := [.f64]) (params := ["x"]) name .cold rest (.tcons (v# 8) .tnil)))))

/-- The program, `rest` a call for the other inputs. -/
def rowInIR (c : RowC) (lo len : BitVec 64) (name : String) (rest : Exp [.f64] (.tup [.f64, .f64])) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .ite (.note (.rem "The two neighboring doubles around the result, the lower one first. The float operations \
        may round in any mode.") <|
      .expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo)) (.word len)) true)
    (.let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    -- [m, l, h, a, x]
    (.unpack (names := ["h", "l", "m"]) (rowRedIR CR.RowData.T c)
    (.note (.rem "Rounding test: lb and ub are h + l moved down and up by w, more than its error. If they \
        are equal, no double lies strictly between lb and the result, whatever the rounding mode.") <|
    .let_ "w" (.mul64 (match c.acos with
      | true => .ite (.lt64 (v# 3) (.f64 wHalf64)) (.f64 wHalf64) (v# 0)
      | false => v# 0) (.f64 wRowE))
      (rowTestIR name rest))))
    (.call (ps := [.f64]) (params := ["x"]) name .cold rest (.tcons (v# 0) .tnil))

/-- `asinpi_in`. -/
def asnRowInFn (name : String) : Fn1DI :=
  ⟨name, rowInIR cAsin 0x3df0000000000000#64 0x0200000000000000#64 "asinpi_in_any_nf" (ansInFn name).body⟩

/-- `acospi_in`. -/
def acsRowInFn (name : String) : Fn1DI :=
  ⟨name, rowInIR cAcos 0x3c80000000000000#64 0x0370000000000000#64 "acospi_in_any_nf" (ancInFn name).body⟩

end Mathri.Atanpi.F64.AnyMode
