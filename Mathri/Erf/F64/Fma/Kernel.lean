/-
The binary64 `erf` kernel with FMA in any rounding mode (`Mathri.Erf.e64KerMF`, the FMA variant of
`e64KerM`): for a finite `2^-30 ≤ |x| < 95/16`, a pair `(s, l)` with the statements of
`Mathri.Erf.e64Ker_specLE` (`e64KerF_specLE`): the same bounds `e64KerET` and `e64KerL`, on the
cell certificates `ECell64.ok` and `smallOK64` as they are (`e64KerG_specLE`).
-/
module

public import Mathri.Erf.F64.Kernel
public import Mathri.Erf.F64.Fma.Fn
public import Mathri.Erf.F64.Fma.Cell

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Erf.F64.Data (words)

/-- The kernel's pair, its low part below `2^-11` and `e64KerL`, its error below `e64KerET`. -/
theorem e64KerF_specLE (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    PairOK (val x) (e64KerMF m words x) ∧ |val (e64KerMF m words x).2| ≤ 1 / 2 ^ 11 ∧
      |val (e64KerMF m words x).2| ≤ e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| ∧
      |val (e64KerMF m words x).1 + val (e64KerMF m words x).2 - erf (val x)| ≤
        e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| :=
  e64KerG_specLE (sm := e64SmallMF m words) (ce := e64CellMF m words)
    (fun hx h0 h1 => small64F_spec F64.Cert.small m hx h0 h1)
    (e64CellG_spec tailF_spec hddF_headSpec (fun _ _ _ => trivial) m) hx h1 h2

/-- The kernel's pair, its low part below `2^-11`. -/
theorem e64KerF_specL (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    PairOK (val x) (e64KerMF m words x) ∧ |val (e64KerMF m words x).2| ≤ 1 / 2 ^ 11 :=
  ⟨(e64KerF_specLE m hx h1 h2).1, (e64KerF_specLE m hx h1 h2).2.1⟩

theorem e64KerF_spec (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) : PairOK (val x) (e64KerMF m words x) :=
  (e64KerF_specLE m hx h1 h2).1

end Mathri.Erf
