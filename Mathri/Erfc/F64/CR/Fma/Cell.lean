/-
The cells of the fast path of the binary64 `erfc_cr` with FMA: `xPairF` is `Mathri.Erfc.xPair` with
the head `Mathri.Erf.hddF` in place of `Mathri.F64.hddM`, and `XCell64.okF_specF` is
`XCell64.okF_spec` for it: the same checks `okF` and `tay` of a cell, so the certificates apply
unchanged, and the same bounds.
-/
module

public import Mathri.Erfc.F64.CR.FastCell
public import Mathri.Erf.F64.Fma.Head
public import Mathri.Erf.F64.Fma.Poly

@[expose] public section

namespace Mathri.Erfc

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Erf (dq hddF hddF_headSpec tailF tailF_spec)

/-- The pair of a cell at `z`, with FMA. -/
noncomputable def xPairF (m : Mode) (e : XCell64) (z : Binary64) : Binary64 × Binary64 :=
  hddF m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z (tailF m (f64w (e.w 3)) z (e.ws.drop 4))

/-- **A cell.** -/
theorem XCell64.okF_specF {e : XCell64} (hok : e.okF = true) (hp : e.tay = true)
    (m : Mode) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ e.R) (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) :
    XCellConcl e z (xPairF m e z) :=
  XCell64.okF_specG tailF_spec hddF_headSpec (fun _ _ _ => trivial) hok hp m fz hz hz0

end Mathri.Erfc
