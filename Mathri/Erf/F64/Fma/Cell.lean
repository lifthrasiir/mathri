/-
The cells and the small path of the binary64 `erf` kernel with FMA, in every rounding mode: the
statements of `Mathri.Erf.ECell64.ok_spec` and `Mathri.Erf.small64_spec` for the head `hddF` and the
tail `tailF`, with the same certificates (`ECell64.ok`, `smallOK64`) and the same bounds
(`ECell64.ok_specG`, `small64_specG`).
-/
module

public import Mathri.Erf.F64.Poly
public import Mathri.Erf.F64.Fma.Head
public import Mathri.Erf.F64.Fma.Poly

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- **A cell** with FMA. -/
theorem ECell64.ok_specF {e : ECell64} (hok : e.ok = true) (m : Mode) {z : Binary64}
    (fz : Fin64 z) (hz : |val z| ≤ 1 / 32)
    (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) :
    CellConcl e z (hddF m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
      (tailF m (f64w (e.w 3)) z (e.ws.drop 4))) :=
  ECell64.ok_specG tailF_spec hddF_headSpec (fun _ _ _ => trivial) hok m fz hz hz0

/-- **The small path with FMA**, `2^-30 ≤ |x| < 1/16`. -/
theorem small64F_spec {S : List ℕ} {N n mm : ℕ} (hok : smallOK64 S N n mm = true) (m : Mode)
    {x : Binary64} (fx : Fin64 x) (hx0 : (2 : ℝ) ^ (-30 : ℤ) ≤ |val x|)
    (hx1 : |val x| < 1 / 16) :
    SmallConcl S N n mm x (hddF m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
      (tailF m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))) :=
  small64_specG tailF_spec hddF_headSpec0 (fun _ _ _ => trivial) hok m fx hx0 hx1

end Mathri.Erf
