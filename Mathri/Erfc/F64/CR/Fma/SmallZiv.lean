/-
The small path of the binary64 `erfc_cr`, `2^-30 ≤ |x|`, `-95/16 < x < 7/16`, with FMA: erf's FMA
kernel pair `s + l` (`Mathri.Erf.e64KerMF`), `H = 1 - s`, `L = ((1 - H) - s) - l` (`c64SmallMF`),
the statements of `Mathri.Erfc.c64Small_spec` (`c64SmallMF_spec`) and `cs_round` (`csF_round`).
-/
module

public import Mathri.Erfc.F64.CR.SmallZiv
public import Mathri.Erf.F64.Fma.Kernel
public import Mathri.Erfc.F64.Small
import Mathri.F64.Err
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Erf (e64KerMF zivLb zivUb wTiny64 wBig64 E64Words)
open Mathri.Erf.F64.Data (words)

/-- `1 - erf x` from erf's FMA kernel, as a pair. -/
noncomputable def c64SmallMF (m : Mode) (Wf : E64Words) (x : Binary64) : Binary64 × Binary64 :=
  c64SmallP m (e64KerMF m Wf x)

/-- **`2^-30 ≤ |x|`, `-95/16 < x < 7/16`**: `(H, ((1 - H) - s) - l)` from erf's pair. -/
theorem c64SmallMF_spec (m : Mode) {x : Binary64} (fx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wBig64) (hx : val x < 7 / 16) :
    PairC (erfc (val x)) (c64SmallMF m words x) :=
  c64SmallP_spec m (Erf.e64KerF_specL m fx h1 h2).1 (Erf.e64KerF_specL m fx h1 h2).2 hx

/-- **The small path's test**: when its two ends agree, `H + (L - e)` is `erfc x` rounded. -/
theorem csF_round (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) (hx7 : val x < 7 / 16)
    (heq : zivLb m (c64SmallMF m words x).1 (c64SmallMF m words x).2 (csE m x) =
      zivUb m (c64SmallMF m words x).1 (c64SmallMF m words x).2 (csE m x)) :
    Fin64 (zivLb m (c64SmallMF m words x).1 (c64SmallMF m words x).2 (csE m x)) ∧
      val (zivLb m (c64SmallMF m words x).1 (c64SmallMF m words x).2 (csE m x)) =
        Model.roundAt fmt (erfc (val x)) m :=
  cs_roundP m hx h1 h2 hx7 (Erf.e64KerF_specLE m hx h1 h2) heq

end Mathri.Erfc
