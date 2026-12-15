/-
**`pow_in` and `powr_in` enclose `x^y` strictly** (axiom `Mathri.TMD.pow_in_tmd`), in the model:
the shells around the core's ends (`Mathri.Pow.powGI_dom`, `Mathri.Pow.powGI_ends`), the core's
word an enclosure of `|x|^y` (`Mathri.Pow.pcMagInW_in`), with the interval accurate path
(`Mathri.Pow.pcAcIn_in`).
-/
module

public import Mathri.Pow.F64.IN.Shell
public import Mathri.Pow.F64.IN.Core
public import Mathri.Pow.Spec
import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words E64Inst)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK)

variable {nf : Bool}

/-- The interval accurate path never fails. -/
theorem paAccInIR_nf (D : PAccData) (ρ : Mathri.IR.Env [.u64, .u64, .u64]) :
    (paAccInIR D [.u64, .u64, .u64]).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  Mathri.IR.Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

/-- The core of `pow_in`, `powr_in` (and of `pown_in` for `|n| ≤ 2^53`) as a model. -/
abbrev pcMagInM (nf : Bool) (L : L64Words) (E : E64Words) (D : PAccData) : BitVec 64 → Binary64 → BitVec 64 :=
  pcMagInW nf L E (pcAcInW (fun w => ExecFloat.Binary.ofNatBits w) (paAccInIR D [.u64, .u64, .u64]))

/-- **The core encloses `|x|^y`**, on finite `y ≠ 0` (axiom `Mathri.TMD.pow_in_tmd`). -/
theorem pcMagInM_in {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) :
    ∀ ax (y : Binary64), Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y → val y ≠ 0 →
      InN64 (pcMagInM nf L E D ax y).toNat (val (ofW64 ax) ^ val y) :=
  fun _ _ h1 h2 h3 h4 => pcMagInW_in hL hE (pcAcIn_in _ hL hDL hD hRn hLin) h1 h2 h3 h4

/-- **`pow_in`'s model encloses `x^y` strictly.** -/
theorem powGI_in {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) :
    PowSpec64In (fun x y => ((powGI (pcMagInM nf L E D) x y).1, (powGI (pcMagInM nf L E D) x y).2.1)) :=
  ⟨fun _ _ hd => powGI_dom _ (pcMagInM_in hL hE hDL hD hRn hLin) hd, (powGI_ends _).1,
    (powGI_ends _).2⟩

/-- **`powr_in`'s model encloses `x^y` strictly.** -/
theorem powrGI_in {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) :
    PowrSpec64In (fun x y => ((powrGI (pcMagInM nf L E D) x y).1, (powrGI (pcMagInM nf L E D) x y).2.1)) :=
  ⟨fun _ _ hd => powrGI_dom _ (pcMagInM_in hL hE hDL hD hRn hLin) hd, (powrGI_ends _).1,
    (powrGI_ends _).2⟩

end Mathri.Pow
