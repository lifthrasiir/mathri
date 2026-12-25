/-
The kernels in plain binary64 as fast paths of the binary64 `pow`, `powr` and `pown`, for
`Mathri.Pow.F64.Fs.powPN`, `powrPN` and `pownPN`.
-/
module

public import Mathri.Pow.F64.LiteRed
public import Mathri.Pow.F64.CR.FastFns

@[expose] public section

namespace Mathri.Pow.F64.Lite

open Mathri.IR Mathri.F64
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64.Dd (ddTabOK ddTab4OK ddExpOK)
open Mathri.Pow.F64.Fs (PowKOK PownKOK powRed_X pownRed_X powG'_dom pownG'_dom)

variable {T E : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true)
  (hE : p0TabOK E = true) (hE' : ddExpOK E = true)

include hT h4 hE hE' in
theorem powL_KOK {nf : Bool} {K : Tier} {p : ℤ} {e d w : ℝ} (hK : K.OK p e (53 / 100 / 2 ^ 53) d w) (he : 26 / 10 / 2 ^ 53 ≤ e)
    (hd : 0 ≤ d) (hw : 0 ≤ w := by positivity) :
    PowKOK ((powL nf T).run E K) p :=
  ⟨LRed.run_nf _ _ _ (hK.1 E), fun x y hg h => by
    have := LRed.run_spec ((powL_ok nf hT h4).mono he hd hw) hE hE' hK hg h
    rwa [powRed_X (powG'_dom hg).2.1] at this⟩

include hT h4 hE hE' in
theorem pownL_KOK {nf : Bool} {K : Tier} {p : ℤ} {e d w : ℝ} (hK : K.OK p e (53 / 100 / 2 ^ 53) d w) (he : 26 / 10 / 2 ^ 53 ≤ e)
    (hd : 0 ≤ d) (hw : 0 ≤ w := by positivity) :
    PownKOK ((pownL nf T).run E K) p :=
  ⟨LRed.run_nf _ _ _ (hK.1 E), fun x n hg h => by
    have := LRed.run_spec ((pownL_ok nf hT h4).mono he hd hw) hE hE' hK hg h
    rwa [pownRed_X (pownG'_dom hg).2.1] at this⟩

end Mathri.Pow.F64.Lite
