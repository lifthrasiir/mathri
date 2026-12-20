/-
The binary64 `rootn` within an ulp: the core's word (`rtMagW`) is below `2^63` and within an ulp of
`|x|^(1/n)`, or `+∞` past the largest finite value (`rtMagW_p0`), by `rtMag_spec` on the split of
`n`; the shell then keeps `rootn`'s promise (`rootn_p0f`). With or without FMA (`nf`).
-/
module

public import Mathri.Rootn.F64.Shell
public import Mathri.Log2.F64.Spec
import Mathri.Rootn.F64.Core
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Rootn

open Mathri.Pow
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (E64Words E64Inst)
open Mathri.Log2 (L64Words L64Inst)

variable {nf : Bool}

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
/-- The word model is the core's. -/
private theorem rtMagWord_eq (L : L64Words) (E : E64Words) (ax n : BitVec 64) :
    ofW64 (rtMagWord nf L E ax n) = rtMag nf L E ax (cvt64F n) (pnNl n) := by
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 ax)) = ax := word64_ofW64 ax
  unfold rtMagWord rtMag pdScale pdW pdY pdFl rtTl rtTh pdLn pdHn pdLog Mathri.Log2.l64Pre
  simp only [hw]
  by_cases hx : ax.toNat < Mathri.Log2.wMinN.toNat <;>
    simp only [hx, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
    split_ifs <;> (try rw [ofW64_word64]) <;> simp only [F64.d64]

/-- **The core's word**: below `2^63` and within an ulp of `|x|^(1/n)`, or `+∞` past the largest
finite value. -/
theorem rtMagW_p0 {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {ax : BitVec 64} {n : BitVec 64}
    (hn : n ≠ 0) (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) :
    (rtMagW nf L E ax n).toNat < 2 ^ 63 ∧
      Close64 (ofW64 (rtMagW nf L E ax n)) (val (ofW64 ax) ^ ((1 : ℝ) / n.toInt)) 0 := by
  have hc := rtMag_spec (nf := nf) hL hE hx hpos hn
  have hc' := close64_abs (Real.rpow_pos_of_pos hpos _) hc
  rw [← rtMagWord_eq, word64_ofW64] at hc'
  refine ⟨?_, hc'⟩
  unfold rtMagW
  rw [BitVec.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

/-- **`rootn` within an ulp**, with no axiom. -/
theorem rootn_p0f {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) :
    RootnSpec64 (rootnG (rtMagW nf L E)) 0 := by
  refine ⟨fun x n hd => ?_, rootnG_ends _⟩
  refine (rootnG_dom _ (fun z r => r ≠ 0 ∧ Close64 z r 0)
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close64_neg hm h.1 h.2⟩)
    (fun hn ax h1 h2 => ?_) hd).2
  obtain ⟨hm, hc⟩ := rtMagW_p0 hL hE hn h1 h2
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

end Mathri.Rootn
