/-
The binary64 `pown` within an ulp: the core's word (`pnMagW`) is below `2^63` and within an ulp of
`|x|^n`, or `+∞` past the largest finite value (`pnMagW_p0`), by `pnMag_spec` on the split of `n`
(`pn_split`). The shell then keeps `pown`'s promise (`pown_p0`).
-/
module

public import Mathri.Pow.F64.P0.Spec
public import Mathri.Pow.F64.ShellN

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (E64Words E64Inst)
open Mathri.Log2 (L64Words L64Inst)

variable {nf : Bool}

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
/-- The word model is the core's. -/
private theorem pnMagWord_eq (L : L64Words) (E : E64Words) (ax n : BitVec 64) :
    ofW64 (pnMagWord nf L E ax n) = pnMag nf L E ax (cvt64F n) (pnNl n) := by
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 ax)) = ax := word64_ofW64 ax
  unfold pnMagWord pnMag pdScale pdW pdY pdFl pnTl pnTh pnC pdTl pdTh pdLn pdHn pdLog
    Mathri.Log2.l64Pre
  simp only [hw]
  by_cases hx : ax.toNat < Mathri.Log2.wMinN.toNat <;>
    simp only [hx, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
    split_ifs <;> (try rw [ofW64_word64]) <;> simp only [F64.d64]

/-- **The core's word**: below `2^63` and within an ulp of `|x|^n`, or `+∞` past the largest finite
value. -/
private theorem pnMagW_p0 {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {ax : BitVec 64} (n : BitVec 64)
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) :
    (pnMagW nf L E ax n).toNat < 2 ^ 63 ∧
      Close64 (ofW64 (pnMagW nf L E ax n)) (val (ofW64 ax) ^ n.toInt) 0 := by
  obtain ⟨fh, fl, hs, hnl, hrel, hnh⟩ := pn_split n
  have hc := pnMag_spec (nf := nf) hL hE hx hpos fh fl hnh hnl hrel
  rw [hs, Real.rpow_intCast] at hc
  have hc' := close64_abs (zpow_pos hpos _) hc
  rw [← pnMagWord_eq, word64_ofW64] at hc'
  refine ⟨?_, hc'⟩
  unfold pnMagW
  rw [BitVec.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

/-- **`pown` within an ulp**, with no axiom. -/
theorem pown_p0 {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) :
    PownSpec64 (pownG (pnMagW nf L E)) 0 := by
  refine ⟨fun x n hxf hx0 => ?_, pownG_ends _⟩
  refine (pownG_dom _ (fun z r => r ≠ 0 ∧ Close64 z r 0) ⟨one_ne_zero, close64_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close64_neg hm h.1 h.2⟩)
    (fun _ ax h1 h2 => ?_) hxf hx0).2
  obtain ⟨hm, hc⟩ := pnMagW_p0 hL hE n h1 h2
  exact ⟨hm, (zpow_pos h2 _).ne', hc⟩

end Mathri.Pow
