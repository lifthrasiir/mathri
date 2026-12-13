/-
The statement of the axiom `Mathri.TMD.log2f_tmd`, proved in the kernel (`log2f_tmd_proved`): every
positive finite binary32 `x` is an input near an excepted lane checked directly
(`Mathri.Log2.F32.CR.Cert.goodCells`), or kept from the midpoints of the output by the lanes of
`Mathri.Log2.F32.CR.Cert` (`Mathri.Log2.F32.CR.good_main`). There are no hard cases.

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
module

public import Mathri.Log2.F32.CR.TMDNear
public import Mathri.Log.F32.CR.TMDMid

@[expose] public section

namespace Mathri.Log2.F32.CR

open Mathri.F32 Mathri.TMD Mathri.Log.F32.CR FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 4000

/-- Every positive input. -/
private theorem good_word (x : Binary32) (hx : Fin32 x) (hpos : 0 < val x) : Good (val x) := by
  by_cases hg : Cert.goodCells.any (·.1 == ExecFloat.Binary.toNatBits x) = true
  · obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 hg
    have hcw : c.1 = ExecFloat.Binary.toNatBits x := by simpa using hcw
    have hx' : x = ExecFloat.Binary.ofNatBits c.1 := by
      rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [hx']; exact good_cell (List.all_eq_true.1 Cert.good_ok c hc)
  · apply good_main (onGrid_val hx) hpos (val_lt_128 x hx)
    intro N E dd hv hN2 hN1
    rw [← word_of_near x hx hpos hv hN2 hN1]
    simp only [Cert.listed, log2fHard, List.lookup, Option.isSome_none, Bool.false_or]
    exact Bool.eq_false_of_ne_true hg

end Mathri.Log2.F32.CR

namespace Mathri.TMD

/-- **The statement of the axiom `log2f_tmd`, proved**, with no axiom beyond Lean's. -/
theorem log2f_tmd_proved : Log2fTMD log2fHard := by
  intro x hx hpos
  exact Mathri.Log2.F32.CR.good_word x hx hpos

end Mathri.TMD
