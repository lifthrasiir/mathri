/-
The statement of the axiom `Mathri.TMD.logf_tmd`, proved in the kernel (`logf_tmd_proved`): every
positive finite binary32 `x` is a hard case of `Mathri.TMD.logfHard` (`hard_word`), an input near an
excepted lane checked directly (`Mathri.Log.F32.CR.Cert.goodCells`), or kept from the midpoints of
the output by the lanes of `Mathri.Log.F32.CR.Cert` (`Mathri.Log.F32.CR.good_main`).

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
import Mathri.Log.F32.CR.TMDNear

namespace Mathri.Log.F32.CR

open Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 4000

theorem lookup_mem {hard : List (ℕ × ℕ)} {w y : ℕ} (h : hard.lookup w = some y) :
    (w, y) ∈ hard := by
  induction hard with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hw : w = a
    · subst hw; simp [List.lookup] at h; subst h; simp
    · have : (w == a) = false := by simpa using hw
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The hard cases, each checked directly. -/
theorem hard_word (x : Binary32) {y : ℕ}
    (hl : logfHard.lookup (ExecFloat.Binary.toNatBits x) = some y) :
    Model.roundAt fmt (Real.log (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hm := List.all_eq_true.1 Cert.hard_cover _ (lookup_mem hl)
  obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 hm
  have hcw : c.1 = ExecFloat.Binary.toNatBits x := by simpa using hcw
  have hx : x = ExecFloat.Binary.ofNatBits c.1 := by
    rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx]
  exact hard_cell (List.all_eq_true.1 Cert.hard_ok c hc) (by rw [hcw]; exact hl)

/-- Every positive input outside the hard cases. -/
theorem good_word (x : Binary32) (hx : Fin32 x) (hpos : 0 < val x)
    (hl : logfHard.lookup (ExecFloat.Binary.toNatBits x) = none) : Good (val x) := by
  by_cases hg : Cert.goodCells.any (·.1 == ExecFloat.Binary.toNatBits x) = true
  · obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 hg
    have hcw : c.1 = ExecFloat.Binary.toNatBits x := by simpa using hcw
    have hx' : x = ExecFloat.Binary.ofNatBits c.1 := by
      rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [hx']; exact good_cell (List.all_eq_true.1 Cert.good_ok c hc)
  · apply good_main (onGrid_val hx) hpos (val_lt_128 x hx)
    intro N E dd hv hN2 hN1
    rw [← word_of_near x hx hpos hv hN2 hN1]
    simp only [Cert.listed, hl, Option.isSome_none, Bool.false_or]
    exact Bool.eq_false_of_ne_true hg

end Mathri.Log.F32.CR

namespace Mathri.TMD

/-- **The statement of the axiom `logf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem logf_tmd_proved : LogfTMD logfHard := by
  intro x hx hpos
  split
  · rename_i y hy; exact Mathri.Log.F32.CR.hard_word x hy
  · rename_i hy; exact Mathri.Log.F32.CR.good_word x hx hpos hy

end Mathri.TMD
