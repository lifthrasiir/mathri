/-
`rootnf` within an ulp with no axiom: the shell (`Mathri.Rootn.rootnfG_dom`, `rootnfG_ends`)
around the faithful core (`Mathri.Rootn.rootMag_p0`).
-/
module

public import Mathri.Rootn.F32.P0.Mag
public import Mathri.Rootn.F32.Shell
import Mathri.Pow.F32.P0.Spec

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow

private theorem ulp32_neg (v : ℝ) : F32.ulp (-v) = F32.ulp v := by
  unfold F32.ulp Model.ulpAt
  rw [← FloatLib.Floats.Formats.Flocq.ulp_abs, abs_neg, FloatLib.Floats.Formats.Flocq.ulp_abs]

/-- Within `2^p` ulp passes to the negation, setting the sign bit. -/
theorem close32_neg {m : BitVec 32} {r : ℝ} {p : ℤ} (hm : m.toNat < 2 ^ 31) (hr0 : r ≠ 0)
    (h : Close32 (ofW32 m) r p) : Close32 (ofW32 (m ||| 0x80000000#32)) (-r) p := by
  rw [ofW32_or_sign hm]
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · refine Or.inl ⟨F32.neg_fin hf, ?_⟩
    rw [F32.val_neg hf, ulp32_neg, show -F32.val (ofW32 m) - -r = -(F32.val (ofW32 m) - r) by ring,
      abs_neg]
    exact hb
  · have hr : 0 < r := by
      rcases lt_or_gt_of_ne hr0 with h | h
      · exfalso
        have := congrArg ExecFloat.Binary.toNatBits hi
        rw [toNatBits_ofW32] at this
        unfold infOf32 at this
        rw [ite_eq_left h] at this
        have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xff800000 : Binary32) = 0xff800000 :=
          by decide
        omega
      · exact h
    refine Or.inr ⟨?_, by rw [abs_neg, ulp32_neg]; exact hb⟩
    rw [hi]
    unfold infOf32
    rw [ite_eq_right (not_lt.2 hr.le), ite_eq_left (by linarith)]
    decide

/-- **`rootnf` within an ulp**, with no axiom. -/
theorem rootnfQ_p0 {c1 c2 c3 c4 e1 e2 e3 : ℚ} (hL : PqLInst c1 c2 c3 c4) (hE : PqEInst e1 e2 e3) :
    RootnSpec32 (rootnfQG pqMag) 0 := by
  rw [rootnfQG_eq]
  refine ⟨fun x n hd => ?_, rootnfG_ends _⟩
  refine (rootnfG_dom _ (fun z r => r ≠ 0 ∧ Close32 z r 0)
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close32_neg hm h.1 h.2⟩)
    (fun hn ax h1 h2 => ?_) hd).2
  obtain ⟨hm, hc⟩ := rootMag_p0 hL hE h1 h2 hn
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

end Mathri.Rootn
