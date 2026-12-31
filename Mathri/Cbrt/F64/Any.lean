/-
A binary64 `cbrt` program proved in every rounding mode as the program of the directed modes of its
tier (`Mathri.AltMode64`): `mathri_cbrt_pN` runs `g` outside round-to-nearest on every finite input
(`finBound`, the word of `+∞`), and itself, behind the rounding-mode guard, on the ends.
-/
module

public import Mathri.Cbrt.F64.Spec
public import Mathri.Promise.Alt64
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Cbrt.F64.Any

open Mathri Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The word of `+∞`: `alt64Cond finBound x` holds on the finite `x`. -/
def finBound : BitVec 64 := 0x7ff0000000000000#64

/-- The condition holds exactly on the finite `x`. -/
theorem cond_iff (x : Binary64) : alt64Cond finBound x ↔ Fin64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show finBound.toNat = 0x7ff0000000000000 from rfl]
  have h := fin_iff_word64 x
  have := toNatBits_lt64 x
  change _ ↔ ExecFloat.Binary.isFinite x = true
  rw [h]
  omega

/-- The promise of `mathri_cbrt_<acc>`, of the function a program computes. -/
def cbrtOn (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Mathri.Cbrt.CbrtSpec64CR g
  | .p n => Mathri.Cbrt.CbrtSpec64 g n

private theorem nfin_inf : ¬ Fin64 inf64 := by unfold inf64 Fin64; decide
private theorem nfin_ninf : ¬ Fin64 ninf64 := by unfold ninf64 Fin64; decide

/-- It suffices to establish the alternate program in the caller's directed mode. -/
theorem alt_of_directed {f g : Mathri.IR.Fn1D} {p : ℤ} (hf : Mathri.Cbrt.CbrtSpec64 f.run p)
    (m : Mode) (hg : m ≠ .nearest → Mathri.Cbrt.CbrtSpec64 (g.runM m) p) :
    Mathri.Cbrt.CbrtSpec64 (f.runAlt64 g finBound m) p := by
  by_cases hn : m = .nearest
  · have e : f.runAlt64 g finBound m = f.run := by
      funext x; unfold Mathri.IR.Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd hn h.1)]
    rw [e]; exact hf
  have hfin : ∀ x, Fin64 x → f.runAlt64 g finBound m x = g.runM m x := fun x hx => by
    unfold Mathri.IR.Fn1D.runAlt64
    rw [ite_eq_left_iff.2 (fun h => absurd ⟨hn, (cond_iff x).2 hx⟩ h)]
  have hnf : ∀ x, ¬ Fin64 x → f.runAlt64 g finBound m x = f.run x := fun x hx => by
    unfold Mathri.IR.Fn1D.runAlt64
    rw [ite_eq_right_iff.2 (fun h => absurd ((cond_iff x).1 h.2) hx)]
  obtain ⟨hf1, e1, e2, e3, e4⟩ := hf
  obtain ⟨hg1, g1, g2, g3, g4⟩ := hg hn
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [hfin x hx]; exact hg1 x hx
  · rw [hnf _ nfin_inf]; exact e1
  · rw [hnf _ nfin_ninf]; exact e2
  · rw [hnf x (fun h => by
      have := Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans h))]
    exact e3 x hx
  · rw [hfin x hx]; exact g4 x hx h0

/-- **A tier within `2^p` ulp in every mode of C**: `f` in round-to-nearest, and outside it `g` on the
finite inputs (`Mathri.AltMode64` with the bound `finBound`), `g` keeping the promise in every mode. -/
theorem alt_spec {f g : Mathri.IR.Fn1D} {p : ℤ} (hf : Mathri.Cbrt.CbrtSpec64 f.run p)
    (hg : ∀ m : Mode, Mathri.Cbrt.CbrtSpec64 (g.runM m) p) (m : Mode) :
    Mathri.Cbrt.CbrtSpec64 (f.runAlt64 g finBound m) p :=
  alt_of_directed hf m (fun _ => hg m)

end Mathri.Cbrt.F64.Any
