/-
**The strict enclosure of `hypot_in`.** The kernel `inK` (`Mathri.Hypot.F64.IN.Core`) inside the interval
shell of `Mathri.Hypot.F64.Fn` keeps `HypotSpec64In` (`hypotIn_spec`).
-/
module

public import Mathri.Hypot.F64.IN.Core

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats

/-- The kernel as a triple `(lo, hi, ())`. -/
def inKer (nf : Bool) (x y : Binary64) : Binary64 × Binary64 × Unit :=
  ((inK nf x y).1, (inK nf x y).2, ())

/-- `hypot`, the enclosure. -/
def hypotIn (nf : Bool) : Binary64 → Binary64 → Binary64 × Binary64 × Unit := hShellI (inKer nf)

/-- `HypotSpec64In` of a function given as triples, from its ends. -/
private theorem spec_of_ends (f : Binary64 → Binary64 → Binary64 × Binary64 × Unit)
    (h1 : ∀ x y : Binary64, Fin64 x → Fin64 y → EnclX (f x y).1 (f x y).2.1 (norm (val x) (val y)))
    (h2 : HypotSpecEnds64 (fun x y => (f x y).1)) (h3 : HypotSpecEnds64 (fun x y => (f x y).2.1)) :
    HypotSpec64In (fun x y => ((f x y).1, (f x y).2.1)) :=
  ⟨h1, h2, h3⟩

/-- **`hypot_in` encloses `√(x² + y²)` strictly.** -/
theorem hypotIn_spec (nf : Bool) :
    HypotSpec64In (fun x y => ((hypotIn nf x y).1, (hypotIn nf x y).2.1)) := by
  refine spec_of_ends (hypotIn nf) (fun x y hx hy => ?_) ?_ ?_
  · rw [hypotIn, (hShellI_ends _ x y).1, (hShellI_ends _ x y).2, hShell_fin _ hx hy,
      hShell_fin _ hx hy]
    exact inK_encl nf hx hy
  · have e : (fun x y => (hypotIn nf x y).1) = hShell (fun x y => (inK nf x y).1) :=
      funext₂ fun x y => by rw [hypotIn, (hShellI_ends _ x y).1]; rfl
    rw [e]
    exact hShell_ends fun x y hx hy hx0 hy0 => congrArg Prod.fst (inK_zero nf hx hy hx0 hy0)
  · have e : (fun x y => (hypotIn nf x y).2.1) = hShell (fun x y => (inK nf x y).2) :=
      funext₂ fun x y => by rw [hypotIn, (hShellI_ends _ x y).2]; rfl
    rw [e]
    exact hShell_ends fun x y hx hy hx0 hy0 => congrArg Prod.snd (inK_zero nf hx hy hx0 hy0)

end Mathri.Hypot.F64
