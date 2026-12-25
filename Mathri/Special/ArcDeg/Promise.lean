/-
The `asindf`, `acosdf` and `atandf` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.ArcDeg.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.ArcDeg

open FloatLib.Floats

/-- The promise at an accuracy: none for correct rounding, which these families do not have. -/
def ArcDegAt (w : ArcFn) (f : Binary32 → Binary32) : Acc → Prop
  | .cr => False
  | .p n => ArcDegSpec32 w f n

theorem arcDeg_weaken {w : ArcFn} {f : Binary32 → Binary32} {a b : Acc} (h : ArcDegAt w f a)
    (hab : a.le b) : ArcDegAt w f b :=
  match a, b, hab with
  | .cr, _, _ => h.elim
  | .p _, .cr, hn => hn.elim
  | .p _, .p _, hmn => by
    cases w
    · exact ⟨fun x hx h1 => F32.close_mono (h.1 x hx h1) hmn, h.2⟩
    · exact ⟨fun x hx h1 => F32.close_mono (h.1 x hx h1) hmn, h.2⟩
    · exact ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩

def arcName : ArcFn → String
  | .sin => "asin"
  | .cos => "acos"
  | .tan => "atan"

/-- The other inputs, for the documentation. -/
def arcSpecial : ArcFn → String
  | .sin => "asind(+-0) = +-0, and an x outside [-1, 1] gives NaN"
  | .cos => "an x outside [-1, 1] gives NaN"
  | .tan => "atand(+-0) = +-0 and atand(+-inf) = +-90"

/-- The binary32 family of `w`: `asindf`, `acosdf` or `atandf`. -/
def arcDeg32 (w : ArcFn) : Family IR.Fn1 where
  name := arcName w ++ "df"
  progs := .f32
  promise f a := ArcDegAt w f.run a
  weaken h hab := arcDeg_weaken h hab
  doc :=
    let f := arcName w ++ "df"
    let d := if w = .tan then "every finite binary32 x" else "every binary32 x in [-1, 1]"
    s!"for {d}, mathri_{f}_pN(x) is finite and within 2^N ulp of
   {arcName w}(x) in degrees, {arcName w}(x) 180 / pi; {arcSpecial w}; NaN gives NaN."
  noCR := some "no search of the hardest cases has been made"

def ofArcDeg32 (c : CertifiedArcDeg32) : Impl (arcDeg32 c.which) :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.ArcDeg
