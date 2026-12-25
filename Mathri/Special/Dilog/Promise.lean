/-
The `dilogf` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Dilog.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Dilog

open FloatLib.Floats

/-- The promise at an accuracy: none for correct rounding, which the family does not have. -/
def DilogAt (f : Binary32 → Binary32) : Acc → Prop
  | .cr => False
  | .p n => DilogSpec32 f n

theorem dilog_weaken {f : Binary32 → Binary32} {a b : Acc} (h : DilogAt f a) (hab : a.le b) :
    DilogAt f b :=
  match a, b, hab with
  | .cr, _, _ => h.elim
  | .p _, .cr, hn => hn.elim
  | .p _, .p _, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩

/-- The binary32 `dilog` family. -/
def dilog32 : Family IR.Fn1 where
  name := "dilogf"
  progs := .f32
  promise f a := DilogAt f.run a
  weaken h hab := dilog_weaken h hab
  doc := "for every finite binary32 x, mathri_dilogf_pN(x) is finite and within 2^N ulp of
   Re Li2(x), minus the integral of log|1 - t| / t from 0 to x (the sum of x^k / k^2 for
   |x| <= 1); dilog(+-0) = +-0, dilog(+-inf) = -inf, and NaN gives NaN."
  noCR := some "no search of the hardest cases has been made"

def ofDilog32 (c : CertifiedDilogf) : Impl dilog32 :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Dilog
