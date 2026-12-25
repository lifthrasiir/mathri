/-
The `sind`, `cosd` and `tand` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Deg.Promise

@[expose] public section

namespace Mathri.Special.Deg

open Mathri.Pi FloatLib.Floats

private theorem acc64_weaken {a b : Acc} (hab : a.le b) {y : Binary64} {v : ℝ} (h : Acc64 a.opt y v) :
    Acc64 b.opt y v :=
  match a, b, hab with
  | .cr, .cr, _ => h
  | .cr, .p _, hn => F64.close_of_rn h hn
  | .p _, .p _, hmn => F64.close_mono h hmn

theorem degSpec64_weaken {w : PiFn} {f : Binary64 → Binary64} {a b : Acc}
    (h : DegSpec64 w f a.opt) (hab : a.le b) : DegSpec64 w f b.opt := by
  cases w
  · exact ⟨fun x hx hc => acc64_weaken hab (h.1 x hx hc), h.2⟩
  · exact ⟨fun x hx hc => acc64_weaken hab (h.1 x hx hc), h.2⟩
  · exact ⟨fun x hx hc => acc64_weaken hab (h.1 x hx hc), h.2⟩

/-- The binary64 family of `w`: `sind`, `cosd` or `tand`. -/
def deg64 (w : PiFn) : Family IR.Fn1D where
  name := degName w ++ "d"
  progs := .f64
  promise f a := DegSpec64 w f.run a.opt
  weaken h hab := degSpec64_weaken h hab
  doc :=
    let f := degName w ++ "d"
    s!"for every finite binary64 x off the zeros and poles, mathri_{f}_pN(x) is finite and within
   2^N ulp of {degName w}(pi x / 180), the {degName w} of x degrees; {degSpecial w}; NaN and
   infinities give NaN."
  noCR := some "no search of the hardest cases exists"

def ofDeg64 (c : CertifiedDeg64) : Impl (deg64 c.which) :=
  { fn := c.fn, acc := .ofOpt c.p, theorem_ := c.theorem_
    sound := by
      show DegSpec64 c.which c.fn.run (Acc.ofOpt c.p).opt
      rw [Acc.opt_ofOpt]; exact c.sound }

end Mathri.Special.Deg
