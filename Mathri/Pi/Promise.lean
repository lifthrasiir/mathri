/-
The `sinpif`, `cospif`, `tanpif`, `sinpi`, `cospi` and `tanpi` families (`Mathri.Promise`).
-/
import Mathri.Pi.Spec
import Mathri.Promise

namespace Mathri.Pi

open FloatLib.Floats

theorem acc32_weaken {a b : Acc} (hab : a.le b) {y : Binary32} {v : ℝ} (h : Acc32 a.opt y v) :
    Acc32 b.opt y v :=
  match a, b, hab with
  | .cr, .cr, _ => h
  | .cr, .p _, hn => F32.close_of_rn h hn
  | .p _, .p _, hmn => F32.close_mono h hmn

theorem acc64_weaken {a b : Acc} (hab : a.le b) {y : Binary64} {v : ℝ} (h : Acc64 a.opt y v) :
    Acc64 b.opt y v :=
  match a, b, hab with
  | .cr, .cr, _ => h
  | .cr, .p _, hn => F64.close_of_rn h hn
  | .p _, .p _, hmn => F64.close_mono h hmn

theorem piSpec32_weaken {w : PiFn} {f : Binary32 → Binary32} {a b : Acc}
    (h : PiSpec32 w f a.opt) (hab : a.le b) : PiSpec32 w f b.opt := by
  cases w
  · exact ⟨fun x hx hc => acc32_weaken hab (h.1 x hx hc), h.2⟩
  · exact ⟨fun x hx hc => acc32_weaken hab (h.1 x hx hc), h.2⟩
  · exact ⟨fun x hx hc => acc32_weaken hab (h.1 x hx hc), h.2⟩

theorem piSpec64_weaken {w : PiFn} {f : Binary64 → Binary64} {a b : Acc}
    (h : PiSpec64 w f a.opt) (hab : a.le b) : PiSpec64 w f b.opt := by
  cases w
  · exact ⟨fun x hx hc => acc64_weaken hab (h.1 x hx hc), h.2⟩
  · exact ⟨fun x hx hc => acc64_weaken hab (h.1 x hx hc), h.2⟩
  · exact ⟨fun x hx hc => acc64_weaken hab (h.1 x hx hc), h.2⟩

def piName : PiFn → String
  | .sin => "sin"
  | .cos => "cos"
  | .tan => "tan"

/-- The IEEE values of the zeros and poles, for the documentation. -/
def piSpecial : PiFn → String
  | .sin => "sinpi(n) = +-0 with the sign of x for every integer n"
  | .cos => "cospi(n + 1/2) = +0 for every integer n"
  | .tan => "tanpi(n) = +-0 (+0 for x = +n even or -n odd) and tanpi(n + 1/2) = +inf for even n,\n   -inf for odd n"

def piDoc (w : PiFn) (fmt c : String) : String :=
  let f := piName w ++ "pi" ++ c
  s!"for every finite {fmt} x off the zeros and poles, mathri_{f}_pN(x) is finite and within
   2^N ulp of {piName w}(pi x), and mathri_{f}_cr(x) is {piName w}(pi x) correctly rounded to
   nearest-even; {piSpecial w}; NaN and infinities give NaN."

/-- The binary32 family of `w`: `sinpif`, `cospif` or `tanpif`. -/
def pi32 (w : PiFn) : Family IR.Fn1 where
  name := piName w ++ "pif"
  progs := .f32
  promise f a := PiSpec32 w f.run a.opt
  weaken h hab := piSpec32_weaken h hab
  doc := piDoc w "binary32" "f"

def ofPi32 (c : CertifiedPi32) : Impl (pi32 c.which) :=
  { fn := c.fn, acc := .ofOpt c.p, theorem_ := c.theorem_, axiom_ := c.axiom_
    sound := by
      show PiSpec32 c.which c.fn.run (Acc.ofOpt c.p).opt
      rw [Acc.opt_ofOpt]; exact c.sound }

/-- The IEEE ends at the zeros and poles of the interval versions, for the documentation. -/
def piSpecialIn : PiFn → String
  | .sin => "[+-0, +-0] with the sign of x at every integer"
  | .cos => "[+0, +0] at every half-integer"
  | .tan => "[r, r] at the zeros and poles, with r the value of mathri_tanpif_cr"

/-- The interval version of `sinpif`, `cospif` or `tanpif`. -/
def pi32In (w : PiFn) : InFamily IR.Fn1I where
  name := piName w ++ "pif"
  progs := .f32
  promise f := PiSpec32In w f.run
  doc := s!"for every finite binary32 x off the zeros and poles, mathri_{piName w}pif_in(x) is
   [lo, hi] with lo <= {piName w}(pi x) <= hi and no finite binary32 strictly between lo and hi
   (lo == hi only where {piName w}(pi x) is a binary32);
   {piSpecialIn w};
   NaN and infinities give [NaN, NaN]."

def ofPi32In (c : CertifiedPi32In) : InImpl (pi32In c.which) :=
  ⟨c.fn, c.theorem_, some c.axiom_, c.sound, none⟩

/-- The binary64 family of `w`: `sinpi`, `cospi` or `tanpi`. -/
def pi64 (w : PiFn) : Family IR.Fn1D where
  name := piName w ++ "pi"
  progs := .f64
  promise f a := PiSpec64 w f.run a.opt
  weaken h hab := piSpec64_weaken h hab
  doc := piDoc w "binary64" ""

def ofPi64 (c : CertifiedPi64) : Impl (pi64 c.which) :=
  { fn := c.fn, acc := .ofOpt c.p, theorem_ := c.theorem_, axiom_ := c.axiom_
    sound := by
      show PiSpec64 c.which c.fn.run (Acc.ofOpt c.p).opt
      rw [Acc.opt_ofOpt]; exact c.sound }

end Mathri.Pi
