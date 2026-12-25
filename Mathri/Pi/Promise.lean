/-
The `sinpif`, `cospif`, `tanpif`, `sinpi`, `cospi` and `tanpi` families (`Mathri.Promise`).
-/
module

public import Mathri.Pi.Spec
public import Mathri.Promise
public import Mathri.Pi.F64.IN.Promise

@[expose] public section

namespace Mathri.Pi

open FloatLib.Floats

private theorem acc32_weaken {a b : Acc} (hab : a.le b) {y : Binary32} {v : ℝ} (h : Acc32 a.opt y v) :
    Acc32 b.opt y v :=
  match a, b, hab with
  | .cr, .cr, _ => h
  | .cr, .p _, hn => F32.close_of_rn h hn
  | .p _, .p _, hmn => F32.close_mono h hmn

private theorem acc64_weaken {a b : Acc} (hab : a.le b) {y : Binary64} {v : ℝ} (h : Acc64 a.opt y v) :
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

/-- The promise of `pi32 w` on a function `Binary32 → Binary32`. -/
def pi32On (w : PiFn) (g : Binary32 → Binary32) (a : Acc) : Prop := PiSpec32 w g a.opt

/-- A program of `pi32 c.which` that keeps its promise in every rounding mode
(`Mathri.AnyMode32`). -/
def anyPi32 (c : CertifiedPi32) (h : ∀ m : IR.Mode, PiSpec32 c.which (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨pi32 c.which, pi32On c.which, fun _ _ => Iff.rfl, ofPi32 c,
    fun m => by show PiSpec32 c.which _ (Acc.ofOpt c.p).opt; rw [Acc.opt_ofOpt]; exact h m, thm⟩

/-- A program `c` run in round-to-nearest and `c0`, of the same function, elsewhere keeps `c`'s
promise in every mode when `c0` keeps its own, at least as strong, in every mode. -/
theorem pi32_alt (c c0 : CertifiedPi32) (hw : c0.which = c.which)
    (h0 : ∀ m : IR.Mode, PiSpec32 c0.which (c0.fn.runM m) c0.p)
    (hp : (Acc.ofOpt c0.p).le (Acc.ofOpt c.p)) (m : IR.Mode) :
    PiSpec32 c.which (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    have h1 : PiSpec32 c.which (c0.fn.runM m) (Acc.ofOpt c0.p).opt := by
      rw [Acc.opt_ofOpt, ← hw]; exact h0 m
    have h2 := piSpec32_weaken h1 hp
    rwa [Acc.opt_ofOpt] at h2

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altPi32 (c c0 : CertifiedPi32) (h0 : ∀ m : IR.Mode, PiSpec32 c0.which (c0.fn.runM m) c0.p)
    (thm0 : String) (h : ∀ m : IR.Mode, PiSpec32 c.which (c.fn.runAlt c0.fn m) c.p)
    (thm : String) : AltMode32 :=
  ⟨pi32 c.which, pi32On c.which, fun _ _ => Iff.rfl, ofPi32 c, anyPi32 c0 h0 thm0,
    fun m => by show PiSpec32 c.which _ (Acc.ofOpt c.p).opt; rw [Acc.opt_ofOpt]; exact h m, thm⟩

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

/-- The binary32 interval version of `c.which`, and its FMA-free variant `n`. -/
def ofPi32In (c n : CertifiedPi32In) (h : n.which = c.which := by rfl) : InImpl (pi32In c.which) :=
  ⟨c.fn, c.theorem_, some c.axiom_, c.sound, some ⟨n.fn, n.theorem_, h ▸ n.sound⟩⟩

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

/-- The special points of a binary64 interval version, for its comment in C. -/
def piSpecialIn64 : PiFn → String
  | .sin => "[+-0, +-0] with the sign of x at every integer"
  | .cos => "[+0, +0] at every half-integer"
  | .tan => "[r, r] at the zeros and poles, with r the value of mathri_tanpi_cr"

/-- The interval version of `sinpi`, `cospi` or `tanpi`. -/
def pi64In (w : PiFn) : InFamily IR.Fn1DI where
  name := piName w ++ "pi"
  progs := .f64
  promise f := PiSpec64In w f.run
  doc := s!"for every finite binary64 x off the zeros and poles, mathri_{piName w}pi_in(x) is
   [lo, hi] with lo <= {piName w}(pi x) <= hi and no finite binary64 strictly between lo and hi
   (lo == hi only where {piName w}(pi x) is a binary64);
   {piSpecialIn64 w};
   NaN and infinities give [NaN, NaN]."

/-- The binary64 interval version of `c.which`, and its FMA-free variant `n`. -/
def ofPi64In (c n : CertifiedPi64In) (h : n.which = c.which := by rfl) : InImpl (pi64In c.which) :=
  ⟨c.fn, c.theorem_, some c.axiom_, c.sound, some ⟨n.fn, n.theorem_, h ▸ n.sound⟩⟩

end Mathri.Pi
