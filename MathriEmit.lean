/-
Print every certified function as C into `DIR/mathri.c` and `DIR/mathri.h`, and list them for the
tests: the binary32 ones in `DIR/manifest.txt` (`name M p T` per line, `M` = `full` for every input,
`p` = `cr` for correct rounding), the binary64 ones in `DIR/manifest64.txt` (`name p T`, `p` = `cr`
for correct rounding); `T` is `fma` for a function that exists only with hardware FMA, `any` else.
`DIR/parts/NAME.c` holds the whole C of one function (its SPMD versions and every function they
call), and `DIR/parts/_prelude.c` what all of them share: the tests key their cache on these.

Usage: lake env lean --run MathriEmit.lean DIR

Only `CertifiedSin`, `CertifiedSinFull`, `CertifiedSinCR`, `CertifiedCos`, `CertifiedCosFull`,
`CertifiedCosCR`, `CertifiedTanFull`, `CertifiedTanCR`, `CertifiedSin64`, `CertifiedSin64CR`,
`CertifiedCos64`, `CertifiedCos64CR`, `CertifiedTan64`, `CertifiedPi32`, `CertifiedExp2f`,
`CertifiedExp2fCR`, `CertifiedExpf`, `CertifiedExpfCR`, `CertifiedExp2`, `CertifiedExp2CR`,
`CertifiedExp`, `CertifiedExpCR`, `CertifiedLog2f`, `CertifiedLog2fCR`, `CertifiedLog2` and
`CertifiedLog2CR` values are printed, and
building one needs its proof, so this program does not build unless every proof below it does.

FMA: a function whose program has an FMA is printed under `#if MATHRI_FMA` (hardware FMA), followed
by `#else` and its FMA-free variant (`Mathri.NoFma`, a program with no FMA proved to keep the same
promise under the same name) when it has one; without a variant it does not exist on other targets,
and `mathri.h` declares it under the same condition. A function without an FMA is printed for every
target.
-/
import Mathri.Emit.C
import Mathri.Emit.CVec
import Mathri.Registry
import Mathri.Registry.NoFma

open Mathri.Sin Mathri.Emit

/-- The FMA-free variant of a function: its definitions and the name of its theorem. -/
structure Variant where
  code : Funs → Except String (Printed × Funs)
  vcode : Nat → Funs → Except String (Printed × Funs)
  theorem_ : String

/-- What the printer prints for one function: its definition, its documented promise, its
manifest line. -/
structure Entry where
  name : String
  /-- The C definition, and the functions it calls that are not in the file yet. -/
  code : Funs → Except String (Printed × Funs)
  /-- The C declaration, without the semicolon. -/
  proto : String
  doc : String
  manifest : String
  /-- Whether the function is binary64 (`manifest64.txt`). -/
  is64 : Bool := false
  /-- The SPMD versions, `NAME_xL` for each lane count: definition and declaration. -/
  vcode : Nat → Funs → Except String (Printed × Funs)
  vproto : Nat → String
  /-- The lane counts of the SPMD versions. -/
  lanes : List Nat
  /-- Whether the program has an FMA. -/
  fma : Bool
  /-- The FMA-free variant, checked to keep the name and the promise and to have no FMA. -/
  nf : Except String (Option Variant)


def ratStr (q : ℚ) : String :=
  if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

/-- The variant `v` of `name`, if it keeps the name and the promise (`same`) and has no FMA. -/
def variant (name : String) {α : Type} (v : Option α) (vname : α → String) (same : α → Bool)
    (hasFma : α → Bool) (mk : α → Variant) : Except String (Option Variant) :=
  match v with
  | none => .ok none
  | some a =>
    if vname a != name then .error s!"{name}: its FMA-free variant is named {vname a}"
    else if !same a then .error s!"{name}: its FMA-free variant promises something else"
    else if hasFma a then .error s!"{name}: its FMA-free variant has an FMA"
    else .ok (some (mk a))

def entry (c : CertifiedSin) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x with |x| <= {ratStr c.M}, the result is finite and
   |{c.fn.name}(x) - sin(x)| <= 2^{c.p} ulp(sin(x)).  Lean: {c.theorem_} */\n"
  manifest := s!"{c.fn.name} {ratStr c.M} {c.p}"
  fma := c.fn.body.hasFma
  nf := variant c.fn.name (Mathri.NoFma.forSin c) (·.fn.name) (fun v => v.M == c.M && v.p == c.p)
    (·.fn.body.hasFma) fun v => ⟨fun fs => fn1 v.fn fs, fun L fs => Vec.fn1 L v.fn fs, v.theorem_⟩

def entryFull (c : CertifiedSinFull) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x the result is finite and
   |{c.fn.name}(x) - sin(x)| <= 2^{c.p} ulp(sin(x)); NaN and infinities give NaN; +-0 give +-0.
   Lean: {c.theorem_} */\n"
  manifest := s!"{c.fn.name} full {c.p}"
  fma := c.fn.body.hasFma
  nf := variant c.fn.name (Mathri.NoFma.forSinFull c) (·.fn.name) (fun v => v.p == c.p)
    (·.fn.body.hasFma) fun v => ⟨fun fs => fn1 v.fn fs, fun L fs => Vec.fn1 L v.fn fs, v.theorem_⟩

def entryCR (c : CertifiedSinCR) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x the result is sin(x) correctly rounded to
   nearest-even; NaN and infinities give NaN; +-0 give +-0.
   Lean: {c.theorem_} (axiom: Mathri.TMD.sinf_tmd) */\n"
  manifest := s!"{c.fn.name} full cr"
  fma := c.fn.body.hasFma
  nf := variant c.fn.name (Mathri.NoFma.forSinCR c) (·.fn.name) (fun _ => true)
    (·.fn.body.hasFma) fun v => ⟨fun fs => fn1 v.fn fs, fun L fs => Vec.fn1 L v.fn fs, v.theorem_⟩

def entryCos (c : Mathri.Cos.CertifiedCos) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x with |x| <= {ratStr c.M}, the result is finite and
   |{c.fn.name}(x) - cos(x)| <= 2^{c.p} ulp(cos(x)).  Lean: {c.theorem_} */\n"
  manifest := s!"{c.fn.name} {ratStr c.M} {c.p}"
  fma := c.fn.body.hasFma
  nf := variant c.fn.name (Mathri.NoFma.forCos c) (·.fn.name) (fun v => v.M == c.M && v.p == c.p)
    (·.fn.body.hasFma) fun v => ⟨fun fs => fn1 v.fn fs, fun L fs => Vec.fn1 L v.fn fs, v.theorem_⟩

def entryCosFull (c : Mathri.Cos.CertifiedCosFull) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x the result is finite and
   |{c.fn.name}(x) - cos(x)| <= 2^{c.p} ulp(cos(x)); NaN and infinities give NaN.
   Lean: {c.theorem_} */\n"
  manifest := s!"{c.fn.name} full {c.p}"
  fma := c.fn.body.hasFma
  nf := variant c.fn.name (Mathri.NoFma.forCosFull c) (·.fn.name) (fun v => v.p == c.p)
    (·.fn.body.hasFma) fun v => ⟨fun fs => fn1 v.fn fs, fun L fs => Vec.fn1 L v.fn fs, v.theorem_⟩

def entryCosCR (c : Mathri.Cos.CertifiedCosCR) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x the result is cos(x) correctly rounded to
   nearest-even; NaN and infinities give NaN.
   Lean: {c.theorem_} (axiom: Mathri.TMD.cosf_tmd) */\n"
  manifest := s!"{c.fn.name} full cr"
  fma := c.fn.body.hasFma
  nf := variant c.fn.name (Mathri.NoFma.forCosCR c) (·.fn.name) (fun _ => true)
    (·.fn.body.hasFma) fun v => ⟨fun fs => fn1 v.fn fs, fun L fs => Vec.fn1 L v.fn fs, v.theorem_⟩

def entry64 (c : CertifiedSin64) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc := s!"/* {c.fn.name}: for every finite binary64 x the result is finite and
   |{c.fn.name}(x) - sin(x)| <= 2^{c.p} ulp(sin(x)); NaN and infinities give NaN; +-0 give +-0.
   Lean: {c.theorem_} */\n"
  manifest := s!"{c.fn.name} {c.p}"
  is64 := true
  fma := c.fn.body.hasFma
  nf := variant c.fn.name (Mathri.NoFma.forSin64 c) (·.fn.name) (fun v => v.p == c.p)
    (·.fn.body.hasFma) fun v => ⟨fun fs => fn1d v.fn fs, fun L fs => Vec.fn1d L v.fn fs, v.theorem_⟩

def entry64CR (c : CertifiedSin64CR) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc := s!"/* {c.fn.name}: for every finite binary64 x the result is sin(x) correctly rounded to
   nearest-even; NaN and infinities give NaN; +-0 give +-0.
   Lean: {c.theorem_} (axiom: Mathri.TMD.sin_tmd) */\n"
  manifest := s!"{c.fn.name} cr"
  is64 := true
  fma := c.fn.body.hasFma
  nf := variant c.fn.name (Mathri.NoFma.forSin64CR c) (·.fn.name) (fun _ => true)
    (·.fn.body.hasFma) fun v => ⟨fun fs => fn1d v.fn fs, fun L fs => Vec.fn1d L v.fn fs, v.theorem_⟩

def entryCos64 (c : Mathri.Cos.CertifiedCos64) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc := s!"/* {c.fn.name}: for every finite binary64 x the result is finite and
   |{c.fn.name}(x) - cos(x)| <= 2^{c.p} ulp(cos(x)); NaN and infinities give NaN.
   Lean: {c.theorem_} */
"
  manifest := s!"{c.fn.name} {c.p}"
  is64 := true
  fma := c.fn.body.hasFma
  nf := variant c.fn.name (Mathri.NoFma.forCos64 c) (·.fn.name) (fun v => v.p == c.p)
    (·.fn.body.hasFma) fun v => ⟨fun fs => fn1d v.fn fs, fun L fs => Vec.fn1d L v.fn fs, v.theorem_⟩

def entryCos64CR (c : Mathri.Cos.CertifiedCos64CR) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc := s!"/* {c.fn.name}: for every finite binary64 x the result is cos(x) correctly rounded to
   nearest-even; NaN and infinities give NaN.
   Lean: {c.theorem_} (axiom: Mathri.TMD.cos_tmd) */
"
  manifest := s!"{c.fn.name} cr"
  is64 := true
  fma := c.fn.body.hasFma
  nf := variant c.fn.name (Mathri.NoFma.forCos64CR c) (·.fn.name) (fun _ => true)
    (·.fn.body.hasFma) fun v => ⟨fun fs => fn1d v.fn fs, fun L fs => Vec.fn1d L v.fn fs, v.theorem_⟩

def entryTan64 (c : Mathri.Tan.CertifiedTan64) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc := s!"/* {c.fn.name}: for every finite binary64 x the result is finite and
   |{c.fn.name}(x) - tan(x)| <= 2^{c.p} ulp(tan(x)); NaN and infinities give NaN; +-0 give +-0.
   Lean: {c.theorem_} */
"
  manifest := s!"{c.fn.name} {c.p}"
  is64 := true
  fma := c.fn.body.hasFma
  nf := variant c.fn.name (Mathri.NoFma.forTan64 c) (·.fn.name) (fun v => v.p == c.p)
    (·.fn.body.hasFma) fun v => ⟨fun fs => fn1d v.fn fs, fun L fs => Vec.fn1d L v.fn fs, v.theorem_⟩

def entryTan64CR (c : Mathri.Tan.CertifiedTan64CR) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc := s!"/* {c.fn.name}: for every finite binary64 x the result is tan(x) correctly rounded to
   nearest-even; NaN and infinities give NaN; +-0 give +-0.
   Lean: {c.theorem_} (axiom: Mathri.TMD.tan_tmd) */
"
  manifest := s!"{c.fn.name} cr"
  is64 := true
  fma := c.fn.body.hasFma
  nf := variant c.fn.name (Mathri.NoFma.forTan64CR c) (·.fn.name) (fun _ => true)
    (·.fn.body.hasFma) fun v => ⟨fun fs => fn1d v.fn fs, fun L fs => Vec.fn1d L v.fn fs, v.theorem_⟩

def entryTanFull (c : Mathri.Tan.CertifiedTanFull) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x the result is finite and
   |{c.fn.name}(x) - tan(x)| <= 2^{c.p} ulp(tan(x)); NaN and infinities give NaN; +-0 give +-0.
   Lean: {c.theorem_} */
"
  manifest := s!"{c.fn.name} full {c.p}"
  fma := c.fn.body.hasFma
  nf := .ok none

def entryTanCR (c : Mathri.Tan.CertifiedTanCR) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x the result is tan(x) correctly rounded to
   nearest-even; NaN and infinities give NaN; +-0 give +-0.
   Lean: {c.theorem_} (axiom: Mathri.TMD.tanf_tmd) */
"
  manifest := s!"{c.fn.name} full cr"
  fma := c.fn.body.hasFma
  nf := .ok none

/-- The IEEE values of the zeros and poles, for the documentation. -/
def piSpecial : Mathri.Pi.PiFn → String
  | .sin => "sinpi(n) = +-0 with the sign of x for every integer n"
  | .cos => "cospi(n + 1/2) = +0 for every integer n"
  | .tan => "tanpi(n) = +-0 (+0 for x = +n even or -n odd) and tanpi(n + 1/2) = +inf for even n,\n   -inf for odd n"

def piName : Mathri.Pi.PiFn → String
  | .sin => "sin"
  | .cos => "cos"
  | .tan => "tan"

def entryPi32 (c : Mathri.Pi.CertifiedPi32) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc :=
    let f := piName c.which
    let acc := match c.p with
      | none => s!"{f}(pi x) correctly rounded to nearest-even"
      | some p => s!"finite and within 2^{p} ulp of {f}(pi x)"
    let ax := match c.axiom_ with
      | some a => s!" (axiom: {a})"
      | none => ""
    s!"/* {c.fn.name}: for every finite binary32 x off the zeros and poles, the result is
   {acc};
   {piSpecial c.which}; NaN and infinities give NaN.
   Lean: {c.theorem_}{ax} */
"
  manifest := s!"{c.fn.name} full {match c.p with | none => "cr" | some p => toString p}"
  fma := c.fn.body.hasFma
  nf := .ok none

def entryPi64 (c : Mathri.Pi.CertifiedPi64) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc :=
    let f := piName c.which
    let acc := match c.p with
      | none => s!"{f}(pi x) correctly rounded to nearest-even"
      | some p => s!"finite and within 2^{p} ulp of {f}(pi x)"
    let ax := match c.axiom_ with
      | some a => s!" (axiom: {a})"
      | none => ""
    s!"/* {c.fn.name}: for every finite binary64 x off the zeros and poles, the result is
   {acc};
   {piSpecial c.which}; NaN and infinities give NaN.
   Lean: {c.theorem_}{ax} */
"
  manifest := s!"{c.fn.name} {match c.p with | none => "cr" | some p => toString p}"
  is64 := true
  fma := c.fn.body.hasFma
  nf := .ok none

def entryExp2f (c : Mathri.Exp2.CertifiedExp2f) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x < 128 the result is finite and
   |{c.fn.name}(x) - 2^x| <= 2^{c.p} ulp(2^x); x >= 128 and +inf give +inf, x <= -150 and -inf
   give +0, NaN gives NaN.
   Lean: {c.theorem_} */
"
  manifest := s!"{c.fn.name} full {c.p}"
  fma := c.fn.body.hasFma
  nf := .ok none

def entryExp2fCR (c : Mathri.Exp2.CertifiedExp2fCR) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x < 128 the result is 2^x correctly rounded to
   nearest-even; x >= 128 and +inf give +inf, x <= -150 and -inf give +0, NaN gives NaN.
   Lean: {c.theorem_} (axiom: Mathri.TMD.exp2f_tmd) */
"
  manifest := s!"{c.fn.name} full cr"
  fma := c.fn.body.hasFma
  nf := .ok none

def entryExpf (c : Mathri.Exp.CertifiedExpf) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x < 128 log 2 the result is finite and
   |{c.fn.name}(x) - e^x| <= 2^{c.p} ulp(e^x); x > 128 log 2 and +inf give +inf, x < -150 log 2
   and -inf give +0, NaN gives NaN.
   Lean: {c.theorem_} */
"
  manifest := s!"{c.fn.name} full {c.p}"
  fma := c.fn.body.hasFma
  nf := .ok none

def entryExpfCR (c : Mathri.Exp.CertifiedExpfCR) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x < 128 log 2 the result is e^x correctly
   rounded to nearest-even; x > 128 log 2 and +inf give +inf, x < -150 log 2 and -inf give +0,
   NaN gives NaN.
   Lean: {c.theorem_} (axiom: Mathri.TMD.expf_tmd) */
"
  manifest := s!"{c.fn.name} full cr"
  fma := c.fn.body.hasFma
  nf := .ok none

def entryExp2 (c : Mathri.Exp2.CertifiedExp2) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc := s!"/* {c.fn.name}: for every finite binary64 x < 1024 the result is finite and
   |{c.fn.name}(x) - 2^x| <= 2^{c.p} ulp(2^x); x >= 1024 and +inf give +inf, x <= -1075 and -inf
   give +0, NaN gives NaN.
   Lean: {c.theorem_} */
"
  manifest := s!"{c.fn.name} {c.p}"
  is64 := true
  fma := c.fn.body.hasFma
  nf := .ok none

def entryExp2CR (c : Mathri.Exp2.CertifiedExp2CR) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc := s!"/* {c.fn.name}: for every finite binary64 x < 1024 the result is 2^x correctly rounded to
   nearest-even; x >= 1024 and +inf give +inf, x <= -1075 and -inf give +0, NaN gives NaN.
   Lean: {c.theorem_} (axiom: Mathri.TMD.exp2_tmd) */
"
  manifest := s!"{c.fn.name} cr"
  is64 := true
  fma := c.fn.body.hasFma
  nf := .ok none

def entryExp (c : Mathri.Exp.CertifiedExp) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc := s!"/* {c.fn.name}: for every finite binary64 x < 1024 log 2 the result is finite and
   |{c.fn.name}(x) - e^x| <= 2^{c.p} ulp(e^x); x > 1024 log 2 and +inf give +inf, x < -1075 log 2
   and -inf give +0, NaN gives NaN.
   Lean: {c.theorem_} */
"
  manifest := s!"{c.fn.name} {c.p}"
  is64 := true
  fma := c.fn.body.hasFma
  nf := .ok none

def entryExpCR (c : Mathri.Exp.CertifiedExpCR) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc := s!"/* {c.fn.name}: for every finite binary64 x < 1024 log 2 the result is e^x correctly
   rounded to nearest-even; x > 1024 log 2 and +inf give +inf, x < -1075 log 2 and -inf give +0,
   NaN gives NaN.
   Lean: {c.theorem_} (axiom: Mathri.TMD.exp_tmd) */
"
  manifest := s!"{c.fn.name} cr"
  is64 := true
  fma := c.fn.body.hasFma
  nf := .ok none

def entryLog2f (c : Mathri.Log2.CertifiedLog2f) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x > 0 the result is finite and
   |{c.fn.name}(x) - log2(x)| <= 2^{c.p} ulp(log2(x)); +-0 give -inf, x < 0 and -inf give NaN,
   +inf gives +inf, NaN gives NaN.
   Lean: {c.theorem_} */
"
  manifest := s!"{c.fn.name} full {c.p}"
  fma := c.fn.body.hasFma
  nf := .ok none

def entryLog2fCR (c : Mathri.Log2.CertifiedLog2fCR) : Entry where
  name := c.fn.name
  code := fun fs => fn1 c.fn fs
  proto := s!"float {c.fn.name}(float x)"
  vcode := fun L fs => Vec.fn1 L c.fn fs
  vproto := Vec.proto1 c.fn.name
  lanes := Vec.lanes32
  doc := s!"/* {c.fn.name}: for every finite binary32 x > 0 the result is log2(x) correctly rounded to
   nearest-even; +-0 give -inf, x < 0 and -inf give NaN, +inf gives +inf, NaN gives NaN.
   Lean: {c.theorem_} (axiom: Mathri.TMD.log2f_tmd) */
"
  manifest := s!"{c.fn.name} full cr"
  fma := c.fn.body.hasFma
  nf := .ok none

def entryLog2 (c : Mathri.Log2.CertifiedLog2) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc := s!"/* {c.fn.name}: for every finite binary64 x > 0 the result is finite and
   |{c.fn.name}(x) - log2(x)| <= 2^{c.p} ulp(log2(x)); +-0 give -inf, x < 0 and -inf give NaN,
   +inf gives +inf, NaN gives NaN.
   Lean: {c.theorem_} */
"
  manifest := s!"{c.fn.name} full {c.p}"
  is64 := true
  fma := c.fn.body.hasFma
  nf := .ok none

def entryLog2CR (c : Mathri.Log2.CertifiedLog2CR) : Entry where
  name := c.fn.name
  code := fun fs => fn1d c.fn fs
  proto := s!"double {c.fn.name}(double x)"
  vcode := fun L fs => Vec.fn1d L c.fn fs
  vproto := Vec.proto1d c.fn.name
  lanes := Vec.lanes64
  doc := s!"/* {c.fn.name}: for every finite binary64 x > 0 the result is log2(x) correctly rounded to
   nearest-even; +-0 give -inf, x < 0 and -inf give NaN, +inf gives +inf, NaN gives NaN.
   Lean: {c.theorem_} (axiom: Mathri.TMD.log2_tmd) */
"
  manifest := s!"{c.fn.name} full cr"
  is64 := true
  fma := c.fn.body.hasFma
  nf := .ok none

def certified : List Entry :=
  Mathri.Registry.all.map entry ++ Mathri.Registry.allFull.map entryFull ++ Mathri.Registry.allCR.map entryCR ++
    Mathri.Registry.allCos.map entryCos ++ Mathri.Registry.allCosFull.map entryCosFull ++
    Mathri.Registry.allCosCR.map entryCosCR ++
    Mathri.Registry.all64.map entry64 ++ Mathri.Registry.allCR64.map entry64CR ++
    Mathri.Registry.allCos64.map entryCos64 ++ Mathri.Registry.allCosCR64.map entryCos64CR ++
    Mathri.Registry.allTan64.map entryTan64 ++ Mathri.Registry.allTanCR64.map entryTan64CR ++
    Mathri.Registry.allTanFull.map entryTanFull ++
    Mathri.Registry.allTanCR.map entryTanCR ++ Mathri.Registry.allPi32.map entryPi32 ++
    Mathri.Registry.allPi64.map entryPi64 ++
    Mathri.Registry.allExp2f.map entryExp2f ++ Mathri.Registry.allExp2fCR.map entryExp2fCR ++
    Mathri.Registry.allExpf.map entryExpf ++ Mathri.Registry.allExpfCR.map entryExpfCR ++
    Mathri.Registry.allExp2.map entryExp2 ++ Mathri.Registry.allExp2CR.map entryExp2CR ++
    Mathri.Registry.allExp.map entryExp ++ Mathri.Registry.allExpCR.map entryExpCR ++
    Mathri.Registry.allLog2f.map entryLog2f ++ Mathri.Registry.allLog2fCR.map entryLog2fCR ++
    Mathri.Registry.allLog2.map entryLog2 ++ Mathri.Registry.allLog2CR.map entryLog2CR

/-- The definitions of one function or of one of its SPMD versions: the original, under
`#if MATHRI_FMA` when it has an FMA, and the FMA-free variant under `#else`. -/
def emitOne (name : String) (fma : Bool) (orig : Funs → Except String (Printed × Funs))
    (nf : Option (Funs → Except String (Printed × Funs))) (funs : Funs) :
    Except String (String × Funs) := do
  let (p, funs) ← orig funs
  if usesFma p.defn != fma then throw s!"{name}: the printed FMAs do not match the program"
  match nf with
  | none =>
    return (p.helpers ++ (if fma then "#if MATHRI_FMA\n" ++ p.defn ++ "#endif\n" else p.defn), funs)
  | some v =>
    if !fma then throw s!"{name}: an FMA-free variant of a program without FMA"
    let (q, funs) ← v funs
    if usesFma (q.helpers ++ q.defn) then throw s!"{name}: the FMA-free variant prints an FMA"
    return (p.helpers ++ q.helpers ++ "#if MATHRI_FMA\n" ++ p.defn ++ "#else\n" ++ q.defn ++
      "#endif\n", funs)

/-- The text of the functions of `funs` that `text` calls, directly or through each other, in the
order of `funs`. -/
def calls (funs : Funs) (text : String) : String := Id.run do
  let mut used : Array Bool := funs.map fun _ => false
  let mut todo := #[text]
  while todo.size > 0 do
    let t := todo.back!
    todo := todo.pop
    for i in [0:funs.size] do
      if !used[i]! && (t.splitOn (funs[i]!.1 ++ "(")).length > 1 then
        used := used.set! i true
        todo := todo.push funs[i]!.2
  return "".intercalate <| (funs.toList.zip used.toList).filterMap fun ((_, t), u) =>
    if u then some (t ++ "\n") else none

def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | IO.eprintln "usage: MathriEmit.lean DIR"; return 2
  IO.FS.createDirAll (System.FilePath.mk dir / "parts")
  let mut parts : Array (String × String) := #[]
  let mut src := "/* Generated by mathri-emit. Do not edit. */\n" ++ prelude ++ Vec.prelude
  let mut manifest := ""
  let mut funs : Funs := #[]
  let mut manifest64 := ""
  let mut hdr := "/* Generated by mathri-emit. Do not edit. */\n#ifndef MATHRI_H\n#define MATHRI_H\n\n" ++
    fmaMacro ++ Vec.headerTypes ++ "\n"
  for c in certified do
    let nf ← match c.nf with
      | .ok v => pure v
      | .error e => IO.eprintln e; return 1
    -- the promise, and where it holds
    let doc := match nf with
      | some v => c.doc ++ s!"/* Without hardware FMA: an FMA-free program, Lean: {v.theorem_} */\n"
      | none => if c.fma then c.doc ++ "/* Only with hardware FMA (MATHRI_FMA). */\n" else c.doc
    let (dopen, dclose) := if c.fma && nf.isNone then ("#if MATHRI_FMA\n", "#endif\n") else ("", "")
    let mut part := ""
    match emitOne c.name c.fma c.code (nf.map (·.code)) funs with
    | .ok (s, fs) => src := src ++ "\n" ++ doc ++ s; funs := fs; part := s
    | .error e => IO.eprintln s!"{c.name}: {e}"; return 1
    hdr := hdr ++ doc ++ dopen ++ c.proto ++ ";\n" ++ dclose ++ "/* the same, lane by lane: */\n"
    for L in c.lanes do
      let (open_, close) := match Vec.guard ((if c.is64 then 8 else 4) * L) with
        | some g => (s!"#ifdef {g}\n", "#endif\n")
        | none => ("", "")
      match emitOne c.name c.fma (c.vcode L) (nf.map (·.vcode L)) funs with
      | .ok (s, fs) =>
        src := src ++ s!"\n/* {c.name}, lane by lane on {L} lanes. */\n" ++ open_ ++ s ++ close
        funs := fs
        part := part ++ open_ ++ s ++ close
      | .error e => IO.eprintln s!"{c.name} (x{L}): {e}"; return 1
      hdr := hdr ++ open_ ++ dopen ++ c.vproto L ++ ";\n" ++ dclose ++ close
    hdr := hdr ++ "\n"
    parts := parts.push (c.name, part)
    if c.is64 then manifest64 := manifest64 ++ c.manifest ++ (if c.fma && nf.isNone then " fma" else " any") ++ "\n"
    else manifest := manifest ++ c.manifest ++ (if c.fma && nf.isNone then " fma" else " any") ++ "\n"
  hdr := hdr ++ "#endif\n"
  for (name, part) in parts do
    IO.FS.writeFile (System.FilePath.mk dir / "parts" / (name ++ ".c")) (calls funs part ++ part)
  IO.FS.writeFile (System.FilePath.mk dir / "parts" / "_prelude.c")
    (prelude ++ Vec.prelude ++ fmaMacro ++ Vec.headerTypes)
  IO.FS.writeFile (System.FilePath.mk dir / "mathri.c") src
  IO.FS.writeFile (System.FilePath.mk dir / "mathri.h") hdr
  IO.FS.writeFile (System.FilePath.mk dir / "manifest.txt") manifest
  IO.FS.writeFile (System.FilePath.mk dir / "manifest64.txt") manifest64
  IO.println s!"wrote {certified.length} function(s) to {dir}"
  return 0
