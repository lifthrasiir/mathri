/-
A check of the printers on `fail` (`Mathri.IR.Exp.fail`): a toy program of two binary64 arguments
that returns `x + y` unless `x < y`, where a cold function fails with the original arguments.
`tests/fail.sh` prints it (scalar and on 2 lanes) with a public name and runs it: the run must
report `mathri_toy_cr(…)` or `mathri_toy_cr_x2(…)` with the arguments and abort.

Usage: lake env lean --run tests/FailEmit.lean OUT.c (then compile OUT.c with `-I c` and
`c/shared/fail.c`)
-/
import Mathri.Emit.C
import Mathri.Emit.CVec

open Mathri.IR Mathri.Emit

/-- The cold step: fails on `[y, x]` (the original arguments) when `x < y`, else `x + y`. -/
def step : Exp [.f64, .f64] .f64 :=
  .ite (.lt64 (v# 1) (v# 0))
    (.fail (.tcons (v# 1) (.tcons (v# 0) .tnil)))
    (.add64 (v# 1) (v# 0))

/-- The program: `call step` on its arguments, through a function that cannot fail. -/
def toy : Fn2D where
  name := "mathri_impl_toy_cr"
  body := .call (ps := [.f64, .f64]) "toy_step" .cold step (.tcons (v# 1) (.tcons (v# 0) .tnil))

def main (args : List String) : IO UInt32 := do
  let some out := args.head? | IO.eprintln "usage: FailEmit.lean OUT.c"; return 2
  let s ← match fn2d toy with
    | .ok (p, fs) => do
      match Vec.fn2d 2 { toy with name := "mathri_impl_toy_cr" } fs with
      | .ok (q, _) => pure (p.helpers ++ p.defn ++ q.helpers ++ q.defn)
      | .error e => IO.eprintln e; return 1
    | .error e => IO.eprintln e; return 1
  -- a vector `fail` outside a cold function must be refused
  let bad : Fn2D := { name := "bad", body := step }
  if (Vec.fn2d 2 bad).toOption.isSome then IO.eprintln "a vector fail was printed"; return 1
  -- on the real headers of `c/` (compiled with `-I c`, linked with `c/shared/fail.c`)
  IO.FS.writeFile out ("#include \"internal.h\"\n" ++ s ++ "
double mathri_toy_cr(double x, double y) { return mathri_impl_toy_cr__n(\"mathri_toy_cr\", x, y); }
mathri_f64x2 mathri_toy_cr_x2(mathri_f64x2 x, mathri_f64x2 y) {
  return mathri_impl_toy_cr_x2__n(\"mathri_toy_cr_x2\", x, y);
}
#include <stdio.h>
#include <string.h>
int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], \"x2\")) {
    mathri_f64x2 a = {3.0, 1.0}, b = {2.0, 0x1.8p-3};
    mathri_f64x2 r = mathri_toy_cr_x2(a, b);
    printf(\"%a %a\\n\", r[0], r[1]);
    fflush(stdout); /* mathri_fail aborts, and abort does not flush */
    mathri_f64x2 c = {3.0, 4.0};
    r = mathri_toy_cr_x2(a, c);
  } else {
    printf(\"%a\\n\", mathri_toy_cr(3.0, 2.0));
    fflush(stdout); /* mathri_fail aborts, and abort does not flush */
    printf(\"%a\\n\", mathri_toy_cr(1.0, 0x1.8p+1));
  }
  return 0;
}
")
  return 0
