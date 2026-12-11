import Lake
open Lake DSL

/-- `lake -K leanThreads=N build …` runs each `lean` on N threads (`tools/buildpar.py --jobs`).
Weak arguments are not part of the trace: a change of N rebuilds nothing. -/
package mathri where
  leanOptions := #[⟨`autoImplicit, false⟩]
  weakLeanArgs := match get_config? leanThreads with
    | some n => #["-j", n]
    | none => #[]

require floatlib from git
  "https://github.com/lean-dojo/FloatLib.git" @ "cae852a3ad458573386ec4574c0a46960fb5ac30"

@[default_target]
lean_lib Mathri

/-- The proofs of axioms too costly for the default build (see `MathriTMD.lean`). -/
lean_lib MathriTMD where
  roots := #[`MathriTMD]

/-! Native programs: `lean --run` would interpret the building of every certified program, which
takes a quarter of an hour each time (the C printer and the differential tests); compiled, a few
minutes. The first build compiles the imported modules of Mathlib and FloatLib to C once. -/

/-- The C printer: `.lake/build/bin/mathri-emit DIR`. -/
lean_exe «mathri-emit» where
  root := `MathriEmit

/-- FloatLib's semantics of the binary32 functions, for the differential test (`tools/check_c.py`). -/
lean_exe «diff-eval» where
  root := `tests.DiffEval

/-- As `diff-eval`, binary64 (`tools/check_c64.py`). -/
lean_exe «diff-eval64» where
  root := `tests.DiffEval64

/-- As `diff-eval`, the functions of two arguments (`tools/checklib.py`). -/
lean_exe «diff-eval2» where
  root := `tests.DiffEval2
