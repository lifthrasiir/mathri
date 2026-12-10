import Lake
open Lake DSL

package mathri where
  leanOptions := #[⟨`autoImplicit, false⟩]

require floatlib from git
  "https://github.com/lean-dojo/FloatLib.git" @ "cae852a3ad458573386ec4574c0a46960fb5ac30"

@[default_target]
lean_lib Mathri

/-- The proofs of axioms too costly for the default build (see `MathriTMD.lean`). -/
lean_lib MathriTMD where
  roots := #[`MathriTMD]
