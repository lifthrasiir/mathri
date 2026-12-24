/-
`mathri_hypot_cr`, the binary64 `hypot` correctly rounded with no axiom: with FMA, the fast path of
`Mathri.Hypot.F64.CR.FastN` (`Mathri.Hypot.F64.nFastFn_spec`); without (`crNoFma`), that of
`Mathri.Hypot.F64.CR.Fast`. Both fall back on the program of `Mathri.Hypot.F64.CR.Fn`, whose
midpoint test settles every hard case exactly, so no table-maker's-dilemma axiom is needed.
-/
module

public import Mathri.Hypot.F64.CR.Fast
public import Mathri.Hypot.F64.CR.FastNSpec

@[expose] public section

namespace Mathri.Hypot.F64.CR.Gen

open Mathri.Hypot Mathri.Hypot.F64

/-- Correctly rounded. -/
def certified : CertifiedHypotCR where
  fn := nFastFn
  theorem_ := "Mathri.Hypot.F64.nFastFn_spec"
  sound := nFastFn_spec

/-- The FMA-free variant: the errors of the squares by Dekker's square. -/
def crNoFma : CertifiedHypotCR where
  fn := crFastFn true "mathri_hypot_cr"
  theorem_ := "Mathri.Hypot.F64.crFastFn_spec"
  sound := crFastFn_spec true _

end Mathri.Hypot.F64.CR.Gen
