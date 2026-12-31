/-
`mathri_exp2f_p0_dir_scalar` uses the same kernel and cutoffs as the vector fallback.
The scalar edge path shares the narrowing operation between tiny inputs and both finite ends.
-/
module

public import Mathri.Exp2.F32.P0.GenDir
public import Mathri.Exp2.F32.P16.NoFma
public import Mathri.Exp2.F32.P20.Gen
public import Mathri.Exp2.F32.P0.NoFma

@[expose] public section

namespace Mathri.Exp2.F32.P0.GenDirScalar

open Mathri.IR

/-- The FMA-free fallback of the scalar programs. -/
def dirFn : Fn1 := GenDir.work true "mathri_exp2f_p0_dir_scalar"

theorem spec (m : Mode) : Exp2Spec32 (dirFn.runM m) 0 :=
  GenDir.work_spec m _ _

def noFma : CertifiedExp2f where
  fn := dirFn
  p := 0
  theorem_ := "Mathri.Exp2.F32.P0.GenDirScalar.noFma"
  sound := exp2Spec32_rn (spec .nearest)

theorem noFma_any (m : Mode) : Exp2Spec32 (noFma.fn.runM m) 0 := spec m

/-! The scalar `p16` and `p20`: the programs of the SPMD versions under other names, so that
scalar code can take `noFma` outside round-to-nearest. -/

def p0 : CertifiedExp2f where
  fn := { P0.NoFma.certified.fn with name := "mathri_exp2f_p0_scalar" }
  p := P0.NoFma.certified.p
  theorem_ := P0.NoFma.certified.theorem_
  sound := P0.NoFma.certified.sound

def p16 : CertifiedExp2f where
  fn := { P16.NoFma.certified.fn with name := "mathri_exp2f_p16_scalar" }
  p := P16.NoFma.certified.p
  theorem_ := P16.NoFma.certified.theorem_
  sound := P16.NoFma.certified.sound

def p20 : CertifiedExp2f where
  fn := { P20.Gen.p20NoFma.fn with name := "mathri_exp2f_p20_scalar" }
  p := P20.Gen.p20NoFma.p
  theorem_ := P20.Gen.p20NoFma.theorem_
  sound := P20.Gen.p20NoFma.sound

end Mathri.Exp2.F32.P0.GenDirScalar
