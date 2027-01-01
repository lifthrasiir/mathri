/-
`mathri_digammaf_p0` (docs/digamma.md): `ψ(x)` in binary32 within an ulp at every finite `x` but the poles, with no
axiom: the fast kernel (`Mathri.Special.Digamma.F32.P0.Ker`), and next to the zeros the binary64 program, with FMA (`p0`) or without
(`p0NoFma`). Outside round-to-nearest they first try `anyFn` in the caller's mode (`altP0`, `altP0NoFma`).
-/
module

public import Mathri.Special.Digamma.F32.P0.Fast
public import Mathri.Special.Digamma.F64.P0A.Gen

@[expose] public section

namespace Mathri.Special.Digamma.F32.P0.Gen

open Mathri.Special.Digamma.F64.P0A.Gen (tabs tabs_ok)

/-- Within one ulp. -/
def p0 : Certified32 where
  fn := Fast.fastFn true tabs "mathri_digammaf_p0"
  p := 0
  theorem_ := "Mathri.Special.Digamma.F32.P0.Gen.p0"
  sound := Fast.fastFn_spec true tabs_ok _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified32 where
  fn := Fast.fastFn false tabs "mathri_digammaf_p0"
  p := 0
  theorem_ := "Mathri.Special.Digamma.F32.P0.Gen.p0NoFma"
  sound := Fast.fastFn_spec false tabs_ok _

/-- The entry of the directed modes for the program `c`. -/
def altOf (c : Certified32) (hc : c.p = 0) (thm : String) : TryModeN where
  F := digammaf
  onRun f _ := fun
    | .cr => False
    | .p n => Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofDigammaf c
  alt := Fast.anyFn
  anyMode m _ := by
    change Spec32 (fun x => Kind.runTryN .f32 c.fn Fast.anyFn m x) c.p
    rw [hc]; exact Fast.anyFn_spec c hc m
  theorem_ := thm

def altP0 : TryModeN := altOf p0 rfl "Mathri.Special.Digamma.F32.P0.Gen.altP0"

def altP0NoFma : TryModeN := altOf p0NoFma rfl "Mathri.Special.Digamma.F32.P0.Gen.altP0NoFma"

end Mathri.Special.Digamma.F32.P0.Gen
