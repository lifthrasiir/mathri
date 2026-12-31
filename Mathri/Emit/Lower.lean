/-
What the scalar printer (`Mathri.Emit.C`) prints of a program: the program itself, with the operations
the C should perform in a particular way in place of the expressions that mean them (`Mathri.IR.Prims`).
Every rewriting is proved to keep the meaning in every rounding mode, and the inputs on which the
program fails (`lower_same`), so nothing here is trusted; the printer writes one C form for each node.

The passes, in order:

* `phRule`: the Payne-Hanek reduction of the binary64 trigonometric functions on 64-bit words;
* `eqRule`: the tests for equality and for zero that word programs write with `<`;
* `nameRule`, `inlineHook`: a comparison bound to a variable is written where the variable is used,
  its operands named, so that each select compares its operands;
* `pickHook`: two selects where a choice between two choices on one condition would take three;
* `mergeRule`: in the body of a cold function, one branch for neighbouring choices on a condition;
* `selectHook`: selects for choices between cheap arms, branches for the others, neither for a choice
  that the branches around it decide; the low bits of a word;
* `absHook`: the word of a variable that is `|x|`, from the word of `x`;
* `signRule`, `lowRule`: signs moved in a float register, masks without wide constants;
* `rows`: the entries of a table's row, each read from the start of the row.

The vector printer (`Mathri.Emit.CVec`) applies `phVecRule` for Payne–Hanek before `rows`.
-/
module

public import Mathri.Emit.Lower.Choose
public import Mathri.Emit.Lower.PayneHanek
public import Mathri.Emit.Lower.Rows
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Emit.Lower

open Mathri.IR

/-- A program as the scalar printer prints it; `cold`: the body of a slow path. The functions it calls are
lowered when they are printed. -/
def lower {Γ : List Ty} {t : Ty} (e : Exp Γ t) (cold : Bool := false) : Exp Γ t :=
  let e := ((e.bottomUp phRule cold).bottomUp eqRule cold).bottomUp nameRule cold
  let e := walk pickHook .empty (walk inlineHook .empty e)
  let e := walk absHook .empty (walk selectHook .empty (e.bottomUp mergeRule cold))
  rows false ((e.bottomUp signRule cold).bottomUp lowRule cold)

/-- **Lowering keeps the meaning**: the same value in every rounding mode, and the same failures. -/
theorem lower_same {Γ : List Ty} {t : Ty} (e : Exp Γ t) (cold : Bool) : (lower e cold).Same e :=
  (rows_same _ _).trans <|
  (Exp.bottomUp_same lowRule_good _ _).trans <|
  (Exp.bottomUp_same signRule_good _ _).trans <|
  (walk_same absHook_sound _).trans <|
  (walk_same selectHook_sound _).trans <|
  (Exp.bottomUp_same mergeRule_good _ _).trans <|
  (walk_same pickHook_sound _).trans <|
  (walk_same inlineHook_sound _).trans <|
  (Exp.bottomUp_same nameRule_good _ _).trans <|
  (Exp.bottomUp_same eqRule_good _ _).trans <|
  Exp.bottomUp_same phRule_good _ _

/-- The vector printer uses widening multiplies for the Payne–Hanek product. -/
def vector {Γ : List Ty} {t : Ty} (e : Exp Γ t) : Exp Γ t :=
  rows true (e.bottomUp phVecRule false)

/-- Vector lowering also keeps the value and the failures in every mode. -/
theorem vector_same {Γ : List Ty} {t : Ty} (e : Exp Γ t) : (vector e).Same e :=
  (rows_same _ _).trans (Exp.bottomUp_same phVecRule_good _ _)

end Mathri.Emit.Lower
