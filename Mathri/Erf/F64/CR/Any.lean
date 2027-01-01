/-
The modes other than round-to-nearest of `mathri_erf_cr` with FMA (docs/erf.md): `Mathri.Erf.erfAnyDirFn`, which
does not change the mode, and behind it the program of every mode (`Mathri.Erf.F64.CR.GenFma`), for the inputs
that it leaves undecided and those below `2^-950`. In round-to-nearest `mathri_erf_cr` stays
`Mathri.Erf.erfRowLinFn`.
-/
module

public import Mathri.Erf.F64.AnyMode.Fn
public import Mathri.Erf.F64.AnyMode.NoFma.Err
public import Mathri.Erf.F64.CR.Trivial
import Mathri.Erf.F64.AnyMode.Spec

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Numerics (erf)

/-- `erfRowLinFn`, with `d` in the modes other than round-to-nearest. -/
def erfRowDirFn (f : Bool) (T : List (BitVec 64)) (cold far dir : String) (g d : Fn1D) (name : String) : Fn1D :=
  rowRn name dir ((erfRowIR f T g cold far).quickLin erfLin .zero) d

/-- The directed modes. -/
def erfDirFn (T : List (BitVec 64)) (cold : String) (g : Fn1D) : Fn1D := erfAnyDirFn T g cold "mathri_erf_cr_dir"

theorem erfRowDir_spec (f : Bool) {T : List (BitVec 64)} (h : ErfRowOK T) {g : Fn1D} (hg : ErfSpec64CR g.run)
    (cold far dir : String) (d : Fn1D) (name : String) : ErfSpec64CR (erfRowDirFn f T cold far dir g d name).run :=
  erfRowLin_spec f h hg cold far name

theorem erfRowDir_isRound (f : Bool) {T : List (BitVec 64)} (h : ErfRowOK T) (hT : NfRowsOK true T) {g : Fn1D}
    (hg : ∀ (m : Mode) {x : Binary64}, Fin64 x → erf (val x) ≠ 0 → IsRound m (erf (val x)) (g.runM m x))
    (cold far dir name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : erf (val x) ≠ 0) :
    IsRound m (erf (val x)) ((erfRowDirFn f T cold far dir g (erfDirFn T cold g) name).runM m x) := by
  by_cases hm : m = .nearest
  · have old := erfRowLin_isRound f h hg cold far name m hx h0
    subst hm
    rw [Fn1D.runM_nearest] at old ⊢
    exact old
  · unfold erfRowDirFn
    rw [rowRn_runM name dir hm]
    exact erfAnyDirFn_isRound hT (hg m hx h0)

theorem erfRowDirFn_noFail (f : Bool) (T : List (BitVec 64)) (cold far dir : String) {g : Fn1D} (d : Fn1D)
    (name : String) (hg : ∀ x, g.fails x = false) (x : Binary64) :
    (erfRowDirFn f T cold far dir g d name).fails x = false := by
  have h := erfRowFn_noFail f T cold far name hg x
  unfold Fn1D.fails erfRowFn rowRn at h
  unfold Fn1D.fails erfRowDirFn rowRn
  simp only [Exp.failsP, Exp.evalP, Bool.false_or, ite_true] at h ⊢
  exact quickLin_failsP _ _ _ _ _ h

end Mathri.Erf
