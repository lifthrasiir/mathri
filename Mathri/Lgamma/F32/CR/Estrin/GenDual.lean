/-
`mathri_lgammaf_cr` with FMA (docs/lgamma.md): in round-to-nearest the 44 cells of
`Mathri.Lgamma.F32.CR.Estrin.Gen`, whose fused operations are right in that mode alone; in the other modes of
C the same cells without FMA (`Mathri.Lgamma.F32.CR.Estrin.NoFma`), right in all of them. The range of the
cells is tested first, and the ends have a path of their own (`Mathri.Lgamma.lgRimFn`). In the SPMD versions,
to nearest, the lanes out of the cells run that program one by one.
-/
module

public import Mathri.Lgamma.F32.CR.Estrin.Gen
public import Mathri.Lgamma.F32.CR.Estrin.NoFma
public import Mathri.Lgamma.F32.CR.Estrin.RimSpec
public import Mathri.Lgamma.F32.CR.Estrin.LanesFn

@[expose] public section

namespace Mathri.Lgamma.F32.CR.Estrin.GenDual

open Mathri.Lgamma Mathri.Tgamma Mathri.IR

/-- The program to nearest, without a test of the mode. -/
def rn : Fn1 :=
  poleRnFn (lgFast Data.T Data.U Data.Q) "lgammaf_cr_slow" CR.Gen.fn "mathri_lgammaf_cr"

/-- The cells, and every other input by the slow programs. -/
def cellsFn : Fn1 :=
  F32.dualFn "lgammaf_cr_main" rn
    ⟨"lgammaf_cr_main",
      .call (ps := [.f32]) (params := ["x"]) "lgammaf_cr_dir" .hot NoFma.fn.body (.tcons (v# 0) .tnil)⟩

/-- `mathri_lgammaf_cr`, with FMA. -/
def fn : Fn1 :=
  lgRimFn Data.U Data.Q CR.Exc.H CR.Exc.K CR.Exc.V cellsFn CR.Gen.fn
    "lgammaf_cr_main" "lgammaf_cr_slow" "mathri_lgammaf_cr"

theorem cellsFn_runM (m : Mode) : cellsFn.runM m = if m = .nearest then rn.run else NoFma.fn.runM m := by
  unfold cellsFn
  rw [F32.dualFn_runM]
  rfl

theorem cellsFn_spec (m : Mode) (hm : lgmCMode m) : LgammaSpec32RM m (cellsFn.runM m) := by
  rw [cellsFn_runM]
  split_ifs with h
  · subst h
    have := Gen.spec .nearest
    unfold Gen.fn lgEstFn at this
    rwa [poleFn_runM, ite_eq_left rfl] at this
  · exact NoFma.spec m hm

theorem rowOK : rimRowOK Data.T = true := by decide +kernel

/-- **`mathri_lgammaf_cr` with FMA is correctly rounded in the four rounding modes of C**, under
`Mathri.TMD.lgammaf_cell`. -/
theorem spec (m : Mode) (hm : lgmCMode m) : LgammaSpec32RM m (fn.runM m) :=
  lgRimFn_spec NoFma.ok rowOK Mathri.TMD.lgammaf_cell CR.Gen.hashOK (cellsFn_spec m hm) (CR.Gen.spec m) _ _ _

/-- `mathri_lgammaf_cr` with FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLgammafCR where
  fn := fn
  theorem_ := "Mathri.Lgamma.F32.CR.Estrin.GenDual.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ spec .nearest (Or.inl rfl)

/-- The cells to nearest, and every other input by `fn`. -/
def lanesRn : Fn1 := poleOneFn (lgFast Data.T Data.U Data.Q) "lgammaf_cr_lane" fn "lgammaf_cr_main"

/-- `mathri_lgammaf_cr` with FMA, the program of the SPMD versions. -/
def lanesFn : Fn1 :=
  F32.dualFn "mathri_lgammaf_cr" lanesRn
    ⟨"mathri_lgammaf_cr",
      .call (ps := [.f32]) (params := ["x"]) "lgammaf_cr_dir" .hot NoFma.fn.body (.tcons (v# 0) .tnil)⟩

/-- **The SPMD versions' program** is correctly rounded in the four rounding modes of C as well. -/
theorem lanesSpec (m : Mode) (hm : lgmCMode m) : LgammaSpec32RM m (lanesFn.runM m) := by
  have e : lanesFn.runM m = if m = .nearest then lanesRn.run else NoFma.fn.runM m := by
    unfold lanesFn
    rw [F32.dualFn_runM]
    rfl
  rw [e]
  split_ifs with h
  · subst h
    have hp := cellsFn_spec .nearest hm
    rw [cellsFn_runM, ite_eq_left rfl] at hp
    have hg := spec .nearest hm
    rw [show fn.runM .nearest = fn.run from funext fn.runM_nearest] at hg
    refine lgammaSpec32RM_pick hp hg fun x => ?_
    unfold lanesRn rn
    rw [lgOneFn_run, lgEstFn_run]
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  · exact NoFma.spec m hm

/-- `lanesFn` in round-to-nearest, as the family promises. -/
def lanes : CertifiedLgammafCR where
  fn := lanesFn
  theorem_ := "Mathri.Lgamma.F32.CR.Estrin.GenDual.lanes"
  sound := (funext lanesFn.runM_nearest : lanesFn.runM .nearest = lanesFn.run) ▸ lanesSpec .nearest (Or.inl rfl)

end Mathri.Lgamma.F32.CR.Estrin.GenDual
