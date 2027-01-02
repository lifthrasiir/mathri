/-
The families `sincosf` and `sincos`: programs of two results (`Mathri.InFamily.sincos`).
-/
module

public import Mathri.Promise
public import Mathri.Promise.CRModeIn
public import Mathri.Special.Sincos.Spec

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri

def sincosf : InFamily IR.Fn1I where
  name := "sincosf"
  progs := .f32
  promise f := Spec32 f.run 0
  sincos := some (.p 0)
  doc := "for every finite binary32 x, .sin is within 1 ulp of sin(x) and .cos of cos(x), both finite;
   NaN and infinities give NaN in both; +-0 gives +-0 and 1."

def sincos : InFamily IR.Fn1DI where
  name := "sincos"
  progs := .f64
  promise f := Spec64 f.run 0
  sincos := some (.p 0)
  doc := "for every finite binary64 x, .sin is within 1 ulp of sin(x) and .cos of cos(x), both finite;
   NaN and infinities give NaN in both; +-0 gives +-0 and 1."

def sincosfCR : InFamily IR.Fn1I where
  name := "sincosf"
  progs := .f32
  promise f := Spec32CRM .nearest f.run
  sincos := some .cr
  doc := "for every finite binary32 x, .sin is sin(x) and .cos is cos(x) correctly rounded, in the caller's
   rounding mode; NaN and infinities give NaN in both; +-0 gives +-0 and 1."

def sincosCR : InFamily IR.Fn1DI where
  name := "sincos"
  progs := .f64
  promise f := Spec64CRM .nearest f.run
  sincos := some .cr
  doc := "for every finite binary64 x, .sin is sin(x) and .cos is cos(x) correctly rounded, in the caller's
   rounding mode; NaN and infinities give NaN in both; +-0 gives +-0 and 1."

/-- A program of `sincosCR` proved in every mode, `thm` its theorem. -/
def anySincos (fn : IR.Fn1DI) (thm : String) (h : ∀ m, Spec64CRM m (fn.runM m)) : CRModeIn where
  F := sincosCR
  onRun := Spec64CRM
  promise_iff f := by
    show Spec64CRM .nearest f.run ↔ Spec64CRM .nearest (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := thm
  anyMode := h
  theorem_ := thm

/-- A program of `sincosfCR` proved in every mode, `thm` its theorem. -/
def anySincosf (fn : IR.Fn1I) (thm : String) (h : ∀ m, Spec32CRM m (fn.runM m)) : CRModeIn where
  F := sincosfCR
  onRun := Spec32CRM
  promise_iff f := by
    show Spec32CRM .nearest f.run ↔ Spec32CRM .nearest (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := thm
  anyMode := h
  theorem_ := thm

/-- A program with FMA and one without. -/
def ofSincosf (c n : Certified32) : InImpl sincosf :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

def ofSincos (c n : Certified64) : InImpl sincos :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Special.Sincos
