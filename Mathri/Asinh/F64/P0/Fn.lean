/-
The faithful binary64 `asinh`, `acosh` and `atanh` (`p0`) on the kernels of the fast paths of the
correctly rounded ones (`Mathri.Asinh.F64.Near`), without their rounding test:

    asinh:  2^-26 ≤ |x| < 2^1000:  h + l ≈ log(X + T),    X + T ≈ |x| + √(1 + x²);  RN(h + l), the sign of x
    acosh:  1 < x < 2^1000:        h + l ≈ log(X + T),    X + T ≈ x + √(x² - 1);    RN(h + l)
    atanh:  2^-26 ≤ |x| < 1:       h + l ≈ log(X + T)/2,  X + T ≈ (1 + x)/(1 - x);  RN(h + l)

and elsewhere a whole faithful program, called cold: the special and tiny inputs, the ends of the range.
No axiom. The programs need FMA.
-/
module

public import Mathri.Asinh.F64.Near
public import Mathri.Asinh.Spec
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log FloatLib.Floats

/-- `asinh`, `g` its slow path, printed as the cold function `cold`. -/
def asinhNearFn (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, knIR asDomIR asArgIR (lfNearIR knP (knSgnIR (.add64 (v# 2) (v# 0)) (v# 15)))
    (g.cold cold (v# 0))⟩

/-- `acosh`. -/
def acoshNearFn (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, knIR acDomIR acXIR (lfNearIR knP (.add64 (v# 2) (v# 0))) (g.cold cold (v# 0))⟩

/-- `atanh`. -/
def atanhNearFn (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, knIR atDomIR atXIR (ahNearIR ahnP (.add64 (v# 2) (v# 0))) (g.cold cold (v# 0))⟩

theorem asinhNearFn_run (g : Fn1D) (cold name : String) (x : Binary64) :
    (asinhNearFn g cold name).run x = if asDom x = true then
      a64Sgn (lfH knP (asX (asAbs x)).1 + lfT knP (asX (asAbs x)).1 (asX (asAbs x)).2) x
      else g.run x := by
  have hd : asDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = asDom x := by
    simp only [asDomIR, Exp.evalP, Env.get]; rfl
  unfold asinhNearFn Fn1D.run Exp.eval
  refine (knIR_eval hd (asArgIR_eval x)).trans ?_
  obtain ⟨a, d, lo, s, kf, v, iw, kk, u, ix, h⟩ := lfNearIR_eval (Γ := [.f64]) knP
    (knSgnIR (.add64 (v# 2) (v# 0)) (v# 15)) (asX (asAbs x)).1 (asX (asAbs x)).2 (.cons x .nil)
    (fun w => ExecFloat.Binary.ofNatBits w)
  rw [h, Fn1D.cold_eval]
  simp only [knSgnIR, Exp.evalP, Env.get]
  rfl

theorem acoshNearFn_run (g : Fn1D) (cold name : String) (x : Binary64) :
    (acoshNearFn g cold name).run x = if acDom x = true then
      lfH knP (acX x).1 + lfT knP (acX x).1 (acX x).2 else g.run x := by
  have hd : acDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = acDom x := by
    simp only [acDomIR, Exp.evalP, Env.get]; rfl
  unfold acoshNearFn Fn1D.run Exp.eval
  refine (knIR_eval hd (acXIR_eval x _ _)).trans ?_
  obtain ⟨a, d, lo, s, kf, v, iw, kk, u, ix, h⟩ := lfNearIR_eval (Γ := [.f64]) knP
    (.add64 (v# 2) (v# 0)) (acX x).1 (acX x).2 (.cons x .nil) (fun w => ExecFloat.Binary.ofNatBits w)
  rw [h, Fn1D.cold_eval]
  simp only [Exp.evalP, Env.get]
  rfl

theorem atanhNearFn_run (g : Fn1D) (cold name : String) (x : Binary64) :
    (atanhNearFn g cold name).run x = if atDom x = true then
      ahH ahnP (atX x).1 + ahT ahnP (atX x).1 (atX x).2 else g.run x := by
  have hd : atDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = atDom x := by
    simp only [atDomIR, Exp.evalP, Env.get]; rfl
  unfold atanhNearFn Fn1D.run Exp.eval
  refine (knIR_eval hd (atXIR_eval x _ _)).trans ?_
  obtain ⟨a, d, lo, s, kf, v, iw, kk, u, ix, h⟩ := ahNearIR_eval (Γ := [.f64]) ahnP
    (.add64 (v# 2) (v# 0)) (atX x).1 (atX x).2 (.cons x .nil) (fun w => ExecFloat.Binary.ofNatBits w)
  rw [h, Fn1D.cold_eval]
  simp only [Exp.evalP, Env.get]
  rfl

/-- **`asinh` is faithful**, around a faithful slow path. -/
theorem asinhNearFn_spec {g : Fn1D} (hg : AsinhSpec64 g.run 0) (cold name : String) :
    AsinhSpec64 (asinhNearFn g cold name).run 0 := by
  have hr := asinhNearFn_run g cold name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ asDom x = true → (asinhNearFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : asDom x = true
    · rw [hr, ite_eq_left hd]
      have hn := (asDom_spec hd).2.1
      obtain ⟨f, h⟩ := (asinh_knear hd).faithful
      rw [(sp64_abs hx hn).2.2.2] at h
      exact sp64_odd Real.arsinh_neg hx hn f h
    · rw [off x hd]; exact hs x hx
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => not_fin_nan hx (asDom_spec h).1)]; exact e3 x hx
  · rw [off x (fun h => by
      have := (asDom_spec h).2.2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

/-- **`acosh` is faithful**, around a faithful slow path. -/
theorem acoshNearFn_spec {g : Fn1D} (hg : AcoshSpec64 g.run 0) (cold name : String) :
    AcoshSpec64 (acoshNearFn g cold name).run 0 := by
  have hr := acoshNearFn_run g cold name
  obtain ⟨hs, e1, e2⟩ := hg
  have off : ∀ x, ¬ acDom x = true → (acoshNearFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, fun x hx hi => ?_⟩
  · by_cases hd : acDom x = true
    · rw [hr, ite_eq_left hd, zpow_zero, one_mul]; exact (acosh_knear hd).faithful
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off x (fun h => hx ⟨(acDom_spec h).1, le_trans (by norm_num) (acDom_spec h).2.1⟩)]
    exact e2 x hx hi

/-- **`atanh` is faithful**, around a faithful slow path. -/
theorem atanhNearFn_spec {g : Fn1D} (hg : AtanhSpec64 g.run 0) (cold name : String) :
    AtanhSpec64 (atanhNearFn g cold name).run 0 := by
  have hr := atanhNearFn_run g cold name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ atDom x = true → (atanhNearFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : atDom x = true
    · rw [hr, ite_eq_left hd, zpow_zero, one_mul]; exact (atanh_knear hd).faithful
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => hx ⟨(atDom_spec h).1, (atDom_spec h).2.2.trans (by norm_num)⟩)]
    exact e3 x hx
  · rw [off x (fun h => by
      have := (atDom_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

end Mathri.Asinh
