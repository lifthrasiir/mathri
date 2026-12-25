/-
The faithful binary64 `asinh`, `acosh` and `atanh` (`p0`) on the kernels of the fast paths of the
correctly rounded ones (`Mathri.Asinh.F64.Near`), without their rounding test:

    asinh:  2^-26 ≤ |x| < 2^1022:  h + l ≈ log(X + T),    X + T ≈ |x| + √(1 + x²);  RN(h + l), the sign of x
    acosh:  1 < x < 2^1022:        h + l ≈ log(X + T),    X + T ≈ x + √(x² - 1);    RN(h + l)
    atanh:  2^-26 ≤ |x| < 1:       h + l ≈ log(X + T)/2,  X + T ≈ (1 + x)/(1 - x);  RN(h + l)

and elsewhere another faithful program, in line. `asinhTinyNearFn` is `asinh` with `x` itself below `2^-26`.
No axiom. The programs need FMA.
-/
module

public import Mathri.Asinh.F64.Near
public import Mathri.Asinh.Spec
public import Mathri.Asinh.F64.Tiny
import Mathri.F64.Bits
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log FloatLib.Floats

/-- `asinh`, `g` elsewhere, in line. -/
def asinhNearFn (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, knIR asDomIR asArgIR (lfNearIR knP (knSgnIR (.add64 (v# 2) (v# 0)) (v# 15)))
    g.body⟩

/-- `asinh` with `x` itself below `2^-26`: then the test of the fast path is that of its upper end. -/
def asinhTinyNearFn (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite (.expect (tinyIR wT26) false) (.flag .underflow (v# 0) (v# 0))
    (knIR (tinyIR 0x7fd0000000000000#64) asArgIR (lfNearIR knP (knSgnIR (.add64 (v# 2) (v# 0)) (v# 15))) g.body)⟩

/-- `acosh`. -/
def acoshNearFn (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, knIR acDomIR acXIR (lfNearIR knP (.add64 (v# 2) (v# 0))) g.body⟩

/-- `atanh`. -/
def atanhNearFn (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, knIR atDomIR atXIR (ahNearIR ahnP (.add64 (v# 2) (v# 0))) g.body⟩

theorem asinhNearFn_run (g : Fn1D) (name : String) (x : Binary64) :
    (asinhNearFn g name).run x = if asDom x = true then
      a64Sgn (lfH knP (asX (asAbs x)).1 + lfT knP (asX (asAbs x)).1 (asX (asAbs x)).2) x
      else g.run x := by
  have hd : asDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = asDom x := by
    simp only [asDomIR, Exp.evalP, Env.get]; rfl
  unfold asinhNearFn Fn1D.run Exp.eval
  refine (knIR_eval hd (asArgIR_eval x)).trans ?_
  obtain ⟨a, d, lo, s, kf, v, iw, kk, u, ix, h⟩ := lfNearIR_eval (Γ := [.f64]) knP
    (knSgnIR (.add64 (v# 2) (v# 0)) (v# 15)) (asX (asAbs x)).1 (asX (asAbs x)).2 (.cons x .nil)
    (fun w => ExecFloat.Binary.ofNatBits w)
  rw [h, body_eval]
  simp only [knSgnIR, Exp.evalP, Env.get]
  rfl

theorem acoshNearFn_run (g : Fn1D) (name : String) (x : Binary64) :
    (acoshNearFn g name).run x = if acDom x = true then
      lfH knP (acX x).1 + lfT knP (acX x).1 (acX x).2 else g.run x := by
  have hd : acDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = acDom x := by
    simp only [acDomIR, Exp.evalP, Env.get]; rfl
  unfold acoshNearFn Fn1D.run Exp.eval
  refine (knIR_eval hd (acXIR_eval x _ _)).trans ?_
  obtain ⟨a, d, lo, s, kf, v, iw, kk, u, ix, h⟩ := lfNearIR_eval (Γ := [.f64]) knP
    (.add64 (v# 2) (v# 0)) (acX x).1 (acX x).2 (.cons x .nil) (fun w => ExecFloat.Binary.ofNatBits w)
  rw [h, body_eval]
  simp only [Exp.evalP, Env.get]

theorem atanhNearFn_run (g : Fn1D) (name : String) (x : Binary64) :
    (atanhNearFn g name).run x = if atDom x = true then
      ahH ahnP (atX x).1 + ahT ahnP (atX x).1 (atX x).2 else g.run x := by
  have hd : atDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = atDom x := by
    simp only [atDomIR, Exp.evalP, Env.get]; rfl
  unfold atanhNearFn Fn1D.run Exp.eval
  refine (knIR_eval hd (atXIR_eval x _ _)).trans ?_
  obtain ⟨a, d, lo, s, kf, v, iw, kk, u, ix, h⟩ := ahNearIR_eval (Γ := [.f64]) ahnP
    (.add64 (v# 2) (v# 0)) (atX x).1 (atX x).2 (.cons x .nil) (fun w => ExecFloat.Binary.ofNatBits w)
  rw [h, body_eval]
  simp only [Exp.evalP, Env.get]

/-- **`asinh` is faithful**, around a faithful slow path. -/
theorem asinhNearFn_spec {g : Fn1D} (hg : AsinhSpec64 g.run 0) (name : String) :
    AsinhSpec64 (asinhNearFn g name).run 0 := by
  have hr := asinhNearFn_run g name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ asDom x = true → (asinhNearFn g name).run x = g.run x := fun x h => by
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

theorem asinhTinyNearFn_run (g : Fn1D) (name : String) (x : Binary64) :
    (asinhTinyNearFn g name).run x = (tinyFn wT26 (asinhNearFn g "") name).run x := by
  unfold asinhTinyNearFn tinyFn asinhNearFn Fn1D.run Exp.eval
  refine (expect_evalP (tinyIR_eval wT26 x)).trans (Eq.trans ?_ (expect_evalP (tinyIR_eval wT26 x)).symm)
  by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT26.toNat
  · rw [ite_eq_left (by simpa using h), ite_eq_left (by simpa using h)]
  · rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h)]
    have hd : asDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = asDom x := by
      simp only [asDomIR, Exp.evalP, Env.get]; rfl
    refine (expect_evalP (tinyIR_eval _ x)).trans (Eq.trans ?_ (expect_evalP hd).symm)
    congr 2
    have hw := toNatBits_lt64 x
    have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [show wT26.toNat = 0x3e50000000000000 from rfl] at h
    unfold asDom
    rw [BitVec.toNat_sub, ha, show (0x3e50000000000000#64).toNat = 0x3e50000000000000 from rfl,
      show (0x4180000000000000#64).toNat = 0x4180000000000000 from rfl,
      show (0x7fd0000000000000#64).toNat = 0x7fd0000000000000 from rfl]
    rw [decide_eq_decide]
    omega

/-- **`asinh` is faithful** with `x` itself below `2^-26`. -/
theorem asinhTinyNearFn_spec {g : Fn1D} (hg : AsinhSpec64 g.run 0) (name : String) :
    AsinhSpec64 (asinhTinyNearFn g name).run 0 := by
  rw [show (asinhTinyNearFn g name).run = _ from funext (asinhTinyNearFn_run g name)]
  exact tiny26_asinh le_rfl (asinhNearFn_spec hg _) _

/-- **`acosh` is faithful**, around a faithful slow path. -/
theorem acoshNearFn_spec {g : Fn1D} (hg : AcoshSpec64 g.run 0) (name : String) :
    AcoshSpec64 (acoshNearFn g name).run 0 := by
  have hr := acoshNearFn_run g name
  obtain ⟨hs, e1, e2⟩ := hg
  have off : ∀ x, ¬ acDom x = true → (acoshNearFn g name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, fun x hx hi => ?_⟩
  · by_cases hd : acDom x = true
    · rw [hr, ite_eq_left hd, zpow_zero, one_mul]; exact (acosh_knear hd).faithful
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off x (fun h => hx ⟨(acDom_spec h).1, le_trans (by norm_num) (acDom_spec h).2.1⟩)]
    exact e2 x hx hi

/-- **`atanh` is faithful**, around a faithful slow path. -/
theorem atanhNearFn_spec {g : Fn1D} (hg : AtanhSpec64 g.run 0) (name : String) :
    AtanhSpec64 (atanhNearFn g name).run 0 := by
  have hr := atanhNearFn_run g name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ atDom x = true → (atanhNearFn g name).run x = g.run x := fun x h => by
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
