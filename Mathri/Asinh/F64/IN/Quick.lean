/-
The binary64 `asinh_in`, `acosh_in` and `atanh_in` with a fast path: the kernels of the fast paths of the
correctly rounded functions (`Mathri.Asinh.F64.Near`) and the neighbour test (`Mathri.Log.KNear.nbr`).

    h, l, e                       h + l within e of f(|x|); for asinh, h and l take the sign of x
    w = half a unit of h's binade - e
    lo = h + (l - w);  hi = h + (l + w)
    [lo, hi] if they are adjacent in one binade, else slow(x)

`slow` is a whole interval program, called cold, on about 0.1% of the inputs and outside the domain of the
fast path, except for the tiny inputs of `asinh` and `atanh`, whose ends (`TinyIn`) are in line. The fast path needs no axiom. The programs need FMA.
-/
module

public import Mathri.Asinh.F64.Near
public import Mathri.Asinh.F64.IN.Promise
public import Mathri.Asinh.F64.Tiny
public import Mathri.F64.EndsSIR

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log FloatLib.Floats

/-- `h` and `l` with the sign of `x`, on what the kernel gives. -/
def asInEndIR (cE : Nat) (slow : Fn1DI) (cold : String) : Exp (KnCtx [.f64]) (.tup [.f64, .f64]) :=
  -- e: [l, v2, h, …, x]
  .note (.rem "h and l with the sign of x, and the width e of what they may be off by") <|
  .let_ "e" (kwIR cE (v# 1) (v# 2))
  -- h': [e, l, v2, h, …, x]
  (.let_ "hp" (knSgnIR (v# 3) (v# 16))
  -- l': [h', e, l, v2, h, …, x]
  (.let_ "lp" (knSgnIR (v# 2) (v# 17))
    (kendsIR (slow.cold cold (v# 21)))))

/-- `h` and `l` as they are. -/
def knInEndIR (cE : Nat) (slow : Fn1DI) (cold : String) : Exp (KnCtx [.f64]) (.tup [.f64, .f64]) :=
  .let_ "e" (kwIR cE (v# 1) (v# 2)) (.let_ "h" (v# 3) (.let_ "l" (v# 2) (kendsIR (slow.cold cold (v# 21)))))

/-- What `asinh_in` does off the domain of the fast path: for `|x| < 2^-26` the ends of `x` and of
the step toward zero, in line, else the call. -/
def asInOffIR (g : Fn1DI) (cold : String) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "|x| < 2^-26: asinh(x) is between x and the next binary64 toward zero") <|
  .ite (tinyIR wT26) (.let_ "umx" (.bits64 (.neg64 (v# 0))) endsSIR) (g.cold cold (v# 0))

/-- What `atanh_in` does there: for `|x| < 2^-27` the ends of `x` and of the step away from zero. -/
def atInOffIR (g : Fn1DI) (cold : String) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "|x| < 2^-27: atanh(x) is between x and the next binary64 away from zero") <|
  .ite (tinyIR wT27) (.let_ "ux" (.bits64 (v# 0)) endsSIR) (g.cold cold (v# 0))

/-- `asinh_in`, `g` its slow path, printed as the cold function `cold`. -/
def asinhQInFn (g : Fn1DI) (cold name : String) : Fn1DI :=
  ⟨name, knIR asDomIR asArgIR (lfNearIR knP (asInEndIR knP.cE g cold)) (asInOffIR g cold)⟩

/-- `acosh_in`. -/
def acoshQInFn (g : Fn1DI) (cold name : String) : Fn1DI :=
  ⟨name, knIR acDomIR acXIR (lfNearIR knP (knInEndIR knP.cE g cold)) (g.cold cold (v# 0))⟩

/-- `atanh_in`. -/
def atanhQInFn (g : Fn1DI) (cold name : String) : Fn1DI :=
  ⟨name, knIR atDomIR atXIR (ahNearIR ahnP (knInEndIR (ahWord 2 ahnP.cE) g cold)) (atInOffIR g cold)⟩

private theorem run_of_eval {f : Fn1DI} {x : Binary64} {z : Binary64 × Binary64}
    (h : f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (z.1, z.2, ())) :
    f.run x = z := by
  unfold Fn1DI.run Exp.eval
  rw [h]

private theorem cold_pair (g : Fn1DI) (cold : String) {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ) (x : Binary64)
    (hy : y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = x) :
    (g.cold cold y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = ((g.run x).1, (g.run x).2, ()) := by
  subst hy; rfl

private theorem knSgn_eval {Γ : List Ty} (r y : Exp Γ .f64) (ρ : Env Γ) (pool : Nat → Binary32) :
    (knSgnIR r y).evalP pool ρ = a64Sgn (r.evalP pool ρ) (y.evalP pool ρ) := rfl

private theorem kw_eval {Γ : List Ty} (cE : Nat) (v2 h : Exp Γ .f64) (ρ : Env Γ) (pool : Nat → Binary32) :
    (kwIR cE v2 h).evalP pool ρ =
      ExecFloat.Binary.fma (v2.evalP pool ρ) (d64 cE) (lfAbs (h.evalP pool ρ) * d64 wP70) := rfl

private theorem asInEnd_eval (cE : Nat) (g : Fn1DI) (cold : String)
    (x l v2 h a d lo s kf v X T : Binary64) (iw kk u ix : BitVec 64) :
    (asInEndIR cE g cold).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons l (.cons v2 (.cons h (.cons a (.cons d (.cons lo (.cons s (.cons kf (.cons v (.cons iw
        (.cons kk (.cons u (.cons ix (.cons X (.cons T (.cons x .nil)))))))))))))))) =
      ((nbrSelS (kends (a64Sgn h x) (a64Sgn l x)
          (ExecFloat.Binary.fma v2 (d64 cE) (lfAbs h * d64 wP70))) (g.run x)).1,
        (nbrSelS (kends (a64Sgn h x) (a64Sgn l x)
          (ExecFloat.Binary.fma v2 (d64 cE) (lfAbs h * d64 wP70))) (g.run x)).2, ()) := by
  unfold asInEndIR
  rw [Exp.evalP, Exp.evalP, Exp.evalP, Exp.evalP, knSgn_eval, knSgn_eval, kw_eval]
  simp only [Exp.evalP, Env.get]
  exact kendsIR_eval _ _ _ _ (fun a b c => cold_pair g cold _ _ x (by simp only [Exp.evalP, Env.get]))

private theorem knInEnd_eval (cE : Nat) (g : Fn1DI) (cold : String)
    (x l v2 h a d lo s kf v X T : Binary64) (iw kk u ix : BitVec 64) :
    (knInEndIR cE g cold).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons l (.cons v2 (.cons h (.cons a (.cons d (.cons lo (.cons s (.cons kf (.cons v (.cons iw
        (.cons kk (.cons u (.cons ix (.cons X (.cons T (.cons x .nil)))))))))))))))) =
      ((nbrSelS (kends h l (ExecFloat.Binary.fma v2 (d64 cE) (lfAbs h * d64 wP70))) (g.run x)).1,
        (nbrSelS (kends h l (ExecFloat.Binary.fma v2 (d64 cE) (lfAbs h * d64 wP70))) (g.run x)).2, ()) := by
  unfold knInEndIR
  rw [Exp.evalP, Exp.evalP, Exp.evalP, kw_eval]
  simp only [Exp.evalP, Env.get]
  exact kendsIR_eval _ _ _ _ (fun a b c => cold_pair g cold _ _ x (by simp only [Exp.evalP, Env.get]))

/-- The tiny ends of `g`, as `asInOffIR` and `atInOffIR` compute them. -/
def TinyIn (w : BitVec 64) (e : Binary64 → BitVec 64) (g : Fn1DI) : Prop :=
  ∀ x, ExecFloat.Binary.toNatBits x % 2 ^ 63 < w.toNat → g.run x = endsSF x (e x)

theorem asInOff_eval {g : Fn1DI} (hg : TinyIn wT26 (fun x => F64.bits64 (-x)) g) (cold : String)
    (x : Binary64) : (asInOffIR g cold).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((g.run x).1, (g.run x).2, ()) := by
  unfold asInOffIR
  rw [Exp.evalP, Exp.evalP, tinyIR_eval, cold_pair g cold _ _ x (by simp only [Exp.evalP, Env.get])]
  by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT26.toNat
  · rw [ite_eq_left (by simpa using h), hg x h]
    simp only [Exp.evalP, Env.get]
    exact endsSIR_eval _ _ _
  · rw [ite_eq_right (by simpa using h)]

theorem atInOff_eval {g : Fn1DI} (hg : TinyIn wT27 F64.bits64 g) (cold : String) (x : Binary64) :
    (atInOffIR g cold).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((g.run x).1, (g.run x).2, ()) := by
  unfold atInOffIR
  rw [Exp.evalP, Exp.evalP, tinyIR_eval, cold_pair g cold _ _ x (by simp only [Exp.evalP, Env.get])]
  by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT27.toNat
  · rw [ite_eq_left (by simpa using h), hg x h]
    simp only [Exp.evalP, Env.get]
    exact endsSIR_eval _ _ _
  · rw [ite_eq_right (by simpa using h)]

theorem asinhQInFn_run {g : Fn1DI} (ht : TinyIn wT26 (fun x => F64.bits64 (-x)) g) (cold name : String) (x : Binary64) :
    (asinhQInFn g cold name).run x = if asDom x = true then
      nbrSelS (kends (a64Sgn (lfH knP (asX (asAbs x)).1) x)
        (a64Sgn (lfDDl knP (asX (asAbs x)).1 (asX (asAbs x)).2) x) (lfW knP (asX (asAbs x)).1)) (g.run x) else g.run x := by
  have hd : asDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = asDom x := by
    simp only [asDomIR, Exp.evalP, Env.get]; rfl
  refine run_of_eval ?_
  unfold asinhQInFn
  refine (knIR_eval hd (asArgIR_eval x)).trans ?_
  obtain ⟨a, d, lo, s, kf, v, iw, kk, u, ix, h⟩ := lfNearIR_eval (Γ := [.f64]) knP
    (asInEndIR knP.cE g cold) (asX (asAbs x)).1 (asX (asAbs x)).2 (.cons x .nil) (fun w => ExecFloat.Binary.ofNatBits w)
  rw [h, asInEnd_eval, asInOff_eval ht]
  by_cases hx : asDom x = true
  · rw [ite_eq_left hx, ite_eq_left hx]; rfl
  · rw [ite_eq_right hx, ite_eq_right hx]

theorem acoshQInFn_run (g : Fn1DI) (cold name : String) (x : Binary64) :
    (acoshQInFn g cold name).run x = if acDom x = true then
      nbrSelS (kends (lfH knP (acX x).1) (lfDDl knP (acX x).1 (acX x).2) (lfW knP (acX x).1)) (g.run x) else g.run x := by
  have hd : acDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = acDom x := by
    simp only [acDomIR, Exp.evalP, Env.get]; rfl
  refine run_of_eval ?_
  unfold acoshQInFn
  refine (knIR_eval hd (acXIR_eval x _ _)).trans ?_
  obtain ⟨a, d, lo, s, kf, v, iw, kk, u, ix, h⟩ := lfNearIR_eval (Γ := [.f64]) knP
    (knInEndIR knP.cE g cold) (acX x).1 (acX x).2 (.cons x .nil) (fun w => ExecFloat.Binary.ofNatBits w)
  rw [h, knInEnd_eval, cold_pair g cold _ _ x (by simp only [Exp.evalP, Env.get])]
  by_cases hx : acDom x = true
  · rw [ite_eq_left hx, ite_eq_left hx]; rfl
  · rw [ite_eq_right hx, ite_eq_right hx]

theorem atanhQInFn_run {g : Fn1DI} (ht : TinyIn wT27 F64.bits64 g) (cold name : String) (x : Binary64) :
    (atanhQInFn g cold name).run x = if atDom x = true then
      nbrSelS (kends (ahH ahnP (atX x).1) (ahT ahnP (atX x).1 (atX x).2) (ahEE ahnP (atX x).1)) (g.run x) else g.run x := by
  have hd : atDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = atDom x := by
    simp only [atDomIR, Exp.evalP, Env.get]; rfl
  refine run_of_eval ?_
  unfold atanhQInFn
  refine (knIR_eval hd (atXIR_eval x _ _)).trans ?_
  obtain ⟨a, d, lo, s, kf, v, iw, kk, u, ix, h⟩ := ahNearIR_eval (Γ := [.f64]) ahnP
    (knInEndIR (ahWord 2 ahnP.cE) g cold) (atX x).1 (atX x).2 (.cons x .nil) (fun w => ExecFloat.Binary.ofNatBits w)
  rw [h, knInEnd_eval, atInOff_eval ht]
  by_cases hx : atDom x = true
  · rw [ite_eq_left hx, ite_eq_left hx]; rfl
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- **`asinh_in` with the fast path encloses strictly**, around a slow path that does. -/
theorem asinhQInFn_spec {g : Fn1DI} (hg : AsinhSpec64In g.run)
    (ht : TinyIn wT26 (fun x => F64.bits64 (-x)) g) (cold name : String) :
    AsinhSpec64In (asinhQInFn g cold name).run := by
  have hr := asinhQInFn_run ht cold name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ asDom x = true → (asinhQInFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : asDom x = true
    · rw [hr, ite_eq_left hd]
      exact nbrSelS_enclX (knear_odd Real.arsinh_neg hx (asDom_spec hd).2.1 (asinh_knear hd)).nbr (hs x hx)
    · rw [off x hd]; exact hs x hx
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => not_fin_nan hx (asDom_spec h).1)]; exact e3 x hx
  · rw [off x (fun h => by
      have := (asDom_spec h).2.2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

/-- **`acosh_in` with the fast path encloses strictly**, around a slow path that does. -/
theorem acoshQInFn_spec {g : Fn1DI} (hg : AcoshSpec64In g.run) (cold name : String) :
    AcoshSpec64In (acoshQInFn g cold name).run := by
  have hr := acoshQInFn_run g cold name
  obtain ⟨hs, e0, e1, e2⟩ := hg
  have off : ∀ x, ¬ acDom x = true → (acoshQInFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_⟩
  · by_cases hd : acDom x = true
    · rw [hr, ite_eq_left hd]; exact nbrSelS_enclX (acosh_knear hd).nbr (hs x hx h1)
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (by decide +kernel)]; exact e0
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off x (fun h => hx ⟨(acDom_spec h).1, le_trans (by norm_num) (acDom_spec h).2.1⟩)]
    exact e2 x hx hi

/-- **`atanh_in` with the fast path encloses strictly**, around a slow path that does. -/
theorem atanhQInFn_spec {g : Fn1DI} (hg : AtanhSpec64In g.run)
    (ht : TinyIn wT27 F64.bits64 g) (cold name : String) :
    AtanhSpec64In (atanhQInFn g cold name).run := by
  have hr := atanhQInFn_run ht cold name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ atDom x = true → (atanhQInFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : atDom x = true
    · rw [hr, ite_eq_left hd]; exact nbrSelS_enclX (atanh_knear hd).nbr (hs x hx h1)
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => hx ⟨(atDom_spec h).1, (atDom_spec h).2.2.trans (by norm_num)⟩)]
    exact e3 x hx
  · rw [off x (fun h => by
      have := (atDom_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

end Mathri.Asinh
