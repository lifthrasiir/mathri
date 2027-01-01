/-
The binary64 `log`, `log2` and `log10` of `pN` in the caller's rounding mode, on the kernel of `cr`'s fast
path in every mode (`Mathri.Log.lcrFn`), without its rounding test:

    if x is positive and normal
      h, l                     h + l ≈ log_b x, every operation rounding in the mode m
      h + l                    for pN, N ≥ 2
      h + (d/2 + l)            for p0, d a step against the mode (`Mathri.F64.nudgeDD`)
    else the special results, or slow(x) if x is subnormal and positive

In base 2 (`two`) the front is that of `Mathri.Log.F64.CR.Base2`. `slow` is a whole faithful program of every mode (`Mathri.Log.lnmFn` and the like), called cold.
-/
module

public import Mathri.Log.F64.CR.Base2
public import Mathri.Log2.F64.P1.Fn
public import Mathri.F64.ModeNudge
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- The end: `h + l`, for `p0` moved against the mode. -/
noncomputable def lcpEnd (m : Mode) (nudge : Bool) (h l : Binary64) : Binary64 :=
  if nudge then nudgeDD m h l else ExecFloat.Binary.add h l m

/-- The main path, on a positive normal `x`. -/
noncomputable def lcpMain (m : Mode) (nudge two e : Bool) (P : LFWords) (x : Binary64) : Binary64 :=
  let v := lcrV m P x
  let s := lcrSQ m two P x
  let t := lcrT m e P v
  lcpEnd m nudge (lcrH m s t) (lcrL m P v s t (lcrA m e P v (lcrLoQ m two P x) t))

/-! ## The program -/

/-- The kernel `h`, `l` on `[a, t, s, v]`, as in `lcrEndIR`. -/
def lcpKerIR (P : LFWords) {Γ : List Ty} {τ : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ :=
  .note (.rem "\nh + l ~ log from s (table, exponent), t ~ v/ln b, a (low part), poly in v") <|
  .let_ "h" (.add64 (v# 2) (v# 1))
  -- l0: [h, a, t, s, v]
  (.let_ "l0" (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) (v# 1))
  -- v2: [l0, h, a, t, s, v]
  (.let_ "v2" (.mul64 (v# 5) (v# 5))
  -- l: [v2, l0, h, a, t, s, v]
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 6) (.f64 P.p5) (.f64 P.p4))
          (.fma64 (v# 6) (.f64 P.p3) (.f64 P.p2)))
        (.fma64 (v# 6) (.f64 P.p1) (.f64 P.p0)))
      (v# 1))
  -- [l, v2, l0, h, a, t, s, v]
    body)))

/-- The end, on `[l, v2, l0, h, …]`. -/
def lcpEndIR (nudge : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  if nudge then
    .note (.rem "d goes against the rounding mode, by 2^-54 to 3*2^-54 of h: h + l + d/2, rounded in the \
        mode, is within an ulp of the result.") <|
    .let_ "d" (.fma64 (v# 3) (.f64 wP54) (.sub64 (v# 3) (.fma64 (v# 3) (.f64 wP54) (v# 3))))
      (.add64 (v# 4) (.fma64 (v# 0) (.f64 wHalf64) (v# 1)))
  else .add64 (v# 3) (v# 0)

/-- The main path on `x`. -/
def lcpMainIR (nudge two e : Bool) (P : LFWords) : Exp [.f64] .f64 :=
  lfFrontQIR two P
    -- [lo, s, kf, v, …, x]
    (.note (.rem "\nt + a = v times the slope of the log at 1") <|
     .let_ "t" (if e then v# 3 else .mul64 (v# 3) (.f64 P.c0h))
    -- [t, lo, s, kf, v, …]
    (.let_ "a" (if e then v# 1 else .add64 (.fma64 (v# 4) (.f64 P.c0h) (.neg64 (v# 0)))
        (.fma64 (v# 4) (.f64 P.c0l) (v# 1)))
    -- [a, t, lo, s, kf, v, …]
    (.let_ "v" (v# 5) (.let_ "s" (v# 4)
    -- [s, v, a, t, …]
    (.let_ "t'" (v# 3) (.let_ "a'" (v# 3)
      (lcpKerIR P (lcpEndIR nudge))))))))

theorem lcpMainIR_evalM (nudge two e : Bool) (P : LFWords) (m : Mode) (pool : Nat → Binary32)
    (x : Binary64) : (lcpMainIR nudge two e P).evalM m pool (.cons x .nil) = lcpMain m nudge two e P x := by
  unfold lcpMainIR lcpMain
  rw [lfFrontQIR_evalM]
  cases e <;> cases nudge <;>
    simp only [lcpKerIR, lcpEndIR, Exp.evalM, Env.get, lcpEnd, lcrT, lcrA, d64, Bool.false_eq_true,
      ↓reduceIte] <;> rfl

/-- The program, `g` its slow path on the positive subnormal inputs, printed as the cold function `cold`. -/
def lcpFn (nudge two e : Bool) (P : LFWords) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "Fast path on positive normal x") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) true)
    (lcpMainIR nudge two e P) (l64ShellIR (g.cold cold (v# 1)))⟩

theorem lcpFn_runM (nudge two e : Bool) (P : LFWords) (g : Fn1D) (cold name : String) (m : Mode)
    (x : Binary64) : (lcpFn nudge two e P g cold name).runM m x =
      lq64G (lcpMain m nudge two e P) (l64Shell (g.runM m)) x := by
  have hs : (l64ShellIR (g.cold cold (v# 1))).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = l64Shell (g.runM m) x := by
    unfold l64ShellIR l64Shell
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    rfl
  unfold lcpFn Fn1D.runM lq64G
  simp only [Exp.evalM, lcpMainIR_evalM, Env.get, decide_eq_true_eq]
  rw [hs]
  rfl

end Mathri.Log
