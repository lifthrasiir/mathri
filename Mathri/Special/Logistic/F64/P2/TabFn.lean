/-
`logistic` on the table of `sinh` and `cosh` (`Mathri.Sinh.hyK`), with FMA, in any rounding mode `m`. For
`a = |x| < 40`, `tm·(1 + qm) = e^-a/2` up to `7.65·2^-62` of itself, and

    M + ml = tm + tm·qm                              M = e^-a/2 rounded
    D + dl = 1/2 + M + ml
    q = N/D,  N + Nl = 1/2 for x ≥ 0, M + ml for x < 0
    w = 2q for x ≥ 0, 2 - 2q for x < 0               1/D: what 1/2 and M are to D adds up to 1
    q + w·((N - q·D) + (Nl - q·dl))

Every rounding but the last is made good, so the result is within `2^-52 + 2^-57`, relatively, in every mode.
Beyond, a select gives `1/2` for `|x| < 2^-52`, `1` from `746` on and a product that underflows below `-746`;
the rest goes to a program without FMA.
-/
module

public import Mathri.Sinh.F64.AnyMode.HypFn
public import Mathri.Sinh.F64.AnyMode.Full

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.IR Mathri.Exp2 Mathri.Exp Mathri.Sinh FloatLib.Floats
open Mathri.F64 (d64)

/-- `1/2`, `2`, `-2`. -/
def wLgHalf : Nat := 0x3fe0000000000000
def wLgTwo : Nat := 0x4000000000000000
def wLgMTwo : Nat := 0xc000000000000000

/-! ## The Lean model -/

/-- `M`, `ml`, `D`, `dl`, of `p = (tm, qm)`. -/
noncomputable def ltM (m : Mode) (p : Binary64 × Binary64) : Binary64 := ExecFloat.Binary.fma p.1 p.2 p.1 m
noncomputable def ltMl (m : Mode) (p : Binary64 × Binary64) : Binary64 :=
  ExecFloat.Binary.fma p.1 p.2 (ExecFloat.Binary.sub p.1 (ltM m p) m) m
noncomputable def ltD (m : Mode) (p : Binary64 × Binary64) : Binary64 :=
  ExecFloat.Binary.add (d64 wLgHalf) (ltM m p) m
noncomputable def ltDl (m : Mode) (p : Binary64 × Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub (d64 wLgHalf) (ltD m p) m) (ltM m p) m) (ltMl m p) m

/-- `q + w·((N - q·D) + (Nl - q·dl))`. -/
noncomputable def ltE (m : Mode) (w q N Nl D dl : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w (ExecFloat.Binary.add (ExecFloat.Binary.fma (-q) D N m) (ExecFloat.Binary.fma (-q) dl Nl m) m) q m

/-- The quotient, for the sign of `x`. -/
noncomputable def ltQT (m : Mode) (s : Bool) (p : Binary64 × Binary64) : Binary64 :=
  let N := if s then ltM m p else d64 wLgHalf
  let q := ExecFloat.Binary.div N (ltD m p) m
  ltE m (if s then ExecFloat.Binary.fma q (d64 wLgMTwo) (d64 wLgTwo) m else ExecFloat.Binary.add q q m) q N
    (if s then ltMl m p else d64 0) (ltD m p) (ltDl m p)

/-- `logistic x` for `|x| < 40`. -/
noncomputable def lgTabF (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  ltQT m (decide (x < d64 0)) (hyK m T (hyAbs x)).2

/-! ## The program -/

/-- `x < 0`, for `x` in the variable `i`. -/
abbrev ltNeg {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .bool := .lt64 x (.f64 0)

/-- What the kernel leaves in scope: `[qm, f, e, r2, lm, tm, i, u, r, k, s, a, x]`. -/
abbrev LgCtx : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64, .f64]

/-- `ltQT`. -/
def lgQuotIR : Exp LgCtx .f64 :=
  -- M: [M, qm, f, e, r2, lm, tm, i, u, r, k, s, a, x]
  .note (.rem "M + ml = e^-a/2, D + dl = 1/2 + M + ml") <|
  .let_ "M" (.fma64 (v# 5) (v# 0) (v# 5))
  (.let_ "ml" (.fma64 (v# 6) (v# 1) (.sub64 (v# 6) (v# 0)))
  (.let_ "D" (.add64 (.f64 wLgHalf) (v# 1))
  (.let_ "dl" (.add64 (.add64 (.sub64 (.f64 wLgHalf) (v# 0)) (v# 2)) (v# 1))
  -- N: [N, dl, D, ml, M, …, x]
  (.note (.rem "1/2 or M + ml over D + dl, and w ~ 1/D, which is twice what 1/2 is to D") <|
  .let_ "N" (.ite (ltNeg (v# 16)) (v# 3) (.f64 wLgHalf))
  (.let_ "Nl" (.ite (ltNeg (v# 17)) (v# 3) (.f64 0))
  (.let_ "q" (.div64 (v# 1) (v# 3))
  (.let_ "w0" (.add64 (v# 0) (v# 0))
  (.let_ "w1" (.fma64 (v# 1) (.f64 wLgMTwo) (.f64 wLgTwo))
  -- w: [w, w1, w0, q, Nl, N, dl, D, …]
  (.let_ "w" (.ite (ltNeg (v# 21)) (v# 0) (v# 1))
    (.fma64 (v# 0) (.add64 (.fma64 (.neg64 (v# 3)) (v# 7) (v# 5)) (.fma64 (.neg64 (v# 3)) (v# 6) (v# 4)))
      (v# 3)))))))))))

private theorem lgQuotIR_evalM (m : Mode) (pool : ℕ → Binary32) (qm f e r2 lm tm r k s a x : Binary64)
    (i u : BitVec 64) :
    lgQuotIR.evalM m pool (.cons qm (.cons f (.cons e (.cons r2 (.cons lm (.cons tm (.cons i (.cons u (.cons r
      (.cons k (.cons s (.cons a (.cons x .nil))))))))))))) = ltQT m (decide (x < d64 0)) (tm, qm) := by
  unfold lgQuotIR ltQT
  simp only [Exp.evalM, Env.get]
  by_cases h : x < d64 0
  · have h' : x < ExecFloat.Binary.ofNatBits 0 := h
    simp only [h', decide_true, ite_true]; rfl
  · have h' : ¬ x < ExecFloat.Binary.ofNatBits 0 := h
    simp only [h', decide_false, ite_false, Bool.false_eq_true]; rfl

/-- `lgTabF`. -/
def lgTabFn (T : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .let_ "a" hyAbsIR
  (.note (.rem "e^-a/2 from a = k log2/512 + r, k either integer next to a*512/log2") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wQInv) (.f64 wQSHb))
  (.let_ "k" (.sub64 (v# 0) (.f64 wQSHb))
  (.let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 wQL2L) (.fma64 (.neg64 (v# 0)) (.f64 wQL2H) (v# 2)))
  -- u: [u, r, k, s, a, x]
  (.let_ "u" (.isub (.word 0xfffffffffffffc00#64) (.bits64 (v# 2)))
    (quickTabIR T
      -- r2: [r2, lm, tm, i, u, r, k, s, a, x]
      (.note (.rem "e^-r - 1 = r^2 (e - r f) - r") <|
      .let_ "r2" (.mul64 (v# 4) (v# 4))
      (.let_ "e" (.fma64 (v# 0) (.f64 wQC4) (.f64 wQC2))
      (.let_ "f" (.fma64 (v# 1) (.f64 wHC5) (.f64 wHC3))
      (.let_ "qm" (.fma64 (v# 2) (.fma64 (.neg64 (v# 7)) (v# 0) (v# 1))
          (.sub64 (.fma64 (.neg64 (v# 3)) (v# 7) (v# 3)) (v# 7)))
        lgQuotIR)))))))))⟩

theorem lgTabFn_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (lgTabFn T name).runM m x = lgTabF m T x := by
  unfold lgTabFn Fn1D.runM quickTabIR
  simp only [Exp.evalM, Env.get]
  exact (lgQuotIR_evalM m _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans rfl

/-- The words of the thresholds: `2^-52`, `40`, `746`. -/
def wLgS : ℕ := 0x3cb0000000000000
def wLg40 : ℕ := 0x4044000000000000
def wLgB : ℕ := 0x4087500000000000

/-- The word of `|x|`. -/
abbrev lgAx : Exp [.f64, .f64] .u64 := .and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)

/-- `1/2` below `wLgS`; `1`, or `2^-600·2^-600` for `x < 0`, above. -/
def lgValD : Exp [.f64] .f64 :=
  .let_ "s" (.ite (ltNeg (v# 0)) (.f64 0x1a70000000000000) (.f64 0x3ff0000000000000))
  (.let_ "t" (.ult lgAx (.word (BitVec.ofNat 64 wLgS)))
  (.mul64 (.ite (v# 0) (.f64 wLgHalf) (v# 1)) (.ite (v# 0) (.f64 0x3ff0000000000000) (v# 1))))

/-- `logistic` on every input: `far` from 40 to 746, on `±∞` and NaN. -/
def lgFull (T : List (BitVec 64)) (far : Fn1D) (farName name : String) : Fn1D :=
  fullFn wLgS wLg40 wLgB lgValD (lgTabFn T name) far farName name

end Mathri.Special.Logistic
