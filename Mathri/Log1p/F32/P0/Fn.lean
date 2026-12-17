/-
The binary32 `log1p` `p0` programs, in a rounding mode `m`, around a binary64 `log2` kernel given
as an argument (`Mathri.Asinh.l64fKerIR` with FMA, `Mathri.Log2.l64nKerIR` without), with the
last rounding `Mathri.F32.rndBIR`. With `X` the binary64 value of `x`, every operation rounding
in `m`:

    |x| < 2^-25:              x
    |x| < 2^-13:              X + (X·X)·(X·C3 - 1/2)              C3 = RN(1/3)
    -1 < x < ∞, else:         u = x > 0 ? X : -X/(1 + X)
                              ±|rnd(L(u))|, the sign of x        L(u) ≈ log(1 + u)
    x = -1:                   -∞ (divide-by-zero)
    x = +∞:                   +∞
    x < -1, -∞, NaN:          NaN (invalid for x < -1 and -∞)

`L` is the `log(1 + u)` of the binary32 `asinh`, `acosh` and `atanh` (`Mathri.Asinh.lpGIR`):
`log1p(-a) = -log(1 + a/(1 - a))`. `log1pfGB` is the model, `log1pfFnFma_runM` and
`log1pfFnB_runM` say that the programs run in `m` are the model.
-/
module

public import Mathri.Asinh.F32.P0.Fn
public import Mathri.Log1p.F32.Arg

@[expose] public section

namespace Mathri.Log1p

set_option maxRecDepth 4000

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.NoFma Mathri.Asinh FloatLib.Floats
open Mathri.F32 (nan32 sgnOr wordOf)

/-- `RN(1/3)`. -/
def wThird : Nat := 0x3fd5555555555555

/-- `1/2`. -/
def wHalf64 : Nat := 0x3fe0000000000000

/-! ## The models -/

/-- The small path, `X + (X·X)·(X·C3 - 1/2)`, in the mode `m`. -/
noncomputable def smallM (m : Mode) (X : Binary64) : Binary64 :=
  add64M m X (mul64M m (mul64M m X X) (sub64M m (mul64M m X (f64w wThird)) (f64w wHalf64)))

/-- The kernel on `ux`: `L(u) ≈ |log(1 + x)|`. -/
noncomputable def log1pKerGM (m : Mode) (K : Binary64 → Binary64 → Binary64 × Binary64) (ux : BitVec 32) :
    Binary64 :=
  lpGM m K (argM m ux)

/-- `log1pf` around a kernel on `ux`, with its last rounding `rndBF m`. -/
noncomputable def log1pfGB (m : Mode) (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x39000000#32).toNat then
    if (wordOf x &&& 0x7fffffff#32).toNat < (0x33000000#32).toNat then x
    else F32.rndBF m (smallM m (extM m x))
  else if (wordOf x).toNat < (0xbf800000#32).toNat then
    if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
      sgnOr (ExecFloat.Binary.abs (F32.rndBF m (ker (wordOf x)))) (wordOf x)
    else if wordOf x = 0x7f800000#32 then ExecFloat.Binary.ofNatBits 0x7f800000
    else nan32
  else if wordOf x = 0xbf800000#32 then ExecFloat.Binary.ofNatBits 0xff800000
  else nan32

/-! ## The programs -/

section
variable (ker : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]))

/-- The small path on `x` in `v# 0`. -/
def smallIR {Γ : List Ty} : Exp (.f32 :: Γ) .f64 :=
  .let_ (.ext (.var .zero))
  (.add64 (v# 0) (.mul64 (.mul64 (v# 0) (v# 0))
    (.sub64 (.mul64 (v# 0) (.f64 wThird)) (.f64 wHalf64))))

/-- The kernel around `ker`, in a context `[ux, …]`. -/
def log1pKerGIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- [X, ux, …]
  .let_ (.ext (.ofBits (.var .zero)))
  -- [un, X, ux, …]
  (.let_ (.div64 (.neg64 (v# 0)) (.add64 (.f64 wOne) (v# 0)))
  -- [u, un, X, ux, …]
  (.let_ (.ite (.ult (v# 2) (.word 0x80000000#32)) (v# 1) (v# 0))
    (lpGIR ker)))

/-- `log1pf` around `ker`. -/
def log1pfIRB : Exp [.f32] .f32 :=
  -- [ux, x], then [ax, ux, x]
  .let_ (.bits (.var .zero))
  (.let_ (.and (.var .zero) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x39000000#32))
    (.ite (.ult (v# 0) (.word 0x33000000#32))
      (v# 2)
      (F32.rndBIR (.let_ (v# 2) smallIR)))
    (.ite (.ult (v# 1) (.word 0xbf800000#32))
      (.ite (.ult (v# 0) (.word 0x7f800000#32))
        (.ofBits (.xor (.bits (.abs (F32.rndBIR (.let_ (v# 1) (log1pKerGIR ker)))))
          (.and (v# 1) (.word 0x80000000#32))))
        (.ite (.eq (v# 1) (.word 0x7f800000#32))
          (.ofBits (.word 0x7f800000#32))
          (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))
      (.ite (.eq (v# 1) (.word 0xbf800000#32))
        (.flag .divByZero (.f32 0) (.ofBits (.word 0xff800000#32)))
        (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))))

end

/-- `mathri_log1pf_p0`. -/
def log1pfFnFma (W : L64Words) (name : String) : Fn1 := ⟨name, log1pfIRB (l64fKerIR W)⟩
/-- `mathri_log1pf_p0` without FMA. -/
def log1pfFnB (W : L64Words) (name : String) : Fn1 := ⟨name, log1pfIRB (l64nKerIR W)⟩

/-! ## The programs in the mode `m` are the models -/

set_option maxRecDepth 8000 in
private theorem l64fKerIR_evalM (m : Mode) (pool : Nat → Binary32) (W : L64Words) {Γ : List Ty}
    (x a : Binary64) (ρ : Env Γ) :
    (l64fKerIR W).evalM m pool (.cons x (.cons a ρ)) =
      ((l64fKerM m W x a).1, (l64fKerM m W x a).2, ()) := by
  simp only [l64fKerIR, hiIR, l64TabIR, Exp.evalM, Env.get]
  rfl

set_option maxRecDepth 8000 in
private theorem l64nKerIR_evalM (m : Mode) (pool : Nat → Binary32) (W : L64Words) {Γ : List Ty}
    (x a : Binary64) (ρ : Env Γ) :
    (l64nKerIR W).evalM m pool (.cons x (.cons a ρ)) =
      ((l64nKerM m W x a).1, (l64nKerM m W x a).2, ()) := by
  simp only [l64nKerIR, hiIR, l64TabIR, Exp.evalM, Env.get]
  rfl

section
variable (m : Mode) (pool : Nat → Binary32)
  {ker : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64])}
  {K : Binary64 → Binary64 → Binary64 × Binary64}
  (hk : ∀ {Γ : List Ty} (x a : Binary64) (ρ : Env Γ),
    ker.evalM m pool (.cons x (.cons a ρ)) = ((K x a).1, (K x a).2, ()))
include hk

private theorem lpGIR_evalM {Γ : List Ty} (u : Binary64) (ρ : Env Γ) :
    (lpGIR ker).evalM m pool (.cons u ρ) = lpGM m K u := by
  simp only [lpGIR, lpGM, Exp.evalM, hk, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq]

private theorem log1pKerGIR_evalM {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (log1pKerGIR ker).evalM m pool (.cons ux ρ) = log1pKerGM m K ux := by
  simp only [log1pKerGIR, Exp.evalM, Env.get, lpGIR_evalM m pool hk, decide_eq_true_eq]
  rfl

omit hk in
private theorem smallIR_evalM {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (smallIR).evalM m pool (.cons x ρ) = smallM m (extM m x) := by
  simp only [smallIR, Exp.evalM, Env.get]
  rfl

private theorem log1pfIRB_evalM (x : Binary32) :
    (log1pfIRB ker).evalM m pool (.cons x .nil) = log1pfGB m (log1pKerGM m K) x := by
  unfold log1pfIRB
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, log1pKerGIR_evalM m pool hk,
    smallIR_evalM, decide_eq_true_eq]
  rfl

end

section
variable (m : Mode) (W : L64Words) (name : String) (x : Binary32)

theorem log1pfFnFma_runM :
    (log1pfFnFma W name).runM m x = log1pfGB m (log1pKerGM m (l64fKerM m W)) x :=
  log1pfIRB_evalM m _ (l64fKerIR_evalM m _ W) x

theorem log1pfFnB_runM :
    (log1pfFnB W name).runM m x = log1pfGB m (log1pKerGM m (l64nKerM m W)) x :=
  log1pfIRB_evalM m _ (l64nKerIR_evalM m _ W) x

end

end Mathri.Log1p
