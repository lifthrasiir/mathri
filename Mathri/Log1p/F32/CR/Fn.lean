/-
The binary32 `log1p` with one polynomial that is correctly rounded in every rounding mode
(CellPoly), as a MathriIR program and its Lean model in the mode `m` (`log1pfCRM`). On the word `ux`
of `x` and `ax`, that of `|x|`, in binary64, every operation rounding in `m`:

    ax < 2^-25                       rnd(x·(1 ∓ 2^-26))            exact; the sign of x picks ∓
    ux < 0xbf800000 (x > -1, +∞, +NaN):
      finite                         the exceptions around rnd(±K)  (Mathri.Asinh.cpExcS, key ux)
      +∞                             +∞
      NaN                            NaN                            invalid for a signaling NaN
    x = -1                           x / +0 = -∞                    divide-by-zero
    otherwise                        NaN                            invalid

with the magnitude `K ≈ |log(1 + x)|` (`lpKerM`):

    |x| < 2^-13:   |X + X²·(-1/2 + X·(c3 + X·(-1/4)))|       X = x in binary64, c3 = RN(1/3)
    otherwise:     L(u)                                        u = argM ux ≥ 2^-13

`L` is the logarithm of the CellPoly `asinhf` family (`Mathri.Asinh.cpLogM`), with the words of
`mathri_atanhf_cr`; `u` is `x` itself for `x > 0` and `-x/(1 + x)` for `x < 0`
(`Mathri.Log1p.argM`), so that `|log(1 + x)| = log(1 + u)`. The sign test of the exceptions is
`ux < s` with `s = 0 - (ux >> 31)`: all ones for a negative `x`, zero for a positive one.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Fn
public import Mathri.Log1p.F32.Arg

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats

/-- `1 - 2^-26`, the factor of the tiny path for `x > 0`. -/
def wTp : Nat := 0x3feffffff8000000

/-- `-1/2`, `RN(1/3)` and `-1/4`: the coefficients of the small path. -/
def wMHalf : Nat := 0xbfe0000000000000
def wC3 : Nat := 0x3fd5555555555555
def wMQuart : Nat := 0xbfd0000000000000

/-! ## The Lean model -/

section
variable (m : Mode)

/-- `X + X²·(-1/2 + X·(c3 + X·(-1/4)))`. -/
noncomputable def lpPolyM (X : Binary64) : Binary64 :=
  add64M m X (mul64M m (mul64M m X X)
    (add64M m (f64w wMHalf) (mul64M m X (add64M m (f64w wC3) (mul64M m X (f64w wMQuart))))))

/-- `|y|`, its sign bit cleared. -/
noncomputable def lpAbsD (y : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat

/-- The magnitude `K ≈ |log(1 + x)|` from the word `ux`. -/
noncomputable def lpKerM (W : CPWords) (ux : BitVec 32) : Binary64 :=
  let p := lpAbsD (lpPolyM m (extM m (ExecFloat.Binary.ofNatBits ux.toNat)))
  let L := cpLogM m W (argM m ux)
  if (ux &&& 0x7fffffff#32).toNat < (0x39000000#32).toNat then p else L

/-- The model of `log1pf`. -/
noncomputable def log1pfCRM (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < (0x33000000#32).toNat then
    rndM m (mul64M m (extM m x)
      (if ux.toNat < (0x80000000#32).toNat then f64w wTp else f64w wTinyAt))
  else if ux.toNat < (0xbf800000#32).toNat then
    if ax.toNat < (0x7f800000#32).toNat then
      cpExcS m E (0#32 - (ux >>> 31)) ux
        (rndM m (if ux.toNat < (0#32 - (ux >>> 31)).toNat then -(lpKerM m W ux)
          else lpKerM m W ux))
    else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits 0x7f800000
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else if ux = 0xbf800000#32 then ExecFloat.Binary.div x (ExecFloat.Binary.ofNatBits 0) m
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

end

/-! ## The MathriIR -/

/-- `argM` on `ux` in `v# 0`. -/
def argIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- [X, ux, …]
  .let_ (.ext (.ofBits (v# 0)))
  -- [un, X, ux, …]
  (.let_ (.div64 (.neg64 (v# 0)) (.add64 (.f64 wOne) (v# 0)))
  (.ite (.ult (v# 2) (.word 0x80000000#32)) (v# 1) (v# 0)))

/-- `lpPolyM` on `X` in `v# 0`. -/
def lpPolyIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .add64 (v# 0) (.mul64 (.mul64 (v# 0) (v# 0))
    (.add64 (.f64 wMHalf) (.mul64 (v# 0) (.add64 (.f64 wC3) (.mul64 (v# 0) (.f64 wMQuart))))))

/-- `lpKerM` on `ux` in `v# 0`: both paths, then a select. -/
def lpKerIR {Γ : List Ty} (W : CPWords) : Exp (.u32 :: Γ) .f64 :=
  -- [X, ux, …]
  .let_ (.ext (.ofBits (v# 0)))
  -- [p, X, ux, …]
  (.let_ (.ofBits64 (.and (.bits64 (.let_ (v# 0) lpPolyIR)) (.word 0x7fffffffffffffff#64)))
  -- [L, p, X, ux, …]
  (.let_ (.let_ (v# 2) (.let_ argIR (cpLogIR W)))
  (.ite (.ult (.and (v# 3) (.word 0x7fffffff#32)) (.word 0x39000000#32)) (v# 1) (v# 0))))

/-- The MathriIR of `log1pf`. -/
def log1pfCRIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  -- [ux, x]
  .let_ (.bits (v# 0))
  -- [ax, ux, x]
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x33000000#32))
    (.rnd (.mul64 (.ext (v# 2))
      (.ite (.ult (v# 1) (.word 0x80000000#32)) (.f64 wTp) (.f64 wTinyAt))))
    (.ite (.ult (v# 1) (.word 0xbf800000#32))
      (.ite (.ult (v# 0) (.word 0x7f800000#32))
        -- [s, ax, ux, x], then [ux, s, ax, ux, x]
        (.let_ (.isub (.word 0#32) (.shr (v# 1) 31))
          (.let_ (v# 2) (cpExcSIR H E (cpSignIR (lpKerIR W)))))
        (.ite (.eq (v# 1) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
          (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))
      (.ite (.eq (v# 1) (.word 0xbf800000#32)) (.div (v# 2) (.f32 0))
        (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))))

/-- The program. -/
def log1pfCRFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, log1pfCRIR W E H⟩

/-! ## The program runs as its model -/

private theorem argIR_evalM (m : Mode) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    argIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) = argM m ux := by
  simp only [argIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

private theorem lpKerIR_evalM (m : Mode) (W : CPWords) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (lpKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) = lpKerM m W ux := by
  simp only [lpKerIR, lpPolyIR, Exp.evalM, Env.get, decide_eq_true_eq, argIR_evalM, cpLogIR_evalM]
  rfl

theorem log1pfCRFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (log1pfCRFn W E H name).runM m x = log1pfCRM m W E x := by
  show (log1pfCRIR W E H).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = _
  unfold log1pfCRIR log1pfCRM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcSIR_evalM m hok, cpSignIR, lpKerIR_evalM]
  rfl

end Mathri.Log1p
