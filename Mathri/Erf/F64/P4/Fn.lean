/-
The binary64 `erf_p4` as a MathriIR program and its Lean model, in the rounding mode `m`, with FMA
(`nf = false`) or without (`nf = true`). It is `Mathri.Erf.e64FG` with `s + l` last: only the cell
path differs from `erf_p0`'s. On `1/16 ≤ a = |x| < 95/16`, `i = ⌊16a⌋`, `z = a - (2i + 1)/32`
(exact), and the polynomial `P_i(z) = c0 + z·(Q1(z) + z⁴·Q2(z))` (`Mathri.Erf.e64QEval`): `c0 = erf`
of the center, `Q1` on `c1 … c4`, `Q2` on `c5 … c8`, the sign of `x` last; no double-double.
The cell's pair is `(y, 0)`.
-/
module

public import Mathri.Erf.F64.P0.Spec
public import Mathri.Erf.F64.P4.Poly
public import Mathri.Erf.F64.Fma.IR

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerFM)

/-- The Horner scheme of the variant: `hornerM` (`nf`, no FMA) or `hornerFM`. -/
noncomputable def e64QHM (nf : Bool) : Mode → Binary64 → List Nat → Binary64 :=
  if nf then hornerM else hornerFM

theorem e64QHM_err (nf : Bool) : HornerErr (e64QHM nf) := by
  cases nf
  · exact hornerFM_HornerErr
  · exact hornerM_HornerErr

/-- The cell path on `ax`: the pair `(y, 0)`. -/
noncomputable def e64QCellM (nf : Bool) (m : Mode) (W : E64Words) (ax : BitVec 64) :
    Binary64 × Binary64 :=
  (e64QEval (e64QHM nf) (maM nf) m
    (sub64M m (f64w ax.toNat) (f64w (erfTab W.C (e64Idx ax))))
    (W.T.map fun T => erfTab T (e64Idx ax)), f64w 0)

/-- The kernel on `2^-30 ≤ |x| < 95/16`, with the sign of `x`. -/
noncomputable def e64QKerM (nf : Bool) (m : Mode) (W : E64Words) (x : Binary64) :
    Binary64 × Binary64 :=
  e64KerG (e64SmallM m W) (e64QCellM nf m W) x

/-- The program: the pair ends as `s + l` in every mode. -/
noncomputable def e64QF (nf : Bool) (m : Mode) (W : E64Words) (x : Binary64) : Binary64 :=
  e64FG (e64QKerM nf m W) finRN m x

section
variable {Γ : List Ty}

/-- The Horner scheme of the variant with the coefficients read from tables at `i`. -/
def hornerQIR (nf : Bool) (r : Exp Γ .f64) (i : Exp Γ .u32) (Ts : List (List (BitVec 64))) :
    Exp Γ .f64 :=
  if nf then hornerTIR r i Ts else hornerFTIR r i Ts

/-- `a·b + c`: with an FMA, or a product and a sum (`nf`). -/
def maIR (nf : Bool) (a b c : Exp Γ .f64) : Exp Γ .f64 :=
  if nf then .add64 (.mul64 a b) c else .fma64 a b c

/-- The cell path, in the context `[ax, …]`. -/
def e64QCellIR (nf : Bool) (W : E64Words) : Exp (.u64 :: Γ) (.tup [.f64, .f64]) :=
  -- i: [i, ax, …]
  .note (.rem "Cell path for 1/16 <= a = |x| < 95/16, in double precision only:\ni = floor(16*a), z = a - (2*i + 1)/32 (exact), erf(a) = c0 + z*q(z).") <|
  .let_ "i" e64IdxIR <|
  -- z: [z, i, ax, …]
  .let_ "z" (.sub64 (.ofBits64 (v# 1)) (.ofBits64 (.table "" W.C (v# 0)))) <|
  -- lo: [lo, z, i, ax, …]
  .note (.rem "q(z) = lo + z^4*hi, two cubics by Horner's scheme: lo on c1..c4, hi on c5..c8.") <|
  .let_ "lo" (hornerQIR nf (v# 0) (v# 1) ((W.T.drop 1).take 4)) <|
  -- hi: [hi, lo, z, i, ax, …]
  .let_ "hi" (hornerQIR nf (v# 1) (v# 2) (W.T.drop 5)) <|
  -- z2: [z2, hi, lo, z, i, ax, …]
  .let_ "z2" (.mul64 (v# 2) (v# 2)) <|
  -- z4: [z4, z2, hi, lo, z, i, ax, …]
  .let_ "z4" (.mul64 (v# 0) (v# 0)) <|
  -- mid: [mid, z4, z2, hi, lo, z, i, ax, …]
  .let_ "q" (maIR nf (v# 0) (v# 2) (v# 3)) <|
  -- y: [y, mid, …]
  .let_ "y" (maIR nf (v# 5) (v# 0) (.ofBits64 (.table "" (W.T.getD 0 []) (v# 6)))) <|
  .tcons (v# 0) (.tcons (.f64 0) .tnil)

/-- The kernel, in the context `[ax, ux, x, …]`. -/
def e64QKerIR (nf : Bool) (W : E64Words) : Exp (.u64 :: .u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  e64KerIRG (e64SmallIR W) (e64QCellIR nf W)

end

/-- The program, named `name`. -/
def e64QFn (nf : Bool) (W : E64Words) (name : String) : Fn1D := ⟨name, e64IRG (e64QKerIR nf W) false⟩

section
variable (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}

theorem hornerQIR_evalM (nf : Bool) (r : Exp Γ .f64) (i : Exp Γ .u32) (ρ : Env Γ)
    (Ts : List (List (BitVec 64))) :
    (hornerQIR nf r i Ts).evalM m pool ρ =
      e64QHM nf m (r.evalM m pool ρ) (Ts.map fun T => erfTab T (i.evalM m pool ρ)) := by
  cases nf
  · exact hornerFTIR_evalM m pool r i ρ Ts
  · exact hornerTIR_evalM m pool r i ρ Ts

theorem maIR_evalM (nf : Bool) (a b c : Exp Γ .f64) (ρ : Env Γ) :
    (maIR nf a b c).evalM m pool ρ = maM nf m (a.evalM m pool ρ) (b.evalM m pool ρ)
      (c.evalM m pool ρ) := by
  cases nf <;> rfl

private theorem getD0_map (T : List (List (BitVec 64))) (i : BitVec 32) :
    (T.map fun t => erfTab t i).getD 0 0 = erfTab (T.getD 0 []) i := by
  cases T <;> simp [erfTab]

theorem e64QCellIR_evalM (nf : Bool) (W : E64Words) (ax : BitVec 64) (ρ : Env Γ) :
    (e64QCellIR nf W).evalM m pool (.cons ax ρ) =
      ((e64QCellM nf m W ax).1, (e64QCellM nf m W ax).2, ()) := by
  simp only [e64QCellIR, e64IdxIR, Exp.evalM, Env.get, hornerQIR_evalM, maIR_evalM, e64QCellM,
    e64QEval, getD0_map, List.map_take, List.map_drop]
  rfl

theorem e64QKerIR_evalM (nf : Bool) (W : E64Words) (x : Binary64) :
    (e64QKerIR (Γ := []) nf W).evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      ((e64QKerM nf m W x).1, (e64QKerM nf m W x).2, ()) :=
  e64KerIRG_evalM (sm := e64SmallM m W) (ce := e64QCellM nf m W) m pool x
    (e64SmallIR_evalM m pool W (bits64 x &&& 0x7fffffffffffffff#64) (bits64 x) x .nil)
    (e64QCellIR_evalM (Γ := [.u64, .f64]) m pool nf W (bits64 x &&& 0x7fffffffffffffff#64)
      (.cons (bits64 x) (.cons x .nil)))

end

theorem e64QFn_runM (nf : Bool) (W : E64Words) (name : String) (m : Mode) (x : Binary64) :
    (e64QFn nf W name).runM m x = e64QF nf m W x :=
  e64IRG_runM (fun m pool x => e64QKerIR_evalM m pool nf W x) false name m x

end Mathri.Erf
