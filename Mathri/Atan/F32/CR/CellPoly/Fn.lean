/-
The binary32 arctangent with one polynomial, correctly rounded in every rounding mode
(`mathri_atanf_cr` after RLIBM; docs/cellpoly.md, docs/atanf.md "CellPoly"), as a MathriIR
program and its Lean model in the mode `m`:

    ux = bits(x), ax = ux & 0x7fffffff, a = |x|
    ax < 2^-12          → rnd(x·(1 - 2^-26))          exact, inside the cell of `arctan x`
    x = ±∞              → rnd(±RN(π/2))
    x NaN               → NaN
    ux listed in E      → rnd(z), z its binary64 (an exception, `cpExc`; by a perfect hash)
    otherwise           → rnd(±y), y the kernel on `a`:

    i = 0                  for a < 2^-6
      = ax/2^19 - 1935     for 2^-6 ≤ a < 64      (binade and the top four bits of a)
      = 193                for a ≥ 64
    h = (a - C[i])/(1 + a·C[i])    for a < 64   (`a - C[i]`, `a·C[i]` exact)
      = -1/a                       for a ≥ 64
    q = h²·(c2 + h²·(c4 + h²·c6))
    y = T[i] + (h + h·q)

with `T[i] ≈ arctan C[i]` (`T[193] ≈ π/2`), so that `y ≈ arctan a` (`Mathri.Real.arctan_sub_eq`).
Every binary64 operation rounds in the caller's mode, the final conversion included. The tables
have 256 entries (the IR's tables have a power-of-two length); those past 193 are never read.
-/
module

public import Mathri.F64.Mode
public import Mathri.F32.CellPoly
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (wordOf)

/-- The words of an instance: the coefficients and the tables `C[i]`, `T[i]` (256 entries). -/
structure ACPWords where
  wC2 : Nat
  wC4 : Nat
  wC6 : Nat
  C : List (BitVec 64)
  T : List (BitVec 64)

/-- `1 - 2^-26`. -/
def wACPTiny : Nat := 0x3feffffff8000000

/-- `RN(π/2)`. -/
def wACPPi2 : Nat := 0x3ff921fb54442d18

/-- `1`. -/
def wACPOne : Nat := 0x3ff0000000000000

/-- `-1`. -/
def wACPM1 : Nat := 0xbff0000000000000

/-- The table index of `ax`, the word of `a = |x|`. -/
def acpIdx (ax : BitVec 32) : BitVec 32 :=
  if ax.toNat < (0x3c800000#32).toNat then 0#32
  else if ax.toNat < (0x42800000#32).toNat then (ax >>> 19) - 1935#32
  else 193#32

/-- The table entry `i`. -/
def acpTab (T : List (BitVec 64)) (i : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD (i.toNat % T.length) 0).toNat

section
variable (m : Mode)

/-- The reduced argument `h` of `a` (of the word `ax`) in the mode `m`. -/
def acpRedM (W : ACPWords) (ax : BitVec 32) : Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  let c := acpTab W.C (acpIdx ax)
  if ax.toNat < (0x42800000#32).toNat then
    div64M m (sub64M m a c) (add64M m (f64w wACPOne) (mul64M m a c))
  else div64M m (f64w wACPM1) a

/-- `q = h²·(c2 + h²·(c4 + h²·c6))` in the mode `m`. -/
def acpPolyM (W : ACPWords) (h : Binary64) : Binary64 :=
  let r2 := mul64M m h h
  mul64M m r2 (add64M m (f64w W.wC2) (mul64M m r2 (add64M m (f64w W.wC4)
    (mul64M m r2 (f64w W.wC6)))))

/-- The kernel `y ≈ arctan a` in the mode `m`, from the word `ax` of `a`. -/
def acpKerM (W : ACPWords) (ax : BitVec 32) : Binary64 :=
  let h := acpRedM m W ax
  add64M m (acpTab W.T (acpIdx ax)) (add64M m h (mul64M m h (acpPolyM m W h)))

/-- `y` with the sign of `ux`. -/
def acpSgn (ux : BitVec 32) (y : Binary64) : Binary64 :=
  if ux.toNat < (0x80000000#32).toNat then y else -y

end

/-- The model of `acpIR` in the mode `m`. -/
def acpF (m : Mode) (W : ACPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := wordOf x
  if (ux &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then
    rndM m (mul64M m (extM m x) (f64w wACPTiny))
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    cpExc m E ux (rndM m (acpSgn ux (acpKerM m W (ux &&& 0x7fffffff#32))))
  else if (ux &&& 0x7fffffff#32) = 0x7f800000#32 then rndM m (acpSgn ux (f64w wACPPi2))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The index in a context `[ax, …]`. -/
def acpIdxIR {Γ : List Ty} : Exp (.u32 :: Γ) .u32 :=
  .ite (.ult (v# 0) (.word 0x3c800000#32)) (.word 0#32)
    (.ite (.ult (v# 0) (.word 0x42800000#32)) (.isub (.shr (v# 0) 19) (.word 1935#32))
      (.word 193#32))

/-- The kernel in a context `[ux, x]`. -/
def acpKerIR (W : ACPWords) : Exp [.u32, .f32] .f64 :=
  -- ax: [ax, ux, x]
  .note (.rem "arctan(a) for a = |x|, one polynomial for all cells.
      i = the cell: 0 below 2^-6, the binade and top four bits of a, 193 from 64 up.") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  -- a: [a, ax, ux, x]
  (.let_ "a" (.ext (.ofBits (v# 0)))
  -- i: [i, a, ax, ux, x]
  (.let_ "i" (.let_ "ax" (v# 1) acpIdxIR)
  -- c: [c, i, a, ax, ux, x]
  (.let_ "c" (.ofBits64 (.table "" W.C (v# 0)))
  -- h: [h, c, i, a, ax, ux, x]
  (.note (.rem "\nWith c = C[i]: atan(a) = atan(c) + atan(h), h = (a - c)/(1 + a*c) (a - c and
      a*c exact); h = -1/a from a = 64 up, where atan(c) is pi/2.") <|
   .let_ "h" (.ite (.ult (v# 3) (.word 0x42800000#32))
      (.div64 (.sub64 (v# 2) (v# 0)) (.add64 (.f64 wACPOne) (.mul64 (v# 2) (v# 0))))
      (.div64 (.f64 wACPM1) (v# 2)))
  -- r2: [r2, h, c, i, a, ax, ux, x]
  (.note (.rem "atan(h) = h + h*q, q = r2*(c2 + r2*(c4 + r2*c6)), r2 = h^2.") <|
   .let_ "r2" (.mul64 (v# 0) (v# 0))
  -- q: [q, r2, h, c, i, a, ax, ux, x]
  (.let_ "q" (.mul64 (v# 0) (.add64 (.f64 W.wC2) (.mul64 (v# 0) (.add64 (.f64 W.wC4)
      (.mul64 (v# 0) (.f64 W.wC6))))))
  (.add64 (.ofBits64 (.table "" W.T (v# 4))) (.add64 (v# 2) (.mul64 (v# 2) (v# 0))))))))))

/-- `y` with the sign of `ux`, in a context `[ux, …]`. -/
def acpSgnIR {Γ : List Ty} (y : Exp (.u32 :: Γ) .f64) : Exp (.u32 :: Γ) .f64 :=
  .let_ "y" y (.ite (.ult (v# 1) (.word 0x80000000#32)) (v# 0) (.neg64 (v# 0)))

/-- The MathriIR of the program. -/
def acpIR (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "atanf, correctly rounded in every rounding mode: |x| < 2^-12 is x*(1 - 2^-26);
      finite x is the kernel with the sign of x, with listed exceptions; +-inf gives +-pi/2;
      NaN gives NaN.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.rnd (.mul64 (.ext (v# 1)) (.f64 wACPTiny)))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (cpExcIR H E (.rnd (acpSgnIR (acpKerIR W))))
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
        (.rnd (acpSgnIR (.opq64 (.f64 wACPPi2))))
        (.ofBits (.word 0x7fc00000#32)))))

/-- The program. -/
def acpFn (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, acpIR W E H⟩

private theorem acpSgnIR_evalM (m : Mode) {Γ : List Ty} (y : Exp (.u32 :: Γ) .f64)
    (ux : BitVec 32) (ρ : Env Γ) :
    (acpSgnIR y).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      acpSgn ux (y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  simp only [acpSgnIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold acpSgn
  rfl

private theorem acpKerIR_evalM (m : Mode) (W : ACPWords) (ux : BitVec 32) (x : Binary32) :
    (acpKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = acpKerM m W (ux &&& 0x7fffffff#32) := by
  simp only [acpKerIR, acpIdxIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold acpKerM acpRedM acpPolyM acpTab acpIdx
  split_ifs <;> rfl

/-- **The program in the mode `m` is the model.** -/
theorem acpFn_runM (m : Mode) (W : ACPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (acpFn W E H name).runM m x = acpF m W E x := by
  unfold acpFn Fn1.runM acpIR acpF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, acpSgnIR_evalM,
    acpKerIR_evalM]
  rfl

end Mathri.Atan
