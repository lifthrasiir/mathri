/-
The binary32 `atan2` `p0` programs, in a rounding mode `m`: the general case of
`Mathri.Atan2.F32.AnyMode.Fn` around a core given as an argument, with the last rounding
`Mathri.F32.rndBIR` (the conversion in round-to-nearest, on the words in the other modes), in the
shell `Mathri.Atan2.atan2fIR`. Around the core with FMA `Mathri.Atan.atKFmaIR` it is
`mathri_atan2f_p0` (`atan2fFnFma`), around the FMA-free `Mathri.Atan.atKIR` its FMA-free variant
(`atan2fFnB`). `…_runM`: the program run in `m` is the model, the shell around `a2fGenGM` of the
core in `m`.
-/
module

public import Mathri.Atan2.F32.AnyMode.Fn
public import Mathri.Atan.F32.P0.Core
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (AtWords atKM atKIR atKIR_evalM atKFmaM atKFmaIR atKFmaIR_evalM ofWM wOne wPI2
  wPI)

/-! ## The model in the mode `m` -/

section
variable (m : Mode) (K : Binary64 → Binary64)

/-- `r` from the core `K` in the mode `m`: `K`, `π/2 - K`, `π - K` or `π/2 + K`. -/
def a2fRGM (xpos inv : Bool) (q : Binary64) : Binary64 :=
  let k := K q
  if xpos then (if inv then sub64M m (f64w wPI2) k else k)
  else (if inv then add64M m (f64w wPI2) k else sub64M m (f64w wPI) k)

/-- The general case after the choice of `a`, `b`, around the core `K` in the mode `m`. -/
def a2fBodyGM (a b : Binary64) (xpos inv : Bool) : BitVec 32 :=
  let q0 := div64M m a b
  if decide ((if xpos then (if inv then f64w wOne else q0) else f64w wOne) < f64w w2m12) then
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (F32.rndBF m
      (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q0) - 1#64).toNat)))
  else
    let q := if decide (q0 < f64w w2m60) then f64w 0 else q0
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (F32.rndBF m (a2fRGM m K xpos inv q)))

/-- The general case on `ux`, `ax`, `ay` (finite, nonzero) around the core `K` in the mode `m`. -/
def a2fGenGM (ux ax ay : BitVec 32) : BitVec 32 :=
  let inv := decide (ax.toNat < ay.toNat)
  a2fBodyGM m K (ofWM m (if inv then ax else ay)) (ofWM m (if inv then ay else ax))
    (decide (ux.toNat < (0x80000000#32).toNat)) inv

end

/-! ## The programs -/

/-- The general case around `core`, in a context `[ux, ax, ay, …]`. -/
def a2fGenIRB (core : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.u32 :: .u32 :: .u32 :: Γ) .u32 :=
  -- [inv, ux, ax, ay]
  .note (.rem "atan2f _p0, general case (both finite, nonzero): q0 = a/b with a <= b the") <|
  .note (.rem "magnitudes |x|, |y| in binary64. inv: |y| > |x|.") <|
  .let_ "inv" (.ult (v# 1) (v# 2))
  -- [mn, inv, ux, ax, ay]
  (.let_ "mn" (.ite (v# 0) (v# 2) (v# 3))
  -- [mx, mn, inv, ux, ax, ay]
  (.let_ "mx" (.ite (v# 1) (v# 4) (v# 3))
  -- [a, mx, mn, inv, ux, ax, ay]
  (.let_ "a" (.ext (.ofBits (v# 1)))
  -- [b, a, mx, mn, inv, ux, ax, ay]
  (.let_ "b" (.ext (.ofBits (v# 1)))
  -- [q0, b, a, mx, mn, inv, ux, ax, ay]
  (.let_ "q0" (.div64 (v# 1) (v# 0))
  -- [xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
  (.let_ "xpos" (.ult (v# 6) (.word 0x80000000#32))
  (.note (.rem "\nTiny case (x > 0, |y| <= |x|, q0 < 2^-12): round the binary64 just below q0") <|
   .note (.rem "to binary32.") <|
  .ite (.lt64 (.ite (v# 0) (.ite (v# 6) (.f64 wOne) (v# 1)) (.f64 wOne)) (.f64 w2m12))
    (.bits (F32.rndBIR (.ofBits64 (.isub (.bits64 (v# 1)) (.word 1#64)))))
    -- [q, xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
    (.note (.rem "\nq0 < 2^-60 is replaced by 0 for the core.") <|
    .let_ "q" (.ite (.lt64 (v# 1) (.f64 w2m60)) (.f64 0) (v# 1))
    -- [k, q, xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
    (.let_ "k" core
    (.note (.rem "k = arctan q; the angle is k, pi/2 - k, pi - k or pi/2 + k by x > 0 and inv;") <|
     .note (.rem "then the last rounding, in any rounding mode.") <|
    .bits (F32.rndBIR (.ite (v# 2)
        (.ite (v# 8) (.sub64 (.f64 wPI2) (v# 0)) (v# 0))
        (.ite (v# 8) (.add64 (.f64 wPI2) (v# 0)) (.sub64 (.f64 wPI) (v# 0)))))))))))))))

/-- `mathri_atan2f_p0`. -/
def atan2fFnFma (W : AtWords) (name : String) : Fn2 := ⟨name, atan2fIR (a2fGenIRB (atKFmaIR W))⟩

/-- `mathri_atan2f_p0` without FMA. -/
def atan2fFnB (W : AtWords) (name : String) : Fn2 := ⟨name, atan2fIR (a2fGenIRB (atKIR W))⟩

/-! ## The programs in the mode `m` are the models -/

section
variable (m : Mode) (pool : Nat → Binary32)

private theorem a2fGenIRB_evalM {core : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64}
    {KF : Binary64 → Binary64}
    (hc : ∀ {Γ : List Ty} (q : Binary64) (ρ : Env Γ), core.evalM m pool (.cons q ρ) = KF q)
    {Γ : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ) :
    (a2fGenIRB core).evalM m pool (.cons ux (.cons ax (.cons ay ρ))) = a2fGenGM m KF ux ax ay := by
  simp only [a2fGenIRB, Exp.evalM, Env.get, hc, F32.rndBIR_evalM]
  rfl

private theorem a2fMagIR_evalM' {Γ : List Ty}
    {gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32}
    {genF : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ'),
      gen.evalM m pool (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (ax ay ux : BitVec 32) (ρ : Env Γ) :
    (a2fMagIR gen).evalM m pool (.cons ax (.cons ay (.cons ux ρ))) = a2fMag genF ux ax ay := by
  simp only [a2fMagIR, Exp.evalM, Env.get, hgen, decide_eq_true_eq]
  rfl

private theorem atan2fIR_evalM' {gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32}
    {genF : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ'),
      gen.evalM m pool (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (y x : Binary32) :
    (atan2fIR gen).evalM m pool (.cons x (.cons y .nil)) = atan2fG genF y x := by
  simp only [atan2fIR, Exp.evalM, Env.get, a2fMagIR_evalM' m pool hgen, decide_eq_true_eq]
  rfl

end

theorem atan2fFnFma_runM (m : Mode) (W : AtWords) (name : String) (y x : Binary32) :
    (atan2fFnFma W name).runM m y x = atan2fG (a2fGenGM m (atKFmaM m W)) y x :=
  atan2fIR_evalM' m _ (fun ux ax ay ρ =>
    a2fGenIRB_evalM m _ (fun q ρ => atKFmaIR_evalM m _ W q ρ) ux ax ay ρ) y x

theorem atan2fFnB_runM (m : Mode) (W : AtWords) (name : String) (y x : Binary32) :
    (atan2fFnB W name).runM m y x = atan2fG (a2fGenGM m (atKM m W)) y x :=
  atan2fIR_evalM' m _ (fun ux ax ay ρ =>
    a2fGenIRB_evalM m _ (fun q ρ => atKIR_evalM m _ W q ρ) ux ax ay ρ) y x

end Mathri.Atan2
