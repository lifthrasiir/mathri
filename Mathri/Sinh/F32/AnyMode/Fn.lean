/-
The binary32 `sinh`, `cosh` and `tanh` with their last rounding on the words (`sinhfFnW`,
`coshfFnW`, `tanhfFnW`: `mathri_<f>_p0`) in a rounding mode `m`: the shells of
`Mathri.Sinh.F32.Fn` without exceptions, the kernel rounded by `Mathri.F32.rndWIR` (which raises
underflow below `2^-126`, so the shell's own underflow flag on a subnormal `x` goes). The kernels
`sinhKerM m`, `coshKerM m`, `tanhKerM m` have every binary64 operation and the extensions round in
`m` (`E⁺`, `E⁻` are `Mathri.Exp.efKerM m`); the last rounding (`Mathri.F32.rndWF`) has no mode.
`…FnW_runM`: the program run in `m` (`Mathri.IR.Fn1.runM`) is the model. `sinhfFnR` and `coshfFnR`
are the same programs with the hardware's last rounding, for round-to-nearest (`…FnR_run`).
-/
module

public import Mathri.Sinh.F32.Fn
public import Mathri.Exp.F32.AnyMode.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F32 (nan32 sgnOr wordOf)

/-! ## The Lean models -/

section
variable (m : Mode)

/-- `E⁺ ≈ e^a` in the mode `m`, on `ax`. -/
def shEPM (S : ShWords) (ax : BitVec 32) : Binary64 := efKerM m S.E (w32 ax)

/-- `E⁻ ≈ e^-a` in the mode `m`, on `ax`. -/
def shENM (S : ShWords) (ax : BitVec 32) : Binary64 :=
  efKerM m S.E (w32 (ax ||| 0x80000000#32))

/-- The odd polynomial in the mode `m`. -/
def shPolyM (S : ShWords) (a : Binary64) : Binary64 :=
  let a2 := mul64M m a a
  add64M m a (mul64M m (mul64M m a a2) (add64M m (f64w S.wS3) (mul64M m a2 (add64M m (f64w S.wS5)
    (mul64M m a2 (add64M m (f64w S.wS7) (mul64M m a2 (f64w S.wS9))))))))

/-- `sinh a` in the mode `m`, on `ax`. -/
def sinhKerM (S : ShWords) (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x3e000000#32).toNat then shPolyM m S (extM m (w32 ax))
  else mul64M m (sub64M m (shEPM m S ax) (shENM m S ax)) (f64w wHalf)

/-- `cosh a` in the mode `m`, on `ax`. -/
def coshKerM (S : ShWords) (ax : BitVec 32) : Binary64 :=
  mul64M m (add64M m (shEPM m S ax) (shENM m S ax)) (f64w wHalf)

/-- `tanh a` in the mode `m`, on `ax`. -/
def tanhKerM (S : ShWords) (ax : BitVec 32) : Binary64 :=
  ExecFloat.Binary.div (sinhKerM m S ax) (coshKerM m S ax) m

end

/-- The whole `sinhf` around a binary32 result `fin ax` below the threshold. -/
def sinhfGW (fin : BitVec 32 → Binary32) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat then
    sgnOr (fin (wordOf x &&& 0x7fffffff#32)) (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then sgnInf x
  else nan32

/-- The whole `coshf` around a binary32 result `fin ax` below the threshold. -/
def coshfGW (fin : BitVec 32 → Binary32) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat then
    fin (wordOf x &&& 0x7fffffff#32)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then
    ExecFloat.Binary.ofNatBits 0x7f800000
  else nan32

/-- The whole `tanhf` around a binary32 result `fin ax` below `10`. -/
def tanhfGW (fin : BitVec 32 → Binary32) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat then
    sgnOr (fin (wordOf x &&& 0x7fffffff#32)) (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then sgnOne x
  else nan32

/-! ## The programs -/

/-- `oddIR` without exceptions, the kernel rounded by `rd`: on the words (`F32.rndWIR`, which raises
underflow where the result is below `2^-126`), or by the hardware (`.rnd`, for round-to-nearest). -/
def oddIRW (lim big : BitVec 32) (ker : Exp [.u32, .u32, .f32] .f64)
    (fl : Exp [.u32, .u32, .f32] .f32 → Exp [.u32, .u32, .f32] .f32 := id)
    (rd : Exp [.u32, .u32, .f32] .f64 → Exp [.u32, .u32, .f32] .f32 := F32.rndWIR) :
    Exp [.f32] .f32 :=
  -- [ux, x], then [ax, ux, x]
  .let_ (.bits (.var .zero))
  (.let_ (.and (.var .zero) (.word 0x7fffffff#32))
  (.ite (.ult (.var .zero) (.word lim))
    (.ofBits (.xor (.bits (rd ker)) (.and (.var (.succ .zero)) (.word 0x80000000#32))))
    (.ite (.ult (.var .zero) (.word 0x7f800001#32))
      (fl (.ofBits (.xor (.word big) (.and (.var (.succ .zero)) (.word 0x80000000#32)))))
      (.ofBits (.word 0x7fc00000#32)))))

/-- `coshfIR` without exceptions, the kernel rounded by `rd` (as `oddIRW`). -/
def coshfIRW (S : ShWords)
    (rd : Exp [.u32, .u32, .f32] .f64 → Exp [.u32, .u32, .f32] .f32 := F32.rndWIR) :
    Exp [.f32] .f32 :=
  .let_ (.bits (.var .zero))
  (.let_ (.and (.var .zero) (.word 0x7fffffff#32))
  (.ite (.ult (.var .zero) (.word 0x42b2d4fd#32))
    (rd (coshKerIR S))
    (.ite (.ult (.var .zero) (.word 0x7f800001#32))
      (ovfIR (.ofBits (.word 0x7f800000#32)))
      (.ofBits (.word 0x7fc00000#32)))))

/-- `mathri_sinhf_p0`. -/
def sinhfFnW (S : ShWords) (name : String) : Fn1 :=
  ⟨name, oddIRW 0x42b2d4fd#32 0x7f800000#32 (sinhKerIR S) ovfIR⟩

/-- `mathri_coshf_p0`. -/
def coshfFnW (S : ShWords) (name : String) : Fn1 :=
  ⟨name, coshfIRW S⟩

/-- The hardware's conversion, raising underflow on a result below `2^-126` (Annex F: `sinh` of a
subnormal `x` is `x` rounded, exactly, but the function is inexact there). -/
def rndUfIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f32 :=
  .let_ (.rnd a) (.flag .underflow (.var .zero) (.var .zero))

/-- `mathri_sinhf_p0` for round-to-nearest: the kernel rounded by the hardware. -/
def sinhfFnR (S : ShWords) (name : String) : Fn1 :=
  ⟨name, oddIRW 0x42b2d4fd#32 0x7f800000#32 (sinhKerIR S) ovfIR rndUfIR⟩

/-- `mathri_coshf_p0` for round-to-nearest: the kernel rounded by the hardware. -/
def coshfFnR (S : ShWords) (name : String) : Fn1 :=
  ⟨name, coshfIRW S .rnd⟩

/-- `mathri_tanhf_p0`. -/
def tanhfFnW (S : ShWords) (name : String) : Fn1 :=
  ⟨name, oddIRW 0x41200000#32 0x3f800000#32 (tanhKerIR S)⟩

/-! ## The programs in the mode `m` compute the models -/

section
variable (m : Mode) (pool : Nat → Binary32)

private theorem shExpIR_evalM (E : EfWords) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (shExpIR E).evalM m pool (.cons x ρ) = efKerM m E x := by
  simp only [shExpIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

private theorem shPolyIR_evalM (S : ShWords) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (shPolyIR S).evalM m pool (.cons a ρ) = shPolyM m S a := by
  simp only [shPolyIR, Exp.evalM, Env.get]
  rfl

private theorem shExpsIR_evalM (S : ShWords) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .u32 :: Γ) t) (ax : BitVec 32) (ρ : Env Γ) :
    (shExpsIR S body).evalM m pool (.cons ax ρ) =
      body.evalM m pool (.cons (shENM m S ax) (.cons (shEPM m S ax) (.cons ax ρ))) := by
  simp only [shExpsIR, Exp.evalM, Env.get, shExpIR_evalM]
  rfl

private theorem sinhKerIR_evalM (S : ShWords) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (sinhKerIR S).evalM m pool (.cons ax ρ) = sinhKerM m S ax := by
  simp only [sinhKerIR, Exp.evalM, Env.get, shPolyIR_evalM, shExpsIR_evalM, decide_eq_true_eq]
  rfl

private theorem coshKerIR_evalM (S : ShWords) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (coshKerIR S).evalM m pool (.cons ax ρ) = coshKerM m S ax := by
  simp only [coshKerIR, shCosIR, Exp.evalM, Env.get, shExpsIR_evalM]
  rfl

private theorem tanhKerIR_evalM (S : ShWords) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (tanhKerIR S).evalM m pool (.cons ax ρ) = tanhKerM m S ax := by
  simp only [tanhKerIR, shSinIR, shCosIR, Exp.evalM, Env.get, shPolyIR_evalM, shExpsIR_evalM,
    decide_eq_true_eq]
  rfl

end

/-- **`sinhf` in the mode `m` is the model.** -/
theorem sinhfFnW_runM (m : Mode) (S : ShWords) (name : String) (x : Binary32) :
    (sinhfFnW S name).runM m x = sinhfGW (fun ax => F32.rndWF (sinhKerM m S ax)) x := by
  unfold Fn1.runM sinhfFnW oddIRW
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, sinhKerIR_evalM, decide_eq_true_eq]
  rfl

/-- **`tanhf` in the mode `m` is the model.** -/
theorem tanhfFnW_runM (m : Mode) (S : ShWords) (name : String) (x : Binary32) :
    (tanhfFnW S name).runM m x = tanhfGW (fun ax => F32.rndWF (tanhKerM m S ax)) x := by
  unfold Fn1.runM tanhfFnW oddIRW
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, tanhKerIR_evalM, decide_eq_true_eq]
  rfl

/-- **`coshf` in the mode `m` is the model.** -/
theorem coshfFnW_runM (m : Mode) (S : ShWords) (name : String) (x : Binary32) :
    (coshfFnW S name).runM m x = coshfGW (fun ax => F32.rndWF (coshKerM m S ax)) x := by
  unfold Fn1.runM coshfFnW coshfIRW
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, coshKerIR_evalM, decide_eq_true_eq]
  rfl

/-- **`sinhfFnR` is the model** in round-to-nearest. -/
theorem sinhfFnR_run (S : ShWords) (name : String) (x : Binary32) :
    (sinhfFnR S name).run x = sinhfGW (fun ax => F64.rndF (sinhKerM .nearest S ax)) x := by
  rw [← Fn1.runM_nearest]
  unfold Fn1.runM sinhfFnR oddIRW rndUfIR
  simp only [Exp.evalM, Env.get, sinhKerIR_evalM, decide_eq_true_eq]
  rfl

/-- **`coshfFnR` is the model** in round-to-nearest. -/
theorem coshfFnR_run (S : ShWords) (name : String) (x : Binary32) :
    (coshfFnR S name).run x = coshfGW (fun ax => F64.rndF (coshKerM .nearest S ax)) x := by
  rw [← Fn1.runM_nearest]
  unfold Fn1.runM coshfFnR coshfIRW
  simp only [Exp.evalM, Env.get, coshKerIR_evalM, decide_eq_true_eq]
  rfl

end Mathri.Sinh
