/-
The binary32 `atan` `p0` program, in a rounding mode `m`: the program of
`Mathri.Atan.F32.AnyMode.Fn` around a core given as an argument, with the last rounding
`Mathri.F32.rndBIR` (the conversion in round-to-nearest, on the words in the other modes). Around
the core with FMA `Mathri.Atan.atKFmaIR` it is `mathri_atanf_p0` (`atanfFnFma`); around the
FMA-free `Mathri.Atan.atKIR`, its FMA-free variant (`atanfFnB`). `…_runM`: the program run in `m`
is the model, the shell `atanfGB` around the kernel `Mathri.Atan.atanKerGM` of the core in `m`.
(`asinf` and `acosf` p0 run another kernel: `Mathri.Atan.F32.P0.Fn`.)
-/
module

public import Mathri.Atan.F32.AnyMode.Fn
public import Mathri.Atan.F32.P0.Kernel
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (nan32 sgnOr wordOf)

/-! ## The shells -/

/-- `atanf` around a kernel on `ax`, its last rounding `rndBF m`. -/
def atanfGB (m : Mode) (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then x
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    sgnOr (ExecFloat.Binary.abs (F32.rndBF m (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then
    ExecFloat.Binary.ofNatBits ((wPI2f ^^^ (wordOf x &&& 0x80000000#32)).toNat)
  else nan32

/-! ## The programs -/

section
variable (core : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64)

/-- `|atan|` around `core`, in a context `[ax, …]`. -/
def atanKerGIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "atan(a) in binary64, a = |x|: the core for a <= 1, else pi/2 - atan(1/a).") <|
  .let_ "a" (.ext (.ofBits (v# 0)))
  (.ite (.ult (v# 1) (.word 0x3f800001#32))
    (.let_ "q" (v# 0) core)
    (.sub64 (.f64 wPI2) (.let_ "q" (.div64 (.f64 wOne) (v# 0)) core)))

/-- `atanf` around `core`. -/
def atanfIRB : Exp [.f32] .f32 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "atanf: |x| < 2^-12 returns x (underflow flag); finite x is the binary64 kernel on
      |x| rounded to binary32, made nonnegative and given the sign of x; +-inf gives +-pi/2,
      NaN gives NaN.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x39800000#32))
    (.flag .underflow (v# 2) (v# 2))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ofBits (.xor (.bits (.abs (F32.rndBIR (atanKerGIR core))))
        (.and (v# 1) (.word 0x80000000#32))))
      (.ite (.ult (v# 0) (.word 0x7f800001#32))
        (.ofBits (.xor (.word wPI2f) (.and (v# 1) (.word 0x80000000#32))))
        (.ofBits (.word 0x7fc00000#32))))))

end

/-- `mathri_atanf_p0`. -/
def atanfFnFma (W : AtWords) (name : String) : Fn1 := ⟨name, atanfIRB (atKFmaIR W)⟩
/-- `mathri_atanf_p0` without FMA. -/
def atanfFnB (W : AtWords) (name : String) : Fn1 := ⟨name, atanfIRB (atKIR W)⟩

/-! ## The programs in the mode `m` are the models -/

section
variable (m : Mode) {core : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64} {KF : Binary64 → Binary64}
  (hc : ∀ {Γ : List Ty} (q : Binary64) (ρ : Env Γ),
    core.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons q ρ) = KF q)
include hc

private theorem atanKerGIR_evalM {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (atanKerGIR core).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) =
      atanKerGM m KF ax := by
  simp only [atanKerGIR, Exp.evalM, Env.get, hc, decide_eq_true_eq]
  rfl

private theorem atanfIRB_evalM (x : Binary32) :
    (atanfIRB core).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      atanfGB m (atanKerGM m KF) x := by
  unfold atanfIRB
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, atanKerGIR_evalM m hc, decide_eq_true_eq]
  rfl

end

section
variable (m : Mode) (W : AtWords) (name : String) (x : Binary32)

private theorem fmaCore {Γ : List Ty} (q : Binary64) (ρ : Env Γ) :
    (atKFmaIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons q ρ) = atKFmaM m W q :=
  atKFmaIR_evalM m _ W q ρ

private theorem nCore {Γ : List Ty} (q : Binary64) (ρ : Env Γ) :
    (atKIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons q ρ) = atKM m W q :=
  atKIR_evalM m _ W q ρ

theorem atanfFnFma_runM :
    (atanfFnFma W name).runM m x = atanfGB m (atanKerGM m (atKFmaM m W)) x :=
  atanfIRB_evalM m (fmaCore m W) x

theorem atanfFnB_runM : (atanfFnB W name).runM m x = atanfGB m (atanKerGM m (atKM m W)) x :=
  atanfIRB_evalM m (nCore m W) x

end

end Mathri.Atan
