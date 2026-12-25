/-
The binary32 `sinh`, `cosh` and `tanh` `p0` programs with the last rounding `Mathri.F32.rndBIR`
(the conversion in round-to-nearest, on the words in the other modes): the shells
`Mathri.Sinh.oddIRW` and `Mathri.Sinh.coshfIRW` with `rndBIR` in place of `rndWIR` (`oddIRB`,
`coshfIRB`), around the kernels of `Mathri.Sinh.F32.Fn` on any `exp` kernel and odd polynomial
(`sinhKerGIR`, `coshKerGIR`, `tanhKerGIR`). With FMA (`…FnFma`, `mathri_<f>_p0`): the `exp` kernel
with FMA (`Mathri.Exp.efKerFmaM`, `shExpFmaIR`) and the polynomial with FMA
(`Mathri.Sinh.shPolyFmaIR`); without (`…FnB`, their FMA-free variants): the kernels of
`Mathri.Sinh.F32.Fn`. `…_runM`: the program run in the mode `m` is the model, on the kernels
`Mathri.Sinh.sinhKerGM`, `Mathri.Sinh.coshKerGM`, `Mathri.Sinh.tanhKerGM`.
-/
module

public import Mathri.Sinh.F32.AnyMode.Fn
public import Mathri.Sinh.F32.P0.Poly
public import Mathri.Sinh.F32.P0.TanhKernel
public import Mathri.Exp.F32.P0.Fn
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats

/-! ## The kernels -/

/-- `e^x` by the `exp` kernel with FMA, in a context `[x, …]` (`Mathri.Exp.efKerFmaIR` on any
context). -/
def shExpFmaIR (E : EfWords) {Γ : List Ty} : Exp (.f32 :: Γ) .f64 :=
  -- [xd, x, …]
  .note (.rem "e^x by the kernel of expf: t ~ x/log 2; adding the shifter rounds t to the table's \
      grid as s.") <|
    .let_ "xd" (.ext (v# 0))
  -- [t, xd, x, …]
  (.let_ "t" (.mul64 (v# 0) (.f64 E.wIH))
  -- [s, t, xd, x, …]
  (.let_ "s" (.add64 (v# 0) (.f64 wSH))
  -- [r, s, t, xd, x, …]
  (.note (.rem "r is the rest, with the low part of 1/log 2; sb, the bits of s, holds the table \
      index and the exponent.") <|
    .let_ "r" (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH))) (.mul64 (v# 2) (.f64 E.wIL)))
  -- [sb, r, s, t, xd, x, …]
  (.let_ "sb" (.bits64 (v# 1)) (e2CoreFmaIR E.W)))))

/-- `E⁺` and `E⁻` by the `exp` kernel `ex`, then `body`, in a context `[ax, …]`. -/
def shExpsGIR (ex : {Γ : List Ty} → Exp (.f32 :: Γ) .f64) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .u32 :: Γ) t) : Exp (.u32 :: Γ) t :=
  -- [ep, ax, …]
  .note (.rem "ep ~ e^a and en ~ e^-a.") <| .let_ "ep" (.let_ "a" (.ofBits (v# 0)) ex)
  -- [en, ep, ax, …]
  (.let_ "en" (.let_ "na" (.ofBits (.or (v# 1) (.word 0x80000000#32))) ex) body)

/-- `sinh a` from `ax` by the polynomial `poly`, in a context `[en, ep, ax, …]`. -/
def shSinGIR (poly : {Γ : List Ty} → Exp (.f64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "\nsinh a: the polynomial below 1/8, where the difference would cancel, else (e^a - \
      e^-a)/2.") <|
  .ite (.ult (v# 2) (.word 0x3e000000#32))
    (.let_ "a" (.ext (.ofBits (v# 2))) poly)
    (.mul64 (.sub64 (v# 1) (v# 0)) (.f64 wHalf))

/-- `sinh a`, in a context `[ax, …]`: the exponentials only off the polynomial. -/
def sinhKerGIR (ex : {Γ : List Ty} → Exp (.f32 :: Γ) .f64)
    (poly : {Γ : List Ty} → Exp (.f64 :: Γ) .f64) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "sinh a: the polynomial below 1/8, else (e^a - e^-a)/2.") <|
  .ite (.ult (v# 0) (.word 0x3e000000#32))
    (.let_ "a" (.ext (.ofBits (v# 0))) poly)
    (shExpsGIR ex (.mul64 (.sub64 (v# 1) (v# 0)) (.f64 wHalf)))

/-- `cosh a`, in a context `[ax, …]`. -/
def coshKerGIR (ex : {Γ : List Ty} → Exp (.f32 :: Γ) .f64) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  shExpsGIR ex shCosIR

/-- `tanh a`, in a context `[ax, …]`. -/
def tanhKerGIR (ex : {Γ : List Ty} → Exp (.f32 :: Γ) .f64)
    (poly : {Γ : List Ty} → Exp (.f64 :: Γ) .f64) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  shExpsGIR ex (.div64 (shSinGIR poly) shCosIR)

/-! ## The shells -/

/-- `Mathri.Sinh.oddIRW` with the last rounding `Mathri.F32.rndBIR`, which raises underflow on a
result below `2^-126` (Annex F: `sinh` and `tanh` of a subnormal `x` are inexact): the rounding on
the words raises it, but in round-to-nearest the kernel's binary64 value there is often `x`
itself, whose conversion is exact and raises nothing, so the shell raises it on the rounded result
(`.flag .underflow`, which leaves the value as it is). -/
def oddIRB (lim big : BitVec 32) (ker : Exp [.u32, .u32, .f32] .f64)
    (fl : Exp [.u32, .u32, .f32] .f32 → Exp [.u32, .u32, .f32] .f32 := id) : Exp [.f32] .f32 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "Odd function: compute on |x| (ax is its bits), then give the result the sign of \
      x.") <|
    .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word lim))
    (.ofBits (.xor (.bits (.note (.rem "Raise underflow from the rounded result: for a subnormal \
        x the conversion alone may be exact.") <|
      .let_ "y" (F32.rndBIR ker) (.flag .underflow (v# 0) (v# 0))))
      (.and (v# 1) (.word 0x80000000#32))))
    (.note (.rem "\nAt and above the limit: a constant with the sign of x; NaN for NaN.") <|
      .ite (.ult (v# 0) (.word 0x7f800001#32))
      (fl (.ofBits (.xor (.word big) (.and (v# 1) (.word 0x80000000#32)))))
      (.ofBits (.word 0x7fc00000#32)))))

/-- `Mathri.Sinh.coshfIRW` with the kernel `ker` and the last rounding `Mathri.F32.rndBIR`. -/
def coshfIRB (ker : Exp [.u32, .u32, .f32] .f64) : Exp [.f32] .f32 :=
  .note (.rem "cosh is even: it depends only on |x| (ax is its bits).") <| .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x42b2d4fd#32))
    (F32.rndBIR ker)
    (.note (.rem "\n|x| at least 0x42b2d4fd (about 89.4): overflow to +inf; NaN for NaN.") <|
      .ite (.ult (v# 0) (.word 0x7f800001#32))
      (ovfIR (.ofBits (.word 0x7f800000#32)))
      (.ofBits (.word 0x7fc00000#32)))))

/-! ## The programs -/

/-- `mathri_sinhf_p0` with FMA. -/
def sinhfFnFma (S : ShWords) (name : String) : Fn1 :=
  ⟨name, oddIRB 0x42b2d4fd#32 0x7f800000#32 (sinhKerGIR (shExpFmaIR S.E) (shPolyFmaIR S)) ovfIR⟩

/-- `mathri_sinhf_p0` without FMA. -/
def sinhfFnB (S : ShWords) (name : String) : Fn1 :=
  ⟨name, oddIRB 0x42b2d4fd#32 0x7f800000#32 (sinhKerGIR (shExpIR S.E) (shPolyIR S)) ovfIR⟩

/-- `mathri_coshf_p0` with FMA. -/
def coshfFnFma (S : ShWords) (name : String) : Fn1 :=
  ⟨name, coshfIRB (coshKerGIR (shExpFmaIR S.E))⟩

/-- `mathri_coshf_p0` without FMA. -/
def coshfFnB (S : ShWords) (name : String) : Fn1 :=
  ⟨name, coshfIRB (coshKerGIR (shExpIR S.E))⟩

/-- `mathri_tanhf_p0` with FMA. -/
def tanhfFnFma (S : ShWords) (name : String) : Fn1 :=
  ⟨name, oddIRB 0x41200000#32 0x3f800000#32 (tanhKerGIR (shExpFmaIR S.E) (shPolyFmaIR S))⟩

/-- `mathri_tanhf_p0` without FMA. -/
def tanhfFnB (S : ShWords) (name : String) : Fn1 :=
  ⟨name, oddIRB 0x41200000#32 0x3f800000#32 (tanhKerGIR (shExpIR S.E) (shPolyIR S))⟩

/-! ## The programs in the mode `m` compute the models -/

section
variable (m : Mode) (pool : Nat → Binary32)

private theorem shExpFmaIR_evalM (E : EfWords) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (shExpFmaIR E).evalM m pool (.cons x ρ) = efKerFmaM m E x := by
  simp only [shExpFmaIR, Exp.evalM, Env.get, e2CoreFmaIR_evalM]
  rfl

private theorem shExpIR_evalM' (E : EfWords) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (shExpIR E).evalM m pool (.cons x ρ) = efKerM m E x := by
  simp only [shExpIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

private theorem shPolyIR_evalM' (S : ShWords) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (shPolyIR S).evalM m pool (.cons a ρ) = shPolyM m S a := by
  simp only [shPolyIR, Exp.evalM, Env.get]
  rfl

variable {ex : {Γ : List Ty} → Exp (.f32 :: Γ) .f64} {EK : Binary32 → Binary64}
  {poly : {Γ : List Ty} → Exp (.f64 :: Γ) .f64} {P : Binary64 → Binary64}

private theorem shExpsGIR_evalM
    (hex : ∀ {Γ : List Ty} (x : Binary32) (ρ : Env Γ), (ex (Γ := Γ)).evalM m pool (.cons x ρ) = EK x)
    {Γ : List Ty} {t : Ty} (body : Exp (.f64 :: .f64 :: .u32 :: Γ) t) (ax : BitVec 32)
    (ρ : Env Γ) :
    (shExpsGIR ex body).evalM m pool (.cons ax ρ) =
      body.evalM m pool
        (.cons (EK (w32 (ax ||| 0x80000000#32))) (.cons (EK (w32 ax)) (.cons ax ρ))) := by
  simp only [shExpsGIR, Exp.evalM, Env.get, hex]

private theorem sinhKerGIR_evalM
    (hex : ∀ {Γ : List Ty} (x : Binary32) (ρ : Env Γ), (ex (Γ := Γ)).evalM m pool (.cons x ρ) = EK x)
    (hp : ∀ {Γ : List Ty} (a : Binary64) (ρ : Env Γ), (poly (Γ := Γ)).evalM m pool (.cons a ρ) = P a)
    {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (sinhKerGIR ex poly).evalM m pool (.cons ax ρ) = sinhKerGM m EK P ax := by
  simp only [sinhKerGIR, Exp.evalM, Env.get, hp, shExpsGIR_evalM m pool hex, decide_eq_true_eq]
  rfl

private theorem coshKerGIR_evalM
    (hex : ∀ {Γ : List Ty} (x : Binary32) (ρ : Env Γ), (ex (Γ := Γ)).evalM m pool (.cons x ρ) = EK x)
    {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (coshKerGIR ex).evalM m pool (.cons ax ρ) = coshKerGM m EK ax := by
  simp only [coshKerGIR, shCosIR, Exp.evalM, Env.get, shExpsGIR_evalM m pool hex]
  rfl

private theorem tanhKerGIR_evalM
    (hex : ∀ {Γ : List Ty} (x : Binary32) (ρ : Env Γ), (ex (Γ := Γ)).evalM m pool (.cons x ρ) = EK x)
    (hp : ∀ {Γ : List Ty} (a : Binary64) (ρ : Env Γ), (poly (Γ := Γ)).evalM m pool (.cons a ρ) = P a)
    {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (tanhKerGIR ex poly).evalM m pool (.cons ax ρ) = tanhKerGM m EK P ax := by
  simp only [tanhKerGIR, shSinGIR, shCosIR, Exp.evalM, Env.get, hp, shExpsGIR_evalM m pool hex,
    decide_eq_true_eq]
  rfl

end

/-- **`sinhf` with FMA in the mode `m` is the model.** -/
theorem sinhfFnFma_runM (m : Mode) (S : ShWords) (name : String) (x : Binary32) :
    (sinhfFnFma S name).runM m x =
      sinhfGW (fun ax => F32.rndBF m (sinhKerGM m (efKerFmaM m S.E) (shPolyFmaM m S) ax)) x := by
  unfold Fn1.runM sinhfFnFma oddIRB
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, decide_eq_true_eq,
    sinhKerGIR_evalM m _ (shExpFmaIR_evalM m _ S.E) (shPolyFmaIR_evalM m _ S)]
  rfl

/-- **`sinhf` without FMA in the mode `m` is the model.** -/
theorem sinhfFnB_runM (m : Mode) (S : ShWords) (name : String) (x : Binary32) :
    (sinhfFnB S name).runM m x =
      sinhfGW (fun ax => F32.rndBF m (sinhKerGM m (efKerM m S.E) (shPolyM m S) ax)) x := by
  unfold Fn1.runM sinhfFnB oddIRB
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, decide_eq_true_eq,
    sinhKerGIR_evalM m _ (shExpIR_evalM' m _ S.E) (shPolyIR_evalM' m _ S)]
  rfl

/-- **`coshf` with FMA in the mode `m` is the model.** -/
theorem coshfFnFma_runM (m : Mode) (S : ShWords) (name : String) (x : Binary32) :
    (coshfFnFma S name).runM m x =
      coshfGW (fun ax => F32.rndBF m (coshKerGM m (efKerFmaM m S.E) ax)) x := by
  unfold Fn1.runM coshfFnFma coshfIRB
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, decide_eq_true_eq,
    coshKerGIR_evalM m _ (shExpFmaIR_evalM m _ S.E)]
  rfl

/-- **`coshf` without FMA in the mode `m` is the model.** -/
theorem coshfFnB_runM (m : Mode) (S : ShWords) (name : String) (x : Binary32) :
    (coshfFnB S name).runM m x =
      coshfGW (fun ax => F32.rndBF m (coshKerGM m (efKerM m S.E) ax)) x := by
  unfold Fn1.runM coshfFnB coshfIRB
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, decide_eq_true_eq,
    coshKerGIR_evalM m _ (shExpIR_evalM' m _ S.E)]
  rfl

/-- **`tanhf` with FMA in the mode `m` is the model.** -/
theorem tanhfFnFma_runM (m : Mode) (S : ShWords) (name : String) (x : Binary32) :
    (tanhfFnFma S name).runM m x =
      tanhfGW (fun ax => F32.rndBF m (tanhKerGM m (efKerFmaM m S.E) (shPolyFmaM m S) ax)) x := by
  unfold Fn1.runM tanhfFnFma oddIRB
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, decide_eq_true_eq,
    tanhKerGIR_evalM m _ (shExpFmaIR_evalM m _ S.E) (shPolyFmaIR_evalM m _ S)]
  rfl

/-- **`tanhf` without FMA in the mode `m` is the model.** -/
theorem tanhfFnB_runM (m : Mode) (S : ShWords) (name : String) (x : Binary32) :
    (tanhfFnB S name).runM m x =
      tanhfGW (fun ax => F32.rndBF m (tanhKerGM m (efKerM m S.E) (shPolyM m S) ax)) x := by
  unfold Fn1.runM tanhfFnB oddIRB
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, decide_eq_true_eq,
    tanhKerGIR_evalM m _ (shExpIR_evalM' m _ S.E) (shPolyIR_evalM' m _ S)]
  rfl

end Mathri.Sinh
