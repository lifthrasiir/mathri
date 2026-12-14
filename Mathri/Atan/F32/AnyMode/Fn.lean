/-
The binary32 `atan`, `asin` and `acos` programs that keep their promise in every rounding mode
(`mathri_atanf_p0`, `mathri_asinf_p0_any`, `mathri_acosf_p0_any`), and their models in a rounding
mode `m` (`Mathri.IR.Exp.evalM`). Against the programs of `Mathri.Atan.F32.Fn`:

* no exceptions, and the binary64 kernel is rounded to binary32 on the words
  (`Mathri.F32.rndWIR`), the same in every mode;
* `atanf` and `asinf` return `x` itself for `|x| < 2^-12` (`ax < 0x39800000`): their kernel rounds
  `64q` to the table index, which rounding upward takes to `1` for a tiny `q`, and the table entry
  then cancels against the polynomial; `x` is also what rounding to nearest gives there;
* the rounded kernel goes through `abs` before the sign is put back (`atanf`, `asinf`) or as the
  result (`acosf`): a kernel of `-0` (`+0 + -0` rounding downward) then gives `+0`.

The kernels themselves (`atanKerIR`, `asinKerIR`, `acosKerIR`) are those of the other programs;
`atKM`, `atanKerM`, `asinKerM`, `acosKerM` are them in the mode `m`. The shells of `asinf` and
`acosf` (`asinfGW`, `asinfIRG`, …) take the kernel and the last rounding as parameters: the programs
of round-to-nearest (`Mathri.Atan.F32.P0.Fn`) use them with another kernel and the hardware's
conversion.
-/
module

public import Mathri.Atan.F32.Fn
public import Mathri.F64.Mode
public import Mathri.F32.RndW

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (nan32 sgnOr wordOf)

section
variable (m : Mode)

/-- `y ≈ arctan h` in the mode `m`. -/
def atPolyM (W : AtWords) (h : Binary64) : Binary64 :=
  let S := mul64M m h h
  add64M m h (mul64M m (mul64M m h S) (add64M m (f64w W.wC1)
    (mul64M m S (add64M m (f64w W.wC2) (mul64M m S (f64w W.wC3))))))

/-- The core `K(q)` in the mode `m`. -/
def atKM (W : AtWords) (q : Binary64) : Binary64 :=
  let s := add64M m (mul64M m q (f64w w64)) (f64w wSH)
  let t := mul64M m (sub64M m s (f64w wSH)) (f64w wI64)
  add64M m (atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)))
    (atPolyM m W (div64M m (sub64M m q t) (add64M m (f64w wOne) (mul64M m q t))))

/-- `a` from the word `ax`, in the mode `m` (exact). -/
def ofWM (w : BitVec 32) : Binary64 := extM m (ExecFloat.Binary.ofNatBits w.toNat)

/-- `|atan|` on `ax` in the mode `m`. -/
def atanKerM (W : AtWords) (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x3f800001#32).toNat then atKM m W (ofWM m ax)
  else sub64M m (f64w wPI2) (atKM m W (div64M m (f64w wOne) (ofWM m ax)))

/-- `√(1 - a·a)` in the mode `m`. -/
def atCoM (a : Binary64) : Binary64 := sqrt64M m (sub64M m (f64w wOne) (mul64M m a a))

/-- `|asin|` on `ax` in the mode `m`. -/
def asinKerM (W : AtWords) (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x3f3504f4#32).toNat then
    atKM m W (div64M m (ofWM m ax) (atCoM m (ofWM m ax)))
  else sub64M m (f64w wPI2) (atKM m W (div64M m (atCoM m (ofWM m ax)) (ofWM m ax)))

/-- `acos` on `ux` in the mode `m`. -/
def acosKerM (W : AtWords) (ux : BitVec 32) : Binary64 :=
  let a := ofWM m (ux &&& 0x7fffffff#32)
  let s := atCoM m a
  if (ux &&& 0x7fffffff#32).toNat < (0x3f3504f4#32).toNat then
    let k := atKM m W (div64M m a s)
    if ux.toNat < (0x80000000#32).toNat then sub64M m (f64w wPI2) k else add64M m (f64w wPI2) k
  else
    let k := atKM m W (div64M m s a)
    if ux.toNat < (0x80000000#32).toNat then k else sub64M m (f64w wPI) k

end

/-! ## The shells -/

/-- `atanf` around a kernel on `ax`, its last rounding on the words. -/
def atanfGW (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then x
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    sgnOr (ExecFloat.Binary.abs (F32.rndWF (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then
    ExecFloat.Binary.ofNatBits ((wPI2f ^^^ (wordOf x &&& 0x80000000#32)).toNat)
  else nan32

/-- `asinf` around a kernel on `ax`, its last rounding `R`. -/
def asinfGW (R : Binary64 → Binary32) (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then x
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat then
    sgnOr (ExecFloat.Binary.abs (R (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x)
  else nan32

/-- `acosf` around a kernel on `ux`, its last rounding `R`. -/
def acosfGW (R : Binary64 → Binary32) (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat then
    ExecFloat.Binary.abs (R (ker (wordOf x)))
  else nan32

/-! ## The programs -/

/-- `mathri_atanf_p0`. -/
def atanfIRW (W : AtWords) : Exp [.f32] .f32 :=
  -- [ux, x], then [ax, ux, x]
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x39800000#32))
    (.flag .underflow (v# 2) (v# 2))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ofBits (.xor (.bits (.abs (F32.rndWIR (atanKerIR W))))
        (.and (v# 1) (.word 0x80000000#32))))
      (.ite (.ult (v# 0) (.word 0x7f800001#32))
        (.ofBits (.xor (.word wPI2f) (.and (v# 1) (.word 0x80000000#32))))
        (.ofBits (.word 0x7fc00000#32))))))

/-- `asinf` around a kernel on `[ax, ux, x]`, its last rounding `rd`. -/
def asinfIRG (ker : Exp [.u32, .u32, .f32] .f64)
    (rd : Exp [.u32, .u32, .f32] .f64 → Exp [.u32, .u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x39800000#32))
    (.flag .underflow (v# 2) (v# 2))
    (.ite (.ult (v# 0) (.word 0x3f800001#32))
      (.ofBits (.xor (.bits (.abs (rd ker)))
        (.and (v# 1) (.word 0x80000000#32))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

/-- `acosf` around a kernel on `[ax, ux, x]`, its last rounding `rd`. -/
def acosfIRG (ker : Exp [.u32, .u32, .f32] .f64)
    (rd : Exp [.u32, .u32, .f32] .f64 → Exp [.u32, .u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x3f800001#32))
    (.abs (rd ker))
    (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- `mathri_asinf_p0_any`. -/
def asinfIRW (W : AtWords) : Exp [.f32] .f32 := asinfIRG (asinKerIR W) F32.rndWIR

/-- `mathri_acosf_p0_any`. -/
def acosfIRW (W : AtWords) : Exp [.f32] .f32 := acosfIRG (acosKerIR W) F32.rndWIR

def atanfFnW (W : AtWords) (name : String) : Fn1 := ⟨name, atanfIRW W⟩
def asinfFnW (W : AtWords) (name : String) : Fn1 := ⟨name, asinfIRW W⟩
def acosfFnW (W : AtWords) (name : String) : Fn1 := ⟨name, acosfIRW W⟩

/-! ## The programs in the mode `m` are the models -/

section
variable (m : Mode) (pool : Nat → Binary32)

private theorem atPolyIR_evalM (W : AtWords) {Γ : List Ty} (h : Binary64) (ρ : Env Γ) :
    (atPolyIR W).evalM m pool (.cons h ρ) = atPolyM m W h := by
  simp only [atPolyIR, Exp.evalM, Env.get]
  rfl

theorem atKIR_evalM (W : AtWords) {Γ : List Ty} (q : Binary64) (ρ : Env Γ) :
    (atKIR W).evalM m pool (.cons q ρ) = atKM m W q := by
  simp only [atKIR, Exp.evalM, Env.get, atPolyIR_evalM]
  rfl

private theorem atanKerIR_evalM (W : AtWords) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (atanKerIR W).evalM m pool (.cons ax ρ) = atanKerM m W ax := by
  simp only [atanKerIR, Exp.evalM, Env.get, atKIR_evalM, decide_eq_true_eq]
  rfl

private theorem asinKerIR_evalM (W : AtWords) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (asinKerIR W).evalM m pool (.cons ax ρ) = asinKerM m W ax := by
  simp only [asinKerIR, atCoIR, Exp.evalM, Env.get, atKIR_evalM, decide_eq_true_eq]
  rfl

private theorem acosKerIR_evalM (W : AtWords) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (acosKerIR W).evalM m pool (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ)) = acosKerM m W ux := by
  simp only [acosKerIR, atCoIR, Exp.evalM, Env.get, atKIR_evalM, decide_eq_true_eq]
  rfl

end

theorem atanfFnW_runM (m : Mode) (W : AtWords) (name : String) (x : Binary32) :
    (atanfFnW W name).runM m x = atanfGW (atanKerM m W) x := by
  unfold Fn1.runM atanfFnW atanfIRW
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, atanKerIR_evalM, decide_eq_true_eq]
  rfl

theorem asinfFnW_runM (m : Mode) (W : AtWords) (name : String) (x : Binary32) :
    (asinfFnW W name).runM m x = asinfGW F32.rndWF (asinKerM m W) x := by
  unfold Fn1.runM asinfFnW asinfIRW asinfIRG
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, asinKerIR_evalM, decide_eq_true_eq]
  rfl

theorem acosfFnW_runM (m : Mode) (W : AtWords) (name : String) (x : Binary32) :
    (acosfFnW W name).runM m x = acosfGW F32.rndWF (acosKerM m W) x := by
  unfold Fn1.runM acosfFnW acosfIRW acosfIRG
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, decide_eq_true_eq]
  simp only [acosKerIR_evalM]
  rfl

end Mathri.Atan
