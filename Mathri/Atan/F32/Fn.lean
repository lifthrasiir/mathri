/-
The binary32 `atan`, `asin` and `acos` as MathriIR programs, and their Lean models. All three run
the core `K(q) ≈ arctan q` on `q ∈ [0, 1]` (`Mathri.Atan.atKF`) in binary64 and round once:

    ux = bits(x), ax = ux & 0x7fffffff, a = |x| (in binary64)

    atanf:  ax not finite → ±RN(π/2) for ±∞, NaN for NaN
            a ≤ 1         → K(a)
            a > 1         → π/2 - K(1/a)
    asinf:  a > 1, NaN    → NaN
            s = √(1 - a·a)
            a < 1/√2      → K(a/s)                    (arcsin a = arctan(a/s), a/s < 1)
            a > 1/√2      → π/2 - K(s/a)
    acosf:  a > 1, NaN    → NaN
            a < 1/√2      → π/2 ∓ K(a/s)              (- for x ≥ 0, + for x < 0)
            a > 1/√2      → K(s/a) for x ≥ 0, π - K(s/a) for x < 0

`atanf` and `asinf` are odd: they compute on `|x|` and flip the sign of the result for a negative `x`. The comparisons with `1` and `1/√2` are on `ax`: `0x3f3504f3` is the binary32 below `1/√2`.
The exceptions (`(ax, |result|)` for the odd functions, `(ux, result)` for `acosf`) go in front of
the rounded kernel.
-/
module

public import Mathri.Atan.F32.Kernel
import Mathri.F64.Cvt
import Mathri.IR
public import Mathri.IR.ExHash
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (nan32 ofW sgnOr wordOf)

/-- `RN(π/2)` in binary64. -/
def wPI2 : Nat := 0x3ff921fb54442d18

/-- `RN(π)` in binary64. -/
def wPI : Nat := 0x400921fb54442d18

/-- `RN(π/2)` in binary32. -/
def wPI2f : BitVec 32 := 0x3fc90fdb#32

/-! ## The Lean model -/

/-- `|atan|` on `ax`. -/
def atanKerF (W : AtWords) (ax : BitVec 32) : Binary64 :=
  let a := ofW ax
  if ax.toNat < (0x3f800001#32).toNat then atKF W a
  else f64w wPI2 - atKF W (f64w wOne / a)

/-- `√(1 - a·a)`. -/
def atCoF (a : Binary64) : Binary64 := ExecFloat.Binary.sqrt (f64w wOne - a * a)

/-- `|asin|` on `ax`. -/
def asinKerF (W : AtWords) (ax : BitVec 32) : Binary64 :=
  let a := ofW ax
  let s := atCoF a
  if ax.toNat < (0x3f3504f4#32).toNat then atKF W (a / s)
  else f64w wPI2 - atKF W (s / a)

/-- `acos` on `ux`. -/
def acosKerF (W : AtWords) (ux : BitVec 32) : Binary64 :=
  let ax := ux &&& 0x7fffffff#32
  let a := ofW ax
  let s := atCoF a
  if ax.toNat < (0x3f3504f4#32).toNat then
    let k := atKF W (a / s)
    if ux.toNat < (0x80000000#32).toNat then f64w wPI2 - k else f64w wPI2 + k
  else
    let k := atKF W (s / a)
    if ux.toNat < (0x80000000#32).toNat then k else f64w wPI - k

/-- The exceptions (`(key, result)` as words), in front of `d`. -/
def atExF : List (BitVec 32 × BitVec 32) → BitVec 32 → Binary32 → Binary32
  | [], _, d => d
  | (w, y) :: l, k, d =>
    if k = w then ExecFloat.Binary.ofNatBits y.toNat else atExF l k d

private theorem atExF_look (l : List (BitVec 32 × BitVec 32)) (k : BitVec 32) (d : Binary32) :
    atExF l k d = match exLook l k with
      | some y => ExecFloat.Binary.ofNatBits y.toNat
      | none => d := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w, y⟩ := p
    by_cases h : k = w <;> simp [atExF, exLook, h, ih]

/-- The whole `atanf` around a kernel on `ax`. -/
def atanfG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    sgnOr (atExF ex (wordOf x &&& 0x7fffffff#32) (rndF (ker (wordOf x &&& 0x7fffffff#32))))
      (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then
    ExecFloat.Binary.ofNatBits ((wPI2f ^^^ (wordOf x &&& 0x80000000#32)).toNat)
  else nan32

/-- The whole `asinf` around a kernel on `ax`. -/
def asinfG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat then
    sgnOr (atExF ex (wordOf x &&& 0x7fffffff#32) (rndF (ker (wordOf x &&& 0x7fffffff#32))))
      (wordOf x)
  else nan32

/-- The whole `acosf` around a kernel on `ux`. -/
def acosfG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat then
    atExF ex (wordOf x) (rndF (ker (wordOf x)))
  else nan32

abbrev atanfF (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  atanfG (atanKerF W) ex

abbrev asinfF (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  asinfG (asinKerF W) ex

abbrev acosfF (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  acosfG (acosKerF W) ex

/-! ## The programs -/

/-- `|atan|`, in a context `[ax, …]`. -/
def atanKerIR (W : AtWords) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "atan(a) in binary64, a = |x|: the core for a <= 1, else pi/2 - atan(1/a).") <|
  .let_ "a" (.ext (.ofBits (v# 0)))
  (.ite (.ult (v# 1) (.word 0x3f800001#32))
    (.let_ "q" (v# 0) (atKIR W))
    (.sub64 (.f64 wPI2) (.let_ "q" (.div64 (.f64 wOne) (v# 0)) (atKIR W))))

/-- `√(1 - a·a)`, in a context `[a, …]`. -/
def atCoIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .sqrt64 (.sub64 (.f64 wOne) (.mul64 (v# 0) (v# 0)))

/-- `|asin|`, in a context `[ax, …]`. -/
def asinKerIR (W : AtWords) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "asin(a) = atan(a/s) with s = sqrt(1 - a^2); from a = sqrt(1/2) up pi/2 -
      atan(s/a), so the core's argument is at most 1.") <|
  .let_ "a" (.ext (.ofBits (v# 0)))
  (.let_ "s" atCoIR
  (.ite (.ult (v# 2) (.word 0x3f3504f4#32))
    (.let_ "q" (.div64 (v# 1) (v# 0)) (atKIR W))
    (.sub64 (.f64 wPI2) (.let_ "q" (.div64 (v# 0) (v# 1)) (atKIR W)))))

/-- `acos`, in a context `[ax, ux, …]`. -/
def acosKerIR (W : AtWords) {Γ : List Ty} : Exp (.u32 :: .u32 :: Γ) .f64 :=
  -- [a, ax, ux, …], then [s, a, ax, ux, …]
  .note (.rem "acos(x) from s = sqrt(1 - a^2), a = |x|. a < sqrt(1/2): pi/2 -+ atan(a/s) by the
      sign of x; else atan(s/a) for x > 0 and pi - atan(s/a) for x < 0.") <|
  .let_ "a" (.ext (.ofBits (v# 0)))
  (.let_ "s" atCoIR
  (.ite (.ult (v# 2) (.word 0x3f3504f4#32))
    -- [k, s, a, ax, ux, …]
    (.let_ "k" (.let_ "q" (.div64 (v# 1) (v# 0)) (atKIR W))
      (.ite (.ult (v# 4) (.word 0x80000000#32))
        (.sub64 (.f64 wPI2) (v# 0)) (.add64 (.f64 wPI2) (v# 0))))
    (.let_ "k" (.let_ "q" (.div64 (v# 0) (v# 1)) (atKIR W))
      (.ite (.ult (v# 4) (.word 0x80000000#32))
        (v# 0) (.sub64 (.f64 wPI) (v# 0))))))

/-- The exceptions, in front of `d`, keyed on the first variable of the context, one key after
another. -/
def atExChainIR {Γ : List Ty} :
    List (BitVec 32 × BitVec 32) → Exp (.u32 :: Γ) .f32 → Exp (.u32 :: Γ) .f32
  | [], d => d
  | (w, y) :: l, d =>
    .ite (.eq (v# 0) (.word w)) (.ofBits (.word y)) (atExChainIR l d)

/-- The exceptions, in front of `d`, keyed on the first variable of the context: by the hash `H`
where it serves (`ExHash.use`). -/
def atExIR {Γ : List Ty} (l : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (d : Exp (.u32 :: Γ) .f32) : Exp (.u32 :: Γ) .f32 :=
  if H.use l then exHashIR H l Var.zero (.ofBits (v# 0)) d else atExChainIR l d

/-- `atanf`. -/
def atanfIR (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] .f32 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "atanf: finite x is the binary64 kernel on |x|, rounded, with listed exceptions
      and the sign of x; +-inf gives +-pi/2, NaN gives NaN.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x7f800000#32))
    (.flag .underflow (v# 2) (.ofBits (.xor (.bits (atExIR ex H (.rnd (atanKerIR W))))
      (.and (v# 1) (.word 0x80000000#32)))))
    (.ite (.ult (v# 0) (.word 0x7f800001#32))
      (.ofBits (.xor (.word wPI2f) (.and (v# 1) (.word 0x80000000#32))))
      (.ofBits (.word 0x7fc00000#32)))))

/-- `asinf`. -/
def asinfIR (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] .f32 :=
  .note (.rem "asinf: for |x| <= 1 the binary64 kernel on |x|, rounded, with listed exceptions
      and the sign of x; else NaN.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x3f800001#32))
    (.flag .underflow (v# 2) (.ofBits (.xor (.bits (atExIR ex H (.rnd (asinKerIR W))))
      (.and (v# 1) (.word 0x80000000#32)))))
    (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- `acosf`. -/
def acosfIR (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] .f32 :=
  .note (.rem "acosf: for |x| <= 1 the binary64 kernel on x, rounded, with listed exceptions;
      else NaN.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x3f800001#32))
    (.let_ "key" (v# 1) (atExIR ex H (.rnd (.let_ "ax" (v# 1) (acosKerIR W)))))
    (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32)

theorem atanKerIR_eval (W : AtWords) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (atanKerIR W).evalP pool (.cons ax ρ) = atanKerF W ax := by
  simp only [atanKerIR, Exp.evalP, Env.get, atKIR_eval, decide_eq_true_eq]
  rfl

theorem asinKerIR_eval (W : AtWords) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (asinKerIR W).evalP pool (.cons ax ρ) = asinKerF W ax := by
  simp only [asinKerIR, atCoIR, Exp.evalP, Env.get, atKIR_eval, decide_eq_true_eq]
  rfl

theorem acosKerIR_eval (W : AtWords) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (acosKerIR W).evalP pool (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ)) = acosKerF W ux := by
  simp only [acosKerIR, atCoIR, Exp.evalP, Env.get, atKIR_eval, decide_eq_true_eq]
  rfl

theorem atExIR_eval {Γ : List Ty} (l : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (d : Exp (.u32 :: Γ) .f32) (k : BitVec 32) (ρ : Env Γ) :
    (atExIR l H d).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons k ρ) =
      atExF l k (d.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons k ρ)) := by
  unfold atExIR
  split
  · rename_i h
    rw [exHashIR_evalP _ (ExHash.use_ok h), atExF_look]
    simp only [Env.get]
    cases exLook l k <;> rfl
  · rename_i h
    clear h
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨w, y⟩ := p
      simp only [atExChainIR, atExF, Exp.evalP, Env.get, decide_eq_true_eq, ih]

end

private theorem atanfIR_eval (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (atanfIR W ex H).eval (.cons x .nil) = atanfF W ex x := by
  unfold Exp.eval atanfIR
  simp only [Exp.evalP, Env.get, atExIR_eval, atanKerIR_eval, decide_eq_true_eq]
  rfl

private theorem asinfIR_eval (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (asinfIR W ex H).eval (.cons x .nil) = asinfF W ex x := by
  unfold Exp.eval asinfIR
  simp only [Exp.evalP, Env.get, atExIR_eval, asinKerIR_eval, decide_eq_true_eq]
  rfl

private theorem acosfIR_eval (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (acosfIR W ex H).eval (.cons x .nil) = acosfF W ex x := by
  unfold Exp.eval acosfIR
  simp only [Exp.evalP, Env.get, atExIR_eval, decide_eq_true_eq]
  simp only [acosKerIR_eval]
  rfl

/-- The functions an instance names. -/
def atanfFn (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, atanfIR W ex H⟩

def asinfFn (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, asinfIR W ex H⟩

def acosfFn (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, acosfIR W ex H⟩

theorem atanfFn_run (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) : (atanfFn W ex name H).run x = atanfF W ex x :=
  atanfIR_eval W ex H x

theorem asinfFn_run (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) : (asinfFn W ex name H).run x = asinfF W ex x :=
  asinfIR_eval W ex H x

theorem acosfFn_run (W : AtWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) : (acosfFn W ex name H).run x = acosfF W ex x :=
  acosfIR_eval W ex H x

end Mathri.Atan
