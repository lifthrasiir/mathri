/-
The cores of the binary64 `asinpi` and `acospi` tiers with FMA, as Lean models and MathriIR programs,
around a kernel `ker w m ml C ≈ C + (m + ml)·S(w)`, `S(w) = arcsin(√w)/(π·√w)`, so that no product by
`1/π` is left. The reduction is that of `asin_cr`'s first stage (`Mathri.Atan.asinRkK`). For
`a = |x| < 1`, with `m0 = RN(√(2·(1 - a)))` and `ml0` its correction (`Mathri.Atan.rkMl`):

    w = a·a below 1/2, else (1 - a)·1/2
    asinpi (on a):  a < 1/2: C = 0, m = a;     else C = 1/2, m = -m0
    acospi (on x):  a < 1/2: C = 1/2, m = -x;  else x > 0: C = 0, m = m0;  x < 0: C = 1, m = -m0

* `akF fe`: `fma(m, fe w, C)`, `fe w ≈ S(w)`;
* `akH ge`: `fma(m, ge w, fma(m, K, C))`, `K = RN(1/π)`, `ge w ≈ S(w) - K`;
* `akG ge`: `p = m·K`, `s = C + p`, `s + fma(m, ge w, fma(ml, K, fma(m, K, -p) + ((C - s) + p)))`.

The first two do not use `ml`, and their programs do not compute it.

Every choice is a select, and the SPMD versions run the same program.
-/
module

public import Mathri.Atan.F64.CR.RowFn
public import Mathri.Atanpi.F64.QuickShell
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-! ## The models -/

/-- A kernel: `C + (m + ml)·S(w)`, on `w`, `m`, `ml`, `C`. -/
abbrev ArcKer := Binary64 → Binary64 → Binary64 → Binary64 → Binary64

/-- One FMA on `fe w ≈ S(w)`. -/
def akF (fe : Binary64 → Binary64) : ArcKer := fun w m _ C => ExecFloat.Binary.fma m (fe w) C

/-- Two FMAs, on `ge w ≈ S(w) - K`. -/
def akH (ge : Binary64 → Binary64) : ArcKer := fun w m _ C =>
  ExecFloat.Binary.fma m (ge w) (ExecFloat.Binary.fma m (d64 wIPh) C)

/-- The head product exact and the low parts in one sum. -/
def akG (ge : Binary64 → Binary64) : ArcKer := fun w m ml C =>
  let p := m * d64 wIPh
  let pl := ExecFloat.Binary.fma m (d64 wIPh) (-p)
  let s := C + p
  s + ExecFloat.Binary.fma m (ge w) (ExecFloat.Binary.fma ml (d64 wIPh) (pl + ((C - s) + p)))

/-- `w`, from `a`. -/
def arcW (a : Binary64) : Binary64 :=
  if rkLo a = true then a * a else (d64 wOne64 - a) * d64 wHalf64

/-- `asinpi` on `a = |x|`, with the correction `mlF a` of the square root `rkM a`. -/
def asinpiArcW (mlF : Binary64 → Binary64) (ker : ArcKer) (a : Binary64) : Binary64 :=
  ker (arcW a) (if rkLo a = true then a else -rkM a) (if rkLo a = true then d64 wZero64 else -mlF a)
    (if rkLo a = true then d64 wZero64 else d64 wHalf64)

/-- `acospi` on `x`, `a = |x|`, with the correction `mlF a` of the square root `rkM a`. -/
def acospiArcW (mlF : Binary64 → Binary64) (ker : ArcKer) (a x : Binary64) : Binary64 :=
  let neg := decide (x < d64 wZero64)
  ker (arcW a) (if rkLo a = true then -x else if neg = true then -rkM a else rkM a)
    (if rkLo a = true then d64 wZero64 else if neg = true then -mlF a else mlF a)
    (if rkLo a = true then d64 wHalf64 else if neg = true then d64 wOne64 else d64 wZero64)

/-- `asinpi` on `a = |x|`. -/
abbrev asinpiArc : ArcKer → Binary64 → Binary64 := asinpiArcW rkMl

/-- `acospi` on `x`, `a = |x|`. -/
abbrev acospiArc : ArcKer → Binary64 → Binary64 → Binary64 := acospiArcW rkMl

/-- `acospi`: the core on `2^-55 ≤ |x| < 1`, `rest` elsewhere. -/
def quickAcospiF (K : Binary64 → Binary64 → Binary64) (rest : Binary64 → Binary64) (x : Binary64) :
    Binary64 :=
  if (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat then
    K (d64 (absW x).toNat) x else rest x

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- The kernel `akF`, or `akH` for `h`, on `[C, m, w, …]`. -/
def akFIR (h : Bool) (fB : Exp [.f64] .f64) (fname : String) : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .fma64 (v# 1) (.call (ps := [.f64]) fname .hot fB (.tcons (v# 2) .tnil))
    (match h with
      | false => v# 0
      | true => .fma64 (v# 1) (.f64 wIPh) (v# 0))

/-- `asinpi` for a kernel without `ml`, on `[a, …]`. -/
def asinpiArcFIR (h : Bool) (fB : Exp [.f64] .f64) (fname : String) : Exp (.f64 :: Γ) .f64 :=
  -- [oma, a]
  .let_ "oma" (.note (.rem "asin(a)/pi = C + m*F(w): m = a, w = a^2 below 1/2; m = -sqrt(2(1 - a)), w = (1 - a)/2.")
      (.sub64 (.f64 wOne64) (v# 0)))
  -- [m0, oma, a]
  (.let_ "m0" (.sqrt64 (.add64 (v# 0) (v# 0)))
  -- [wA, m0, oma, a]
  (.let_ "wA" (.mul64 (v# 2) (v# 2))
  -- [wB, wA, m0, oma, a]
  (.let_ "wB" (.mul64 (v# 2) (.f64 wHalf64))
  -- [nm, wB, wA, m0, oma, a]
  (.let_ "nm" (.neg64 (v# 2))
  -- [w, nm, wB, wA, m0, oma, a]
  (.let_ "w" (.ite (.lt64 (v# 5) (.f64 wHalf64)) (v# 2) (v# 1))
  -- [m, w, nm, wB, wA, m0, oma, a]
  (.let_ "m" (.ite (.lt64 (v# 6) (.f64 wHalf64)) (v# 6) (v# 1))
  -- [C, m, w, nm, wB, wA, m0, oma, a]
  (.let_ "C" (.ite (.lt64 (v# 7) (.f64 wHalf64)) (.f64 wZero64) (.f64 wHalf64))
  (akFIR h fB fname))))))))

/-- `acospi` for a kernel without `ml`, on `[a, x, …]`. -/
def acospiArcFIR (h : Bool) (fB : Exp [.f64] .f64) (fname : String) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [oma, a, x]
  .let_ "oma" (.note (.rem "acos(x)/pi = C + m*F(w): m = -x, w = x^2 below 1/2; m = +-sqrt(2(1 - a)), w = (1 - a)/2.")
      (.sub64 (.f64 wOne64) (v# 0)))
  -- [m0, oma, a, x]
  (.let_ "m0" (.sqrt64 (.add64 (v# 0) (v# 0)))
  -- [wA, m0, oma, a, x]
  (.let_ "wA" (.mul64 (v# 2) (v# 2))
  -- [wB, wA, m0, oma, a, x]
  (.let_ "wB" (.mul64 (v# 2) (.f64 wHalf64))
  -- [nm0, wB, wA, m0, oma, a, x]
  (.let_ "nm0" (.neg64 (v# 2))
  -- [nx, nm0, wB, wA, m0, oma, a, x]
  (.let_ "nx" (.neg64 (v# 6))
  -- [hm, nx, nm0, wB, wA, m0, oma, a, x]
  (.let_ "hm" (.ite (.lt64 (v# 7) (.f64 wZero64)) (v# 1) (v# 4))
  -- [hC, hm, nx, nm0, wB, wA, m0, oma, a, x]
  (.let_ "hC" (.ite (.lt64 (v# 8) (.f64 wZero64)) (.f64 wOne64) (.f64 wZero64))
  -- [w, hC, hm, nx, nm0, wB, wA, m0, oma, a, x]
  (.let_ "w" (.ite (.lt64 (v# 8) (.f64 wHalf64)) (v# 5) (v# 4))
  -- [m, w, hC, hm, nx, nm0, wB, wA, m0, oma, a, x]
  (.let_ "m" (.ite (.lt64 (v# 9) (.f64 wHalf64)) (v# 3) (v# 2))
  -- [C, m, w, hC, hm, nx, nm0, wB, wA, m0, oma, a, x]
  (.let_ "C" (.ite (.lt64 (v# 10) (.f64 wHalf64)) (.f64 wHalf64) (v# 2))
  (akFIR h fB fname)))))))))))

/-- The kernel `akG`, on `[C, ml, m, w, …]`. -/
def akGIR (pB : Exp [.f64] .f64) (pname : String) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [g, C, ml, m, w]
  .let_ "g" (.note (.rem "C + (m + ml)/pi + m*g(w): p + pl = m/pi, s = C + p; the rest is added last.")
      (.call (ps := [.f64]) pname .hot pB (.tcons (v# 3) .tnil)))
  -- [p, g, C, ml, m, w]
  (.let_ "p" (.mul64 (v# 3) (.f64 wIPh))
  -- [pl, p, g, C, ml, m, w]
  (.let_ "pl" (.fma64 (v# 4) (.f64 wIPh) (.neg64 (v# 0)))
  -- [s, pl, p, g, C, ml, m, w]
  (.let_ "s" (.add64 (v# 3) (v# 1))
  (.add64 (v# 0) (.fma64 (v# 6) (v# 3)
    (.fma64 (v# 5) (.f64 wIPh) (.add64 (v# 1) (.add64 (.sub64 (v# 4) (v# 0)) (v# 2)))))))))

/-- The arguments of a kernel `ker` on `[C, ml, m, w, …]` for `asinpi`, after the square root, on
`[ml0, m0, q, oma, a, …]`. -/
def asinpiSelIR (ker : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [wA, ml0, m0, q, oma, a]
  .let_ "wA" (.note (.rem "asin: below 1/2 m = a, w = a^2, C = 0; from there m = -sqrt, w = (1 - a)/2, C = 1/2.")
      (.mul64 (v# 4) (v# 4)))
  -- [wB, wA, ml0, m0, q, oma, a]
  (.let_ "wB" (.mul64 (v# 4) (.f64 wHalf64))
  -- [nm, wB, wA, ml0, m0, q, oma, a]
  (.let_ "nm" (.neg64 (v# 3))
  -- [nl, nm, wB, wA, ml0, m0, q, oma, a]
  (.let_ "nl" (.neg64 (v# 3))
  -- [w, nl, nm, wB, wA, ml0, m0, q, oma, a]
  (.let_ "w" (.ite (.lt64 (v# 8) (.f64 wHalf64)) (v# 3) (v# 2))
  -- [m, w, nl, nm, wB, wA, ml0, m0, q, oma, a]
  (.let_ "m" (.ite (.lt64 (v# 9) (.f64 wHalf64)) (v# 9) (v# 2))
  -- [ml, m, w, nl, nm, wB, wA, ml0, m0, q, oma, a]
  (.let_ "ml" (.ite (.lt64 (v# 10) (.f64 wHalf64)) (.f64 wZero64) (v# 2))
  -- [C, ml, m, w, nl, …, a]
  (.let_ "C" (.ite (.lt64 (v# 11) (.f64 wHalf64)) (.f64 wZero64) (.f64 wHalf64)) ker)))))))

/-- `asinpi` for the kernel `akG`, on `[a, …]`. -/
def asinpiArcGIR (pB : Exp [.f64] .f64) (pname : String) : Exp (.f64 :: Γ) .f64 :=
  rkSqrtIR (asinpiSelIR (akGIR pB pname))

/-- The same for `acospi`, on `[ml0, m0, q, oma, a, x, …]`. -/
def acospiSelIR (ker : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [wA, ml0, m0, q, oma, a, x]
  .let_ "wA" (.note (.rem "acos: below 1/2 m = -x, w = x^2, C = 1/2; from there m = +-sqrt, w = (1 - a)/2, C = 0 or 1.")
      (.mul64 (v# 4) (v# 4)))
  -- [wB, wA, ml0, m0, q, oma, a, x]
  (.let_ "wB" (.mul64 (v# 4) (.f64 wHalf64))
  -- [nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ "nm0" (.neg64 (v# 3))
  -- [nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ "nl0" (.neg64 (v# 3))
  -- [nx, nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ "nx" (.neg64 (v# 9))
  -- [hm, nx, nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ "hm" (.ite (.lt64 (v# 10) (.f64 wZero64)) (v# 2) (v# 6))
  -- [hl, hm, nx, nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ "hl" (.ite (.lt64 (v# 11) (.f64 wZero64)) (v# 2) (v# 6))
  -- [hC, hl, hm, nx, nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ "hC" (.ite (.lt64 (v# 12) (.f64 wZero64)) (.f64 wOne64) (.f64 wZero64))
  -- [w, hC, hl, hm, nx, nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ "w" (.ite (.lt64 (v# 12) (.f64 wHalf64)) (v# 7) (v# 6))
  -- [m, w, hC, hl, hm, nx, nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ "m" (.ite (.lt64 (v# 13) (.f64 wHalf64)) (v# 4) (v# 3))
  -- [ml, m, w, hC, hl, hm, nx, …, a, x]
  (.let_ "ml" (.ite (.lt64 (v# 14) (.f64 wHalf64)) (.f64 wZero64) (v# 3))
  -- [C, ml, m, w, hC, hl, hm, nx, …, a, x]
  (.let_ "C" (.ite (.lt64 (v# 15) (.f64 wHalf64)) (.f64 wHalf64) (v# 3)) ker)))))))))))

/-- `acospi` for the kernel `akG`, on `[a, x, …]`. -/
def acospiArcGIR (pB : Exp [.f64] .f64) (pname : String) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  rkSqrtIR (acospiSelIR (akGIR pB pname))

end

/-- `acospi` off `[2^-55, 1)`: `1/2` for a tiny `x`, `±1`, NaN, on `[|x|'s word, x's word, x]`. -/
def acospiOutIR : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.note (.rem "|x| < 2^-55: 1/2. x = 1 gives 0, x = -1 gives 1; |x| > 1 and NaN give NaN.")
      (.ult (v# 0) (.word 0x3c80000000000000#64))) (.f64 wHalf64)
    (.ite (.expect (.ult (v# 0) (.word 0x3ff0000000000001#64)) true)
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wOne64))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- `acospi` around the core `K` on `[a, x, |x|'s word, x's word, x]`, on constants in the SPMD lanes
off its range. -/
def quickAcospiIR (K : Exp [.f64, .f64, .u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ "ux" (.note (.rem "acos(x)/pi for 2^-55 <= |x| < 1.") (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3c80000000000000#64)) (.word 0x0370000000000000#64)) true)
    (.let_ "x" (.ite (.ult (.isub (v# 0) (.word 0x3c80000000000000#64)) (.word 0x0370000000000000#64)) (v# 2)
      (.f64 0x3c80000000000000))
    (.let_ "a" (.ofBits64 (.ite (.ult (.isub (v# 1) (.word 0x3c80000000000000#64))
      (.word 0x0370000000000000#64)) (v# 1) (.word 0x3c80000000000000#64))) K))
    acospiOutIR))

/-- The same for scalar code: off the range nothing of the core runs, and its arguments are `|x|` and `x`
themselves, where the selects cost 11 cycles of latency on the Apple M4. -/
def quickAcospiSIR (K : Exp [.f64, .f64, .u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ "ux" (.note (.rem "acos(x)/pi for 2^-55 <= |x| < 1.") (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3c80000000000000#64)) (.word 0x0370000000000000#64)) true)
    (.let_ "x" (v# 2) (.let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) K))
    acospiOutIR))

/-! ## The programs compute the models -/

/-- `Mathri.Atan.rkSqrtIR_eval` with any pool. -/
private theorem sqrtIR_eval {Γ : List Ty} {t : Ty} (pool : Nat → Binary32)
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) (a : Binary64) (ρ : Env Γ) :
    (rkSqrtIR body).evalP pool (.cons a ρ) = body.evalP pool
      (.cons (rkMl a) (.cons (rkM a) (.cons (rkQ a) (.cons (d64 wOne64 - a) (.cons a ρ))))) := rfl

/-- The arguments of the kernel for `asinpi`, with the square root `m0` and its correction `ml0`. -/
theorem asinpiSelIR_eval {pool : Nat → Binary32} {Γ : List Ty} {k : ArcKer}
    {ker : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .f64 :: .f64 :: Γ) .f64}
    (hk : ∀ w m ml C ρ, ker.evalP pool (.cons C (.cons ml (.cons m (.cons w ρ)))) = k w m ml C)
    (ml0 m0 q a : Binary64) (ρ : Env Γ) :
    (asinpiSelIR ker).evalP pool (.cons ml0 (.cons m0 (.cons q (.cons (d64 wOne64 - a) (.cons a ρ))))) =
      k (arcW a) (if rkLo a = true then a else -m0) (if rkLo a = true then d64 wZero64 else -ml0)
        (if rkLo a = true then d64 wZero64 else d64 wHalf64) := by
  unfold asinpiSelIR arcW rkLo
  simp only [Exp.evalP, Env.get, hk]
  rfl

/-- The arguments of the kernel for `acospi`. -/
theorem acospiSelIR_eval {pool : Nat → Binary32} {Γ : List Ty} {k : ArcKer}
    {ker : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64}
    (hk : ∀ w m ml C ρ, ker.evalP pool (.cons C (.cons ml (.cons m (.cons w ρ)))) = k w m ml C)
    (ml0 m0 q a x : Binary64) (ρ : Env Γ) :
    (acospiSelIR ker).evalP pool
        (.cons ml0 (.cons m0 (.cons q (.cons (d64 wOne64 - a) (.cons a (.cons x ρ)))))) =
      k (arcW a) (if rkLo a = true then -x else if decide (x < d64 wZero64) = true then -m0 else m0)
        (if rkLo a = true then d64 wZero64 else if decide (x < d64 wZero64) = true then -ml0 else ml0)
        (if rkLo a = true then d64 wHalf64 else if decide (x < d64 wZero64) = true then d64 wOne64
          else d64 wZero64) := by
  unfold acospiSelIR arcW rkLo
  simp only [Exp.evalP, Env.get, hk]
  rfl

section
variable {pool : Nat → Binary32} {Γ : List Ty} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
  (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w)
include hp

theorem asinpiArcFIR_eval (h : Bool) (n : String) (a : Binary64) (ρ : Env Γ) :
    (asinpiArcFIR h pB n).evalP pool (.cons a ρ) = asinpiArc (if h then akH pe else akF pe) a := by
  unfold asinpiArcFIR akFIR asinpiArc asinpiArcW akF akH arcW rkLo rkM rkQ
  cases h <;> simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, hp] <;> rfl

theorem acospiArcFIR_eval (h : Bool) (n : String) (a x : Binary64) (ρ : Env Γ) :
    (acospiArcFIR h pB n).evalP pool (.cons a (.cons x ρ)) =
      acospiArc (if h then akH pe else akF pe) a x := by
  unfold acospiArcFIR akFIR acospiArc acospiArcW akF akH arcW rkLo rkM rkQ
  cases h <;> simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, hp] <;> rfl

private theorem akGIR_eval (n : String) (w m ml C : Binary64) (ρ : Env Γ) :
    (akGIR pB n).evalP pool (.cons C (.cons ml (.cons m (.cons w ρ)))) = akG pe w m ml C := by
  unfold akGIR akG
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, hp]

theorem asinpiArcGIR_eval (n : String) (a : Binary64) (ρ : Env Γ) :
    (asinpiArcGIR pB n).evalP pool (.cons a ρ) = asinpiArc (akG pe) a :=
  (sqrtIR_eval _ _ _ _).trans (asinpiSelIR_eval (akGIR_eval hp n) _ _ _ _ _)

theorem acospiArcGIR_eval (n : String) (a x : Binary64) (ρ : Env Γ) :
    (acospiArcGIR pB n).evalP pool (.cons a (.cons x ρ)) = acospiArc (akG pe) a x :=
  (sqrtIR_eval _ _ _ _).trans (acospiSelIR_eval (akGIR_eval hp n) _ _ _ _ _ _)

end

/-- `Mathri.Atanpi.acp64F` off `[2^-55, 1)`. -/
theorem acospiOut_eval (pool : Nat → Binary32) (x : Binary64)
    (h : ¬ (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat) :
    acospiOutIR.evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = acp64F true x := by
  rw [BitVec.toNat_sub] at h
  simp only [BitVec.toNat_ofNat] at h
  have hw : (absW x).toNat < 2 ^ 63 := by rw [sp64_absW]; omega
  unfold acospiOutIR acp64F wOne64
  by_cases h1 : (absW x).toNat < 0x3c80000000000000
  · rw [ite_eq_left (by omega), ite_eq_left h1]
    exact a64ite_T _ (by exact decide_eq_true h1)
  · rw [ite_eq_right (by omega)]
    refine (a64ite_F _ (by exact decide_eq_false h1)).trans ?_
    by_cases h2 : (absW x).toNat < 0x3ff0000000000001
    · rw [ite_eq_left (by omega)]
      refine (a64ite_T _ (by exact decide_eq_true h2)).trans ?_
      by_cases h3 : (bits64 x).toNat < 2 ^ 63
      · rw [ite_eq_left h3]; exact a64ite_T _ (by exact decide_eq_true h3)
      · rw [ite_eq_right h3]; exact a64ite_F _ (by exact decide_eq_false h3)
    · rw [ite_eq_right (by omega)]
      exact a64ite_F _ (by exact decide_eq_false h2)

private theorem coreArgs_eval {lo len : BitVec 64} {c : Nat} {K : Exp [.f64, .f64, .u64, .u64, .f64] .f64}
    {k : Binary64 → Binary64 → Binary64} (pool : Nat → Binary32)
    (hK : ∀ (a x : Binary64) (ρ : Env [.u64, .u64, .f64]), K.evalP pool (.cons a (.cons x ρ)) = k a x)
    (w u : BitVec 64) (x : Binary64) (h : (w - lo).toNat < len.toNat) :
    (Exp.let_ "x" (.ite (.ult (.isub (v# 0) (.word lo)) (.word len)) (v# 2) (.f64 c))
      (.let_ "a" (.ofBits64 (.ite (.ult (.isub (v# 1) (.word lo)) (.word len)) (v# 1) (.word lo))) K)).evalP
      pool (.cons w (.cons u (.cons x .nil))) = k (d64 w.toNat) x := by
  rw [a64let_eval, a64let_eval, hK]
  refine congrArg₂ (fun (v : BitVec 64) y => k (d64 v.toNat) y) ?_ ?_
  · refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · rfl
  · refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · rfl

theorem quickAcospiIR_eval {K : Exp [.f64, .f64, .u64, .u64, .f64] .f64}
    {k : Binary64 → Binary64 → Binary64}
    (hK : ∀ (pool : Nat → Binary32) (a x : Binary64) (ρ : Env [.u64, .u64, .f64]),
      K.evalP pool (.cons a (.cons x ρ)) = k a x) (name : String) :
    (⟨name, quickAcospiIR K⟩ : Fn1D).run = quickAcospiF k (acp64F true) := by
  funext x
  show (quickAcospiIR K).evalP _ (.cons x .nil) = _
  unfold quickAcospiIR quickAcospiF
  rw [a64let_eval, a64let_eval]
  by_cases h : (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · exact coreArgs_eval _ (hK _) (absW x) (bits64 x) x h
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans (acospiOut_eval _ x h)
    exact decide_eq_false h

theorem quickAcospiSIR_run {K : Exp [.f64, .f64, .u64, .u64, .f64] .f64}
    {k : Binary64 → Binary64 → Binary64}
    (hK : ∀ (a x : Binary64) (ρ : Env [.u64, .u64, .f64]),
      K.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons x ρ)) = k a x) (name : String) :
    (⟨name, quickAcospiSIR K⟩ : Fn1D).run = quickAcospiF k (acp64F true) := by
  funext x
  show (quickAcospiSIR K).evalP _ (.cons x .nil) = _
  unfold quickAcospiSIR quickAcospiF
  rw [a64let_eval, a64let_eval]
  by_cases h : (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · rw [a64let_eval, a64let_eval, hK]; rfl
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans (acospiOut_eval _ x h)
    exact decide_eq_false h

end Mathri.Atanpi
