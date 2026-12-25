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

/-- `asinpi` on `a = |x|`. -/
def asinpiArc (ker : ArcKer) (a : Binary64) : Binary64 :=
  ker (arcW a) (if rkLo a = true then a else -rkM a) (if rkLo a = true then d64 wZero64 else -rkMl a)
    (if rkLo a = true then d64 wZero64 else d64 wHalf64)

/-- `acospi` on `x`, `a = |x|`. -/
def acospiArc (ker : ArcKer) (a x : Binary64) : Binary64 :=
  let neg := decide (x < d64 wZero64)
  ker (arcW a) (if rkLo a = true then -x else if neg = true then -rkM a else rkM a)
    (if rkLo a = true then d64 wZero64 else if neg = true then -rkMl a else rkMl a)
    (if rkLo a = true then d64 wHalf64 else if neg = true then d64 wOne64 else d64 wZero64)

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
  .let_ (.sub64 (.f64 wOne64) (v# 0))
  -- [m0, oma, a]
  (.let_ (.sqrt64 (.add64 (v# 0) (v# 0)))
  -- [wA, m0, oma, a]
  (.let_ (.mul64 (v# 2) (v# 2))
  -- [wB, wA, m0, oma, a]
  (.let_ (.mul64 (v# 2) (.f64 wHalf64))
  -- [nm, wB, wA, m0, oma, a]
  (.let_ (.neg64 (v# 2))
  -- [w, nm, wB, wA, m0, oma, a]
  (.let_ (.ite (.lt64 (v# 5) (.f64 wHalf64)) (v# 2) (v# 1))
  -- [m, w, nm, wB, wA, m0, oma, a]
  (.let_ (.ite (.lt64 (v# 6) (.f64 wHalf64)) (v# 6) (v# 1))
  -- [C, m, w, nm, wB, wA, m0, oma, a]
  (.let_ (.ite (.lt64 (v# 7) (.f64 wHalf64)) (.f64 wZero64) (.f64 wHalf64))
  (akFIR h fB fname))))))))

/-- `acospi` for a kernel without `ml`, on `[a, x, …]`. -/
def acospiArcFIR (h : Bool) (fB : Exp [.f64] .f64) (fname : String) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [oma, a, x]
  .let_ (.sub64 (.f64 wOne64) (v# 0))
  -- [m0, oma, a, x]
  (.let_ (.sqrt64 (.add64 (v# 0) (v# 0)))
  -- [wA, m0, oma, a, x]
  (.let_ (.mul64 (v# 2) (v# 2))
  -- [wB, wA, m0, oma, a, x]
  (.let_ (.mul64 (v# 2) (.f64 wHalf64))
  -- [nm0, wB, wA, m0, oma, a, x]
  (.let_ (.neg64 (v# 2))
  -- [nx, nm0, wB, wA, m0, oma, a, x]
  (.let_ (.neg64 (v# 6))
  -- [hm, nx, nm0, wB, wA, m0, oma, a, x]
  (.let_ (.ite (.lt64 (v# 7) (.f64 wZero64)) (v# 1) (v# 4))
  -- [hC, hm, nx, nm0, wB, wA, m0, oma, a, x]
  (.let_ (.ite (.lt64 (v# 8) (.f64 wZero64)) (.f64 wOne64) (.f64 wZero64))
  -- [w, hC, hm, nx, nm0, wB, wA, m0, oma, a, x]
  (.let_ (.ite (.lt64 (v# 8) (.f64 wHalf64)) (v# 5) (v# 4))
  -- [m, w, hC, hm, nx, nm0, wB, wA, m0, oma, a, x]
  (.let_ (.ite (.lt64 (v# 9) (.f64 wHalf64)) (v# 3) (v# 2))
  -- [C, m, w, hC, hm, nx, nm0, wB, wA, m0, oma, a, x]
  (.let_ (.ite (.lt64 (v# 10) (.f64 wHalf64)) (.f64 wHalf64) (v# 2))
  (akFIR h fB fname)))))))))))

/-- The kernel `akG`, on `[C, ml, m, w, …]`. -/
def akGIR (pB : Exp [.f64] .f64) (pname : String) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [g, C, ml, m, w]
  .let_ (.call (ps := [.f64]) pname .hot pB (.tcons (v# 3) .tnil))
  -- [p, g, C, ml, m, w]
  (.let_ (.mul64 (v# 3) (.f64 wIPh))
  -- [pl, p, g, C, ml, m, w]
  (.let_ (.fma64 (v# 4) (.f64 wIPh) (.neg64 (v# 0)))
  -- [s, pl, p, g, C, ml, m, w]
  (.let_ (.add64 (v# 3) (v# 1))
  (.add64 (v# 0) (.fma64 (v# 6) (v# 3)
    (.fma64 (v# 5) (.f64 wIPh) (.add64 (v# 1) (.add64 (.sub64 (v# 4) (v# 0)) (v# 2)))))))))

/-- `asinpi` for the kernel `akG`, on `[a, …]`. -/
def asinpiArcGIR (pB : Exp [.f64] .f64) (pname : String) : Exp (.f64 :: Γ) .f64 :=
  rkSqrtIR
  -- [wA, ml0, m0, q, oma, a]
  (.let_ (.mul64 (v# 4) (v# 4))
  -- [wB, wA, ml0, m0, q, oma, a]
  (.let_ (.mul64 (v# 4) (.f64 wHalf64))
  -- [nm, wB, wA, ml0, m0, q, oma, a]
  (.let_ (.neg64 (v# 3))
  -- [nl, nm, wB, wA, ml0, m0, q, oma, a]
  (.let_ (.neg64 (v# 3))
  -- [w, nl, nm, wB, wA, ml0, m0, q, oma, a]
  (.let_ (.ite (.lt64 (v# 8) (.f64 wHalf64)) (v# 3) (v# 2))
  -- [m, w, nl, nm, wB, wA, ml0, m0, q, oma, a]
  (.let_ (.ite (.lt64 (v# 9) (.f64 wHalf64)) (v# 9) (v# 2))
  -- [ml, m, w, nl, nm, wB, wA, ml0, m0, q, oma, a]
  (.let_ (.ite (.lt64 (v# 10) (.f64 wHalf64)) (.f64 wZero64) (v# 2))
  -- [C, ml, m, w, nl, …, a]
  (.let_ (.ite (.lt64 (v# 11) (.f64 wHalf64)) (.f64 wZero64) (.f64 wHalf64))
  (akGIR pB pname)))))))))

/-- `acospi` for the kernel `akG`, on `[a, x, …]`. -/
def acospiArcGIR (pB : Exp [.f64] .f64) (pname : String) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  rkSqrtIR
  -- [wA, ml0, m0, q, oma, a, x]
  (.let_ (.mul64 (v# 4) (v# 4))
  -- [wB, wA, ml0, m0, q, oma, a, x]
  (.let_ (.mul64 (v# 4) (.f64 wHalf64))
  -- [nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ (.neg64 (v# 3))
  -- [nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ (.neg64 (v# 3))
  -- [nx, nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ (.neg64 (v# 9))
  -- [hm, nx, nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ (.ite (.lt64 (v# 10) (.f64 wZero64)) (v# 2) (v# 6))
  -- [hl, hm, nx, nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ (.ite (.lt64 (v# 11) (.f64 wZero64)) (v# 2) (v# 6))
  -- [hC, hl, hm, nx, nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ (.ite (.lt64 (v# 12) (.f64 wZero64)) (.f64 wOne64) (.f64 wZero64))
  -- [w, hC, hl, hm, nx, nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ (.ite (.lt64 (v# 12) (.f64 wHalf64)) (v# 7) (v# 6))
  -- [m, w, hC, hl, hm, nx, nl0, nm0, wB, wA, ml0, m0, q, oma, a, x]
  (.let_ (.ite (.lt64 (v# 13) (.f64 wHalf64)) (v# 4) (v# 3))
  -- [ml, m, w, hC, hl, hm, nx, …, a, x]
  (.let_ (.ite (.lt64 (v# 14) (.f64 wHalf64)) (.f64 wZero64) (v# 3))
  -- [C, ml, m, w, hC, hl, hm, nx, …, a, x]
  (.let_ (.ite (.lt64 (v# 15) (.f64 wHalf64)) (.f64 wHalf64) (v# 3))
  (akGIR pB pname)))))))))))))

end

/-- `acospi` around the core `K` on `[a, x, |x|'s word, x's word, x]`. -/
def quickAcospiIR (K : Exp [.f64, .f64, .u64, .u64, .f64] .f64) (rname : String)
    (rest : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3c80000000000000#64)) (.word 0x0370000000000000#64)) true)
    (.let_ (v# 2) (.let_ (.ofBits64 (v# 1)) K))
    (.call (ps := [.f64]) rname .cold rest (.tcons (v# 2) .tnil))))

/-! ## The programs compute the models -/

section
variable {pool : Nat → Binary32} {Γ : List Ty} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
  (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w)
include hp

theorem asinpiArcFIR_eval (h : Bool) (n : String) (a : Binary64) (ρ : Env Γ) :
    (asinpiArcFIR h pB n).evalP pool (.cons a ρ) = asinpiArc (if h then akH pe else akF pe) a := by
  unfold asinpiArcFIR akFIR asinpiArc akF akH arcW rkLo rkM rkQ
  cases h <;> simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, hp] <;> rfl

theorem acospiArcFIR_eval (h : Bool) (n : String) (a x : Binary64) (ρ : Env Γ) :
    (acospiArcFIR h pB n).evalP pool (.cons a (.cons x ρ)) =
      acospiArc (if h then akH pe else akF pe) a x := by
  unfold acospiArcFIR akFIR acospiArc akF akH arcW rkLo rkM rkQ
  cases h <;> simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, hp] <;> rfl

private theorem akGIR_eval (n : String) (w m ml C : Binary64) (ρ : Env Γ) :
    (akGIR pB n).evalP pool (.cons C (.cons ml (.cons m (.cons w ρ)))) = akG pe w m ml C := by
  unfold akGIR akG
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, hp]

theorem asinpiArcGIR_eval (n : String) (a : Binary64) (ρ : Env Γ) :
    (asinpiArcGIR pB n).evalP pool (.cons a ρ) = asinpiArc (akG pe) a := by
  unfold asinpiArcGIR asinpiArc arcW rkLo rkSqrtIR
  simp only [Exp.evalP, Env.get, akGIR_eval hp]
  rfl

theorem acospiArcGIR_eval (n : String) (a x : Binary64) (ρ : Env Γ) :
    (acospiArcGIR pB n).evalP pool (.cons a (.cons x ρ)) = acospiArc (akG pe) a x := by
  unfold acospiArcGIR acospiArc arcW rkLo rkSqrtIR
  simp only [Exp.evalP, Env.get, akGIR_eval hp]
  rfl

end

theorem quickAcospiIR_eval {K : Exp [.f64, .f64, .u64, .u64, .f64] .f64}
    {k : Binary64 → Binary64 → Binary64}
    (hK : ∀ (pool : Nat → Binary32) (a x : Binary64) (ρ : Env [.u64, .u64, .f64]),
      K.evalP pool (.cons a (.cons x ρ)) = k a x) (rname : String) (rest : Fn1D) (name : String) :
    (⟨name, quickAcospiIR K rname rest.body⟩ : Fn1D).run = quickAcospiF k rest.run := by
  funext x
  show (quickAcospiIR K rname rest.body).evalP _ (.cons x .nil) = _
  unfold quickAcospiIR quickAcospiF
  rw [a64let_eval, a64let_eval]
  by_cases h : (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · rw [a64let_eval, a64let_eval]; exact hK _ _ _ _
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans ?_
    · exact decide_eq_false h
    · rfl

end Mathri.Atanpi
