/-
The cores of the FMA-free binary64 `asinpi_p0` and `acospi_p0`, as Lean models and MathriIR programs: the
reduction of `Mathri.Atanpi.ArcFn`, `f = C + (m + ml)·S(w)`, `S(w) = arcsin(√w)/(π·√w)`, with

* the correction of the square root from an exact product: `mh` the 26 leading bits of `m0`, `q = 2·(1 - a)`,
  `ml0 = ((q - mh·mh) - (m0 - mh)·(m0 + mh))/(m0 + m0)` (`rkMlN`);
* the kernel `akN ge`: `Kn` the 27 leading bits of `1/π`, `mh` the 26 leading bits of `m`, so that `p = mh·Kn`
  is exact, `ge w ≈ S(w) - Kn`, `s = C + p` and

      s + (((C - s) + p) + ((m - mh) + ml)·Kn + m·ge w)

  where all but the last sum is of terms below `|m|/60`.
-/
module

public import Mathri.Atanpi.F64.ArcFn
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- The 27 leading bits of `1/π`. -/
def wIPn : Nat := 0x3fd45f306c000000

/-- The 26 leading bits of `m`. -/
def hi26 (m : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (bits64 m &&& 0xfffffffff8000000#64).toNat

/-- The correction of `rkM a`. -/
def rkMlN (a : Binary64) : Binary64 :=
  ((rkQ a - hi26 (rkM a) * hi26 (rkM a)) - (rkM a - hi26 (rkM a)) * (rkM a + hi26 (rkM a))) / (rkM a + rkM a)

/-- The kernel. -/
def akN (ge : Binary64 → Binary64) : ArcKer := fun w m ml C =>
  let mh := hi26 m
  let p := mh * d64 wIPn
  let s := C + p
  s + ((((C - s) + p) + ((m - mh) + ml) * d64 wIPn) + m * ge w)

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- `body` on `[rkMlN a, rkM a, rkQ a, 1 - a, a, …]`. -/
def rkSqrtNIR {t : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) : Exp (.f64 :: Γ) t :=
  -- [oma, a], [q, oma, a], [m0, q, oma, a]
  .let_ "oma" (.note (.rem "m0 + ml0 = sqrt(2(1 - a)): the rest of the root from its square, split into halves.")
      (.sub64 (.f64 wOne64) (v# 0)))
  (.let_ "q" (.add64 (v# 0) (v# 0))
  (.let_ "m0" (.sqrt64 (v# 0))
  -- [ml0, m0, q, oma, a], from [mh, m0, q, oma, a]
  (.let_ "ml0" (.let_ "mh" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0xfffffffff8000000#64)))
    (.div64 (.sub64 (.sub64 (v# 2) (.mul64 (v# 0) (v# 0))) (.mul64 (.sub64 (v# 1) (v# 0)) (.add64 (v# 1) (v# 0))))
      (.add64 (v# 1) (v# 1)))) body)))

/-- The kernel `akN`, on `[C, ml, m, w, …]`. -/
def akNIR (pB : Exp [.f64] .f64) (pname : String) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [g, C, ml, m, w]
  .let_ "g" (.note (.rem "C + (m + ml)*D0 + m*g(w): p = mh*D0 is exact, mh the leading 26 bits of m, D0 of 27.")
      (.call (ps := [.f64]) pname .hot pB (.tcons (v# 3) .tnil)))
  -- [mh, g, C, ml, m, w]
  (.let_ "mh" (.ofBits64 (.and (.bits64 (v# 3)) (.word 0xfffffffff8000000#64)))
  -- [p, mh, g, C, ml, m, w]
  (.let_ "p" (.mul64 (v# 0) (.f64 wIPn))
  -- [s, p, mh, g, C, ml, m, w]
  (.let_ "s" (.add64 (v# 3) (v# 0))
  (.add64 (v# 0) (.add64 (.add64 (.add64 (.sub64 (v# 4) (v# 0)) (v# 1))
    (.mul64 (.add64 (.sub64 (v# 6) (v# 2)) (v# 5)) (.f64 wIPn))) (.mul64 (v# 6) (v# 3)))))))

/-- `asinpi`, on `[a, …]`. -/
def asinpiArcNIR (pB : Exp [.f64] .f64) (pname : String) : Exp (.f64 :: Γ) .f64 :=
  rkSqrtNIR (asinpiSelIR (akNIR pB pname))

/-- `acospi`, on `[a, x, …]`. -/
def acospiArcNIR (pB : Exp [.f64] .f64) (pname : String) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  rkSqrtNIR (acospiSelIR (akNIR pB pname))

end

theorem rkSqrtNIR_eval {Γ : List Ty} {t : Ty} (pool : Nat → Binary32)
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) (a : Binary64) (ρ : Env Γ) :
    (rkSqrtNIR body).evalP pool (.cons a ρ) = body.evalP pool
      (.cons (rkMlN a) (.cons (rkM a) (.cons (rkQ a) (.cons (d64 wOne64 - a) (.cons a ρ))))) := rfl

section
variable {pool : Nat → Binary32} {Γ : List Ty} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
  (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w)
include hp

private theorem akNIR_eval (n : String) (w m ml C : Binary64) (ρ : Env Γ) :
    (akNIR pB n).evalP pool (.cons C (.cons ml (.cons m (.cons w ρ)))) = akN pe w m ml C := by
  unfold akNIR akN hi26
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, hp]

theorem asinpiArcNIR_eval (n : String) (a : Binary64) (ρ : Env Γ) :
    (asinpiArcNIR pB n).evalP pool (.cons a ρ) = asinpiArcW rkMlN (akN pe) a :=
  (rkSqrtNIR_eval _ _ _ _).trans (asinpiSelIR_eval (akNIR_eval hp n) _ _ _ _ _)

theorem acospiArcNIR_eval (n : String) (a x : Binary64) (ρ : Env Γ) :
    (acospiArcNIR pB n).evalP pool (.cons a (.cons x ρ)) = acospiArcW rkMlN (akN pe) a x :=
  (rkSqrtNIR_eval _ _ _ _).trans (acospiSelIR_eval (akNIR_eval hp n) _ _ _ _ _ _)

end

end Mathri.Atanpi
