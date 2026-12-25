/-
The binary32 `sinhf_p2` and `coshf_p2` as MathriIR programs, all in binary32 with FMA:

    ax = bits(x) & 0x7fffffff
    if ax < bits(87)
      [sinh only] if ax < bits(1.25): the polynomial (`Mathri.Sinh.spF`)
      a  = |x|
      t  = fma(a, 1/log 2, 1.5·2^23),  n = t - 1.5·2^23
      r  = fma(n, LN2L, fma(n, -LN2H, a))                 -- a - n·log 2
      hi = ofBits(((bits(t) + 126 - 0x4b400000) << 23) + sign)   -- ±2^(n-1), sign for sinh only
      m  = ofBits((127 + 0x4b400000 - bits(t)) << 23)            -- 2^-n
      w  = m·m (cosh), -(m·m) (sinh)
      cP = 1 + w,  cM = 1 - w,  s = r·r
      T  = fma(cP·s, fma(s, fma(s, E6, E4), E2), fma((cM·r)·s, fma(s, E5, E3), fma(cM, r, w)))
      fma(T, hi, hi)                                      -- hi·(1 + T)
    else
      the faithful program, on the same x

`E2 … E6` are the coefficients of `mathri_expf_p1`'s polynomial; the kernel is
`Mathri.Sinh.shKerF`.
-/
module

public import Mathri.Sinh.F32.P2.KerSpec
public import Mathri.Sinh.F32.P2.Poly
public import Mathri.IR

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F32 FloatLib.Floats

/-! ## The Lean model -/

/-- `87`'s word, the bound of the fast path. -/
def wThr87 : BitVec 32 := 0x42ae0000#32
/-- `1.25`'s word, the bound of `sinh`'s polynomial. -/
def wThrP : BitVec 32 := 0x3fa00000#32

/-- The magnitude word of `x`. -/
def axW (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32

/-- The whole `sinh` (`σ`) or `cosh`: the fast path below `87`, `slow` otherwise. -/
def shFullF (σ : Bool) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (axW x).toNat < wThr87.toNat then
    (if σ then (if (axW x).toNat < wThrP.toNat then spF x else shKerF true x)
      else shKerF false x)
  else slow x

/-! ## The program -/

/-- The kernel path, on `x` on top of the context. -/
def shKerIR (σ : Bool) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- a: [x]
  .note (.rem "a = |x| = n*log 2 + r with n the nearest integer (t = n + shifter).") <|
    .let_ "a" (.abs (v# 0))
  -- t: [a, x]
  (.let_ "t" (.fma (v# 0) (.f32 0x3fb8aa3b) (.f32 0x4b400000))
  -- n: [t, a, x]
  (.let_ "n" (.sub (v# 0) (.f32 0x4b400000))
  -- r: [n, t, a, x]
  (.let_ "r" (.fma (v# 0) (.f32 0x3102e308) (.fma (v# 0) (.f32 0xbf317218) (v# 2)))
  -- hi: [r, n, t, a, x]
  (.note (.rem "\nhi = 2^(n-1) with the sign of x, m = 2^-n, from the bits of t.") <|
    .let_ "hi" (.ofBits (if σ then .iadd (.shl (.iadd (.bits (v# 2)) (.word wKh)) 23)
      (.and (.bits (v# 4)) (.word 0x80000000#32))
    else .shl (.iadd (.bits (v# 2)) (.word wKh)) 23))
  -- m: [hi, r, n, t, a, x]
  (.let_ "m" (.ofBits (.shl (.isub (.word wKm) (.bits (v# 3))) 23))
  -- w: [m, hi, r, n, t, a, x]
  (.note (.rem "sinh: w = -4^-n, cosh: w = 4^-n. The result is hi*(cP*cosh r + cM*sinh r), cP = 1 \
      + w, cM = 1 - w.") <|
    .let_ "w" (if σ then .neg (.mul (v# 0) (v# 0)) else .mul (v# 0) (v# 0))
  -- cP: [w, m, hi, r, n, t, a, x]
  (.let_ "cP" (.add (.f32 0x3f800000) (v# 0))
  -- cM: [cP, w, m, hi, r, n, t, a, x]
  (.let_ "cM" (.sub (.f32 0x3f800000) (v# 1))
  -- s: [cM, cP, w, m, hi, r, n, t, a, x]
  (.let_ "s" (.mul (v# 5) (v# 5))
  -- T: [s, cM, cP, w, m, hi, r, n, t, a, x]
  (.note (.rem "\nT = cP*(cosh r - 1) + cM*sinh r + w, so the result is hi*(1 + T).") <|
    .let_ "T" (.fma (.mul (v# 2) (v# 0))
      (.fma (v# 0) (.fma (v# 0) (.f32 wE6) (.f32 wE4)) (.f32 wE2))
      (.fma (.mul (.mul (v# 1) (v# 6)) (v# 0)) (.fma (v# 0) (.f32 wE5) (.f32 wE3))
        (.fma (v# 1) (v# 6) (v# 3))))
  -- [T, s, cM, cP, w, m, hi, r, n, t, a, x]
  (.fma (v# 0) (v# 6) (v# 6))))))))))))

/-- The polynomial path, on `x` on top of the context. -/
def spIR {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- a2: [x]
  .note (.rem "sinh x for small |x|: an odd polynomial in x, a2 = x^2.") <|
    .let_ "a2" (.mul (v# 0) (v# 0))
  -- [a2, x]
  (.fma (.mul (v# 1) (v# 0))
    (.fma (v# 0) (.fma (v# 0) (.fma (v# 0) (.f32 wS9) (.f32 wS7)) (.f32 wS5)) (.f32 wS3))
    (v# 1))

private theorem shKerIR_eval (σ : Bool) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (shKerIR σ).eval (.cons x ρ) = shKerF σ x := by
  cases σ
  · simp only [shKerIR, Exp.eval, Exp.evalP, Env.get, Bool.false_eq_true, ite_false]
    unfold shKerF shHi
    simp only [Bool.false_eq_true, ite_false, BitVec.add_zero]
    rfl
  · simp only [shKerIR, Exp.eval, Exp.evalP, Env.get, ite_true]
    rfl

private theorem spIR_eval {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    spIR.eval (.cons x ρ) = spF x := by
  simp only [spIR, Exp.eval, Exp.evalP, Env.get]
  rfl

/-- The magnitude word, as the programs compute it. -/
def axIR {Γ : List Ty} : Exp (.f32 :: Γ) .u32 := .and (.bits (v# 0)) (.word 0x7fffffff#32)

/-- The whole program, around the program `slow` of the other inputs. -/
def shIR (σ : Bool) (slow : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "|x| < 87: the fast path in binary32; else the slow path.") <|
  .ite (.ult axIR (.word wThr87))
    (if σ then .ite (.ult axIR (.word wThrP)) spIR (shKerIR true) else shKerIR false) slow

/-- The function an instance names. -/
def shFn (σ : Bool) (slow : Exp [.f32] .f32) (name : String) : Fn1 := ⟨name, shIR σ slow⟩

theorem shFn_run (σ : Bool) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (shFn σ slow name).run x = shFullF σ slowF x := by
  have h0 := hs x
  have h1 := shKerIR_eval true x (.nil)
  have h2 := shKerIR_eval false x (.nil)
  have h3 := spIR_eval x (.nil)
  unfold Exp.eval at h0 h1 h2 h3
  unfold shFn Fn1.run Exp.eval shIR shFullF axW
  cases σ <;>
    simp only [axIR, Exp.evalP, Env.get, decide_eq_true_eq, h0, h1, h2, h3, Bool.false_eq_true,
      ite_false, ite_true]

end Mathri.Sinh
