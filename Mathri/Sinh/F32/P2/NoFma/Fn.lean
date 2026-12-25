module

public import Mathri.Sinh.F32.P2.NoFma.Spec
public import Mathri.IR

@[expose] public section

/-!
The binary32 `coshf_p2` without FMA as a MathriIR program, all in binary32:

    ax = bits(x) & 0x7fffffff
    if ax < bits(87)
      a  = |x|
      t  = a·(1/log 2) + 1.5·2^23,  n = t - 1.5·2^23
      r  = (a - n·LN2H) - n·LN2L                         -- a - n·log 2
      hi = ofBits((bits(t) + 126 - 0x4b400000) << 23)    -- 2^(n-1)
      m  = ofBits((127 + 0x4b400000 - bits(t)) << 23)    -- 2^-n
      w  = m·m,  cP = 1 + w,  cM = 1 - w,  s = r·r
      T  = cP·s·(s·(s·E6 + E4) + E2) + (cM·r·s·(s·E5 + E3) + (w - w·r + r))
      (1 + T)·hi
    else
      the faithful program, on the same x

The model is `Mathri.Sinh.coshFullN`.
-/

namespace Mathri.Sinh

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- The kernel path, on `x` on top of the context. -/
def coshKerNIR {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- a: [x]
  .note (.rem "a = |x| = n*log 2 + r with n the nearest integer (t = n + shifter).") <|
    .let_ "a" (.abs (v# 0))
  -- t: [a, x]
  (.let_ "t" (.add (.mul (v# 0) (.f32 0x3fb8aa3b)) (.f32 0x4b400000))
  -- n: [t, a, x]
  (.let_ "n" (.sub (v# 0) (.f32 0x4b400000))
  -- r: [n, t, a, x]
  (.let_ "r" (.sub (.sub (v# 2) (.mul (v# 0) (.f32 0x3f317200))) (.mul (v# 0) (.f32 0x35bfbe8e)))
  -- hi: [r, n, t, a, x]
  (.note (.rem "\nhi = 2^(n-1), m = 2^-n, from the bits of t.") <|
    .let_ "hi" (.ofBits (.shl (.iadd (.bits (v# 2)) (.word wKh)) 23))
  -- m: [hi, r, n, t, a, x]
  (.let_ "m" (.ofBits (.shl (.isub (.word wKm) (.bits (v# 3))) 23))
  -- w: [m, hi, r, n, t, a, x]
  (.note (.rem "w = m^2 = 4^-n; the result is hi*(cP*cosh r + cM*sinh r), cP = 1 + w, cM = 1 - \
      w.") <|
    .let_ "w" (.mul (v# 0) (v# 0))
  -- cP: [w, m, hi, r, n, t, a, x]
  (.let_ "cP" (.add (.f32 0x3f800000) (v# 0))
  -- cM: [cP, w, m, hi, r, n, t, a, x]
  (.let_ "cM" (.sub (.f32 0x3f800000) (v# 1))
  -- s: [cM, cP, w, m, hi, r, n, t, a, x]
  (.let_ "s" (.mul (v# 5) (v# 5))
  -- T: [s, cM, cP, w, m, hi, r, n, t, a, x]
  (.note (.rem "\nT = cP*(cosh r - 1) + cM*sinh r + w, so the result is hi*(1 + T).") <|
    .let_ "T" (.add
      (.mul (.mul (v# 2) (v# 0))
        (.add (.mul (v# 0) (.add (.mul (v# 0) (.f32 wE6)) (.f32 wE4))) (.f32 wE2)))
      (.add (.mul (.mul (.mul (v# 1) (v# 6)) (v# 0)) (.add (.mul (v# 0) (.f32 wE5)) (.f32 wE3)))
        (.add (.sub (v# 3) (.mul (v# 3) (v# 6))) (v# 6))))
  -- [T, s, cM, cP, w, m, hi, r, n, t, a, x]
  (.mul (.add (.f32 0x3f800000) (v# 0)) (v# 6))))))))))))

private theorem coshKerNIR_eval {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    coshKerNIR.eval (.cons x ρ) = coshKerN x := by
  simp only [coshKerNIR, Exp.eval, Exp.evalP, Env.get]
  unfold coshKerN shHi
  simp only [BitVec.add_zero]
  rfl

/-- The whole program, around the program `slow` of the other inputs. -/
def coshNIR (slow : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "|x| < 87: the fast path in binary32; else the slow path.") <|
  .ite (.ult axIR (.word wThr87)) coshKerNIR slow

/-- The function an instance names. -/
def coshNFn (slow : Exp [.f32] .f32) (name : String) : Fn1 := ⟨name, coshNIR slow⟩

theorem coshNFn_run {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (coshNFn slow name).run x = coshFullN slowF x := by
  have h0 := hs x
  have h1 := coshKerNIR_eval x (.nil)
  unfold Exp.eval at h0 h1
  unfold coshNFn Fn1.run Exp.eval coshNIR coshFullN axW
  simp only [axIR, Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

end Mathri.Sinh
