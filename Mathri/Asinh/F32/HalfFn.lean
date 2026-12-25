/-
The binary32 `asinhf`, `acoshf` and `atanhf` on the half-angle kernels (`hrKer` of `Mathri.Asinh.F32.HalfRoot`
on the arguments of `HalfRootRed`, `atHalf` of `HalfAtanhKer`), as MathriIR programs and what they compute:

    asinhf:  2^-12 ≤ |x| < 2^60:      a = |x|,    r = √fma(a, a, 1),   hrKer(a, 1 + r, r + a), the sign of x
    acoshf:  1 < x < 2^60:            M = x + 1,  r = √((x - 1)·M),    hrKer(r, M, r + x)
    atanhf:  2^-12 ≤ |x| < 1 - 2^-17: atHalf(|x|), the sign of x

and elsewhere a program of at least the same accuracy, called as a cold function. No table, one division (and
one square root); FMA.
-/
module

public import Mathri.Asinh.F32.HalfAtanhKer
public import Mathri.Asinh.F32.HalfPoly
public import Mathri.Asinh.F32.HalfRootRed
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Asinh.F32

open Mathri.Log2 (d32)
open Mathri.IR Mathri.F32 FloatLib.Floats

/-! ## The programs -/

/-- `y` with the sign of `x`. -/
def hSgnIR {Γ : List Ty} (y x : Exp Γ .f32) : Exp Γ .f32 :=
  .ofBits (.xor (.bits y) (.and (.bits x) (.word 0x80000000#32)))

/-- `hrKer` on `[X, M, N, …]`. -/
def hrKerIR (H : HalfPoly) {Γ : List Ty} : Exp (.f32 :: .f32 :: .f32 :: Γ) .f32 :=
  -- kk: [X, M, N, …]
  .let_ (.shr (.iadd (.bits (v# 0)) (.word wHrSel)) 23)
  -- P: [kk, X, M, N, …]
  (.let_ (.ofBits (.shl (v# 0) 23))
  -- n1: [P, kk, X, M, N, …]
  (.let_ (.sub (v# 2) (v# 0))
  -- d1: [n1, P, kk, X, M, N, …]
  (.let_ (.add (v# 3) (v# 1))
  -- n: [d1, n1, P, kk, X, M, N, …]
  (.let_ (.ite (.ult (.word 0) (.isub (v# 3) (.word 127#32))) (v# 1) (v# 6))
  -- d: [n, d1, n1, P, kk, X, M, N, …]
  (.let_ (.ite (.ult (.word 0) (.isub (v# 4) (.word 127#32))) (v# 1) (v# 6))
  -- s: [d, n, d1, n1, P, kk, X, M, N, …]
  (.let_ (.div (v# 1) (v# 0))
  -- t: [s, d, n, d1, n1, P, kk, X, M, N, …]
  (.let_ (.mul (v# 0) (v# 0))
  -- sL: [t, s, d, n, d1, n1, P, kk, X, M, N, …]
  (.let_ (.add (v# 1) (v# 1))
  -- t: [sL, t, s, d, n, d1, n1, P, kk, X, M, N, …]
  (.let_ (v# 1)
  -- q: [t, sL, t, s, d, n, d1, n1, P, kk, X, M, N, …]
  (.let_ (H.ir _)
  -- [q, t, sL, t, s, d, n, d1, n1, P, kk, X, M, N, …]
  (.fma (.cvt (.zext (.isub (v# 10) (.word 127#32)))) (.f32 wLn2h)
    (.fma (.mul (v# 2) (v# 1)) (v# 0) (v# 2)))))))))))))

/-- `2^-12 ≤ |x| < 2^60`, `1 < x < 2^60`, `2^-12 ≤ |x| < 1 - 2^-17`, by the word. -/
def asHDomIR : Exp [.f32] .bool :=
  .ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x24000000#32)

@[inherit_doc asHDomIR]
def acHDomIR : Exp [.f32] .bool :=
  .ult (.isub (.bits (v# 0)) (.word 0x3f800001#32)) (.word 0x1dffffff#32)

@[inherit_doc asHDomIR]
def ahDomIR : Exp [.f32] .bool :=
  .ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x05ffff80#32)

/-- `asinh` of `|x|`, with the sign of `x`. -/
def asHalfIR (H : HalfPoly) : Exp [.f32] .f32 :=
  -- a: [x]
  .let_ (.ofBits (.and (.bits (v# 0)) (.word 0x7fffffff#32)))
  -- r: [a, x]
  (.let_ (.sqrt (.fma (v# 0) (v# 0) (.f32 wOne32)))
  -- N: [r, a, x]
  (.let_ (v# 1)
  -- M: [N, r, a, x]
  (.let_ (.add (.f32 wOne32) (v# 1))
  -- X: [M, N, r, a, x]
  (.let_ (.add (v# 2) (v# 3))
  -- y: [X, M, N, r, a, x]
  (.let_ (hrKerIR H)
  -- [y, X, M, N, r, a, x]
  (hSgnIR (v# 0) (v# 6)))))))

/-- `acosh`. -/
def acHalfIR (H : HalfPoly) : Exp [.f32] .f32 :=
  -- r: [x]
  .let_ (.sqrt (.mul (.sub (v# 0) (.f32 wOne32)) (.add (v# 0) (.f32 wOne32))))
  -- M: [r, x]
  (.let_ (.add (v# 1) (.f32 wOne32))
  -- X: [M, r, x]
  (.let_ (.add (v# 1) (v# 2))
  -- [X, M, r, x]
  (hrKerIR H)))

/-- `atHalf` of `|x|`, with the sign of `x`. -/
def atHalfIR (H : HalfPoly) : Exp [.f32] .f32 :=
  -- a: [x]
  .let_ (.ofBits (.and (.bits (v# 0)) (.word 0x7fffffff#32)))
  -- kk: [a, x]
  (.let_ (.shr (.iadd (.isub (.bits (.add (.f32 wOne32) (v# 0))) (.bits (.sub (.f32 wOne32) (v# 0))))
    (.word wAtSel)) 23)
  -- P: [kk, a, x]
  (.let_ (.ofBits (.shl (v# 0) 23))
  -- A: [P, kk, a, x]
  (.let_ (.add (.f32 wOne32) (v# 0))
  -- B: [A, P, kk, a, x]
  (.let_ (.sub (.f32 wOne32) (v# 1))
  -- s: [B, A, P, kk, a, x]
  (.let_ (.div (.fma (v# 4) (v# 1) (v# 0)) (.fma (v# 4) (v# 0) (v# 1)))
  -- t: [s, B, A, P, kk, a, x]
  (.let_ (.mul (v# 0) (v# 0))
  -- q: [t, s, B, A, P, kk, a, x]
  (.let_ (H.ir _)
  -- [q, t, s, B, A, P, kk, a, x]
  (hSgnIR (.fma (.cvt (.zext (.isub (v# 6) (.word 127#32)))) (.f32 wHalfLn2)
    (.fma (.mul (v# 2) (v# 1)) (v# 0) (v# 2))) (v# 8)))))))))

/-- The programs, `g` elsewhere, printed as the cold function `cold`. -/
def asHalfFn (H : HalfPoly) (g : Fn1) (cold name : String) : Fn1 :=
  ⟨name, .ite (.expect asHDomIR true) (asHalfIR H) (g.cold cold (v# 0))⟩

@[inherit_doc asHalfFn]
def acHalfFn (H : HalfPoly) (g : Fn1) (cold name : String) : Fn1 :=
  ⟨name, .ite (.expect acHDomIR true) (acHalfIR H) (g.cold cold (v# 0))⟩

@[inherit_doc asHalfFn]
def atHalfFn (H : HalfPoly) (g : Fn1) (cold name : String) : Fn1 :=
  ⟨name, .ite (.expect ahDomIR true) (atHalfIR H) (g.cold cold (v# 0))⟩

/-! ## Their meaning -/

/-- `|x|`. -/
def hAbs (x : Binary32) : Binary32 := ExecFloat.Binary.ofNatBits (wordOf x &&& 0x7fffffff#32).toNat

theorem hrKerIR_eval (H : HalfPoly) {Γ : List Ty} (X M N : Binary32) (ρ : Env Γ) :
    (hrKerIR H).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons X (.cons M (.cons N ρ))) =
      hrKer H.Q N M X := by
  unfold hrKerIR
  simp only [Exp.evalP, Env.get, H.eval, decide_eq_true_eq]
  rfl

/-- The tests on the word of `x`. -/
def asHDom (x : Binary32) : Bool :=
  decide (((wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x24000000#32).toNat)

@[inherit_doc asHDom]
def acHDom (x : Binary32) : Bool := decide ((wordOf x - 0x3f800001#32).toNat < (0x1dffffff#32).toNat)

@[inherit_doc asHDom]
def ahDom (x : Binary32) : Bool :=
  decide (((wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x05ffff80#32).toNat)

theorem asHalfFn_run (H : HalfPoly) (g : Fn1) (cold name : String) (x : Binary32) :
    (asHalfFn H g cold name).run x = if asHDom x = true then
      sgnOr (hrKer H.Q (hAbs x) (d32 wOne32 + asHR (hAbs x)) (asHR (hAbs x) + hAbs x)) (wordOf x) else g.run x := by
  have hd : asHDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = asHDom x := by
    simp only [asHDomIR, Exp.evalP, Env.get]; rfl
  have hc := Fn1.cold_eval g cold (v# 0) (.cons x .nil)
  have hk : (asHalfIR H).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      sgnOr (hrKer H.Q (hAbs x) (d32 wOne32 + asHR (hAbs x)) (asHR (hAbs x) + hAbs x)) (wordOf x) := by
    unfold asHalfIR
    simp only [hSgnIR, Exp.evalP, Env.get, hrKerIR_eval]
    rfl
  unfold asHalfFn Fn1.run Exp.eval
  rw [Exp.evalP, Exp.evalP, hd, hc, hk]
  simp only [Exp.evalP, Env.get]
  rfl

theorem acHalfFn_run (H : HalfPoly) (g : Fn1) (cold name : String) (x : Binary32) :
    (acHalfFn H g cold name).run x = if acHDom x = true then
      hrKer H.Q (acHR x) (x + d32 wOne32) (acHR x + x) else g.run x := by
  have hd : acHDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = acHDom x := by
    simp only [acHDomIR, Exp.evalP, Env.get]; rfl
  have hc := Fn1.cold_eval g cold (v# 0) (.cons x .nil)
  have hk : (acHalfIR H).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      hrKer H.Q (acHR x) (x + d32 wOne32) (acHR x + x) := by
    unfold acHalfIR
    simp only [Exp.evalP, Env.get, hrKerIR_eval]
    rfl
  unfold acHalfFn Fn1.run Exp.eval
  rw [Exp.evalP, Exp.evalP, hd, hc, hk]
  simp only [Exp.evalP, Env.get]
  rfl

theorem atHalfFn_run (H : HalfPoly) (g : Fn1) (cold name : String) (x : Binary32) :
    (atHalfFn H g cold name).run x = if ahDom x = true then
      sgnOr (atHalf wHalfLn2 H.Q (hAbs x)) (wordOf x) else g.run x := by
  have hd : ahDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ahDom x := by
    simp only [ahDomIR, Exp.evalP, Env.get]; rfl
  have hc := Fn1.cold_eval g cold (v# 0) (.cons x .nil)
  have hk : (atHalfIR H).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      sgnOr (atHalf wHalfLn2 H.Q (hAbs x)) (wordOf x) := by
    unfold atHalfIR
    simp only [hSgnIR, Exp.evalP, Env.get, H.eval]
    rfl
  unfold atHalfFn Fn1.run Exp.eval
  rw [Exp.evalP, Exp.evalP, hd, hc, hk]
  simp only [Exp.evalP, Env.get]
  rfl

end Mathri.Asinh.F32
