/-
The binary32 `asinhf`, `acoshf` and `atanhf` on the half-angle kernels (`hrKerC` of `Mathri.Asinh.F32.HalfRoot`
on the arguments of `HalfRootRed`, `atHalfT` of `HalfAtanhLast`), as MathriIR programs and what they compute:

    asinhf:  2^-12 ≤ |x| < 2^60:  a = |x|,    r = √fma(a, a, 1),   hrKer(a, 1 + r, r + a), the sign of x
    acoshf:  1 < x < 2^12:        M = x + 1,  r = √((x - 1)·M),    hrKer(r, M, r + x)
             2^12 ≤ x < ∞:        hrKerC 123 (x/8)
    atanhf:  |x| < 2^-12:         x
             2^-12 ≤ |x| < 1:     atHalfT(|x|), the sign of x

and elsewhere another program, in line. The small and the large arguments of `acoshf` differ in what they give
the kernel, so that a vector of both runs it once. In the lanes of the tiny inputs, among others in a
vector, the odd functions' kernels run on `2^-12`: the square of a tiny number would underflow, which is slow. That
is a maximum of the words, one instruction, where a choice by the range would delay the root. No table, one
division (and one square root); FMA.
-/
module

public import Mathri.Asinh.F32.HalfAtanhLast
public import Mathri.Asinh.F32.HalfPoly
public import Mathri.Asinh.F32.HalfRootRed
public import Mathri.Asinh.F32.Tiny
import Mathri.Asinh.F32.Pn.Wrap

@[expose] public section

namespace Mathri.Asinh.F32

open Mathri.Log2 (d32)
open Mathri.IR Mathri.F32 FloatLib.Floats

/-! ## The programs -/

/-- `y` with the sign of `x`. -/
def hSgnIR {Γ : List Ty} (y x : Exp Γ .f32) : Exp Γ .f32 :=
  .ofBits (.xor (.bits y) (.and (.bits x) (.word 0x80000000#32)))

/-- `hrKerC` on `[2^23 + 128 - c, X, M, N, …]`. -/
def hrKerIR (H : HalfPoly) {Γ : List Ty} : Exp (.u32 :: .f32 :: .f32 :: .f32 :: Γ) .f32 :=
  -- kk: [c, X, M, N, …]
  .note (.rem "log X = k*log 2 + 2*artanh(s) for X = 2^k*(1 + s)/(1 - s): s = N/M for k = 0, where") <|
  .note (.rem "X - 1 would cancel, else (X - P)/(X + P), P = 2^k on the scale of X") <|
  .let_ "kk" (.shr (.iadd (.bits (v# 1)) (.word wHrSel)) 23)
  -- P: [kk, c, X, M, N, …]
  (.let_ "P" (.ofBits (.shl (v# 0) 23))
  -- n1: [P, kk, c, X, M, N, …]
  (.let_ "n1" (.sub (v# 3) (v# 0))
  -- d1: [n1, P, kk, c, X, M, N, …]
  (.let_ "d1" (.add (v# 4) (v# 1))
  -- n: [d1, n1, P, kk, c, X, M, N, …]
  (.let_ "n" (.ite (.ult (.word 0) (.isub (v# 3) (.word 127#32))) (v# 1) (v# 7))
  -- d: [n, d1, n1, P, kk, c, X, M, N, …]
  (.let_ "d" (.ite (.ult (.word 0) (.isub (v# 4) (.word 127#32))) (v# 1) (v# 7))
  -- s: [d, n, d1, n1, P, kk, c, X, M, N, …]
  (.let_ "s" (.div (v# 1) (v# 0))
  -- t: [s, d, n, d1, n1, P, kk, c, X, M, N, …]
  (.let_ "t" (.mul (v# 0) (v# 0))
  -- sL: [t, s, d, n, d1, n1, P, kk, c, X, M, N, …]
  (.note (.rem "artanh(s) ~= s + s*t*Q(t), t = s^2") <|
  .let_ "sL" (.add (v# 1) (v# 1))
  -- t: [sL, t, s, d, n, d1, n1, P, kk, c, X, M, N, …]
  (.let_ "t" (v# 1)
  -- q: [t, sL, t, s, d, n, d1, n1, P, kk, c, X, M, N, …]
  (.let_ "q" (H.ir _)
  -- [q, t, sL, t, s, d, n, d1, n1, P, kk, c, X, M, N, …]
  (.fma (.sub (.ofBits (.iadd (v# 10) (v# 11))) (.f32 wMag)) (.f32 wLn2h)
    (.fma (.mul (v# 2) (v# 1)) (v# 0) (v# 2)))))))))))))

/-- `2^-12 ≤ |x| < 2^60`, by the word. -/
def asHDomIR : Exp [.f32] .bool :=
  .ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x24000000#32)

/-- `1 < x < ∞`, by the word. -/
def acHDomIR : Exp [.f32] .bool :=
  .ult (.isub (.bits (v# 0)) (.word 0x3f800001#32)) (.word 0x3fffffff#32)

/-- `2^-12`. -/
def wT12 : BitVec 32 := 0x39800000#32

/-- `max(|x|, 2^-12)`, of the words. -/
def hAbsIR : Exp [.f32] .f32 :=
  .ofBits (.ite (.expect (tinyIR wT12) false) (.word wT12) (.and (.bits (v# 0)) (.word 0x7fffffff#32)))

/-- `a < 2^12`. -/
def smallIR {Γ : List Ty} (a : Exp Γ .f32) : Exp Γ .bool := .ult (.bits a) (.word 0x45800000#32)

/-- `1/8`. -/
def wEighth : Nat := 0x3e000000

/-- `(N, M, X, 2^23 + 128 - c)` for a large argument `a`. -/
def hrBigIR {Γ : List Ty} : Exp (.f32 :: Γ) (.tup [.f32, .f32, .f32, .u32]) :=
  .tcons (v# 0) (.tcons (v# 0) (.tcons (.mul (v# 0) (.f32 wEighth)) (.tcons (.word 0x4b000005#32) .tnil)))

/-- `(N, M, X, 2^23 + 128 - c)` of `acosh x`, on `[x, …]`. -/
def acArgIR {Γ : List Ty} : Exp (.f32 :: Γ) (.tup [.f32, .f32, .f32, .u32]) :=
  .ite (.expect (smallIR (v# 0)) true)
    -- r: [x, …]
    (.let_ "r" (.sqrt (.mul (.sub (v# 0) (.f32 wOne32)) (.add (v# 0) (.f32 wOne32))))
      -- [r, x, …]
      (.tcons (v# 0) (.tcons (.add (v# 1) (.f32 wOne32)) (.tcons (.add (v# 0) (v# 1)) (.tcons (.word 0x4b000001#32) .tnil)))))
    hrBigIR

/-- `asinh` of `|x|`, with the sign of `x`. -/
def asHalfIR (H : HalfPoly) : Exp [.f32] .f32 :=
  -- a: [x]
  .note (.rem "asinh on 2^-12 <= |x| < 2^60 by the half-angle kernel: a = |x|, r = sqrt(1 + a^2),") <|
  .note (.rem "X = a + r, tanh(asinh(a)/2) = a/(1 + r) = N/M") <|
  .let_ "a" hAbsIR
  -- r: [a, x]
  (.let_ "r" (.sqrt (.fma (v# 0) (v# 0) (.f32 wOne32)))
  -- N: [r, a, x]
  (.let_ "N" (v# 1)
  -- M: [N, r, a, x]
  (.let_ "M" (.add (.f32 wOne32) (v# 1))
  -- X: [M, N, r, a, x]
  (.let_ "X" (.add (v# 2) (v# 3))
  -- c: [X, M, N, r, a, x]
  (.let_ "c" (.word 0x4b000001#32)
  -- y: [c, X, M, N, r, a, x]
  (.let_ "y" (hrKerIR H)
  -- [y, c, X, M, N, r, a, x]
  (hSgnIR (v# 0) (v# 7))))))))

/-- `acosh`. -/
def acHalfIR (H : HalfPoly) : Exp [.f32] .f32 :=
  .note (.rem "acosh on x > 1 by the half-angle kernel: r = sqrt(x^2 - 1), X = x + r (2x from 2^12") <|
  .note (.rem "on), tanh(acosh(x)/2) = r/(x + 1) = N/M") <|
  .unpack (names := ["N", "M", "X", "c"]) acArgIR (hrKerIR H)

/-- `atHalfT` of `|x|`, with the sign of `x`. -/
def atHalfIR (H : HalfPoly) : Exp [.f32] .f32 :=
  -- a: [x]
  .note (.rem "atanh by the half-angle kernel: a = |x|, (1 + a)/(1 - a) = P*(1 + s)/(1 - s) with") <|
  .note (.rem "P = 2^k, so s = (a*A + B)/(a*B + A), A = 1 + P, B = 1 - P") <|
  .let_ "a" hAbsIR
  -- kk: [a, x]
  (.let_ "kk" (.shr (.iadd (.isub (.bits (.add (.f32 wOne32) (v# 0))) (.bits (.sub (.f32 wOne32) (v# 0))))
    (.word wAtSel)) 23)
  -- P: [kk, a, x]
  (.let_ "P" (.ofBits (.shl (v# 0) 23))
  -- A: [P, kk, a, x]
  (.let_ "A" (.add (.f32 wOne32) (v# 0))
  -- B: [A, P, kk, a, x]
  (.let_ "B" (.sub (.f32 wOne32) (v# 1))
  -- s: [B, A, P, kk, a, x]
  (.let_ "s" (.div (.ite (.ult (.bits (v# 4)) (.word 0x3f7ffffe#32)) (.fma (v# 4) (v# 1) (v# 0)) (.f32 0))
    (.fma (v# 4) (v# 0) (v# 1)))
  -- t: [s, B, A, P, kk, a, x]
  (.note (.rem "k/2*log 2 + artanh(s), artanh(s) ~= s + s*t*Q(t), t = s^2") <|
  .let_ "t" (.mul (v# 0) (v# 0))
  -- q: [t, s, B, A, P, kk, a, x]
  (.let_ "q" (H.ir _)
  -- [q, t, s, B, A, P, kk, a, x]
  (hSgnIR (.fma (.sub (.ofBits (.iadd (v# 6) (.word 0x4b000001#32))) (.f32 wMag)) (.f32 wHalfLn2)
    (.fma (.mul (v# 2) (v# 1)) (v# 0) (v# 2))) (v# 8)))))))))

/-- The programs, `g` elsewhere. -/
def asHalfFn (H : HalfPoly) (g : Fn1) (name : String) : Fn1 :=
  ⟨name, .ite (.expect asHDomIR true) (asHalfIR H) g.body⟩

@[inherit_doc asHalfFn]
def acHalfFn (H : HalfPoly) (g : Fn1) (name : String) : Fn1 :=
  ⟨name, .ite (.expect acHDomIR true) (acHalfIR H) g.body⟩

@[inherit_doc asHalfFn]
def atHalfFn (H : HalfPoly) (g : Fn1) (name : String) : Fn1 :=
  ⟨name, .ite (.expect (tinyIR wT12) false) (v# 0)
    (.ite (.expect (tinyIR 0x3f800000#32) true) (atHalfIR H) g.body)⟩

/-! ## Their meaning -/

/-- `|x|`. -/
def hAbs (x : Binary32) : Binary32 := ExecFloat.Binary.ofNatBits (wordOf x &&& 0x7fffffff#32).toNat

private theorem hrKerIR_eval (H : HalfPoly) {Γ : List Ty} (c : BitVec 32) (X M N : Binary32) (ρ : Env Γ) :
    (hrKerIR H).evalP (fun w => ExecFloat.Binary.ofNatBits w) 
      (.cons (0x4b000080#32 - c) (.cons X (.cons M (.cons N ρ)))) =
      hrKerC c H.Q N M X := by
  unfold hrKerIR
  simp only [Exp.evalP, Env.get, H.eval, decide_eq_true_eq]
  rfl

private theorem hrKerIR_eval_small (H : HalfPoly) {Γ : List Ty} (X M N : Binary32) (ρ : Env Γ) :
    (hrKerIR H).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons 0x4b000001#32 (.cons X (.cons M (.cons N ρ)))) = hrKerC 127#32 H.Q N M X := by
  rw [show 0x4b000001#32 = 0x4b000080#32 - 127#32 by decide]; exact hrKerIR_eval H _ X M N ρ

private theorem hrKerIR_eval_big (H : HalfPoly) {Γ : List Ty} (X M N : Binary32) (ρ : Env Γ) :
    (hrKerIR H).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons 0x4b000005#32 (.cons X (.cons M (.cons N ρ)))) = hrKerC 123#32 H.Q N M X := by
  rw [show 0x4b000005#32 = 0x4b000080#32 - 123#32 by decide]; exact hrKerIR_eval H _ X M N ρ

/-- `a < 2^12`. -/
def hSmall (a : Binary32) : Bool := decide ((wordOf a).toNat < 0x45800000)

private theorem smallIR_eval {Γ : List Ty} (a : Exp Γ .f32) (ρ : Env Γ) (pool : Nat → Binary32) :
    (smallIR a).evalP pool ρ = hSmall (a.evalP pool ρ) := by
  simp only [smallIR, Exp.evalP]; rfl

/-- `acosh x`. -/
def acHalfV (Q : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if hSmall x = true then hrKerC 127#32 Q (acHR x) (x + d32 wOne32) (acHR x + x)
  else hrKerC 123#32 Q x x (x * d32 wEighth)

/-- `|x|` in range, by the word. -/
abbrev AxIn (lo hi : ℕ) (x : Binary32) : Prop :=
  lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < hi

/-- The tests on the word of `x`. -/
def asHDom (x : Binary32) : Bool :=
  decide (((wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x24000000#32).toNat)

@[inherit_doc asHDom]
def acHDom (x : Binary32) : Bool := decide ((wordOf x - 0x3f800001#32).toNat < (0x3fffffff#32).toNat)

private theorem abs_eval {x : Binary32} (h : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    hAbsIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = hAbs x := by
  unfold hAbsIR
  rw [Exp.evalP, expect_evalP (tinyIR_eval wT12 x),
    ite_eq_right (by rw [decide_eq_true_eq, show wT12.toNat = 0x39800000 from rfl]; omega)]; rfl

private theorem asHDom_ge {x : Binary32} (h : asHDom x = true) :
    0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  unfold asHDom at h
  rw [decide_eq_true_eq, BitVec.toNat_sub, wordOf, ah_ax_eq] at h
  simp only [BitVec.toNat_ofNat] at h
  omega

/-- A program of the shape of `atHalfFn`. -/
private theorem tiny_run {K : Exp [.f32] .f32} {F : Binary32 → Binary32} {hi : BitVec 32} {g : Fn1}
    (hg : TinyId g) (x : Binary32)
    (hK : AxIn 0x39800000 hi.toNat x → K.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = F x) :
    (Exp.ite (.expect (tinyIR wT12) false) (v# 0)
      (.ite (.expect (tinyIR hi) true) K g.body)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if AxIn 0x39800000 hi.toNat x then F x else g.run x := by
  refine (expect_evalP (tinyIR_eval wT12 x)).trans ?_
  by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · rw [ite_eq_left (by rw [decide_eq_true_eq]; exact h), ite_eq_right (fun h2 => by have := h2.1; omega), hg x h]
    simp only [Exp.evalP, Env.get]
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact h)]
    refine (expect_evalP (tinyIR_eval hi x)).trans ?_
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < hi.toNat
    · have h3 : AxIn 0x39800000 hi.toNat x := ⟨by omega, h2⟩
      rw [ite_eq_left (by simpa using h2), ite_eq_left h3, hK h3]
    · rw [ite_eq_right (by simpa using h2), ite_eq_right (fun h3 => h2 h3.2), body_eval]

theorem asHalfFn_run (H : HalfPoly) (g : Fn1) (name : String) (x : Binary32) :
    (asHalfFn H g name).run x = if asHDom x = true then
      sgnOr (hrKer H.Q (hAbs x) (d32 wOne32 + asHR (hAbs x)) (asHR (hAbs x) + hAbs x)) (wordOf x) else g.run x := by
  have hd : asHDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = asHDom x := by
    simp only [asHDomIR, Exp.evalP, Env.get]; rfl
  unfold asHalfFn
  refine (expect_evalP hd).trans ?_
  rw [body_eval]
  by_cases h : asHDom x = true
  · rw [ite_eq_left h, ite_eq_left h]
    unfold asHalfIR
    rw [Exp.evalP, Exp.evalP, Exp.evalP, abs_eval (asHDom_ge h)]
    simp only [hSgnIR, Exp.evalP, Env.get, hrKerIR_eval_small]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

theorem acHalfFn_run (H : HalfPoly) (g : Fn1) (name : String) (x : Binary32) :
    (acHalfFn H g name).run x = if acHDom x = true then acHalfV H.Q x else g.run x := by
  have hd : acHDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = acHDom x := by
    simp only [acHDomIR, Exp.evalP, Env.get]; rfl
  unfold acHalfFn
  refine (expect_evalP hd).trans ?_
  rw [body_eval]
  congr 1
  unfold acHalfIR acArgIR hrBigIR acHalfV
  by_cases hs : hSmall x = true
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, hrKerIR_eval_small, smallIR_eval, hs, ↓reduceIte]
    rfl
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, hrKerIR_eval_big, smallIR_eval, hs,
      Bool.false_eq_true, ↓reduceIte]

theorem atHalfFn_run (H : HalfPoly) {g : Fn1} (hg : TinyId g) (name : String) (x : Binary32) :
    (atHalfFn H g name).run x = if AxIn 0x39800000 0x3f800000 x then
      sgnOr (atHalfT wHalfLn2 H.Q (hAbs x)) (wordOf x) else g.run x := by
  refine tiny_run (hi := 0x3f800000#32) (F := fun x => sgnOr (atHalfT wHalfLn2 H.Q (hAbs x)) (wordOf x))
    hg x fun h => ?_
  unfold atHalfIR
  rw [Exp.evalP, Exp.evalP, Exp.evalP, abs_eval h.1]
  simp only [hSgnIR, Exp.evalP, Env.get, H.eval, decide_eq_true_eq]
  rfl

end Mathri.Asinh.F32
