/-
The binary32 `log1pf_pN` (`N ≥ 5`) as MathriIR programs, all in binary32, in base `b` with
`L = log b` (`C = RN(log_b 2)` and the coefficients in `Mathri.Log2.LP32Words`): the reduction of
`logf_pN` (`Mathri.Log2.F32.PnFn`) on `u = RN(1 + x)`, and `f = (1 + x)·2^-k - 1` rounded once.

    if 0 < |x| < 2^126 and -1 < x                 -- one test on the word; 2^-24 ≤ |x| < 2^23 without FMA
      u  = 1 + x
      kk = (bits(u) + (2^30 - OFF)) >> 23           k + 128, u·2^-k ∈ [0.70, 1.41)
      s  = 2^-k                                     the word (255 - kk)·2^23
      t  = s - 1                                    exact for -24 ≤ k ≤ 24
      kc = (kk - 128)·C
      f  = fma(x, s, t)                             RN((1 + x)·2^-k - 1); x·s + t without FMA
      fma(f, P(f), kc)                              RN(RN(f·P(f)) + kc) without FMA
    else
      the program `slow` (`log1pf_p0`), on the same x

At `k = 0` (`s = 1`, `t = 0`) `f = x` exactly and the result is `RN(x·P(x))`, relative to
`log(1 + x)`; elsewhere `|log(1 + x)| ≥ 0.33` and the rounding of `f` costs an absolute `2^-24`.
Only `C` and `P` depend on the base, so `log2p1f` and `log10p1f` can run the same program.
-/
module

public import Mathri.Log2.F32.PnFn
public import Mathri.Log2.F32.NoFma.PnFn

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F32 Mathri.Log2 FloatLib.Floats

/-- The word of `+∞`, less `kk·2^23`, is the word of `2^(128 - kk)`. -/
def wInfW32 : BitVec 32 := 0x7f800000#32

/-! ## The Lean models -/

/-- The shared reduction: `kk = k + 128` and `s = 2^-k` from `u = RN(1 + x)`. -/
def l1p32KK (x : Binary32) : BitVec 32 :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (d32 wOne32 + x)) + wAdd32) >>> 23

def l1p32S (x : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (wInfW32 - (l1p32KK x <<< 23)).toNat

def l1p32Kc (P : LP32Words) (x : Binary32) : Binary32 :=
  (cvtF ((l1p32KK x).setWidth 64) - d32 w128f) * d32 P.wCH

/-- The fast path with FMA, `H` its polynomial. -/
def l1p32FastH (H : Binary32 → Binary32) (P : LP32Words) (x : Binary32) : Binary32 :=
  let f := ExecFloat.Binary.fma x (l1p32S x) (l1p32S x - d32 wOne32)
  ExecFloat.Binary.fma f (H f) (l1p32Kc P x)

/-- The fast path without FMA, `H` its polynomial. -/
def l1pn32FastH (H : Binary32 → Binary32) (P : LP32Words) (x : Binary32) : Binary32 :=
  let f := x * l1p32S x + (l1p32S x - d32 wOne32)
  f * H f + l1p32Kc P x

/-- The fast path with FMA, by Horner's scheme. -/
def l1p32Fast (P : LP32Words) (x : Binary32) : Binary32 := l1p32FastH (fun f => lp32Horn f P.cs) P x

/-- The fast path without FMA, by Horner's scheme. -/
def l1pn32Fast (P : LP32Words) (x : Binary32) : Binary32 := l1pn32FastH (fun f => lpn32Horn f P.cs) P x

/-- The test of the fast path: `2^-24 ≤ |x| < 2^23` and `x` above `-1`. -/
def l1p32Test (x : Binary32) : BitVec 32 :=
  (if ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 0x33800000#32).toNat <
      (0x17800000#32).toNat then 1#32 else 0#32) &&&
  (if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0xbf800000#32).toNat
    then 1#32 else 0#32)

/-- The test of the fast path with FMA: `0 < |x| < 2^126` and `x` above `-1`. -/
def l1p32WTest (x : Binary32) : BitVec 32 :=
  (if ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat <
      (0x7e7fffff#32).toNat then 1#32 else 0#32) &&&
  (if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0xbf800000#32).toNat
    then 1#32 else 0#32)

/-- One or the other: the wide one where `w`. -/
def l1p32T (w : Bool) (x : Binary32) : BitVec 32 := if w then l1p32WTest x else l1p32Test x

/-- The whole function: `fast` where the test holds, `slow` elsewhere. -/
def l1p32F (w : Bool) (fast slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if l1p32T w x = 1#32 then fast x else slow x

/-! ## The programs -/

private theorem hornIR_eval {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lp32HornIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lp32Horn f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := hornIR_eval f ρ (c' :: cs)
    simp only [lp32HornIR, lp32Horn, Exp.evalP, Env.get, ih]

private theorem hornnIR_eval {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lpn32HornIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lpn32Horn f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := hornnIR_eval f ρ (c' :: cs)
    simp only [lpn32HornIR, lpn32Horn, Exp.evalP, Env.get, ih]

/-- The reduction, on `x` on top of the context, around `k`, which sees `[kc, t, s, kk, u, x, …]`. -/
def l1p32RedIR (P : LP32Words) {Γ : List Ty}
    (k : Exp (.f32 :: .f32 :: .f32 :: .u32 :: .f32 :: .f32 :: Γ) .f32) : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "Reduction: u = 1 + x rounded, kk = k + 128, u*2^-k in [0.70, 1.41), s = 2^-k,") <|
  .note (.rem "kc = k*C (C: the log of 2 in the wanted base).") <|
  -- u: [x]
  .let_ "u" (.add (.f32 wOne32) (v# 0))
  -- kk: [u, x]
  (.let_ "kk" (.shr (.iadd (.bits (v# 0)) (.word wAdd32)) 23)
  -- s: [kk, u, x]
  (.let_ "s" (.ofBits (.isub (.word wInfW32) (.shl (v# 0) 23)))
  -- t: [s, kk, u, x]
  (.let_ "t" (.sub (v# 0) (.f32 wOne32))
  -- kc: [t, s, kk, u, x]
  (.let_ "kc" (.mul (.sub (.cvt (.zext (v# 2))) (.f32 w128f)) (.f32 P.wCH)) k))))

/-- The fast path with FMA, on `x` on top of the context. -/
def l1p32FastIR (P : LP32Words) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  l1p32RedIR P
    -- f: [kc, t, s, kk, u, x]
    (.note (.rem "f = (1 + x)*2^-k - 1, rounded once; the result is f*P(f) + kc.") <|
     .let_ "f" (.fma (v# 5) (v# 2) (v# 1))
    -- [f, kc, …]
    (.fma (v# 0) (lp32HornIR P.cs) (v# 1)))

/-- The fast path without FMA, on `x` on top of the context. -/
def l1pn32FastIR (P : LP32Words) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  l1p32RedIR P
    (.note (.rem "f ~ (1 + x)*2^-k - 1 = x*s + t; the result is f*P(f) + kc.") <|
     .let_ "f" (.add (.mul (v# 5) (v# 2)) (v# 1))
    (.add (.mul (v# 0) (lpn32HornIR P.cs)) (v# 1)))

theorem l1p32FastIR_eval (P : LP32Words) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (l1p32FastIR P).eval (.cons x ρ) = l1p32Fast P x := by
  unfold Exp.eval l1p32FastIR l1p32RedIR
  simp only [Exp.evalP, Env.get, hornIR_eval]
  rfl

theorem l1pn32FastIR_eval (P : LP32Words) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (l1pn32FastIR P).eval (.cons x ρ) = l1pn32Fast P x := by
  unfold Exp.eval l1pn32FastIR l1p32RedIR
  simp only [Exp.evalP, Env.get, hornnIR_eval]
  rfl

/-- The test, on `x` on top of the context. -/
def l1p32TestIR {Γ : List Ty} : Exp (.f32 :: Γ) .bool :=
  .eq (.and
      (.ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x33800000#32))
        (.word 0x17800000#32)) (.word 1#32) (.word 0#32))
      (.ite (.ult (.bits (v# 0)) (.word 0xbf800000#32)) (.word 1#32) (.word 0#32)))
    (.word 1#32)

/-- The wide test, on `x` on top of the context. -/
def l1p32WTestIR {Γ : List Ty} : Exp (.f32 :: Γ) .bool :=
  .eq (.and
      (.ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 1#32))
        (.word 0x7e7fffff#32)) (.word 1#32) (.word 0#32))
      (.ite (.ult (.bits (v# 0)) (.word 0xbf800000#32)) (.word 1#32) (.word 0#32)))
    (.word 1#32)

def l1p32TIR (w : Bool) {Γ : List Ty} : Exp (.f32 :: Γ) .bool := if w then l1p32WTestIR else l1p32TestIR

theorem l1p32TIR_eval (w : Bool) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (l1p32TIR w).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = decide (l1p32T w x = 1#32) := by
  unfold l1p32TIR l1p32T
  cases w
  · simp only [Bool.false_eq_true, ↓reduceIte, l1p32TestIR, l1p32Test, Exp.evalP, Env.get, decide_eq_true_eq]
  · simp only [↓reduceIte, l1p32WTestIR, l1p32WTest, Exp.evalP, Env.get, decide_eq_true_eq]

/-- `mathri_log1pf_pN` with FMA, around the program `slow` of the other inputs. -/
def l1p32Fn (P : LP32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .note (.rem "Fast path for 0 < |x| < 2^126 and x > -1, else log1pf_p0.") <|
    .ite (l1p32TIR true) (l1p32FastIR P) slow⟩

/-- `mathri_log1pf_pN` without FMA, around the program `slow` of the other inputs. -/
def l1pn32Fn (P : LP32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .note (.rem "Fast path for 2^-24 <= |x| < 2^23 and x > -1, else log1pf_p0.") <|
    .ite (l1p32TIR false) (l1pn32FastIR P) slow⟩

theorem l1p32Fn_run (P : LP32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (l1p32Fn P slow name).run x = l1p32F true (l1p32Fast P) slowF x := by
  have h0 := hs x
  have h1 := l1p32FastIR_eval P x (.nil)
  unfold Exp.eval at h0 h1
  unfold l1p32Fn Fn1.run Exp.eval l1p32F
  simp only [Exp.evalP, l1p32TIR_eval, decide_eq_true_eq, h0, h1]

theorem l1pn32Fn_run (P : LP32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (l1pn32Fn P slow name).run x = l1p32F false (l1pn32Fast P) slowF x := by
  have h0 := hs x
  have h1 := l1pn32FastIR_eval P x (.nil)
  unfold Exp.eval at h0 h1
  unfold l1pn32Fn Fn1.run Exp.eval l1p32F
  simp only [Exp.evalP, l1p32TIR_eval, decide_eq_true_eq, h0, h1]

end Mathri.Log1p
