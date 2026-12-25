/-
The binary32 `log2f_pN` and `logf_pN` (`N ≥ 5`) as MathriIR programs, all in binary32, in base `b`
with `L = log b`: `p1`'s reduction (`Mathri.Log2.F32.P1.Fn`) with no table, and one polynomial in
`f = z - 1` on the whole range of `z`.

    if bits(x) - 2^23 < 0x7f000000                 -- x positive and normal
      u  = bits(x) + (2^30 - OFF),  kk = u >> 23
      z  = value of bits(x) - kk·2^23 + 2^30                   z ∈ [0.70, 1.41), x = 2^(kk-128)·z
      kf = kk - 128,  kc = kf·C                                C = RN(log_b 2)
      f  = z - 1                                               exact
      fma(f, P(f), kc)                                         P = C0 + f·(C1 + …), Horner
    else
      the faithful function, on the same x

The reduction keeps `f` exact and the result near `x = 1` is `RN(f·P(f))` (`k = 0`, `kc = 0`), so
the error stays relative to `log_b x` there. The degree of `P` is the tier's (`LP32Words.cs`); the
program needs FMA.
-/
module

public import Mathri.Log2.F32.P1.Fn

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- The words of the fast path: `C = RN(log_b 2)` and the coefficients `C0, C1, …` of `P`. -/
structure LP32Words where
  wCH : Nat
  cs : List Nat

/-- `P(f)` by Horner's scheme, one FMA per coefficient after the last. -/
def lp32Horn (f : Binary32) : List Nat → Binary32
  | [] => d32 0
  | [c] => d32 c
  | c :: c' :: cs => ExecFloat.Binary.fma f (lp32Horn f (c' :: cs)) (d32 c)

/-! ## The Lean model -/

/-- The fast path, on a positive normal `x`. -/
def lp32Fast (P : LP32Words) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let kk := (ix + wAdd32) >>> 23
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 23)) + 0x40000000#32)).toNat : Binary32)
  let kf := cvtF (kk.setWidth 64) - d32 w128f
  let kc := kf * d32 P.wCH
  let f := z - d32 wOne32
  ExecFloat.Binary.fma f (lp32Horn f P.cs) kc

/-- The whole function: the fast path on positive normal `x`, `slow` otherwise. -/
def lp32F (P : LP32Words) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat then
    lp32Fast P x
  else slow x

/-! ## The program -/

/-- `P(f)`, with `f` on top of the context. -/
def lp32HornIR {Γ : List Ty} : List Nat → Exp (.f32 :: Γ) .f32
  | [] => .f32 0
  | [c] => .f32 c
  | c :: c' :: cs => .fma (v# 0) (lp32HornIR (c' :: cs)) (.f32 c)

private theorem lp32HornIR_eval {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lp32HornIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lp32Horn f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := lp32HornIR_eval f ρ (c' :: cs)
    simp only [lp32HornIR, lp32Horn, Exp.evalP, Env.get, ih]

/-- The fast path, on `x` on top of the context. -/
def lp32FastIR (P : LP32Words) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- ix: [x]
  .note (.rem "log(x) in binary32: x = 2^k * z with z in [0.70, 1.41), k = kk - 128.")
  <| .let_ "ix" (.bits (v# 0))
  -- kk: [ix, x]
  (.let_ "kk" (.shr (.iadd (v# 0) (.word wAdd32)) 23)
  -- z: [kk, ix, x]
  (.let_ "z" (.ofBits (.iadd (.isub (v# 1) (.shl (v# 0) 23)) (.word 0x40000000#32)))
  -- kf: [z, kk, ix, x]
  (.let_ "kf" (.sub (.cvt (.zext (v# 1))) (.f32 w128f))
  -- kc: [kf, z, kk, ix, x]
  (.note (.rem "\nkc = k * log(2) in the base of the function, f = z - 1 (exact).")
  <| .let_ "kc" (.mul (v# 0) (.f32 P.wCH))
  -- f: [kc, kf, z, kk, ix, x]
  (.let_ "f" (.sub (v# 2) (.f32 wOne32))
  -- [f, kc, kf, z, kk, ix, x]
  (.note (.rem "f * P(f) + kc, P by Horner's scheme.")
  <| .fma (v# 0) (lp32HornIR P.cs) (v# 1)))))))

private theorem lp32FastIR_eval (P : LP32Words) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (lp32FastIR P).eval (.cons x ρ) = lp32Fast P x := by
  unfold Exp.eval lp32FastIR
  simp only [Exp.evalP, Env.get, lp32HornIR_eval]
  rfl

/-- The whole program, around the program `slow` of the other inputs. -/
def lp32IR (P : LP32Words) (slow : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Fast path for positive normal x; the other inputs go to the faithful function.")
  <| .ite (.ult (.isub (.bits (v# 0)) (.word wMinN32)) (.word wNormW32)) (lp32FastIR P) slow

/-- The function an instance names. -/
def lp32Fn (P : LP32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 := ⟨name, lp32IR P slow⟩

theorem lp32Fn_run (P : LP32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (lp32Fn P slow name).run x = lp32F P slowF x := by
  have h0 := hs x
  have h1 := lp32FastIR_eval P x (.nil)
  unfold Exp.eval at h0 h1
  unfold lp32Fn Fn1.run Exp.eval lp32IR lp32F
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

end Mathri.Log2
