/-
The FMA-free binary32 `log2f_pN` and `logf_pN` (`N ≥ 5`, `Mathri.Log2.F32.PnFn`) as MathriIR
programs: the same reduction, words and coefficients, with every FMA a product and a sum, each
rounded.

    if bits(x) - 2^23 < 0x7f000000                 -- x positive and normal
      kk, z, kc = kf·C, f = z - 1                              as with FMA
      p  = C_d,  p = f·p + C_i  for i = d-1 … 0                 P(f) by Horner's scheme
      f·p + kc
    else
      the faithful FMA-free function, on the same x

At `k = 0`, `kc = 0` and the result is `RN(f·P(f))`, as with FMA.
-/
module

public import Mathri.Log2.F32.PnFn

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- `P(f)` by Horner's scheme, a product and a sum per coefficient after the last. -/
def lpn32Horn (f : Binary32) : List Nat → Binary32
  | [] => d32 0
  | [c] => d32 c
  | c :: c' :: cs => f * lpn32Horn f (c' :: cs) + d32 c

/-! ## The Lean model -/

/-- The fast path, on a positive normal `x`. -/
def lpn32Fast (P : LP32Words) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let kk := (ix + wAdd32) >>> 23
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 23)) + 0x40000000#32)).toNat : Binary32)
  let kf := cvtF (kk.setWidth 64) - d32 w128f
  let kc := kf * d32 P.wCH
  let f := z - d32 wOne32
  f * lpn32Horn f P.cs + kc

/-- The whole function: the fast path on positive normal `x`, `slow` otherwise. -/
def lpn32F (P : LP32Words) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat then
    lpn32Fast P x
  else slow x

/-! ## The program -/

/-- `P(f)`, with `f` on top of the context. -/
def lpn32HornIR {Γ : List Ty} : List Nat → Exp (.f32 :: Γ) .f32
  | [] => .f32 0
  | [c] => .f32 c
  | c :: c' :: cs => .add (.mul (v# 0) (lpn32HornIR (c' :: cs))) (.f32 c)

private theorem lpn32HornIR_eval {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lpn32HornIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lpn32Horn f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := lpn32HornIR_eval f ρ (c' :: cs)
    simp only [lpn32HornIR, lpn32Horn, Exp.evalP, Env.get, ih]

/-- The fast path, on `x` on top of the context. -/
def lpn32FastIR (P : LP32Words) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- ix: [x]
  .note (.rem "log(x) in binary32 without FMA: x = 2^k * z with z in [0.70, 1.41), k = kk - 128.")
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
  <| .add (.mul (v# 0) (lpn32HornIR P.cs)) (v# 1)))))))

private theorem lpn32FastIR_eval (P : LP32Words) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (lpn32FastIR P).eval (.cons x ρ) = lpn32Fast P x := by
  unfold Exp.eval lpn32FastIR
  simp only [Exp.evalP, Env.get, lpn32HornIR_eval]
  rfl

/-- The whole program, around the program `slow` of the other inputs. -/
def lpn32IR (P : LP32Words) (slow : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Fast path for positive normal x; the other")
    <| .note (.rem "inputs go to the faithful FMA-free function.")
  <| .ite (.ult (.isub (.bits (v# 0)) (.word wMinN32)) (.word wNormW32)) (lpn32FastIR P) slow

/-- The function an instance names. -/
def lpn32Fn (P : LP32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, lpn32IR P slow⟩

theorem lpn32Fn_run (P : LP32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (lpn32Fn P slow name).run x = lpn32F P slowF x := by
  have h0 := hs x
  have h1 := lpn32FastIR_eval P x (.nil)
  unfold Exp.eval at h0 h1
  unfold lpn32Fn Fn1.run Exp.eval lpn32IR lpn32F
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

end Mathri.Log2
