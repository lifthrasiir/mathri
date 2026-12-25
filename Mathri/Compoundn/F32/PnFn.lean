/-
The binary32 `compoundnf_pN` (`N ≥ 10`): the cores of the binary32 powers within `2^N` ulp
(`Mathri.Pow.F32.PnFn`) on `2^(n·log2(1 + x))`, as MathriIR programs and their Lean models, in the
shell of `compoundnf` (`Mathri.Compoundn.cmfG`).

The core, on a finite `x > -1`, `x ≠ 0`, and `n ≠ 0`, all in binary32 on the fast path:

    if 2^-24 ≤ |x| < 2^23                                   (`Mathri.Log1p.l1p32Test`)
      L = Lg(x)                   the fast path of `log2p1f_pN` (`Mathri.Log1p.l1p32Fast`)
      t = (float)n·L              two roundings
      if |t| < 125                (`Mathri.Pow.pzGate`)
        2^t                       `Mathri.Exp2.e2pFast K t`, the fast path of `exp2f_pN`
      else the faithful core, on the same `(x, n)`
    else the faithful core, on the same `(x, n)`

`n` is any `int64_t`: `(float)n` is within `2^-24` relatively.
-/
module

public import Mathri.Compoundn.F32.Fn
public import Mathri.Pow.F32.PnFn
public import Mathri.Log1p.F32.PnFn

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.F32 Mathri.Pow Mathri.Log1p FloatLib.Floats

/-! ## The Lean model -/

/-- The core of `compoundnf` within `2^N` ulp, around the faithful core `slow` on `(x, n)`. -/
def czCore (Lg K : Binary32 → Binary32) (slow : Binary32 → BitVec 64 → BitVec 32) (x : Binary32)
    (n : BitVec 64) : BitVec 32 :=
  if l1p32Test x = 1#32 then
    (if pzGate (cvtF n * Lg x) then wordOf (Exp2.e2pFast K (cvtF n * Lg x)) else slow x n)
  else slow x n

/-! ## The program -/

/-- The call of the faithful core `slow` (the cold C function `name`) on `(x, n)`. -/
def czSlowIR (name : String) (slow : Exp [.u64, .f32] .u32) {Γ : List Ty} (x : Exp Γ .f32)
    (n : Exp Γ .u64) : Exp Γ .u32 :=
  .call (ps := [.f32, .u64]) (params := ["x", "n"]) name .cold slow (.tcons x (.tcons n .tnil))

/-- The core, in the context `[n, x]`; `lg` and `ker` take their argument on top of the context. -/
def czCoreIR (lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (name : String)
    (slow : Exp [.u64, .f32] .u32) : Exp [.u64, .f32] .u32 :=
  .note (.rem "Fast path in binary32, for 2^-24 <= |x| < 2^23; otherwise the faithful core.") <|
  .ite (.let_ "" (v# 1) l1p32TestIR)
    -- t: [n, x]
    (.note (.rem "t = (float)n * log2(1 + x), two roundings.") <|
     .let_ "t" (.mul (.cvt (v# 0)) (.let_ "" (v# 1) lg))
      -- [t, n, x]
      (.note (.rem "2^t by the fast path of exp2f while |t| < 125.") <|
       .ite (pzGateIR (v# 0)) (.bits (Exp2.e2pFastIR ker)) (czSlowIR name slow (v# 2) (v# 1))))
    (czSlowIR name slow (v# 1) (v# 0))

/-- The call of the core on `(x, n)`, as the C function `cname`. -/
def czCallIR (lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (cname name : String)
    (slow : Exp [.u64, .f32] .u32) {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) :
    Exp Γ .u32 :=
  .call (ps := [.f32, .u64]) (params := ["x", "n"]) cname .hot (czCoreIR lg ker name slow)
    (.tcons x (.tcons n .tnil))

/-! ## The program runs the model -/

theorem czCallIR_ok {lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {Lg K : Binary32 → Binary32}
    (hl : PzOK lg Lg) (hk : PzOK ker K) (cname name : String) {slow : Exp [.u64, .f32] .u32}
    {slowF : Binary32 → BitVec 64 → BitVec 32}
    (hs : ∀ x n, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      slowF x n) :
    CmMagOK (fun x n => czCallIR lg ker cname name slow x n) (czCore Lg K slowF) := by
  intro Γ' x n ρ
  have he : ∀ {Δ : List Ty} (a : Binary32) (ρ : Env Δ),
      (Exp2.e2pFastIR (Γ := Δ) ker).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
        Exp2.e2pFast K a := fun a ρ => e2pFastIR_ok hk a ρ
  have hc : ∀ {Γ : List Ty} (ρ : Env Γ) (a : Exp Γ .f32) (b : Exp Γ .u64),
      (czSlowIR name slow a b).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        slowF (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ a b => hs _ _
  have hb : ∀ (a : Binary32) (m : BitVec 64),
      (czCoreIR lg ker name slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons m (.cons a .nil)) =
        czCore Lg K slowF a m := by
    intro a m
    simp only [czCoreIR, Exp.evalP, Env.get, hc, hl]
    simp only [he]
    simp only [czCore, l1p32TestIR, pzGateIR, pzGate, Exp.evalP, Env.get, wordOf, l1p32Test,
      decide_eq_true_eq]
    rfl
  exact hb _ _

end Mathri.Compoundn
