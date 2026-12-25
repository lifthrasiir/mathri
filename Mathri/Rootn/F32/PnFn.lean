/-
The binary32 `rootnf_pN` (`N ≥ 10`): the cores of the binary32 powers within `2^N` ulp
(`Mathri.Pow.F32.PnFn`) on the exponent `1/n`, as MathriIR programs and their Lean models, in the
shell of `rootnf` (`Mathri.Rootn.rootnfQGN`).

The core, on the word `ax` of `|x|` (finite, nonzero) and `n ≠ 0`, all in binary32 on the fast path:

    if ax is normal and not 1                              (`Mathri.Pow.pzTestNW`)
      y = 1/(float)n              two roundings, `(float)n` and the quotient; off the logarithm's path
      t = y·Lg(x)                 the `log2` kernel `Lg`, one more rounding
      if |t| < 125                (`Mathri.Pow.pzGate`)
        2^t                       `Mathri.Exp2.e2pFast K t`, the fast path of `exp2f_pN`
      else the faithful core, on the same `(ax, n)`
    else the faithful core, on the same `(ax, n)`

`n` is any `int64_t`: `(float)n` is within `2^-24` relatively, and `y` within `2.1·2^-24` of `1/n`
(`rzY_spec`).
-/
module

public import Mathri.Rootn.F32.Fn
public import Mathri.Pow.F32.PnFn

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.F32 Mathri.Pow FloatLib.Floats

/-! ## The Lean model -/

/-- `1/(float)n`, in binary32. -/
def rzY (n : BitVec 64) : Binary32 := (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) / cvtF n

/-- The core of `rootnf` within `2^N` ulp, around the faithful core `slow` on `(ax, n)`. -/
def rzCore (Lg K : Binary32 → Binary32) (slow : BitVec 32 → BitVec 64 → BitVec 32)
    (ax : BitVec 32) (n : BitVec 64) : BitVec 32 :=
  if pzTestNW ax then
    (if pzGate (rzY n * Lg (ofW32 ax)) then wordOf (Exp2.e2pFast K (rzY n * Lg (ofW32 ax)))
      else slow ax n)
  else slow ax n

/-! ## The program -/

/-- The call of the faithful core `slow` (the cold C function `name`) on `(ax, n)`. -/
def rzSlowIR (name : String) (slow : Exp [.u64, .u32] .u32) {Γ : List Ty} (ax : Exp Γ .u32)
    (n : Exp Γ .u64) : Exp Γ .u32 :=
  .call (ps := [.u32, .u64]) (params := ["ax", "n"]) name .cold slow (.tcons ax (.tcons n .tnil))

/-- The core, in the context `[n, ax]`; `lg` and `ker` take their argument on top of the context. -/
def rzCoreIR (lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (name : String)
    (slow : Exp [.u64, .u32] .u32) : Exp [.u64, .u32] .u32 :=
  .note (.rem "|x|^(1/n) = 2^t, t = (1/(float)n)*log2|x|, all in binary32, for normal |x| != 1") <|
  .ite (pzTestNIR (v# 1))
    -- t: [n, ax]
    (.let_ "t" (.mul (.div (.f32 0x3f800000) (.cvt (v# 0))) (.let_ "x" (.ofBits (v# 1)) lg))
      -- [t, n, ax]
      (.note (.rem "2^t directly if |t| < 125, else the faithful core")
      (.ite (pzGateIR (v# 0)) (.bits (Exp2.e2pFastIR ker)) (rzSlowIR name slow (v# 2) (v# 1)))))
    (rzSlowIR name slow (v# 1) (v# 0))

/-- The call of the core on `(ax, n)`, as the C function `cname`. -/
def rzCallIR (lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (cname name : String)
    (slow : Exp [.u64, .u32] .u32) {Γ : List Ty} (ax : Exp Γ .u32) (n : Exp Γ .u64) :
    Exp Γ .u32 :=
  .call (ps := [.u32, .u64]) (params := ["ax", "n"]) cname .hot (rzCoreIR lg ker name slow)
    (.tcons ax (.tcons n .tnil))

/-! ## The program runs the model -/

theorem rzCallIR_ok {lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {Lg K : Binary32 → Binary32}
    (hl : PzOK lg Lg) (hk : PzOK ker K) (cname name : String) {slow : Exp [.u64, .u32] .u32}
    {slowF : BitVec 32 → BitVec 64 → BitVec 32}
    (hs : ∀ ax n, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ax .nil)) =
      slowF ax n) :
    RtMagOK (fun ax n => rzCallIR lg ker cname name slow ax n) (rzCore Lg K slowF) := by
  intro Γ' ax n ρ
  have he : ∀ {Δ : List Ty} (a : Binary32) (ρ : Env Δ),
      (Exp2.e2pFastIR (Γ := Δ) ker).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
        Exp2.e2pFast K a := fun a ρ => e2pFastIR_ok hk a ρ
  have hc : ∀ {Γ : List Ty} (ρ : Env Γ) (a : Exp Γ .u32) (b : Exp Γ .u64),
      (rzSlowIR name slow a b).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        slowF (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ a b => hs _ _
  have hb : ∀ (a : BitVec 32) (m : BitVec 64),
      (rzCoreIR lg ker name slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons m (.cons a .nil)) =
        rzCore Lg K slowF a m := by
    intro a m
    simp only [rzCoreIR, Exp.evalP, Env.get, hc, hl]
    simp only [he]
    simp only [rzCore, rzY, pzTestNIR, pzGateIR, pzTestNW, pzGate, Exp.evalP, Env.get, wordOf, ofW32]
    rfl
  exact hb _ _

end Mathri.Rootn
