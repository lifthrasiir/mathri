/-
The binary32 base-2 logarithm as a MathriIR program, and its Lean model.

    ux = bits(x)
    0 < x < +∞          → rnd(y), y the binary64 kernel below, or the listed word of an exception
    x = ±0              → -∞
    x = +∞              → +∞
    otherwise           → NaN (x < 0, -∞ and NaN)

The kernel works in binary64, where every positive binary32 is normal. With `OFF` the word of
`0.7005…` and `u = bits(x) + (2^62 - OFF)`:

    k = ⌊u/2^52⌋ - 1024,  i = ⌊u/2^45⌋ mod 128      x = 2^k·z, z = the word bits(x) - k·2^52
    w = z·R[i] - 1                                  exact: z has 24 bits, R[i] at most 29
    p = w·(C1 + w·(C2 + … + w·C7))                  ≈ log2(1 + w)
    y = (k + Lh[i]) + (p + Ll[i])                   k + Lh[i] exact: Lh[i] is a multiple of 2^-44

so `z` lies in `[OFF, 2·OFF)`, which the index `i` cuts into 128 intervals of `2^45` words, and
`Lh[i] + Ll[i] ≈ -log2 R[i]` gives `y ≈ k + log2 z = log2 x`. The interval around `1` has
`R = 1` and `Lh = Ll = 0`, so near `1` the result is `p` alone. It uses no FMA, and it is the same
program on every target.
-/
module

import Mathri.Log2.Spec
public import Mathri.Log2.Red
public import Mathri.Exp2.F32.Fn

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of an instance: the binary64 coefficients of `p`, and the three tables. -/
structure L2Words where
  wC1 : Nat
  wC2 : Nat
  wC3 : Nat
  wC4 : Nat
  wC5 : Nat
  wC6 : Nat
  wC7 : Nat
  R : List (BitVec 64)
  Lh : List (BitVec 64)
  Ll : List (BitVec 64)

/-- The word of `1`. -/
def wOne : Nat := 0x3ff0000000000000

/-! ## The Lean model -/

/-- The table entry at `i mod #T`. -/
def l2Tab (T : List (BitVec 64)) (i : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD ((i.setWidth 32).toNat % T.length) 0).toNat

/-- `p ≈ log2 (1 + w)`. -/
def l2PolyF (W : L2Words) (w : Binary64) : Binary64 :=
  w * (f64w W.wC1 + w * (f64w W.wC2 + w * (f64w W.wC3 + w * (f64w W.wC4 + w * (f64w W.wC5 +
    w * (f64w W.wC6 + w * f64w W.wC7))))))

/-- A binary64 kernel on the tables of `W`, with the tail `tl w Ll[i] ≈ log2 (1 + w) + Ll[i]`. -/
def l2KerG (W : L2Words) (tl : Binary64 → Binary64 → Binary64) (x : Binary32) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x))
  let u := ix + wAdd
  let kk := u >>> 52
  let iw := u >>> 45
  let z : Binary64 := ExecFloat.Binary.ofNatBits (ix - (kk <<< 52) + 0x4000000000000000#64).toNat
  let w := z * l2Tab W.R iw - f64w wOne
  (cvt64F kk - f64w w1024 + l2Tab W.Lh iw) + tl w (l2Tab W.Ll iw)

/-- The tail of the binary64 kernel: `p + Ll`. -/
def l2PolyTail (W : L2Words) (w ll : Binary64) : Binary64 := l2PolyF W w + ll

/-- The binary64 kernel. -/
abbrev l2KerF (W : L2Words) : Binary32 → Binary64 := l2KerG W (l2PolyTail W)

/-- The whole function around a binary64 kernel `ker`, with the exceptions `ex`
(`Mathri.Exp2.e2ExF`). -/
def l2Shell (ker : Binary32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat then
    Mathri.Exp2.e2ExF ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndF (ker x))
  else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (1#32).toNat then
    ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
    ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The whole function, with the exceptions `ex`. -/
abbrev l2F (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  l2Shell (l2KerF W) ex

/-! ## The program -/

/-- A table read at the word `i`. -/
def l2TabIR {Γ : List Ty} (T : List (BitVec 64)) (i : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.table "" T (.trunc i))

/-- `p`, with `w` on top of the context. -/
def l2PolyIR (W : L2Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .mul64 (v# 0) (.add64 (.f64 W.wC1) (.mul64 (v# 0) (.add64 (.f64 W.wC2)
    (.mul64 (v# 0) (.add64 (.f64 W.wC3) (.mul64 (v# 0) (.add64 (.f64 W.wC4)
      (.mul64 (v# 0) (.add64 (.f64 W.wC5) (.mul64 (v# 0) (.add64 (.f64 W.wC6)
        (.mul64 (v# 0) (.f64 W.wC7)))))))))))))

/-- The context of the kernel's tail: `[w, iw, kk, u, ix, ux, x]`. -/
abbrev L2Ctx : List Ty := [.f64, .u64, .u64, .u64, .u64, .u32, .f32]

/-- A kernel on the tables of `W`, in the context `[ux, x]`, with the tail `tl ll` (`w` on top of
the context, `ll` the expression of `Ll[i]`). -/
def l2KerIRG (W : L2Words) (tl : Exp L2Ctx .f64 → Exp L2Ctx .f64) : Exp [.u32, .f32] .f64 :=
  -- ix: [ux, x]
  .note (.rem "log(x) in binary64, in the base of the tables:")
    <| .note (.rem "x = 2^k * z with z in [0.70, 1.40), and j the")
    <| .note (.rem "index of the interval of z.")
  <| .let_ "ix" (.bits64 (.ext (v# 1)))
  -- u: [ix, ux, x]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, ux, x]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, ux, x]
  (.let_ "iw" (.shr (v# 1) 45)
  -- w: [iw, kk, u, ix, ux, x]
  (.note (.rem "\nw = z * R[j] - 1, exactly. Result: (k + Lh[j])")
    <| .note (.rem "+ (poly(w) + Ll[j]), where k + Lh[j] is exact")
    <| .note (.rem "and Lh[j] + Ll[j] ~ -log(R[j]).")
  <| .let_ "w" (.sub64 (.mul64
      (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52))
        (.word 0x4000000000000000#64)))
      (l2TabIR W.R (v# 0))) (.f64 wOne))
  -- [w, iw, kk, u, ix, ux, x]
    (.add64
      (.add64 (.sub64 (.cvt64 (v# 2)) (.f64 w1024))
        (l2TabIR W.Lh (v# 1)))
      (tl (l2TabIR W.Ll (v# 1))))))))

/-- The tail `p + Ll`. -/
def l2PolyTailIR (W : L2Words) (ll : Exp L2Ctx .f64) : Exp L2Ctx .f64 := .add64 (l2PolyIR W) ll

/-- The kernel, in the context `[ux, x]`. -/
abbrev l2KerIR (W : L2Words) : Exp [.u32, .f32] .f64 := l2KerIRG W (l2PolyTailIR W)

/-- The whole program around a kernel in the context `[ux, x]`, with the exceptions `ex` (by the
hash `H` where it serves). -/
def l2ShellIR (ker : Exp [.u32, .f32] .f64) (ex : List (BitVec 32 × BitVec 32))
    (H : ExHash := .empty) : Exp [.f32] .f32 :=
  .note (.rem "Positive finite x: round the binary64 kernel value")
    <| .note (.rem "(or take the listed exception). Else")
    <| .note (.rem "-inf at x = +-0, +inf at +inf, NaN for x < 0 and NaN.")
  <| .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    (Mathri.Exp2.e2ExIR ex H (.rnd ker))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32))
      (.flag .divByZero (v# 1) (.ofBits (.word 0xff800000#32)))
      (.ite (.eq (v# 0) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

/-- The whole program. -/
abbrev l2IR (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) : Exp [.f32] .f32 :=
  l2ShellIR (l2KerIR W) ex H

/-- The program of a kernel computes its model, given that of the tail. -/
theorem l2KerIRG_eval (W : L2Words) {tl : Exp L2Ctx .f64 → Exp L2Ctx .f64}
    {tlF : Binary64 → Binary64 → Binary64}
    (ht : ∀ (e : Exp L2Ctx .f64) (ρ : Env L2Ctx),
      (tl e).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        tlF (ρ.get .zero) (e.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ))
    (ux : BitVec 32) (x : Binary32) :
    (l2KerIRG W tl).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      l2KerG W tlF x := by
  simp only [l2KerIRG, l2TabIR, Exp.evalP, ht, Env.get]
  rfl

theorem l2KerIR_eval (W : L2Words) (ux : BitVec 32) (x : Binary32) :
    (l2KerIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      l2KerF W x :=
  l2KerIRG_eval W (fun e ρ => by
    cases ρ
    simp only [l2PolyTailIR, l2PolyIR, Exp.evalP, Env.get]
    rfl) ux x

/-- The function an instance names. -/
def l2Fn (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, l2IR W ex H⟩

/-- The program around a kernel computes the function around its model. -/
theorem l2ShellIR_run {ker : Exp [.u32, .f32] .f64} {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) (x : Binary32) :
    (l2ShellIR ker ex H).eval (.cons x .nil) = l2Shell kerF ex x := by
  unfold Exp.eval l2ShellIR
  simp only [Exp.evalP, Env.get, Mathri.Exp2.e2ExIR_eval, decide_eq_true_eq, hk]
  rfl

theorem l2Fn_run (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash)
    (x : Binary32) : (l2Fn W ex name H).run x = l2F W ex x :=
  l2ShellIR_run (l2KerIR_eval W) ex H x

end Mathri.Log2
