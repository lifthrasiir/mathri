/-
The binary32 powers within `2^N` ulp, `N ≥ 5` (`mathri_powf_pN`, `mathri_pownf_pN`,
`mathri_powrf_pN`), as MathriIR programs and their Lean models: all in binary32, a `log2` kernel
`Lg` on positive normal `x`, one product, and the fast path of the binary32 `exp2f_pN` with the
kernel `K` (`Mathri.Exp2.e2pFast`):

    if x is positive, normal and not 1, and 2^-100 ≤ |y| < 2^120                  (pzTestW)
      L = Lg(x)                      ≈ log2 x
      t = y·L
      if |t| < 125                   (pzGate, on the word of t)
        2^t                          e2pFast K t: p(r)·2^k, t = k + r, |r| ≤ 1/2
      else the faithful program, on the same (x, y)
    else the faithful program, on the same (x, y)

`pownf` takes the fast path for `0 < |n| < 2^24`, where `y = (float)n` is exact. `powrf` is
`powf` on its own fallback: on the fast path's inputs the two agree.
-/
module

public import Mathri.Exp2.F32.P1.Fn
public import Mathri.F32.Word
public import Mathri.F32.Cvt

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F32 FloatLib.Floats

/-! ## The tests -/

/-- The fast test on the words `ux` of `x` and `uy` of `y`: `x` positive normal and not `1`,
`2^-100 ≤ |y| < 2^120` (when the `or` of the three terms is below `0x7f000000`, so is each). The
bounds on `y` keep `y·L` normal, so the fast path raises no underflow or overflow. -/
def pzTestW (ux uy : BitVec 32) : Bool :=
  decide (((ux - 0x00800000#32) |||
    (if decide (((uy &&& 0x7fffffff#32) - 0x0d800000#32).toNat < (0x6e000000#32).toNat) then 0#32
      else 0xffffffff#32) |||
    (if decide (ux = 0x3f800000#32) then 0xffffffff#32 else 0#32)).toNat < (0x7f000000#32).toNat)

/-- The fast test of `pownf` on the word `ux` of `x`: `x` positive normal and not `1`. `n = 0`
stays on the fast path, where a select gives `1`: SPMD lanes with `n = 0` do not take the slow
path. -/
def pzTestNW (ux : BitVec 32) : Bool :=
  decide (((ux - 0x00800000#32) ||| (if decide (ux = 0x3f800000#32) then 0xffffffff#32 else 0#32)).toNat <
    (0x7f000000#32).toNat)

/-- `|n| < 2^24`: `n + (2^24 - 1)` below `2^25 - 1`, unsigned. -/
def pzSmallN (n : BitVec 64) : Bool := decide ((n + 0xffffff#64).toNat < (0x1ffffff#64).toNat)

/-- `|t| < 125`, on the word of `t`. -/
def pzGate (t : Binary32) : Bool :=
  decide ((wordOf t &&& 0x7fffffff#32).toNat < (0x42fa0000#32).toNat)

/-! ## The Lean models -/

/-- `powf` (and `powrf`) within `2^N` ulp, around the faithful `slow`. -/
def pzG (Lg K : Binary32 → Binary32) (slow : Binary32 → Binary32 → Binary32) (x y : Binary32) :
    Binary32 :=
  if pzTestW (wordOf x) (wordOf y) then
    if pzGate (y * Lg x) then Exp2.e2pFast K (y * Lg x) else slow x y
  else slow x y

/-- `pownf` within `2^N` ulp, around the faithful `slow`. -/
def pznG (Lg K : Binary32 → Binary32) (slow : Binary32 → BitVec 64 → Binary32) (x : Binary32)
    (n : BitVec 64) : Binary32 :=
  if pzTestNW (wordOf x) then
    if decide (n = 0#64) then ExecFloat.Binary.ofNatBits 0x3f800000
    else if pzSmallN n then
      if pzGate (cvtF n * Lg x) then Exp2.e2pFast K (cvtF n * Lg x) else slow x n
    else slow x n
  else slow x n

/-! ## The programs -/

def pzTestIR {Γ : List Ty} (ux uy : Exp Γ .u32) : Exp Γ .bool :=
  .ult (.or (.or (.isub ux (.word 0x00800000#32))
      (.ite (.ult (.isub (.and uy (.word 0x7fffffff#32)) (.word 0x0d800000#32)) (.word 0x6e000000#32))
        (.word 0#32) (.word 0xffffffff#32)))
    (.ite (.eq ux (.word 0x3f800000#32)) (.word 0xffffffff#32) (.word 0#32))) (.word 0x7f000000#32)

def pzTestNIR {Γ : List Ty} (ux : Exp Γ .u32) : Exp Γ .bool :=
  .ult (.or (.isub ux (.word 0x00800000#32))
      (.ite (.eq ux (.word 0x3f800000#32)) (.word 0xffffffff#32) (.word 0#32))) (.word 0x7f000000#32)

def pzSmallNIR {Γ : List Ty} (n : Exp Γ .u64) : Exp Γ .bool :=
  .ult (.iadd n (.word 0xffffff#64)) (.word 0x1ffffff#64)

def pzGateIR {Γ : List Ty} (t : Exp Γ .f32) : Exp Γ .bool :=
  .ult (.and (.bits t) (.word 0x7fffffff#32)) (.word 0x42fa0000#32)

/-- The call of the fallback `slow` (the cold C function `name`) on `(x, y)`. -/
def pzSlowIR (name : String) (slow : Exp [.f32, .f32] .f32) {Γ : List Ty} (x y : Exp Γ .f32) :
    Exp Γ .f32 :=
  .call (ps := [.f32, .f32]) (params := ["x", "y"]) name .cold slow (.tcons x (.tcons y .tnil))

/-- The call of the fallback `slow` (the cold C function `name`) on `(x, n)`. -/
def pzSlowNIR (name : String) (slow : Exp [.u64, .f32] .f32) {Γ : List Ty} (x : Exp Γ .f32)
    (n : Exp Γ .u64) : Exp Γ .f32 :=
  .call (ps := [.f32, .u64]) (params := ["x", "n"]) name .cold slow (.tcons x (.tcons n .tnil))

/-- `powf` (and `powrf`), in the context `[y, x]`: `lg` and `ker` take their argument on top of
the context. -/
def pzIR (lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (name : String)
    (slow : Exp [.f32, .f32] .f32) : Exp [.f32, .f32] .f32 :=
  .note (.rem "Fast path, all binary32: x positive normal and not 1, 2^-100 <= |y| < 2^120.") <|
  .ite (pzTestIR (.bits (v# 1)) (.bits (v# 0)))
    -- t: [y, x]
    (.note (.rem "t = y*log2(x); 2^t by the fast exp2 if |t| < 125, else the faithful program.") <|
    .let_ "t" (.mul (v# 0) (.let_ "" (v# 1) lg))
      -- [t, y, x]
      (.ite (pzGateIR (v# 0)) (Exp2.e2pFastIR ker) (pzSlowIR name slow (v# 2) (v# 1))))
    (pzSlowIR name slow (v# 1) (v# 0))

/-- `pownf`, in the context `[n, x]`. -/
def pznIR (lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (name : String)
    (slow : Exp [.u64, .f32] .f32) : Exp [.u64, .f32] .f32 :=
  .note (.rem "Fast path: x positive normal, not 1; n = 0 gives 1; |n| < 2^24 (exact float).") <|
  .ite (pzTestNIR (.bits (v# 1)))
    (.ite (.eq (v# 0) (.word 0#64)) (.ofBits (.word 0x3f800000#32)) <| .ite (pzSmallNIR (v# 0))
      -- t: [n, x]
      (.let_ "t" (.mul (.cvt (v# 0)) (.let_ "" (v# 1) lg))
        -- [t, n, x]
        (.ite (pzGateIR (v# 0)) (Exp2.e2pFastIR ker) (pzSlowNIR name slow (v# 2) (v# 1))))
      (pzSlowNIR name slow (v# 1) (v# 0)))
    (pzSlowNIR name slow (v# 1) (v# 0))

/-! ## The programs run their models -/

/-- An expression on top of the context runs the function `F` of that value. -/
abbrev PzOK (e : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (F : Binary32 → Binary32) : Prop :=
  ∀ {Δ : List Ty} (a : Binary32) (ρ : Env Δ),
    (e (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = F a

theorem e2pFastIR_ok {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {K : Binary32 → Binary32}
    (hk : PzOK ker K) : PzOK (fun {Δ} => Exp2.e2pFastIR (Γ := Δ) ker) (Exp2.e2pFast K) := by
  intro Δ a ρ
  simp only [Exp2.e2pFastIR, Exp.evalP, Env.get, hk]
  rfl

theorem pzIR_eval {lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {Lg K : Binary32 → Binary32}
    (hl : PzOK lg Lg) (hk : PzOK ker K) (name : String) {slow : Exp [.f32, .f32] .f32}
    {slowF : Binary32 → Binary32 → Binary32}
    (hs : ∀ x y, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      slowF x y) (x y : Binary32) :
    (pzIR lg ker name slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      pzG Lg K slowF x y := by
  have he : ∀ {Δ : List Ty} (a : Binary32) (ρ : Env Δ),
      (Exp2.e2pFastIR (Γ := Δ) ker).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
        Exp2.e2pFast K a := fun a ρ => e2pFastIR_ok hk a ρ
  have hc : ∀ {Γ : List Ty} (ρ : Env Γ) (a b : Exp Γ .f32),
      (pzSlowIR name slow a b).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        slowF (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ a b => hs _ _
  simp only [pzIR, Exp.evalP, Env.get, hc, hl]
  simp only [he]
  simp only [pzG, pzTestIR, pzGateIR, pzTestW, pzGate, Exp.evalP, Env.get, wordOf]
  rfl

theorem pznIR_eval {lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {Lg K : Binary32 → Binary32}
    (hl : PzOK lg Lg) (hk : PzOK ker K) (name : String) {slow : Exp [.u64, .f32] .f32}
    {slowF : Binary32 → BitVec 64 → Binary32}
    (hs : ∀ x n, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      slowF x n) (x : Binary32) (n : BitVec 64) :
    (pznIR lg ker name slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pznG Lg K slowF x n := by
  have he : ∀ {Δ : List Ty} (a : Binary32) (ρ : Env Δ),
      (Exp2.e2pFastIR (Γ := Δ) ker).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
        Exp2.e2pFast K a := fun a ρ => e2pFastIR_ok hk a ρ
  have hc : ∀ {Γ : List Ty} (ρ : Env Γ) (a : Exp Γ .f32) (b : Exp Γ .u64),
      (pzSlowNIR name slow a b).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        slowF (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ a b => hs _ _
  simp only [pznIR, Exp.evalP, Env.get, hc, hl]
  simp only [he]
  simp only [pznG, pzTestNIR, pzSmallNIR, pzGateIR, pzTestNW, pzSmallN, pzGate, Exp.evalP,
    Env.get, wordOf]
  rfl

end Mathri.Pow
