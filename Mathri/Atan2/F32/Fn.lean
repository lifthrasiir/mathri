/-
The binary32 `atan2` (`atan2f`) as a MathriIR program, and its Lean model. With `uy`, `ux` the words
of `y`, `x`, `ay`, `ax` those of `|y|`, `|x|`, it computes the magnitude word `W` of the result and
gives it the sign of `y` (`W ^ (uy & 0x80000000)`):

    NaN in                 → NaN
    y = ±∞                 → π/2 (x finite), π/4 (x = +∞), 3π/4 (x = -∞), as `RN` words
    x = ±∞, y finite       → 0 (x = +∞), RN(π) (x = -∞)
    y = ±0, x finite       → 0 (x with a clear sign bit), RN(π) otherwise
    x = ±0, y ≠ 0 finite   → RN(π/2)
    otherwise              → the general case on `ux`, `ax`, `ay`

The general case divides the smaller of `|x|`, `|y|` by the larger, `q0 = a/b` in binary64 (`inv`:
`|y| > |x|`, by the words), and

    x > 0, |y| ≤ |x|, q0 < 2^-26
                       → RN(pred(q0)), the binary64 below `q0` rounded to binary32: `atan z` is
                         `z` less a hair, and `z = y/x` is no closer than 2^-49 relative to a
                         binary32 midpoint unless it is one (`Mathri.Atan2.F32.Tiny`)
    otherwise          → q = q0 (or 0 when `q0 < 2^-60`), K = K(q)
                         (`Mathri.Atan.atKF`), r = K, π/2 - K, π - K or π/2 + K by `x > 0` and
                         `inv`, and the tail on `r` (the rounding, or Ziv's test and the accurate
                         path of `atan2f_cr`).
-/
module

public import Mathri.Atan.F32.Fn

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (nan32 ofW wordOf)
open Mathri.Atan (AtWords atKF atKIR atKIR_eval wOne wPI2 wPI)

/-- The magnitude words of `RN(π)`, `RN(π/2)`, `RN(π/4)`, `RN(3π/4)` in binary32. -/
def wPIf : BitVec 32 := 0x40490fdb#32
def wPI2f : BitVec 32 := 0x3fc90fdb#32
def wPI4f : BitVec 32 := 0x3f490fdb#32
def wPI34f : BitVec 32 := 0x4016cbe4#32

/-- `2^-26` and `2^-60` in binary64. -/
def w2m26 : Nat := 0x3e50000000000000
def w2m60 : Nat := 0x3c30000000000000

/-! ## The Lean model -/

/-- `r` from the core: `K`, `π/2 - K`, `π - K` or `π/2 + K`. -/
def a2fR (W : AtWords) (xpos inv : Bool) (q : Binary64) : Binary64 :=
  let k := atKF W q
  if xpos then (if inv then f64w wPI2 - k else k) else (if inv then f64w wPI2 + k else f64w wPI - k)

/-- The tiny branch: the binary64 below `q0` (its word less one), rounded to binary32. -/
def a2fTiny (q0 : Binary64) : BitVec 32 :=
  BitVec.ofNat 32 (ExecFloat.Binary.toNatBits
    (rndF (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q0) - 1#64).toNat)))

/-- The general case on `ux`, `ax`, `ay` (finite, nonzero), with the tiny branch `tiny q0` and the
tail `tl r a b xpos inv`, of any result type (a word for `atan2f`, the ends for `atan2f_in`). -/
def a2fGenA {α : Type} (W : AtWords) (tiny : Binary64 → α)
    (tl : Binary64 → Binary64 → Binary64 → Bool → Bool → α) (ux ax ay : BitVec 32) : α :=
  let inv := decide (ax.toNat < ay.toNat)
  let mn := if inv then ax else ay
  let mx := if inv then ay else ax
  let a := ofW mn
  let b := ofW mx
  let q0 := a / b
  let xpos := decide (ux.toNat < (0x80000000#32).toNat)
  if decide ((if xpos then (if inv then f64w wOne else q0) else f64w wOne) < f64w w2m26) then
    tiny q0
  else
    let q := if decide (q0 < f64w w2m60) then f64w 0 else q0
    tl (a2fR W xpos inv q) a b xpos inv

/-- The general case of `atan2f`, with the tail `tl r a b xpos inv`. -/
abbrev a2fGen (W : AtWords) (tl : Binary64 → Binary64 → Binary64 → Bool → Bool → BitVec 32) :
    BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 :=
  a2fGenA W a2fTiny tl

/-- The magnitude word on `ux`, `ax`, `ay` (no NaN), around the general case `gen ux ax ay`. -/
def a2fMag (gen : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (ux ax ay : BitVec 32) :
    BitVec 32 :=
  if ay.toNat < (0x7f800000#32).toNat then
    if ax.toNat < (0x7f800000#32).toNat then
      if ay.toNat < (1#32).toNat then
        (if ux.toNat < (0x80000000#32).toNat then 0#32 else wPIf)
      else if ax.toNat < (1#32).toNat then wPI2f else gen ux ax ay
    else (if ux.toNat < (0x80000000#32).toNat then 0#32 else wPIf)
  else if ax.toNat < (0x7f800000#32).toNat then wPI2f
  else (if ux.toNat < (0x80000000#32).toNat then wPI4f else wPI34f)

/-- The whole `atan2f(y, x)` around the general case. -/
def atan2fG (gen : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (y x : Binary32) : Binary32 :=
  let uy := wordOf y
  let ux := wordOf x
  let ay := uy &&& 0x7fffffff#32
  let ax := ux &&& 0x7fffffff#32
  if ay.toNat < (0x7f800001#32).toNat then
    if ax.toNat < (0x7f800001#32).toNat then
      ExecFloat.Binary.ofNatBits ((a2fMag gen ux ax ay ^^^ (uy &&& 0x80000000#32)).toNat)
    else nan32
  else nan32

/-! ## The program -/

/-- The context of a tail: `[r, a, b, xpos, inv, …]`. -/
abbrev TailCtx (Γ : List Ty) : List Ty := .f64 :: .f64 :: .f64 :: .bool :: .bool :: Γ

/-- The tiny branch of `atan2f`, in a context `[xpos, q0, …]`. -/
def a2fTinyIR {Γ : List Ty} : Exp (.bool :: .f64 :: Γ) .u32 :=
  .bits (.rnd (.ofBits64 (.isub (.bits64 (v# 1)) (.word 1#64))))

/-- The general case, in a context `[ux, ax, ay, …]`, with the tiny branch `tiny` (in a context
`[xpos, q0, …]`) and the tail `tl r a b xpos inv`. -/
def a2fGenIRA {τ : Ty} (W : AtWords) (tiny : ∀ {Γ' : List Ty}, Exp (.bool :: .f64 :: Γ') τ)
    (tl : ∀ {Γ' : List Ty}, Exp (TailCtx Γ') τ) {Γ : List Ty} : Exp (.u32 :: .u32 :: .u32 :: Γ) τ :=
  -- [inv, ux, ax, ay]
  .note (.rem "General case of atan2f (both finite, nonzero): q0 = a/b in binary64 with a <= b") <|
  .note (.rem "the magnitudes |x|, |y|. inv: |y| > |x|.") <|
  .let_ "inv" (.ult (v# 1) (v# 2))
  -- [mn, inv, ux, ax, ay]
  (.let_ "mn" (.ite (v# 0) (v# 2) (v# 3))
  -- [mx, mn, inv, ux, ax, ay]
  (.let_ "mx" (.ite (v# 1) (v# 4) (v# 3))
  -- [a, mx, mn, inv, ux, ax, ay]
  (.let_ "a" (.ext (.ofBits (v# 1)))
  -- [b, a, mx, mn, inv, ux, ax, ay]
  (.let_ "b" (.ext (.ofBits (v# 1)))
  -- [q0, b, a, mx, mn, inv, ux, ax, ay]
  (.let_ "q0" (.div64 (v# 1) (v# 0))
  -- [xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
  (.let_ "xpos" (.ult (v# 6) (.word 0x80000000#32))
  (.note (.rem "\nTiny case (x > 0, |y| <= |x|, q0 < 2^-26): atan z is just below z, so round") <|
   .note (.rem "the binary64 below q0; z = y/x is no closer than 2^-49 to a midpoint unless it") <|
   .note (.rem "is one.") <|
  .ite (.lt64 (.ite (v# 0) (.ite (v# 6) (.f64 wOne) (v# 1)) (.f64 wOne)) (.f64 w2m26))
    tiny
    -- [q, xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
    (.note (.rem "\nq0 < 2^-60 is replaced by 0 for the core.") <|
    .let_ "q" (.ite (.lt64 (v# 1) (.f64 w2m60)) (.f64 0) (v# 1))
    -- [k, q, xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
    (.let_ "k" (atKIR W)
    -- [r, k, q, xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
    (.note (.rem "\nk = arctan q; r is k, pi/2 - k, pi - k or pi/2 + k by x > 0 and inv.") <|
    .let_ "r" (.ite (v# 2)
        (.ite (v# 8) (.sub64 (.f64 wPI2) (v# 0)) (v# 0))
        (.ite (v# 8) (.add64 (.f64 wPI2) (v# 0)) (.sub64 (.f64 wPI) (v# 0))))
    -- [inv, …], [xpos, inv, …], [b, xpos, inv, …], [a, b, xpos, inv, …], [r, a, b, xpos, inv, …]
    (.let_ "inv" (v# 9) (.let_ "xpos" (v# 4) (.let_ "b" (v# 7) (.let_ "a" (v# 9)
        (.let_ "r" (v# 4) tl)))))))))))))))

/-- The general case of `atan2f`, with the tail `tl`. -/
abbrev a2fGenIR (W : AtWords) (tl : ∀ {Γ' : List Ty}, Exp (TailCtx Γ') .u32) {Γ : List Ty} :
    Exp (.u32 :: .u32 :: .u32 :: Γ) .u32 :=
  a2fGenIRA W a2fTinyIR tl

/-- The magnitude word, in a context `[ax, ay, ux, …]`, around the general case `gen` (in a context
`[ux, ax, ay, …]`). -/
def a2fMagIR {Γ : List Ty} (gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32) :
    Exp (.u32 :: .u32 :: .u32 :: Γ) .u32 :=
  .note (.rem "\nSpecial values: the infinities and zeros give constants (pi, pi/2, pi/4,") <|
  .note (.rem "3pi/4, 0).") <|
  .ite (.ult (v# 1) (.word 0x7f800000#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.ult (v# 1) (.word 1#32))
        (.ite (.ult (v# 2) (.word 0x80000000#32)) (.word 0#32) (.word wPIf))
        (.ite (.ult (v# 0) (.word 1#32)) (.word wPI2f)
          -- [ay, ax, ay, ux], [ax, ay, ax, ay, ux], [ux, ax, ay, …]
          (.let_ "ay" (v# 1) (.let_ "ax" (v# 1) (.let_ "ux" (v# 4) gen)))))
      (.ite (.ult (v# 2) (.word 0x80000000#32)) (.word 0#32) (.word wPIf)))
    (.ite (.ult (v# 0) (.word 0x7f800000#32)) (.word wPI2f)
      (.ite (.ult (v# 2) (.word 0x80000000#32)) (.word wPI4f) (.word wPI34f)))

/-- `atan2f`, in the context `[x, y]` of `Mathri.IR.Fn2` (the first argument is `y`). -/
def atan2fIR (gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32) : Exp [.f32, .f32] .f32 :=
  -- [uy, x, y], [ux, uy, x, y], [ay, ux, uy, x, y], [ax, ay, ux, uy, x, y]
  .note (.rem "atan2f: the magnitude of the angle from |x|, |y|; y gives the sign; NaN in, NaN") <|
  .note (.rem "out.") <|
  .let_ "uy" (.bits (v# 1))
  (.let_ "ux" (.bits (v# 1))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  (.ite (.ult (v# 1) (.word 0x7f800001#32))
    (.ite (.ult (v# 0) (.word 0x7f800001#32))
      (.ofBits (.xor (a2fMagIR gen) (.and (v# 3) (.word 0x80000000#32))))
      (.ofBits (.word 0x7fc00000#32)))
    (.ofBits (.word 0x7fc00000#32))))))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32)

/-- A tail program computes its model. -/
def TailOK (tl : ∀ {Γ' : List Ty}, Exp (TailCtx Γ') .u32)
    (tF : Binary64 → Binary64 → Binary64 → Bool → Bool → BitVec 32) : Prop :=
  ∀ {Γ' : List Ty} (r a b : Binary64) (xp iv : Bool) (ρ : Env Γ'),
    tl.evalP pool (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ))))) = tF r a b xp iv

theorem a2fGenIRA_eval {τ : Ty} (W : AtWords) {tiny : ∀ {Γ' : List Ty}, Exp (.bool :: .f64 :: Γ') τ}
    {tinyF : Binary64 → τ.denote}
    (hti : ∀ {Γ' : List Ty} (xp : Bool) (q0 : Binary64) (ρ : Env Γ'),
      tiny.evalP pool (.cons xp (.cons q0 ρ)) = tinyF q0)
    {tl : ∀ {Γ' : List Ty}, Exp (TailCtx Γ') τ}
    {tF : Binary64 → Binary64 → Binary64 → Bool → Bool → τ.denote}
    (htl : ∀ {Γ' : List Ty} (r a b : Binary64) (xp iv : Bool) (ρ : Env Γ'),
      tl.evalP pool (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ))))) = tF r a b xp iv)
    {Γ : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ) :
    (a2fGenIRA W tiny tl).evalP pool (.cons ux (.cons ax (.cons ay ρ))) =
      a2fGenA W tinyF tF ux ax ay := by
  simp only [a2fGenIRA, Exp.evalP, Env.get, htl, hti, atKIR_eval]
  rfl

private theorem a2fGenIR_eval (W : AtWords) {tl : ∀ {Γ' : List Ty}, Exp (TailCtx Γ') .u32}
    {tF : Binary64 → Binary64 → Binary64 → Bool → Bool → BitVec 32} (htl : TailOK pool tl tF)
    {Γ : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ) :
    (a2fGenIR W tl).evalP pool (.cons ux (.cons ax (.cons ay ρ))) = a2fGen W tF ux ax ay :=
  a2fGenIRA_eval pool W (tinyF := a2fTiny) (fun _ _ _ => rfl) htl ux ax ay ρ

theorem a2fMagIR_eval {Γ : List Ty} {gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32}
    {genF : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ'),
      gen.evalP pool (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (ax ay ux : BitVec 32) (ρ : Env Γ) :
    (a2fMagIR gen).evalP pool (.cons ax (.cons ay (.cons ux ρ))) = a2fMag genF ux ax ay := by
  simp only [a2fMagIR, Exp.evalP, Env.get, hgen, decide_eq_true_eq]
  rfl

theorem atan2fIR_eval {gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32}
    {genF : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ'),
      gen.evalP pool (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (y x : Binary32) :
    (atan2fIR gen).evalP pool (.cons x (.cons y .nil)) = atan2fG genF y x := by
  simp only [atan2fIR, Exp.evalP, Env.get, a2fMagIR_eval pool hgen, decide_eq_true_eq]
  rfl

end

/-! ## The functions -/

/-- `atan2f` with the tail `tl`, as a function of two arguments (`y` first). -/
def atan2fFn (W : AtWords) (tl : ∀ {Γ' : List Ty}, Exp (TailCtx Γ') .u32) (name : String) : Fn2 :=
  ⟨name, atan2fIR (a2fGenIR W tl)⟩

theorem atan2fFn_run (W : AtWords) {tl : ∀ {Γ' : List Ty}, Exp (TailCtx Γ') .u32}
    {tF : Binary64 → Binary64 → Binary64 → Bool → Bool → BitVec 32}
    (htl : TailOK (fun w => ExecFloat.Binary.ofNatBits w) tl tF) (name : String) (y x : Binary32) :
    (atan2fFn W tl name).run y x = atan2fG (a2fGen W tF) y x :=
  atan2fIR_eval _ (fun ux ax ay ρ => a2fGenIR_eval _ W htl ux ax ay ρ) y x

end Mathri.Atan2
