/-
The general case of the binary32 `atan2f` programs `_pN` as a MathriIR program, all in binary32
with FMA, around the node `d` of a tier (`Mathri.Atan2.Pn.A2Tier`), and its Lean model. With `ux`
the word of `x` and `ax`, `ay` those of `|x|`, `|y|` (finite, nonzero; the shell is
`Mathri.Atan2.atan2fIR`):

    inv = |y| > |x| (by the words),   a, b = the smaller and the larger of |x|, |y|
    q = a / b,   xpos = x > 0
    k, C, D = (1, 0, 0), (-1, π/2), (-1, π), (1, π/2)   by xpos and inv (`kSel`, `cSel`, `dSel`)
    r = fma(k, q, C) + d(q, k, C, D)
    |q| (xpos, not inv, |q| < 2^-12 by the word),   |r| otherwise

The constants and the tiny case are selected, not branched: `?:` in C.
-/
module

public import Mathri.Atan2.F32.Fn
public import Mathri.Atan.F32.P1.Fn

@[expose] public section

namespace Mathri.Atan2.Pn

open Mathri.IR FloatLib.Floats Mathri.Atan.F32.P1.Data
open Mathri.Atan.P1 (d32)
open Mathri.F32 (wordOf)

/-! ## The model -/

def kSel (xpos inv : Bool) : Binary32 :=
  if xpos then (if inv then d32 wMOne32 else d32 wOne32)
  else (if inv then d32 wOne32 else d32 wMOne32)
def cSel (xpos inv : Bool) : Binary32 :=
  if inv then d32 wPI2h else (if xpos then d32 wZero32 else d32 wPIh)
def dSel (xpos inv : Bool) : Binary32 :=
  if inv then d32 wPI2l else (if xpos then d32 wZero32 else d32 wPIl)

/-- The general case on `ux`, `ax`, `ay`, with the node `dF q k C D`. -/
noncomputable def genF (dF : Binary32 → Binary32 → Binary32 → Binary32 → Binary32)
    (ux ax ay : BitVec 32) : BitVec 32 :=
  let inv := decide (ax.toNat < ay.toNat)
  let a : Binary32 := ExecFloat.Binary.ofNatBits (if inv then ax else ay).toNat
  let b : Binary32 := ExecFloat.Binary.ofNatBits (if inv then ay else ax).toNat
  let q := a / b
  let xpos := decide (ux.toNat < (0x80000000#32).toNat)
  let tiny := decide ((if xpos then (if inv then 0xffffffff#32 else wordOf q &&& 0x7fffffff#32)
    else 0xffffffff#32).toNat <
    (0x39800000#32).toNat)
  let r := ExecFloat.Binary.fma (kSel xpos inv) q (cSel xpos inv) +
    dF q (kSel xpos inv) (cSel xpos inv) (dSel xpos inv)
  wordOf (if tiny then q else r) &&& 0x7fffffff#32

/-! ## The program -/

/-- The general case, in a context `[ux, ax, ay, …]`, around `dIR` (in a context
`[D, C, k, q, …]`). -/
def genIR (dIR : ∀ {Γ : List Ty}, Exp (.f32 :: .f32 :: .f32 :: .f32 :: Γ) .f32) {Γ : List Ty} :
    Exp (.u32 :: .u32 :: .u32 :: Γ) .u32 :=
  -- [inv, ux, ax, ay]
  .note (.rem "atan2f _pN, general case (both finite, nonzero), all in binary32: q = a/b with") <|
  .note (.rem "a <= b the magnitudes |x|, |y|. inv: |y| > |x|.") <|
  .let_ "inv" (.ult (v# 1) (v# 2))
  -- [a, inv, ux, ax, ay]
  (.let_ "a" (.ofBits (.ite (v# 0) (v# 2) (v# 3)))
  -- [b, a, inv, ux, ax, ay]
  (.let_ "b" (.ofBits (.ite (v# 1) (v# 4) (v# 3)))
  -- [q, b, a, inv, ux, ax, ay]
  (.let_ "q" (.div (v# 1) (v# 0))
  -- [xpos, q, b, a, inv, ux, …]
  (.let_ "xpos" (.ult (v# 4) (.word 0x80000000#32))
  -- [tiny, xpos, q, b, a, inv, …]
  (.note (.rem "tiny: x > 0, |y| <= |x| and |q| < 2^-12: the result is q itself.") <|
  .let_ "tiny" (.ult (.ite (v# 0)
      (.ite (v# 4) (.word 0xffffffff#32) (.and (.bits (v# 1)) (.word 0x7fffffff#32)))
      (.word 0xffffffff#32))
    (.word 0x39800000#32))
  -- [q, tiny, xpos, q, b, a, inv, …]
  (.let_ "q" (v# 2)
  -- [k, q, tiny, xpos, q, b, a, inv, …]
  (.note (.rem "\nThe angle is C + k*arctan q: (k, C) = (1, 0), (-1, pi/2), (-1, pi), (1, pi/2)") <|
   .note (.rem "by x > 0 and inv, C = C + D in two words. Constants are selected, not") <|
   .note (.rem "branched.") <|
  .let_ "k" (.ite (v# 2) (.ite (v# 6) (.f32 wMOne32) (.f32 wOne32))
    (.ite (v# 6) (.f32 wOne32) (.f32 wMOne32)))
  -- [C, k, q, tiny, xpos, q, b, a, inv, …]
  (.let_ "C" (.ite (v# 7) (.f32 wPI2h) (.ite (v# 3) (.f32 wZero32) (.f32 wPIh)))
  -- [D, C, k, q, tiny, xpos, q, b, a, inv, …]
  (.let_ "D" (.ite (v# 8) (.f32 wPI2l) (.ite (v# 4) (.f32 wZero32) (.f32 wPIl)))
  -- [d, D, C, k, q, tiny, …]
  (.let_ "d" dIR
  -- [r, d, D, C, k, q, tiny, …]
  (.note (.rem "r = fma(k, q, C) + d, d the correction from the tier's polynomial.") <|
  .let_ "r" (.add (.fma (v# 3) (v# 4) (v# 2)) (v# 0))
  (.and (.bits (.ite (v# 6) (v# 5) (v# 0))) (.word 0x7fffffff#32)))))))))))))

theorem genIR_eval (pool : Nat → Binary32) (hpool : ∀ w, pool w = ExecFloat.Binary.ofNatBits w)
    {dIR : ∀ {Γ : List Ty}, Exp (.f32 :: .f32 :: .f32 :: .f32 :: Γ) .f32}
    {dF : Binary32 → Binary32 → Binary32 → Binary32 → Binary32}
    (hd : ∀ {Γ : List Ty} (D C k q : Binary32) (ρ : Env Γ),
      dIR.evalP pool (.cons D (.cons C (.cons k (.cons q ρ)))) = dF q k C D)
    {Γ : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ) :
    (genIR dIR).evalP pool (.cons ux (.cons ax (.cons ay ρ))) = genF dF ux ax ay := by
  simp only [genIR, Exp.evalP, Env.get, hd, hpool]
  unfold genF kSel cSel dSel
  rfl

end Mathri.Atan2.Pn
