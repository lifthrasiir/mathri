/-
`mathri_lgammaf_cr` with FMA: the range of the cells first (docs/lgamma.md), in every mode,

    2^-18 ≤ |x| < 4:                  the program `p`, by one comparison of words
    |x| < 2^-18, normal:              (c₁·x + c₂·x²) - log |x|
    2^23 ≤ x < 2^121:                 (x - 1/2)·(log x - 1) + (log 2π - 1)/2, log x = k·log 2 - (0 - log(x·2^-k)), k = 64 or 128
    x ≤ -2^23 (an integer):           1/0
    the rest:                         the program `g` of every mode

On inputs of every magnitude the ends take nine in ten, and what they take is easy to predict. One logarithm,
that of the cells (`Mathri.Lgamma.lgmOut`), serves both, and selects choose its argument and its use.
-/
module

public import Mathri.Lgamma.F32.Fn
public import Mathri.Lgamma.F32.CR.Estrin.NoFma.Fn

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats

/-- The word of `x`. -/
abbrev rimU (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)

/-- The word of `|x|`. -/
def rimA (ux : BitVec 32) : BitVec 32 := ux &&& 0x7fffffff#32

/-- Whether `2^-18 ≤ |x| < 4`. -/
def rimMid (ux : BitVec 32) : Prop := (rimA ux - 0x36800000#32).toNat < (0x0a000000#32 : BitVec 32).toNat

instance (ux : BitVec 32) : Decidable (rimMid ux) := by unfold rimMid; infer_instance

/-- The word of `|x|`, or `0` from `2^-18` to `2^23`. -/
def rimK (ux : BitVec 32) : BitVec 32 :=
  if (rimA ux - 0x36800000#32).toNat < (0x14800000#32 : BitVec 32).toNat then 0#32 else rimA ux

/-- Whether the ends take `x`. -/
def rimEnd (ux : BitVec 32) : Prop :=
  (rimK ux - 0x00800000#32).toNat <
    (if ux.toNat < (0x80000000#32 : BitVec 32).toNat then 0x7b800000#32 else 0x7f000000#32 : BitVec 32).toNat

instance (ux : BitVec 32) : Decidable (rimEnd ux) := by unfold rimEnd; infer_instance

/-- `c₁` and `c₂`, those of the cell around `0`. -/
def wRc1 : ℕ := 0xbfe2788cfc6fb619
def wRc2 : ℕ := 0x3fea51a66253b51d
/-- `64·log 2` and `128·log 2`. -/
def wLn64 : ℕ := 0x40462e42fefa39ef
def wLn128 : ℕ := 0x40562e42fefa39ef

/-- `c₁·x + c₂·x²`. -/
noncomputable def rimL (m : IR.Mode) (z : Binary64) : Binary64 :=
  mul64M m z (add64M m (f64w wRc1) (mul64M m (f64w wRc2) z))

/-- Stirling's series without its terms in `1/x`, for `M = -log (x·2^-k)` and `c = k·log 2`. -/
noncomputable def rimS (m : IR.Mode) (z c M : Binary64) : Binary64 :=
  add64M m (mul64M m (sub64M m z (f64w wHalf64)) (sub64M m (sub64M m c M) (f64w wLOne))) (f64w wC0)

/-- The binary64 at the ends, for `z = (double)x`. -/
noncomputable def rimV (m : IR.Mode) (U : List (BitVec 64)) (Q : List ℕ) (ux : BitVec 32) (z : Binary64) :
    Binary64 :=
  let w := if (rimA ux).toNat < (0x36800000#32 : BitVec 32).toNat then rimA ux else
    ux - (if ux.toNat < (0x5f800000#32 : BitVec 32).toNat then 0x20000000#32 else 0x40000000#32)
  let L := if (rimA ux).toNat < (0x36800000#32 : BitVec 32).toNat then rimL m z else f64w 0
  let M := lgmOut m U Q w L
  let s := rimS m z (if ux.toNat < (0x5f800000#32 : BitVec 32).toNat then f64w wLn64 else f64w wLn128) M
  let p := div64M m (f64w wLOne) (if ux.toNat < (0xb6800000#32 : BitVec 32).toNat then f64w wLOne else f64w 0)
  let r := if (rimA ux).toNat < (0x36800000#32 : BitVec 32).toNat then M else s
  if ux.toNat < (0xb6800000#32 : BitVec 32).toNat then r else p

/-- The word of `|x|`, on `[ux, x]`. -/
def rimAIR : Exp [.u32, .f32] .u32 := .and (v# 0) (.word 0x7fffffff#32)

/-- The ends, on `[ux, x]`. -/
def rimVIR (U : List (BitVec 64)) (Q : List ℕ) : Exp [.u32, .f32] .f64 :=
  .note (.rem "|x| < 2^-18: log|Gamma(x)| = c1*x + c2*x^2 - log|x|. x >= 2^23: Stirling's series, with the") <|
  .note (.rem "logarithm of x*2^-64 or x*2^-128. One logarithm serves both, of the value of word w.") <|
  .let_ "z" (.ext (v# 1)) <|
  .let_ "ax" (.and (v# 1) (.word 0x7fffffff#32)) <|
  -- [ax, z, ux, x]
  .let_ "far" (.isub (v# 2) (.ite (.ult (v# 2) (.word 0x5f800000#32)) (.word 0x20000000#32) (.word 0x40000000#32))) <|
  .let_ "w" (.ite (.ult (v# 1) (.word 0x36800000#32)) (v# 1) (v# 0)) <|
  -- [w, far, ax, z, ux, x]
  .let_ "near" (.mul64 (v# 3) (.add64 (.f64 wRc1) (.mul64 (.f64 wRc2) (v# 3)))) <|
  .let_ "zero" (.f64 0) <|
  .let_ "L" (.ite (.ult (v# 4) (.word 0x36800000#32)) (v# 1) (v# 0)) <|
  -- [L, zero, near, w, far, ax, z, ux, x]
  .let_ "M" (.let_ "w" (v# 3) (.let_ "L" (v# 1) (lgmOutIR U Q))) <|
  .let_ "c64" (.f64 wLn64) <|
  .let_ "c128" (.f64 wLn128) <|
  .let_ "c" (.ite (.ult (v# 10) (.word 0x5f800000#32)) (v# 1) (v# 0)) <|
  -- [c, c128, c64, M, L, zero, near, w, far, ax, z, ux, x]
  .note (.rem "\nlog|Gamma(x)| = (x - 1/2)*(log x - 1) + (log(2 pi) - 1)/2 + O(1/x).") <|
  .let_ "stir" (.add64 (.mul64 (.sub64 (v# 10) (.f64 wHalf64)) (.sub64 (.sub64 (v# 0) (v# 3)) (.f64 wLOne)))
    (.f64 wC0)) <|
  .let_ "r" (.ite (.ult (v# 10) (.word 0x36800000#32)) (v# 4) (v# 0)) <|
  -- [r, stir, c, c128, c64, M, L, zero, near, w, far, ax, z, ux, x]
  .note (.rem "x <= -2^23 is an integer: 1/0 gives +inf and raises divide-by-zero.") <|
  .let_ "one" (.f64 wLOne) <|
  .let_ "d" (.ite (.ult (v# 14) (.word 0xb6800000#32)) (v# 0) (v# 8)) <|
  .let_ "pole" (.div64 (v# 1) (v# 0)) <|
  .ite (.ult (v# 16) (.word 0xb6800000#32)) (v# 3) (v# 0)

/-- The program. -/
def lgRimFn (U : List (BitVec 64)) (Q : List ℕ) (H : ExHash2) (K : List (BitVec 32)) (V : List (BitVec 64))
    (p g : Fn1) (main slow name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) <|
    .note (.rem "2^-18 <= |x| < 4: the cells.") <|
    .ite (.expect (.ult (.isub rimAIR (.word 0x36800000#32)) (.word 0x0a000000#32)) true)
      (.call (ps := [.f32]) (params := ["x"]) main .hot p.body (.tcons (v# 1) .tnil)) <|
    .note (.rem "Nearer to 0, from 2^23 to 2^121 and up to -2^23.") <|
    .ite (.expect (.ult (.isub
          (.ite (.ult (.isub rimAIR (.word 0x36800000#32)) (.word 0x14800000#32)) (.word 0#32) rimAIR)
        (.word 0x00800000#32))
        (.ite (.ult (v# 0) (.word 0x80000000#32)) (.word 0x7b800000#32) (.word 0x7f000000#32))) true)
      (exc2IR H K V (.rnd (rimVIR U Q)))
      (.call (ps := [.f32]) (params := ["x"]) slow .cold g.body (.tcons (v# 1) .tnil))⟩

theorem rimVIR_evalM (m : IR.Mode) (U : List (BitVec 64)) (Q : List ℕ) (ux : BitVec 32) (x : Binary32) :
    (rimVIR U Q).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      rimV m U Q ux (extM m x) := by
  unfold rimVIR rimV rimA rimS rimL
  simp only [Exp.evalM, Env.get, lgmOutIR_evalM, decide_eq_true_eq]
  rfl

/-- **The program is its model.** -/
theorem lgRimFn_runM {U : List (BitVec 64)} {Q : List ℕ} {X : List (Nat × Nat)} {H : ExHash2}
    {K : List (BitVec 32)} {V : List (BitVec 64)} (hH : H.ok X K V = true) (p g : Fn1) (main slow name : String)
    (m : IR.Mode) (x : Binary32) :
    (lgRimFn U Q H K V p g main slow name).runM m x =
      if rimMid (rimU x) then p.runM m x
      else if rimEnd (rimU x) then cpExc m X (rimU x) (rndM m (rimV m U Q (rimU x) (extM m x)))
      else g.runM m x := by
  unfold Fn1.runM lgRimFn
  simp only [Exp.evalM, Env.get, exc2IR_evalM m hH, rimVIR_evalM, decide_eq_true_eq]
  rfl

end Mathri.Lgamma
