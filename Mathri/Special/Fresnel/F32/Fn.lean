/-
The binary32 Fresnel integrals as a MathriIR program and its Lean model, every operation in the mode
`m` (the promise is for round-to-nearest). With `a = |x|`, `z = a²` (exact in binary64):

    a < 3/4:            S: (a·z)·Q(z²),  C: a·Q(z²)
    3/4 ≤ a < 2^24:     (F, G) = (F_i, G_i)(a - C[i]),  i = ⌊16a⌋      a < 8
                               = the asymptotic series in 1/a         a ≥ 8
                        s, c = sin, cos of πz/2                       (`trig`)
                        S: 1/2 - (F·c + G·s),  C: 1/2 + (F·s - G·c)
    2^24 ≤ a, ±∞:       1/2

with the sign of `x`, and one rounding to binary32. `trig` reduces `z` exactly: `q = rint(z/4)`,
`y = 64·(z - 4q)`, `K = rint(y)`, `t = y - K`, and the kernel of `sinpif` gives `sin(πz/2)` at
`t = 64z - (K + 256q)` and the index `K mod 256`, `cos(πz/2)` at the index `K + 64`.
-/
module

public import Mathri.Erf.F32.Fn
public import Mathri.Pi.F32.AnyMode.Fn
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Special.Fresnel

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats
open Mathri.Erf (erfTab erfIdx erfIdxIR hornerTIR hornerTIR_evalM)
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Pi (pfKerM pfIdx)

/-- The tables. -/
structure Words where
  C : List (BitVec 64)
  F : List (List (BitVec 64))
  G : List (List (BitVec 64))
  tF : List Nat
  tG : List Nat
  Q : List Nat

/-- `1/2`, `1`, `1/4`, `4`, `64` and the shifter `1.5·2^52`. -/
def wH : Nat := 0x3fe0000000000000
def wO : Nat := 0x3ff0000000000000
def wQ : Nat := 0x3fd0000000000000
def w4 : Nat := 0x4010000000000000
def w64 : Nat := 0x4050000000000000
def wS : Nat := 0x4338000000000000

/-- `3/4`, `8` and `2^24` as binary32 words. -/
def w34 : Nat := 0x3f400000
def w8 : Nat := 0x41000000
def w24 : Nat := 0x4b800000

/-- `t` and the word that holds the index. -/
def redM (m : Mode) (z : Binary64) : Binary64 × Binary64 :=
  let q := sub64M m (add64M m (mul64M m z (f64w wQ)) (f64w wS)) (f64w wS)
  let y := mul64M m (sub64M m z (mul64M m q (f64w w4))) (f64w w64)
  let k := add64M m y (f64w wS)
  (sub64M m y (sub64M m k (f64w wS)), k)

/-- The value of the auxiliary functions' path. -/
def combM (m : Mode) (c : Bool) (F G sn cs : Binary64) : Binary64 :=
  if c then add64M m (f64w wH) (sub64M m (mul64M m F sn) (mul64M m G cs))
  else sub64M m (f64w wH) (add64M m (mul64M m F cs) (mul64M m G sn))

/-- The value before the rounding, for the word `ax` of `|x|`. -/
noncomputable def valM (m : Mode) (T : CRWords) (W : Words) (c : Bool) (ax : BitVec 32) : Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  let z := mul64M m a a
  if ax.toNat < (BitVec.ofNat 32 w34).toNat then
    mul64M m (if c then a else mul64M m a z) (hornerM m (mul64M m z z) W.Q)
  else if ax.toNat < (BitVec.ofNat 32 w24).toNat then
    let i := erfIdx ax
    let h := sub64M m a (f64w (erfTab W.C i))
    let r := ExecFloat.Binary.div (f64w wO) a m
    let F := if ax.toNat < (BitVec.ofNat 32 w8).toNat then hornerM m h (W.F.map fun T => erfTab T i)
      else hornerM m r W.tF
    let G := if ax.toNat < (BitVec.ofNat 32 w8).toNat then hornerM m h (W.G.map fun T => erfTab T i)
      else hornerM m r W.tG
    combM m c F G (pfKerM m T (redM m z).1 (pfIdx (redM m z).2))
      (pfKerM m T (redM m z).1 (pfIdx (redM m z).2 + 64#32))
  else f64w wH

/-- The model. -/
noncomputable def fresF (m : Mode) (T : CRWords) (W : Words) (c : Bool) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if (0x7f800000#32).toNat < ax.toNat then ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else if ux.toNat < (0x80000000#32).toNat then rndM m (valM m T W c ax)
  else rndM m (-valM m T W c ax)

section
variable {Γ : List Ty}

/-- `valM`, on `[ax, …]`. -/
def valIR (T : CRWords) (W : Words) (c : Bool) : Exp (.u32 :: Γ) .f64 :=
  -- [z, a, ax, …]
  .let_ "z" (.ext (.ofBits (v# 0))) <| .let_ "z" (.mul64 (v# 0) (v# 0)) <|
  .ite (.ult (v# 2) (.word (BitVec.ofNat 32 w34)))
    (.let_ "" (.mul64 (v# 0) (v# 0)) <|
      .mul64 (if c then v# 2 else .mul64 (v# 2) (v# 1)) (hornerIR (v# 0) W.Q)) <|
  .ite (.ult (v# 2) (.word (BitVec.ofNat 32 w24)))
    -- i: [i, z, a, ax, …], h: [h, i, z, a, ax, …]
    (.let_ "i" (.let_ "" (v# 2) erfIdxIR) <|
      .let_ "h" (.sub64 (v# 2) (.ofBits64 (.table "" W.C (v# 0)))) <|
      -- r: [r, h, i, z, a, ax, …]
      .let_ "r" (.div64 (.f64 wO) (v# 3)) <|
      -- F: [F, r, h, i, z, a, ax, …], G: [G, F, r, h, i, z, a, ax, …]
      .let_ "F" (.ite (.ult (v# 5) (.word (BitVec.ofNat 32 w8))) (hornerTIR (v# 1) (v# 2) W.F)
        (hornerIR (v# 0) W.tF)) <|
      .let_ "G" (.ite (.ult (v# 6) (.word (BitVec.ofNat 32 w8))) (hornerTIR (v# 2) (v# 3) W.G)
        (hornerIR (v# 1) W.tG)) <|
      -- q: [q, G, F, r, h, i, z, …], y: [y, q, G, F, …], k: [k, y, q, G, F, …]
      .let_ "q" (.sub64 (.add64 (.mul64 (v# 5) (.f64 wQ)) (.f64 wS)) (.f64 wS)) <|
      .let_ "y" (.mul64 (.sub64 (v# 6) (.mul64 (v# 0) (.f64 w4))) (.f64 w64)) <|
      .let_ "k" (.add64 (v# 0) (.f64 wS)) <|
      -- t: [t, k, y, q, G, F, …], j: [j, t, k, y, q, G, F, …]
      .let_ "t" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wS))) <|
      .let_ "j" (.trunc (.bits64 (v# 1))) <|
      -- sn: [sn, j, t, k, y, q, G, F, …], cs: [cs, sn, j, t, k, y, q, G, F, …]
      .let_ "sn" (crKerIR T) <|
      .let_ "" (.let_ "" (v# 2) (.let_ "" (.iadd (v# 2) (.word 64#32)) (crKerIR T))) <|
      if c then .add64 (.f64 wH) (.sub64 (.mul64 (v# 8) (v# 1)) (.mul64 (v# 7) (v# 0)))
      else .sub64 (.f64 wH) (.add64 (.mul64 (v# 8) (v# 0)) (.mul64 (v# 7) (v# 1)))) <|
  .f64 wH

end

private theorem ker_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (W : CRWords)
    (i : BitVec 32) (t : Binary64) (ρ : Env Γ) :
    (crKerIR W).evalM m pool (.cons i (.cons t ρ)) = pfKerM m W t i := by
  simp only [crKerIR, Exp.evalM, Env.get, pfKerM, Mathri.Pi.pfKFM]

/-- The program. -/
def fresFn (T : CRWords) (W : Words) (c : Bool) (name : String) : Fn1 :=
  ⟨name, .let_ "" (.bits (v# 0)) <| .let_ "" (.and (v# 0) (.word 0x7fffffff#32)) <|
    .ite (.ult (.word 0x7f800000#32) (v# 0)) (.ofBits (.word 0x7fc00000#32)) <|
    .let_ "" (valIR T W c) <| .let_ "" (.neg64 (v# 0)) <|
      .rnd (.ite (.ult (v# 3) (.word 0x80000000#32)) (v# 1) (v# 0))⟩

/-- **The program in the mode `m` is its model.** -/
theorem fresFn_runM (m : Mode) (T : CRWords) (W : Words) (c : Bool) (name : String) (x : Binary32) :
    (fresFn T W c name).runM m x = fresF m T W c x := by
  unfold fresFn Fn1.runM fresF
  cases c <;>
  · simp only [valIR, Exp.evalM, Env.get, decide_eq_true_eq, erfIdxIR, hornerTIR_evalM,
      hornerIR_evalM, ker_evalM, Bool.false_eq_true, ite_true, ite_false, valM, combM, redM, erfIdx,
      erfTab, pfIdx]
    split_ifs <;> rfl

end Mathri.Special.Fresnel
