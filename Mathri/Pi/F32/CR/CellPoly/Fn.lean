/-
The binary32 `sinpi` and `cospi` with one binary64 polynomial each that are correctly rounded in
every rounding mode (`mathri_sinpif_cr`, `mathri_cospif_cr`, after RLIBM; docs/pif.md,
"CellPoly"), as MathriIR programs and their Lean models in the mode `m`:

    ux = bits(x), ax = ux & 0x7fffffff, a = |x| in binary64
    s = a + 1.5·2^52, u = a - (s - 1.5·2^52)     a - K exactly, K = ⌊a⌋ or ⌈a⌉ (by the mode)
    sinpi:  r = 1/2 - |1/2 - |u||,  sign = sign(x) ⊕ (K odd) ⊕ (u < 0)
    cospi:  v = 1/2 - |u|, r = |v|, sign = (K odd) ⊕ (v < 0)
    0 < r < 1/2  → rnd(±r·P(r²))       (`pcKer`, every operation in the mode)
    r = 1/2      → ±1
    r = 0        → sinpi: the zero with the sign of x; cospi: +0

The reduction and the folds are exact in every mode, and `r` and the sign do not depend on which
`K` the mode gives. The other inputs: `sinpi` returns `rnd(x·π)` for `0 < |x| < 2^-29`, the zero
with the sign of `x` from `2^23` up; `cospi` returns `rnd(1 - 2^-31)` for `0 < |x| < 2^-14`, `±1`
by the parity of `x` on `[2^23, 2^24)` and `1` above; NaN for NaN and the infinities, raising
invalid for an infinity (`Exp.flag`). `x = ±0` runs the reduction (`r = 0` for `sinpi`, `r = 1/2`
for `cospi`).
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Kernel
public import Mathri.F32.CellPoly

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-! ## The constants -/

/-- `1.5·2^52`: adding it rounds to an integer. -/
def wPCSH : Nat := 0x4338000000000000
/-- `1/2`. -/
def wPCHalf : Nat := 0x3fe0000000000000
/-- `π` in binary64. -/
def wPCPi : Nat := 0x400921fb54442d18
/-- `1 - 2^-31`: `cospi` near zero. -/
def wPCCos1 : Nat := 0x3fefffffffc00000

/-- A program's polynomial: the words of `c₀, c₁, …`. -/
structure PCPoly where
  c : Nat
  cs : List Nat

/-! ## The models -/

/-- `|u|`, by clearing the sign bit. -/
def pcAbs (u : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) &&& 0x7fffffffffffffff#64).toNat)

/-- `a = |x|` in binary64. -/
def pcA (m : Mode) (x : Binary32) : Binary64 := extM m (ExecFloat.Binary.abs x)

/-- `s = a + 1.5·2^52`. -/
def pcS (m : Mode) (x : Binary32) : Binary64 := add64M m (pcA m x) (f64w wPCSH)

/-- `u = a - (s - 1.5·2^52)`. -/
def pcU (m : Mode) (x : Binary32) : Binary64 :=
  sub64M m (pcA m x) (sub64M m (pcS m x) (f64w wPCSH))

/-- `v = 1/2 - |u|`. -/
def pcV (m : Mode) (x : Binary32) : Binary64 := sub64M m (f64w wPCHalf) (pcAbs (pcU m x))

/-- `sinpi`'s `r = 1/2 - |v|`. -/
def pcRS (m : Mode) (x : Binary32) : Binary64 := sub64M m (f64w wPCHalf) (pcAbs (pcV m x))

/-- `cospi`'s `r = |v|`. -/
def pcRC (m : Mode) (x : Binary32) : Binary64 := pcAbs (pcV m x)

/-- The parity of `K`, from the low bit of `s`. -/
def pcPar (m : Mode) (x : Binary32) : BitVec 32 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (pcS m x))).setWidth 32 &&& 1#32

/-- `sinpi`'s sign word (1: negative). -/
def pcSgS (m : Mode) (x : Binary32) (ux : BitVec 32) : BitVec 32 :=
  ux >>> 31 ^^^ pcPar m x ^^^
    (if pcU m x < (ExecFloat.Binary.ofNatBits 0 : Binary64) then 1#32 else 0#32)

/-- `cospi`'s sign word. -/
def pcSgC (m : Mode) (x : Binary32) : BitVec 32 :=
  pcPar m x ^^^ (if pcV m x < (ExecFloat.Binary.ofNatBits 0 : Binary64) then 1#32 else 0#32)

/-- The kernel's result with its sign, before the conversion. -/
def pcSigned (sg : BitVec 32) (y : Binary64) : Binary64 := if sg = 1#32 then -y else y

/-- `±1` by the sign word. -/
def pcOne (sg : BitVec 32) : Binary32 :=
  if sg = 1#32 then ExecFloat.Binary.ofNatBits 0xbf800000 else ExecFloat.Binary.ofNatBits 0x3f800000

/-- The reduced branch: the kernel for `0 < r < 1/2`, `±1` at `r = 1/2`, `zero` at `r = 0`. -/
def pcBranch (m : Mode) (P : PCPoly) (r : Binary64) (sg : BitVec 32) (zero : Binary32) :
    Binary32 :=
  if (ExecFloat.Binary.ofNatBits 0 : Binary64) < r then
    if r < f64w wPCHalf then rndM m (pcSigned sg (pcKer m (f64w P.c) (P.cs.map f64w) r))
    else pcOne sg
  else zero

/-- The model of `sinpi` in the mode `m`, without the exceptions. -/
def pcSinC (m : Mode) (P : PCPoly) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x30ffffff#32).toNat then
    rndM m (mul64M m (extM m x) (f64w wPCPi))
  else if (ux &&& 0x7fffffff#32).toNat < (0x4b000000#32).toNat then
    pcBranch m P (pcRS m x) (pcSgS m x ux)
      (ExecFloat.Binary.ofNatBits (ux &&& 0x80000000#32).toNat)
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    ExecFloat.Binary.ofNatBits (ux &&& 0x80000000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model of `cospi` in the mode `m`, without the exceptions. -/
def pcCosC (m : Mode) (P : PCPoly) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x387fffff#32).toNat then
    rndM m (f64w wPCCos1)
  else if (ux &&& 0x7fffffff#32).toNat < (0x4b000000#32).toNat then
    pcBranch m P (pcRC m x) (pcSgC m x) (ExecFloat.Binary.ofNatBits 0)
  else if (ux &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat then
    pcOne (ux &&& 1#32)
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    ExecFloat.Binary.ofNatBits 0x3f800000
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model of `sinpi`: the exceptions `E` (pairs of words of `x` and of a binary64 `z`, whose
rounding is returned; `Mathri.CellPoly.cpExc`), else `pcSinC`. -/
def pcSinF (m : Mode) (P : PCPoly) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcSinC m P x)

/-- The model of `cospi`, as `pcSinF`. -/
def pcCosF (m : Mode) (P : PCPoly) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcCosC m P x)

/-! ## The MathriIR -/

/-- Horner's rule on the variable `s` (variable 0), as `pcHorner`. -/
def pcHornerIR {Γ : List Ty} : Nat → List Nat → Exp (.f64 :: Γ) .f64
  | c, [] => .f64 c
  | c, d :: ds => .add64 (.f64 c) (.mul64 (v# 0) (pcHornerIR d ds))

theorem pcHornerIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (s : Binary64)
    (ρ : Env Γ) : ∀ (c : Nat) (cs : List Nat),
    (pcHornerIR c cs).evalM m pool (.cons s ρ) = pcHorner m s (f64w c) (cs.map f64w)
  | c, [] => rfl
  | c, d :: ds => by
    simp only [pcHornerIR, Exp.evalM, Env.get, pcHornerIR_evalM m pool s ρ d ds]
    rfl

/-- `|e|` by clearing the sign bit. -/
def pcAbsIR {Γ : List Ty} (e : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 e) (.word 0x7fffffffffffffff#64))

/-- The reduced branch on `r` (variable 1) and the sign word (variable 0). -/
def pcBranchIR {Γ : List Ty} (P : PCPoly) (zero : Exp (.u32 :: .f64 :: Γ) .f32) :
    Exp (.u32 :: .f64 :: Γ) .f32 :=
  .note (.rem "0 < r < 1/2: round +-r*P(r^2), in the current mode; r = 1/2 gives +-1.") <|
  .ite (.lt64 (.f64 0) (v# 1))
    (.ite (.lt64 (v# 1) (.f64 wPCHalf))
      (.rnd (.let_ "s" (.mul64 (v# 1) (v# 1))
        (.let_ "y" (.mul64 (v# 2) (pcHornerIR P.c P.cs))
          (.ite (.eq (v# 2) (.word 1#32)) (.neg64 (v# 0)) (v# 0)))))
      (.ite (.eq (v# 0) (.word 1#32)) (.f32 0xbf800000) (.f32 0x3f800000)))
    zero

/-- The reduction on `ax` (variable 0) and `x` (variable 2): `a`, `s`, `u`, then `body`. -/
def pcRedIR {Γ : List Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .u32 :: .u32 :: .f32 :: Γ) .f32) :
    Exp (.u32 :: .u32 :: .f32 :: Γ) .f32 :=
  .note (.rem "\nReduction: u = a - K exactly, K = floor(a) or ceil(a) by the mode, from") <|
  .note (.rem "s = a + 1.5*2^52, whose low bit is the parity of K.") <|
  .let_ "a" (.ext (.abs (v# 2)))
    (.let_ "s" (.add64 (v# 0) (.f64 wPCSH))
      (.let_ "u" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wPCSH))) body))

/-- The MathriIR of `sinpi` on `ux` and `x`, without the exceptions. -/
def pcSinCIR (P : PCPoly) : Exp [.u32, .f32] .f32 :=
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x30ffffff#32))
      (.note (.rem "0 < |x| < 2^-29: x*pi rounded.") <|
       .rnd (.mul64 (.ext (v# 2)) (.f64 wPCPi)))
      (.ite (.ult (v# 0) (.word 0x4b000000#32))
        (pcRedIR
          (.note (.rem "sin(pi*a) = +-sin(pi*r), r = 1/2 - |1/2 - |u||.") <|
           .note (.rem "Sign: sign(x) ^ (K odd) ^ (u < 0).") <|
           .let_ "r" (.sub64 (.f64 wPCHalf) (pcAbsIR (.sub64 (.f64 wPCHalf) (pcAbsIR (v# 0)))))
            (.let_ "sg" (.xor (.xor (.shr (v# 5) 31) (.and (.trunc (.bits64 (v# 2))) (.word 1#32)))
                (.ite (.lt64 (v# 1) (.f64 0)) (.word 1#32) (.word 0#32)))
              (pcBranchIR P (.ofBits (.and (v# 6) (.word 0x80000000#32)))))))
        (.ite (.ult (v# 0) (.word 0x7f800000#32))
          (.note (.rem "From 2^23 up x is an integer: the zero with the sign of x.") <|
           .ofBits (.and (v# 1) (.word 0x80000000#32)))
          (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))))

/-- The MathriIR of `cospi` on `ux` and `x`, without the exceptions. -/
def pcCosCIR (P : PCPoly) : Exp [.u32, .f32] .f32 :=
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x387fffff#32))
      (.note (.rem "0 < |x| < 2^-14: 1 - 2^-31 rounds like cos(pi*x) in the current mode.") <|
       .rnd (.opq64 (.f64 wPCCos1)))
      (.ite (.ult (v# 0) (.word 0x4b000000#32))
        (pcRedIR
          (.note (.rem "cos(pi*a) = +-sin(pi*r), v = 1/2 - |u|, r = |v|.") <|
           .note (.rem "Sign: (K odd) ^ (v < 0).") <|
           .let_ "v" (.sub64 (.f64 wPCHalf) (pcAbsIR (v# 0)))
            (.let_ "r" (pcAbsIR (v# 0))
              (.let_ "sg" (.xor (.and (.trunc (.bits64 (v# 3))) (.word 1#32))
                  (.ite (.lt64 (v# 1) (.f64 0)) (.word 1#32) (.word 0#32)))
                (pcBranchIR P (.f32 0))))))
        (.ite (.ult (v# 0) (.word 0x4b800000#32))
          (.note (.rem "x is an integer: +-1 by its parity below 2^24; above, x is even.") <|
           .ite (.eq (.and (v# 1) (.word 1#32)) (.word 1#32)) (.f32 0xbf800000) (.f32 0x3f800000))
          (.ite (.ult (v# 0) (.word 0x7f800000#32))
            (.f32 0x3f800000)
            (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))))

/-- The MathriIR of `sinpi`, the exceptions read by the perfect hash `H`. -/
def pcSinIR (P : PCPoly) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "Listed exceptional inputs return a stored value, found by a perfect hash.") <|
  .let_ "ux" (.bits (v# 0)) (cpExcIR H E (pcSinCIR P))

/-- The MathriIR of `cospi`. -/
def pcCosIR (P : PCPoly) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "Listed exceptional inputs return a stored value, found by a perfect hash.") <|
  .let_ "ux" (.bits (v# 0)) (cpExcIR H E (pcCosCIR P))

/-- The programs. -/
def pcSinFn (P : PCPoly) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, pcSinIR P E H⟩
def pcCosFn (P : PCPoly) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, pcCosIR P E H⟩

private theorem pcSinCIR_evalM (m : Mode) (P : PCPoly) (ux : BitVec 32) (x : Binary32)
    (hux : ux = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) :
    (pcSinCIR P).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      pcSinC m P x := by
  subst hux
  unfold pcSinCIR pcSinC pcRedIR pcBranchIR pcBranch pcAbsIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, pcHornerIR_evalM]
  rfl

private theorem pcCosCIR_evalM (m : Mode) (P : PCPoly) (ux : BitVec 32) (x : Binary32)
    (hux : ux = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) :
    (pcCosCIR P).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      pcCosC m P x := by
  subst hux
  unfold pcCosCIR pcCosC pcRedIR pcBranchIR pcBranch pcAbsIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, pcHornerIR_evalM]
  rfl

/-- **`sinpi` in the mode `m` is the model.** -/
theorem pcSinFn_runM (m : Mode) (P : PCPoly) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (pcSinFn P E H name).runM m x = pcSinF m P E x := by
  unfold pcSinFn Fn1.runM pcSinIR pcSinF
  simp only [Exp.evalM, Env.get, cpExcIR_evalM m hok]
  rw [pcSinCIR_evalM m P _ x rfl]

/-- **`cospi` in the mode `m` is the model.** -/
theorem pcCosFn_runM (m : Mode) (P : PCPoly) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (pcCosFn P E H name).runM m x = pcCosF m P E x := by
  unfold pcCosFn Fn1.runM pcCosIR pcCosF
  simp only [Exp.evalM, Env.get, cpExcIR_evalM m hok]
  rw [pcCosCIR_evalM m P _ x rfl]

end Mathri.Pi
