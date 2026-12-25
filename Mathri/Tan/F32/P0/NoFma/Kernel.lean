/-
The kernel of the FMA-free `mathri_tanf_p0`, in binary64 without FMA and without tables, in any
rounding mode `m`. From the reduction `x·128/π = K + T` (`t ≈ T`, the index `i ≡ K mod 256`):

    i' = i + 32;  j = (i' & 63) - 32                 (K = 64·q + j, -32 ≤ j < 32)
    y  = j + t                                        (y ≈ Y = j + T, |Y| ≤ 32.5 + 2^-20)
    z  = y·y;  z2 = z·z
    s  = y·(Es(z2) + z·Os(z2))                        (≈ sin(π·y/128))
    c  = Ec(z2) + z·Oc(z2)                            (≈ cos(π·y/128))
    q  = (bit 6 of i' ? -c : s) / (bit 6 of i' ? s : c)

so that `x = q·π/2 + π·Y/128` and `q ≈ tan x`. The polynomials are those of an instance
(`NFPoly`, `NFInst`): `interval` checks each against the Taylor series of `sin` and `cos` with the
rounding error of `Mathri.Tan.splitM` (`nfSin_spec`: within `14·2^-31` relative; `nfCos_spec`:
within `2^-30`).
-/
module

public import Mathri.Tan.F32.P0.NoFma.Poly
public import Mathri.IR

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Kernel

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- An instance's coefficient words, in `S = y²`: the even and odd parts of `sin(π·y/128)/y`
(`se :: ses`, `so :: sos`) and of `cos(π·y/128)` (`ce :: ces`, `co :: cos`), and the bounds `rs`,
`rc` of their rounding errors. -/
structure NFPoly where
  se : Nat
  ses : List Nat
  so : Nat
  sos : List Nat
  ce : Nat
  ces : List Nat
  co : Nat
  cos : List Nat
  rs : ℚ
  rc : ℚ

/-- `y` from `t` and the index. -/
def nfY (m : Mode) (t : Binary64) (i : BitVec 32) : Binary64 :=
  ExecFloat.Binary.add (cvt64M m (((i + 32#32) &&& 63#32).setWidth 64 - 32#64)) t m

/-- Whether the quadrant `q` is odd: bit 6 of `i + 32`. -/
def nfOdd (i : BitVec 32) : Bool := decide (((i + 32#32) >>> 6) &&& 1#32 = 1#32)

/-- `s ≈ sin(π·y/128)` from `y`, `z ≈ y²`, `z2 ≈ y⁴`. -/
def nfSinM (m : Mode) (P : NFPoly) (y z z2 : Binary64) : Binary64 :=
  ExecFloat.Binary.mul y (splitM m z z2 (d64 P.se) (P.ses.map d64) (d64 P.so) (P.sos.map d64)) m

/-- `c ≈ cos(π·y/128)` from `z ≈ y²`, `z2 ≈ y⁴`. -/
def nfCosM (m : Mode) (P : NFPoly) (z z2 : Binary64) : Binary64 :=
  splitM m z z2 (d64 P.ce) (P.ces.map d64) (d64 P.co) (P.cos.map d64)

/-- The mask of the odd quadrants: all ones when `q` is odd, zero when it is even. -/
def nfMask (i : BitVec 32) : BitVec 64 := 0#64 - (((i + 32#32) >>> 6) &&& 1#32).setWidth 64

/-- The word of a binary64. -/
def nfBits (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

/-- The numerator, chosen on the words: `s` in an even quadrant, `-c` in an odd one. -/
def nfNum (i : BitVec 32) (s c : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (nfBits s ^^^ ((nfBits s ^^^ nfBits c) &&& nfMask i) ^^^
    (nfMask i &&& 0x8000000000000000#64)).toNat

/-- The denominator, chosen on the words: `c` in an even quadrant, `s` in an odd one. -/
def nfDen (i : BitVec 32) (s c : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (nfBits c ^^^ ((nfBits s ^^^ nfBits c) &&& nfMask i)).toNat

/-- The quotient of the chosen numerator and denominator in the mode `m`. -/
def nfDivM (m : Mode) (i : BitVec 32) (s c : Binary64) : Binary64 :=
  ExecFloat.Binary.div (nfNum i s c) (nfDen i s c) m

/-- `s ≈ sin(π·y/128)` from `t` and the index `i`, in the mode `m`. -/
def nfS (m : Mode) (P : NFPoly) (t : Binary64) (i : BitVec 32) : Binary64 :=
  nfSinM m P (nfY m t i) (ExecFloat.Binary.mul (nfY m t i) (nfY m t i) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.mul (nfY m t i) (nfY m t i) m)
      (ExecFloat.Binary.mul (nfY m t i) (nfY m t i) m) m)

/-- `c ≈ cos(π·y/128)` from `t` and the index `i`, in the mode `m`. -/
def nfC (m : Mode) (P : NFPoly) (t : Binary64) (i : BitVec 32) : Binary64 :=
  nfCosM m P (ExecFloat.Binary.mul (nfY m t i) (nfY m t i) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.mul (nfY m t i) (nfY m t i) m)
      (ExecFloat.Binary.mul (nfY m t i) (nfY m t i) m) m)

/-- The kernel's quotient in the mode `m`: `q ≈ tan x`. -/
def nfQM (m : Mode) (P : NFPoly) (t : Binary64) (i : BitVec 32) : Binary64 :=
  nfDivM m i (nfS m P t i) (nfC m P t i)
/-- Horner's rule without FMA in MathriIR (`hornM`). -/
def hornIR {Γ : List Ty} (w : Exp Γ .f64) : Nat → List Nat → Exp Γ .f64
  | c, [] => .f64 c
  | c, d :: ds => .add64 (.f64 c) (.mul64 w (hornIR w d ds))

theorem hornIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (w : Exp Γ .f64)
    (ρ : Env Γ) : ∀ (c : Nat) (cs : List Nat),
      (hornIR w c cs).evalM m pool ρ = hornM m (w.evalM m pool ρ) (d64 c) (cs.map d64)
  | c, [] => by simp only [hornIR, Exp.evalM, hornM, List.map_nil]
  | c, d :: ds => by
    simp only [hornIR, Exp.evalM, hornM, List.map_cons, hornIR_evalM m pool w ρ d ds]

/-- The split polynomial in MathriIR (`splitM`). -/
def splitIR {Γ : List Ty} (z z2 : Exp Γ .f64) (ce : Nat) (ces : List Nat) (co : Nat)
    (cos : List Nat) : Exp Γ .f64 :=
  .add64 (hornIR z2 ce ces) (.mul64 z (hornIR z2 co cos))

theorem splitIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (z z2 : Exp Γ .f64)
    (ρ : Env Γ) (ce : Nat) (ces : List Nat) (co : Nat) (cos : List Nat) :
    (splitIR z z2 ce ces co cos).evalM m pool ρ =
      splitM m (z.evalM m pool ρ) (z2.evalM m pool ρ) (d64 ce) (ces.map d64) (d64 co)
        (cos.map d64) := by
  simp only [splitIR, Exp.evalM, splitM, hornIR_evalM]

/-- The kernel's quotient in MathriIR, with the index at variable 0 and `t` at variable 1. The
numerator and denominator are chosen on the words (`nfNum`, `nfDen`), with no branch. -/
def nfQIR {Γ : List Ty} (P : NFPoly) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  -- [i', i, t]
  .note (.rem "Kernel: x*128/pi = K + t, i = K mod 256. With i' = i + 32 = 64*q + j + 32 and") <|
  .note (.rem "-32 <= j < 32, x = q*pi/2 + pi*y/128 for y = j + t.") <|
  .let_ "ip" (.iadd (v# 0) (.word 32#32))
  -- [y, i', i, t]
  (.let_ "y" (.add64 (.cvt64 (.isub (.zext (.and (v# 0) (.word 63#32))) (.word 32#64))) (v# 2))
  -- [z, y, i', i, t]
  (.let_ "z" (.mul64 (v# 0) (v# 0))
  -- [z2, z, y, i', i, t]
  (.let_ "z2" (.mul64 (v# 0) (v# 0))
  -- [s, z2, z, y, i', i, t]
  (.note (.rem "s ~ sin(pi*y/128) and c ~ cos(pi*y/128), polynomials in z = y*y split into even") <|
   .note (.rem "and odd powers of z, evaluated in z2 = z*z.") <|
   .let_ "s" (.mul64 (v# 2) (splitIR (v# 1) (v# 0) P.se P.ses P.so P.sos))
  -- [c, s, z2, z, y, i', i, t]
  (.let_ "c" (splitIR (v# 2) (v# 1) P.ce P.ces P.co P.cos)
  -- [mask, c, s, z2, z, y, i', i, t]
  (.note (.rem "tan(x) is s/c for an even quadrant q and -c/s for an odd one (bit 6 of i').") <|
   .note (.rem "Numerator and denominator are selected with a mask, without a branch.") <|
   .let_ "mask" (.isub (.word 0#64) (.zext (.and (.shr (v# 5) 6) (.word 1#32))))
  -- [d, mask, c, s, …]
  (.let_ "d" (.and (.xor (.bits64 (v# 2)) (.bits64 (v# 1))) (v# 0))
  -- [num, d, mask, c, s, …]
  (.let_ "num" (.ofBits64 (.xor (.xor (.bits64 (v# 3)) (v# 0))
      (.and (v# 1) (.word 0x8000000000000000#64))))
  -- [den, num, d, mask, c, s, …]
  (.let_ "den" (.ofBits64 (.xor (.bits64 (v# 3)) (v# 1)))
    (.div64 (v# 1) (v# 0)))))))))))
theorem nfQIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (P : NFPoly) (i : BitVec 32)
    (t : Binary64) (ρ : Env Γ) : (nfQIR P).evalM m pool (.cons i (.cons t ρ)) = nfQM m P t i := by
  simp only [nfQIR, Exp.evalM, Env.get, splitIR_evalM, nfQM, nfS, nfC, nfDivM, nfNum, nfDen, nfBits, nfMask,
    nfY, nfSinM, nfCosM, cvt64M]

/-! ## The instance's obligations -/

/-- The bound on `|y|`. -/
noncomputable def nfB : ℝ := 2081 / 64

/-- The error of `z = y·y` against `S = y²`. -/
noncomputable def nfEz (S : ℝ) : ℝ := 2 * u * S + 2 * η

/-- The error of `z2 = z·z` against `S²`. -/
noncomputable def nfEz2 (S : ℝ) : ℝ :=
  (2 * S + nfEz S) * nfEz S + 2 * u * (S + nfEz S) ^ 2 + 2 * η

/-- What an instance proves of its words, with `interval` in `S = y² ≤ nfB²`. -/
structure NFInst (P : NFPoly) : Prop where
  fse : Fin64 (d64 P.se)
  fses : ∀ d ∈ P.ses.map d64, Fin64 d
  fso : Fin64 (d64 P.so)
  fsos : ∀ d ∈ P.sos.map d64, Fin64 d
  fce : Fin64 (d64 P.ce)
  fces : ∀ d ∈ P.ces.map d64, Fin64 d
  fco : Fin64 (d64 P.co)
  fcos : ∀ d ∈ P.cos.map d64, Fin64 d
  safeS : ∀ S ∈ Set.Icc (0 : ℝ) (nfB ^ 2), splitSafe S (nfEz S) (nfEz2 S) (val (d64 P.se))
    ((P.ses.map d64).map val) (val (d64 P.so)) ((P.sos.map d64).map val)
  safeC : ∀ S ∈ Set.Icc (0 : ℝ) (nfB ^ 2), splitSafe S (nfEz S) (nfEz2 S) (val (d64 P.ce))
    ((P.ces.map d64).map val) (val (d64 P.co)) ((P.cos.map d64).map val)
  rndS : ∀ S ∈ Set.Icc (0 : ℝ) (nfB ^ 2),
    splitE S (nfEz S) (nfEz2 S) (val (d64 P.se)) ((P.ses.map d64).map val) (val (d64 P.so))
        ((P.sos.map d64).map val) +
      2 * u * (|splitR S (val (d64 P.se)) ((P.ses.map d64).map val) (val (d64 P.so))
          ((P.sos.map d64).map val)| +
        splitE S (nfEz S) (nfEz2 S) (val (d64 P.se)) ((P.ses.map d64).map val) (val (d64 P.so))
          ((P.sos.map d64).map val)) ≤ P.rs
  rndC : ∀ S ∈ Set.Icc (0 : ℝ) (nfB ^ 2),
    splitE S (nfEz S) (nfEz2 S) (val (d64 P.ce)) ((P.ces.map d64).map val) (val (d64 P.co))
      ((P.cos.map d64).map val) ≤ P.rc
  apxS : ∀ S ∈ Set.Icc (0 : ℝ) (nfB ^ 2),
    |splitR S (val (d64 P.se)) ((P.ses.map d64).map val) (val (d64 P.so))
        ((P.sos.map d64).map val) - tayS (Real.pi / 128) S| +
      remS (Real.pi / 128) S + P.rs ≤
        14 / 2 ^ 31 * (Real.pi / 128) * (1 - (Real.pi / 128) ^ 2 * S / 6)
  apxC : ∀ S ∈ Set.Icc (0 : ℝ) (nfB ^ 2),
    |splitR S (val (d64 P.ce)) ((P.ces.map d64).map val) (val (d64 P.co))
        ((P.cos.map d64).map val) - tayC (Real.pi / 128) S| +
      remC (Real.pi / 128) S + P.rc ≤ 1 / 2 ^ 30 * (1 - (Real.pi / 128) ^ 2 * S / 2)

end Mathri.Tan
