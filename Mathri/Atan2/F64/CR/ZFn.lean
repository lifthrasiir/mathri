/-
The first stage of the two-stage binary64 `atan2` and `atan2pi` around a kernel (`Z2Ker`:
`Mathri.Atan2.atan2ZK`, `Mathri.Atanpi.atan2piZK`), as a Lean model (`z2SL`) and as MathriIR programs. For
`|x|`, `|y|` with exponents in `[-511, 512]` (the frame, `Mathri.Atan2.flatIR`, scales them there):

    A = min(|x|, |y|),  B = max(|x|, |y|)
    D = lg B - lg A,  lg w = w/2^42 + corr[w/2^45 mod 128] ≈ 1024·(log2 + 1023)
    j = min((D + 16)/32, 225),  the row t ≈ 2^(-j/32), Th + Tl ≈ arctan t  (rows from 225 on are 0)
    σ = the sign of the angle in the result, sign(x)·sign(y)·(|y| > |x| ? -1 : 1)
    C + Cl = 0, ±π/2 or ±π by the quadrant and the octant
    s, L from the kernel, on t, σ·Th, σ·Tl, C, Cl, σ·A, σ·B, A, B

without a branch on the quadrant or the octant; the frame has the words of `A` and `B`. What becomes of
`s` and `L` is up to the caller: the rounding test of `Mathri.Atan2.z2CrFn`, the neighbour test of `Mathri.Atan2.z2InFn`.
-/
module

public import Mathri.Atan.F64.CR.ZFn
public import Mathri.Atan2.F64.CR.ZLog
public import Mathri.Atan2.F64.Flat

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- The tables of a function: the rows (`Mathri.Atan2.Z2Row`) and the constants of the 8 quadrants and
octants. -/
structure Z2W where
  T : List (BitVec 64)
  wC : List (BitVec 64)
  wCl : List (BitVec 64)

/-! ## The model -/

/-- An entry of a table of words (modulo the length, as the IR's tables). -/
def z2At (T : List (BitVec 64)) (i : BitVec 64) : BitVec 64 :=
  T.getD ((i.setWidth 32).toNat % T.length) 0

/-- `lg w`. -/
def z2LW (w : BitVec 64) : BitVec 64 := (w >>> 42) + z2At z2Corr (w >>> 45)

/-- Four times the row. -/
def z2JW (d : BitVec 64) : BitVec 64 :=
  let j := (d + 16#64) >>> 5
  (if decide (j.toNat < (225#64).toNat) = true then j else 225#64) <<< 2

/-- The sign of the angle, from the words of `x`, `y` and `g = 1` when `|y| > |x|`. -/
def z2Sg (ux uy g : BitVec 64) : BitVec 64 := (ux ^^^ uy ^^^ (g <<< 63)) &&& 0x8000000000000000#64

/-- The quadrant and the octant. -/
def z2Qi (ux uy g : BitVec 64) : BitVec 64 := g ||| ((ux >>> 63) <<< 1) ||| ((uy >>> 63) <<< 2)

/-- `s` and `L`, from the row (with the sign), the constants and the operands. -/
abbrev Z2Ker : Type := Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 →
  Binary64 → Binary64 → Binary64 × Binary64

/-- The first stage around a kernel, on the words `ux`, `uy` of `x`, `y`, the smaller and the larger
magnitude `lo`, `hi`, four times the row `j` and `g = 1` when `|y| > |x|`. -/
def z2Body (W : Z2W) (K : Z2Ker) (ux uy lo hi j g : BitVec 64) : Binary64 × Binary64 :=
  let sg := z2Sg ux uy g
  let q := z2Qi ux uy g
  K (d64 (z2At W.T j).toNat) (d64 (z2At W.T (j + 1#64) ^^^ sg).toNat)
    (d64 (z2At W.T (j + 2#64) ^^^ sg).toNat) (d64 (z2At W.wC q).toNat) (d64 (z2At W.wCl q).toNat)
    (d64 (lo ^^^ sg).toNat) (d64 (hi ^^^ sg).toNat) (d64 lo.toNat) (d64 hi.toNat)

/-- Four times the row of the magnitudes `lo ≤ hi`. -/
def z2Idx (lo hi : BitVec 64) : BitVec 64 := z2JW (z2LW hi - z2LW lo)

/-- The operands the first stage takes: exponents in `[-511, 512]`, at most 55 apart. -/
def z2In (y x : Binary64) : Prop :=
  ((absW x) - 0x2000000000000000#64).toNat < 0x4000000000000000 ∧
    ((absW y) - 0x2000000000000000#64).toNat < 0x4000000000000000 ∧
    (flatHi y x).toNat ≤ (flatLo y x).toNat + 55 * 2 ^ 52

/-- The first stage's `s` and `L` for `atan2(y, x)`. -/
def z2SL (W : Z2W) (K : Z2Ker) (y x : Binary64) : Binary64 × Binary64 :=
  z2Body W K (bits64 x) (bits64 y) (flatLo y x) (flatHi y x) (z2Idx (flatLo y x) (flatHi y x))
    ((absW x - absW y) >>> 63)

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- The context of a kernel: `[cl, c, l, h, t, σ·B, σ·A, B, A, …]`. -/
abbrev Z2Ctx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ

def z2LIR (w : Exp Γ .u64) : Exp Γ .u64 := .iadd (.shr w 42) (.table "" z2Corr (.trunc (.shr w 45)))

/-- Four times the row, on `[d, …]`. -/
def z2JIR : Exp (.u64 :: Γ) .u64 :=
  .let_ "j" (.note (.rem "Table row j = min((d + 16)/32, 225): t = 2^(-j/32) nears the ratio.")
      (.shr (.iadd (v# 0) (.word 16#64)) 5))
  (.shl (.ite (.ult (v# 0) (.word 225#64)) (v# 0) (.word 225#64)) 2)

end

/-- `[hb, la, g, j, d]` before `FlatK`: the larger and the smaller magnitude's scaled words, whether
`|y| > |x|`, four times the row and the difference of the logarithms. -/
abbrev Z2Rest : List Ty := .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: FlatK

/-- The first stage around the kernel `K`. -/
def z2BodyIR (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) :
    Exp Z2Rest (.tup [.f64, .f64]) :=
  -- [hb, la, g, j, d, k, hi, lo, inv, ax, ay, ux, uy, x, y]
  .let_ "sg" (.note (.rem "\nsg: sign of the angle inside the quadrant; q: quadrant and octant (8 cases).") <|
    .and (.xor (.xor (v# 11) (v# 12)) (.shl (v# 2) 63)) (.word 0x8000000000000000#64))
  -- [sg, hb, la, g, j, …]
  (.let_ "q" (.or (.or (v# 3) (.shl (.shr (v# 12) 63) 1)) (.shl (.shr (v# 13) 63) 2))
  -- [q, sg, hb, la, g, j, …]
  (.let_ "a" (.note (.rem "a = min(|x|, |y|) and b = max(|x|, |y|), scaled, then both times sg.")
      (.ofBits64 (v# 3))) (.let_ "b" (.ofBits64 (v# 3))
  -- [b, a, q, sg, hb, la, g, j, …]
  (.let_ "as" (.ofBits64 (.xor (v# 5) (v# 3))) (.let_ "bs" (.ofBits64 (.xor (v# 5) (v# 4)))
  -- [bs, as, b, a, q, sg, hb, la, g, j, …]
  (.let_ "t" (.note (.rem "Row j: t and atan(t) = h + l, with the sign; c + cl = 0, +-pi/2 or +-pi by q.")
      (.ofBits64 (.table "" W.T (.trunc (v# 9)))))
  -- [t, bs, as, b, a, q, sg, hb, la, g, j, …]
  (.let_ "h" (.ofBits64 (.xor (.table "" W.T (.trunc (.iadd (v# 10) (.word 1#64)))) (v# 6)))
  -- [h, t, bs, as, b, a, q, sg, hb, la, g, j, …]
  (.let_ "l" (.ofBits64 (.xor (.table "" W.T (.trunc (.iadd (v# 11) (.word 2#64)))) (v# 7)))
  -- [l, h, t, bs, as, b, a, q, sg, …], then [c, l, h, t, bs, as, b, a, q, sg, …]
  (.let_ "c" (.ofBits64 (.table "" W.wC (.trunc (v# 7)))) (.let_ "cl" (.ofBits64 (.table "" W.wCl (.trunc (v# 8))))
  -- [cl, c, l, h, t, bs, as, b, a, …]
  K))))))))))

/-! ## The programs compute the models -/

/-- A kernel's program computes its model. -/
def Z2KOK (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) (k : Z2Ker) : Prop :=
  ∀ (Γ : List Ty) (t h l c cl as bs a b : Binary64) (ρ : Env Γ),
    (K (Γ := Γ)).evalP a64XPool (.cons cl (.cons c (.cons l (.cons h (.cons t (.cons bs (.cons as
      (.cons b (.cons a ρ))))))))) = ((k t h l c cl as bs a b).1, (k t h l c cl as bs a b).2, ())

theorem z2BodyIR_eval (W : Z2W) {K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])} {k : Z2Ker}
    (hK : Z2KOK K k) (hb la g j d k₀ hi lo ax ay ux uy : BitVec 64) (inv : Bool) (x y : Binary64) :
    (z2BodyIR W K).evalP a64XPool (.cons hb (.cons la (.cons g (.cons j (.cons d (.cons k₀ (.cons hi
      (.cons lo (.cons inv (.cons ax (.cons ay (.cons ux (.cons uy (.cons x (.cons y .nil))))))))))))))) =
      ((z2Body W k ux uy la hb j g).1, (z2Body W k ux uy la hb j g).2, ()) := by
  unfold z2BodyIR
  simp only [Exp.evalP, Env.get, hK _ _ _ _ _ _ _ _ _ _]
  rfl

end Mathri.Atan2
