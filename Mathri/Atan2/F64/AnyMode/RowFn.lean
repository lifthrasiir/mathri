/-
The binary64 `atan2` of the directed modes on the rows of `Mathri.Atan2.Row`, one division: the kernel
`Mathri.Atan2.Row.KerM` in the frame of round-to-nearest's programs (`Mathri.Atan2.flatIR`), and for `|y/x|` outside
about `2^±55` the quotient `|y|/|x|` or the constant of the quadrant, chosen without a branch (`farMIR`). NaN, undecided,
for a zero, an infinity, a NaN, or both operands below `2^-967`.
-/
module

public import Mathri.Atan2.Row.KerM
public import Mathri.Atan2.Row.Shell64
public import Mathri.Atan2.F32.CR.Row.Rows
public import Mathri.Atan2.F64.P0.RowEnd
public import Mathri.Atan2.F64.AnyMode.Fn

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.Atan2 Mathri.Atan2.Row Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-! ## The far quotients -/

/-- The sign is clear when `1 ≤ lo` and `56·2^52 ≤ hi < 2047·2^52`. -/
def farMT (lo hi : BitVec 64) : BitVec 64 :=
  ((lo - 1#64) ||| (hi - 0x0380000000000000#64)) ||| (0x7fefffffffffffff#64 - hi)

/-- The result far from the diagonals: `q (|y|) (|x|)` for `0 < x`, `|y| ≤ |x|`, and else the constant `c2`
(`|x| < |y|`) or `c1`, with the sign of `y`. -/
noncomputable def farM (c2 c1 : Nat) (q : Binary64 → Binary64 → Binary64) (y x : Binary64) : Binary64 :=
  if (farMT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat then
    a64Sgn (if (absW x).toNat < (absW y).toNat then d64 c2
      else if (bits64 x).toNat < (0x8000000000000000#64).toNat then q (d64 (absW y).toNat) (d64 (absW x).toNat)
      else d64 c1) y
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- `farM`, `q` on `[|x|, |y|, …]`. -/
def farMIR (c2 c1 : Nat) (q : Exp (.f64 :: .f64 :: Flat) .f64) : Exp Flat .f64 :=
  -- [hi, lo, inv, ax, ay, ux, uy, x, y]
  .ite (.expect (.ult (.or (.or (.isub (v# 1) (.word 1#64)) (.isub (v# 0) (.word 0x0380000000000000#64)))
      (.isub (.word 0x7fefffffffffffff#64) (v# 0))) (.word 0x8000000000000000#64)) true)
    (.note (.rem "|y/x| below about 2^-55 or above 2^55: the quotient for x > 0 and |y| <= |x|, else the\n\
        constant of the quadrant.") <|
     .let_ "ma" (.ofBits64 (v# 4))
    (.let_ "mb" (.ofBits64 (v# 4))
    (.let_ "q" q
    (.let_ "c" (.ofBits64 (.ite (v# 5) (.word (BitVec.ofNat 64 c2)) (.word (BitVec.ofNat 64 c1))))
      -- [c, q, mb, ma, hi, lo, inv, ax, ay, ux, uy, x, y]
      (.let_ "r" (.ite (v# 6) (v# 0) (.ite (.ult (v# 9) (.word 0x8000000000000000#64)) (v# 1) (v# 0)))
        (aoSgnIR (v# 0) (v# 11)))))))
    (.note (.rem "A zero, an infinity or a NaN, or both operands tiny: undecided.") <|
      .ofBits64 (.word 0x7ff8000000000000#64))

theorem farMIR_evalM {c2 c1 : Nat} (h2 : c2 < 2 ^ 64) (h1 : c1 < 2 ^ 64) {q : Exp (.f64 :: .f64 :: Flat) .f64}
    (m : Mode) (pool : Nat → Binary32) {qF : Binary64 → Binary64 → Binary64} (y x : Binary64)
    (hq : ∀ a b, q.evalM m pool (.cons b (.cons a (flatEnv y x))) = qF a b) :
    (farMIR c2 c1 q).evalM m pool (flatEnv y x) = farM c2 c1 qF y x := by
  have e2 : (BitVec.ofNat 64 c2).toNat = c2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  have e1 : (BitVec.ofNat 64 c1).toNat = c1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  have hq' := hq (d64 (absW y).toNat) (d64 (absW x).toNat)
  unfold flatEnv at hq' ⊢
  simp only [farMIR, Exp.evalM, Env.get, hq', aoSgnIR, decide_eq_true_eq]
  unfold farM farMT a64Sgn wSgn64
  by_cases hi : (absW x).toNat < (absW y).toNat
  · simp only [hi, ↓reduceIte, e2]
  · simp only [hi, ↓reduceIte, e1]

/-! ## The program -/

/-- The low part of `π/2` over the high one, rounded. -/
def wRowKl : Nat := 0x3c8678afae35cdd1

/-- The faithful program of the directed modes. -/
def arFn : Fn2D := ⟨"mathri_atan2_p0_any",
  flatIR (rowNearIR Mathri.Atan2.F32.CR.Row.Data.K (kmIR kcW wRowKl))
    (farMIR wPI2h wPIh (.div64 (v# 1) (v# 0)))⟩

end Mathri.Atan2.F64.AnyMode
