/-
The first stage of `erfc_cr` with FMA (docs/erfc.md), to nearest, as a Lean model and a MathriIR
program: the rows of `erf` (`Mathri.Erf.rowKer`) with other constants, `erfc x = 1 - σ'·erf a` for
`a = |x|`, `σ'` the sign of `x`. For `2^-60 ≤ a` and `a < 32.5/16` (`x > 0`) or `a < 95.5/16` (`x < 0`):

    j/16 the cell nearest to a,  z = a - j/16,  zs = -σ'·z       a product by ±1
    h0 + h1 = 1 - σ'·erf (j/16) and the test's constant: words 10 … 12 of the row, or 13 … 15 for x < 0

A rejected `x` (about 0.9%) and every other one take the program of every mode, a cold call.
-/
module

public import Mathri.Erf.F64.CR.Row.Fn

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats

/-! ## The model -/

/-- The word of `2^-60`; that of `32.5/16` less it; and that of `95.5/16` less that of `32.5/16`. -/
def rcLo : ℕ := 0x3c30000000000000
def rcP : ℕ := 0x4000400000000000 - 0x3c30000000000000
def rcD : ℕ := 0x4017e00000000000 - 0x4000400000000000

/-- All ones for `x < 0`. -/
def rcM (x : Binary64) : BitVec 64 := 0#64 - bits64 x >>> 63

/-- `-1` or `1`, the sign that is not `x`'s. -/
def rcSg (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((bits64 x &&& 0x8000000000000000#64) ^^^ 0xbff0000000000000#64).toNat

/-- The start of the constants, for the row at `r`. -/
def rcR (x : Binary64) (r : BitVec 32) : BitVec 32 := r + ((rcM x).setWidth 32 &&& 3#32)

/-- The kernel of `erfc` on `x`, `a = |x|`. -/
def erfcRowK (T : List (BitVec 64)) (x a : Binary64) : Binary64 × Binary64 :=
  rowKer (rowW T (rwJ a <<< 4) (rcR x (rwJ a <<< 4))) (rwZ a) (rcSg x * rwZ a)

/-- `erfc`, `g` the program of every mode. -/
def erfcRowF (T : List (BitVec 64)) (g : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 rcLo).toNat < (BitVec.ofNat 64 rcP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat then
    if rowAcc (erfcRowK T x (f64w (absW x).toNat))
        (rwAt T (rcR x (rwJ (f64w (absW x).toNat) <<< 4)) 12) then
      ztY (erfcRowK T x (f64w (absW x).toNat)).1 (erfcRowK T x (f64w (absW x).toNat)).2
    else g x
  else g x

/-! ## The program -/

/-- `erfc` to nearest. -/
def erfcRowIR (T : List (BitVec 64)) (g : Fn1D) (cold : String) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ "m" (.note (.rem "First stage of erfc(x), to nearest, with FMA. m = all ones for x < 0.")
      (.isub (.word 0#64) (.shr (v# 1) 63))) <|
  -- [m, ax, ux, x]
  .ite (.expect (.ult (.isub (v# 1) (.word (BitVec.ofNat 64 rcLo)))
      (.iadd (.word (BitVec.ofNat 64 rcP)) (.and (v# 0) (.word (BitVec.ofNat 64 rcD))))) true)
    (.let_ "a" (.ofBits64 (v# 1)) <|
     .let_ "sh" (.note (.rem "j/16 is the cell nearest to a = |x|: sh = a + shifter holds j in its low bits")
      (.add64 (v# 0) (.f64 rwM))) <|
     .let_ "r" (.shl (.trunc (.bits64 (v# 0))) 4) <|
     .let_ "rc" (.iadd (v# 0) (.and (.trunc (v# 3)) (.word 3#32))) <|
     -- [r', r, s, a, m, ax, ux, x]
     .let_ "z" (.note (.rem "z = a - j/16, zs = -sign(x)*z. erfc(x) = 1 - sign(x)*erf(a).")
       (.sub64 (v# 3) (.sub64 (v# 2) (.f64 rwM)))) <|
     .let_ "zs" (.mul64 (.ofBits64 (.xor (.and (v# 7) (.word 0x8000000000000000#64))
       (.word 0xbff0000000000000#64))) (v# 0)) <|
     .unpack (names := ["s", "l"]) (rowKerIR T) <|
     -- [l, s, zs, z, r', r, …], then [c, y, l, s, zs, z, r', r, s, a, m, ax, ux, x]
     .let_ "y" (.note (.rem "y = s + l, c = the constant of the rounding test (row of the sign of x)")
       (.add64 (v# 1) (v# 0))) <|
     .let_ "c" (rwIR T (v# 5) 12) <|
     .ite rowAccIR (v# 1) (g.cold cold (v# 13)))
    (.note (.rem "outside the range, or rejected: the program of every mode")
      (g.cold cold (v# 3)))

/-- **The program is the model.** -/
theorem erfcRowIR_eval (T : List (BitVec 64)) (g : Fn1D) (cold : String) (x : Binary64) :
    (erfcRowIR T g cold).eval (.cons x .nil) = erfcRowF T g.run x := by
  unfold Exp.eval erfcRowIR erfcRowF
  rw [let_eval, let_eval, let_eval]
  refine ite_eval (P := (absW x - BitVec.ofNat 64 rcLo).toNat <
    (BitVec.ofNat 64 rcP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat) rfl ?_ rfl
  rw [let_eval, let_eval, let_eval, let_eval, let_eval, let_eval, unpack_eval]
  refine (congrArg (fun k => Exp.evalP rwPool _ (Env.pushT k _))
    (rowKerIR_eval T (rwZ (f64w (absW x).toNat)) (rcSg x * rwZ (f64w (absW x).toNat))
      (rwJ (f64w (absW x).toNat) <<< 4) (rcR x (rwJ (f64w (absW x).toNat) <<< 4)) _)).trans ?_
  change _ = if rowAcc (rowKer _ _ _) _ then ztY (rowKer _ _ _).1 (rowKer _ _ _).2 else _
  generalize rowKer (rowW T (rwJ (f64w (absW x).toNat) <<< 4) (rcR x (rwJ (f64w (absW x).toNat) <<< 4)))
    (rwZ (f64w (absW x).toNat)) (rcSg x * rwZ (f64w (absW x).toNat)) = k
  rw [let_eval, let_eval]
  exact ite_eval rfl rfl rfl

end Mathri.Erfc
