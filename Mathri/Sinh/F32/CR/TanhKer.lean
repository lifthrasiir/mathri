/-
The kernels of `mathri_tanhf_cr` on a table of polynomials (docs/exptab.md), in any rounding mode:

* `2^-5 ≤ |x| < 8` (`cellF`): the row `a` of eight coefficients is the top of the word of `|x|`, the
  centre `c` of its cell is that word with `0x40000` for its low 19 bits, `r = |x| - c` is exact in
  binary32, and

      r2 = r·r;  r4 = r2·r2
      y = fma(r4, fma(r2, fma(r, a7, a6), fma(r, a5, a4)), fma(r2, fma(r, a3, a2), fma(r, a1, a0)))

  with the sign of `x` put on `y` (`Mathri.Sinh.Tanh.cellF_spec`).

* `2^-12 ≤ |x| < 2^-5` (`smallF`): `x + x·x²·(t0 + … + t4·x^8)` (`Mathri.Sinh.Tanh.smallF_spec`).
-/
module

public import Mathri.Exp2.F32.CR.TabM
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh.Tanh

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The programs -/

/-- The coefficient `i` of the row whose first entry is `a`. -/
noncomputable def cfT (T : List (BitVec 64)) (a i : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD ((a + i).toNat % T.length) 0).toNat

/-- Estrin's scheme for the eight coefficients. -/
noncomputable def est8F (m : Mode) (a0 a1 a2 a3 a4 a5 a6 a7 r : Binary64) : Binary64 :=
  let r2 := mul64M m r r
  fma64M m (mul64M m r2 r2)
    (fma64M m r2 (fma64M m r a7 a6) (fma64M m r a5 a4))
    (fma64M m r2 (fma64M m r a3 a2) (fma64M m r a1 a0))

def cfIR {Γ : List Ty} (T : List (BitVec 64)) (a : Exp Γ .u32) (i : BitVec 32) : Exp Γ .f64 :=
  .ofBits64 (.table "" T (.iadd a (.word i)))

/-- The MathriIR of the scheme, the row's first entry in `v# 0` and `r` in `v# 1`. -/
def est8IR {Γ : List Ty} (T : List (BitVec 64)) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "Degree-7 polynomial in r by Estrin's scheme, with the eight coefficients of the \
      row.") <|
    .let_ "r2" (.mul64 (v# 1) (v# 1))
    (.fma64 (.mul64 (v# 0) (v# 0))
      (.fma64 (v# 0) (.fma64 (v# 2) (cfIR T (v# 1) 7) (cfIR T (v# 1) 6))
        (.fma64 (v# 2) (cfIR T (v# 1) 5) (cfIR T (v# 1) 4)))
      (.fma64 (v# 0) (.fma64 (v# 2) (cfIR T (v# 1) 3) (cfIR T (v# 1) 2))
        (.fma64 (v# 2) (cfIR T (v# 1) 1) (cfIR T (v# 1) 0))))

/-- The word of `|x|`. -/
def axW (x : Binary32) : BitVec 32 := bits32 x &&& 0x7fffffff#32

/-- The first entry of the row, the centre of the cell and `|x| - c`. -/
def rowW (ax : BitVec 32) : BitVec 32 := (ax - 0x3d000000#32) >>> 19 <<< 3
def midW (ax : BitVec 32) : BitVec 32 := (ax &&& 0xfff80000#32) + 0x40000#32
noncomputable def cellR (m : Mode) (ax : BitVec 32) : Binary32 :=
  ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits ax.toNat) (ExecFloat.Binary.ofNatBits (midW ax).toNat) m

/-- The kernel on the cells. -/
noncomputable def cellF (T : List (BitVec 64)) (m : Mode) (x : Binary32) : Binary64 :=
  let a := rowW (axW x)
  a64Sgn (est8F m (cfT T a 0) (cfT T a 1) (cfT T a 2) (cfT T a 3) (cfT T a 4) (cfT T a 5) (cfT T a 6)
    (cfT T a 7) (extM m (cellR m (axW x)))) (extM m x)

/-- Its MathriIR, in the context `[ux, x]`. -/
def cellIR (T : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  .note (.rem "tanh |x| for 2^-5 <= |x| < 8: a polynomial on each cell, 16 cells per binade.") <|
    .let_ "ax" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  (.note (.rem "c is the centre of the cell of |x|; r = |x| - c is exact.") <|
    .let_ "r" (.ext (.sub (.ofBits (v# 0)) (.ofBits (.iadd (.and (v# 0) (.word 0xfff80000#32)) (.word 0x40000#32)))))
  (.note (.rem "The index of the row's first coefficient, from the top bits of |x|.") <|
    .let_ "row" (.shl (.shr (.isub (v# 1) (.word 0x3d000000#32)) 19) 3)
    (.note (.rem "\nPut the sign of x on the polynomial's value.")
      (.ofBits64 (.xor (.bits64 (est8IR T)) (.and (.bits64 (.ext (v# 4))) (.word 0x8000000000000000#64)))))))

theorem cellIR_evalM (T : List (BitVec 64)) (m : Mode) (ux : BitVec 32) (x : Binary32) :
    (cellIR T).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      cellF T m x := (rfl)

/-- `(tanh x/x - 1)/x²` in `x²`. -/
def wT0 : ℕ := 0xbfd5555555555555
def wT1 : ℕ := 0x3fc1111111111106
def wT2 : ℕ := 0xbfaba1ba1b9bfc28
def wT3 : ℕ := 0x3f9664f4078a1555
def wT4 : ℕ := 0xbf82224b060f1c2b

/-- The kernel below the cells. -/
noncomputable def smallF (m : Mode) (x : Binary32) : Binary64 :=
  let z := extM m x
  let z2 := mul64M m z z
  fma64M m (mul64M m z z2)
    (fma64M m z2 (fma64M m (mul64M m z2 z2) (fma64M m z2 (f64w wT4) (f64w wT3))
      (fma64M m z2 (f64w wT2) (f64w wT1))) (f64w wT0)) z

def smallIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "tanh x = x + x^3*P(x^2), for 2^-12 <= |x| < 2^-5.") <| .let_ "z" (.ext (v# 1))
  (.let_ "z2" (.mul64 (v# 0) (v# 0))
    (.fma64 (.mul64 (v# 1) (v# 0))
      (.fma64 (v# 0) (.fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (v# 0) (.f64 wT4) (.f64 wT3))
        (.fma64 (v# 0) (.f64 wT2) (.f64 wT1))) (.f64 wT0)) (v# 1)))

theorem smallIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    smallIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      smallF m x := (rfl)

end Mathri.Sinh.Tanh
