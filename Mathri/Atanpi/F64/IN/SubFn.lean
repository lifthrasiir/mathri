/-
The ends of `asinpi_in` for `4·2^-1074 ≤ |x| < 2^-1021`, where they are multiples of `2^-1074`, in front of the
slow path (`Mathri.Atanpi.subSlowF`). With `X = 2^600·x` and `B = ±2^-422` of the sign of `x`, whose last place is
`2^600·2^-1074`, `y = fma(c, X, B)` is `B` and the multiple `n` of that place nearest to `c·X`, `c = RN(1/π)`. What `y`
lacks of `B + X/π` lies between `r0 = fma(c', X, B - y)` and `r1 = fma(c, X, B - y)`, `c'` the binary64 below `c`;
if they have one sign, it is the side of `n` on which the other end is.
-/
module

public import Mathri.Atanpi.F64.AnyMode.RowTinyFn
public import Mathri.Atanpi.F64.IN.Const
public import Mathri.F64.EndsSIR
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats
open Mathri.Atanpi.F64.AnyMode.RowTiny (wC wC0 wS wB)

/-- `X`, `B` and `y`. -/
def subIX (x : Binary64) : Binary64 := x * d64 wS
def subIB (x : Binary64) : Binary64 := .ofNatBits (wB ||| (bits64 x &&& wSgn64)).toNat
def subIY (x : Binary64) : Binary64 := ExecFloat.Binary.fma (d64 wC) (subIX x) (subIB x)

/-- `c·X - (y - B)`. -/
def subIR (c : ℕ) (x : Binary64) : Binary64 := ExecFloat.Binary.fma (d64 c) (subIX x) (subIB x - subIY x)

/-- `r0` and `r1` have one sign, and are not zero. -/
def subIOK (x : Binary64) : Prop :=
  d64 0 < subIR wC0 x * subIR wC x

instance (x : Binary64) : Decidable (subIOK x) := by unfold subIOK; infer_instance

/-- The ends, or those of `slow`. -/
def subSlowF (slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x - 4#64).toNat < 0x001ffffffffffffc then
    if subIOK x then endsSF (.ofNatBits (bits64 (subIY x) - wB).toNat) (bits64 (subIR wC x)) else slow x
  else slow x

variable {Γ : List Ty}

/-- `subSlowF`. -/
def subSlowIR (S : {Γ : List Ty} → Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])) (e : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64]) :=
  .let_ "x" e (.ite (.note (.rem "|x| < 2^-1021: the ends are multiples of 2^-1074, the last place of B = +-2^-422 after") <|
      .note (.rem "a scaling by 2^600. y - B is the multiple nearest to X/pi, and the signs of r0 and r1, for the") <|
      .note (.rem "two neighbours of 1/pi, tell its side.") <|
      .ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 4#64)) (.word 0x001ffffffffffffc#64))
    -- [X, x], [B, X, x], [y, B, X, x], [d, y, B, X, x], [r0, d, y, B, X, x], [r1, r0, d, y, B, X, x]
    (.let_ "X" (.mul64 (v# 0) (.f64 wS))
    (.let_ "B" (.ofBits64 (.or (.word wB) (.and (.bits64 (v# 1)) (.word wSgn64))))
    (.let_ "y" (.fma64 (.f64 wC) (v# 1) (v# 0))
    (.let_ "d" (.sub64 (v# 1) (v# 0))
    (.let_ "r0" (.fma64 (.f64 wC0) (v# 3) (v# 0))
    (.let_ "r1" (.fma64 (.f64 wC) (v# 4) (v# 1))
    (.ite (.expect (.lt64 (.f64 0) (.mul64 (v# 1) (v# 0))) true)
      (.let_ "c" (.ofBits64 (.isub (.bits64 (v# 3)) (.word wB))) (.let_ "e" (.bits64 (v# 1)) endsSIR))
      (S (v# 6)))))))))
    (S (v# 0)))

theorem rest64_sub {S : {Γ : List Ty} → Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])}
    {s : Binary64 → Binary64 × Binary64} (h : Rest64 S s) : Rest64 (subSlowIR S) (subSlowF s) := by
  intro Γ e ρ x hx
  unfold subSlowIR subSlowF
  rw [a64let_eval, hx]
  by_cases hd : (absW x - 4#64).toNat < 0x001ffffffffffffc
  · rw [ite_eq_left hd]
    refine (a64ite_T _ (by exact decide_eq_true hd)).trans ?_
    rw [a64let_eval, a64let_eval, a64let_eval, a64let_eval, a64let_eval, a64let_eval]
    by_cases ht : subIOK x
    · rw [ite_eq_left ht]
      refine (a64ite_T _ (by exact decide_eq_true ht)).trans ?_
      rw [a64let_eval, a64let_eval]
      exact endsSIR_eval _ _ _
    · rw [ite_eq_right ht]
      refine (a64ite_F _ (by exact decide_eq_false ht)).trans ?_
      exact h _ _ _ rfl
  · rw [ite_eq_right hd]
    refine (a64ite_F _ (by exact decide_eq_false hd)).trans ?_
    exact h _ _ _ rfl

end Mathri.Atanpi
