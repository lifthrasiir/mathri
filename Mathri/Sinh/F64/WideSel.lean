/-
The kernel of `sinh` and `cosh` on `|x| ≤ 620` with FMA (`f = true`, `Mathri.Sinh.wideKerIR`) or without
(`Mathri.Sinh.wideKerNIR`), so that the programs around it and their proofs are written once.
-/
module

public import Mathri.Sinh.F64.NoFma.Wide
import Mathri.Sinh.F64.Wide

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats

/-- `h` for `sinh`. -/
def wSh (f : Bool) (T : List (BitVec 64)) (a : Binary64) : Binary64 := if f then quickSh T a else nfSh T a
/-- `h` for `cosh`. -/
def wHS (f : Bool) (T : List (BitVec 64)) (a : Binary64) : Binary64 := if f then quickHS T a else nfHS T a
/-- `l` for `sinh`. -/
def wSl (f : Bool) (T : List (BitVec 64)) (a : Binary64) : Binary64 := if f then wideSl T a else nfSl T a
/-- `l` for `cosh`. -/
def wCl (f : Bool) (T : List (BitVec 64)) (a : Binary64) : Binary64 := if f then wideCl T a else nfCl T a

/-- The kernel. -/
def wKerIR (f sinh : Bool) (T : List (BitVec 64)) {τ : Ty} (k : Exp WideCtx τ) : Exp [.f64, .f64] τ :=
  if f then wideKerIR sinh T k else wideKerNIR sinh T k

/-- The share of `S` that the interval test of `sinh` takes for the error: `0x1.64p-61`, `0x1.ap-61`. -/
def wGW (f : Bool) : Nat := if f then wQuickG else 0x3c2a000000000000

/-- Its error, in units of `2^-63·cosh a`. -/
noncomputable def wErr (f : Bool) : ℝ := if f then 483 / 100 else 556 / 100

theorem wErr_le (f : Bool) : wErr f ≤ 556 / 100 := by cases f <;> norm_num [wErr]

theorem wErr_mul (f : Bool) (X : ℝ) :
    wErr f / 2 ^ 63 * Real.cosh X ≤ 556 / 100 / 2 ^ 63 * Real.cosh X :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (wErr_le f) (by positivity)) (Real.cosh_pos X).le

theorem wSinhV (f : Bool) {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {a : Binary64} (ha : Fin64 a) (h0 : 0 ≤ val a) (hxa : val a ≤ 620) :
    Fin64 (wSh f T a) ∧ Fin64 (wSl f T a) ∧ |val (wSh f T a)| ≤ 1001 / 1000 * Real.cosh (val a) ∧
      |val (wSl f T a)| ≤ 70 / 10 ^ 5 * Real.cosh (val a) ∧
      |val (wSh f T a) + val (wSl f T a) - Real.sinh (val a)| ≤ wErr f / 2 ^ 63 * Real.cosh (val a) := by
  cases f with
  | true =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := wideSinhV hT hs ha h0 hxa
    exact ⟨a1, a2, a3, a4.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.cosh_pos _).le), a5⟩
  | false => exact nfSinhV hT hs ha h0 hxa

theorem wCoshV (f : Bool) {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {a : Binary64} (ha : Fin64 a) (h0 : 0 ≤ val a) (hxa : val a ≤ 620) :
    Fin64 (wHS f T a) ∧ Fin64 (wCl f T a) ∧ |val (wHS f T a)| ≤ 1001 / 1000 * Real.cosh (val a) ∧
      |val (wCl f T a)| ≤ 70 / 10 ^ 5 * Real.cosh (val a) ∧
      |val (wHS f T a) + val (wCl f T a) - Real.cosh (val a)| ≤ wErr f / 2 ^ 63 * Real.cosh (val a) := by
  cases f with
  | true =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := wideCoshV hT hs ha h0 hxa
    exact ⟨a1, a2, a3, a4.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.cosh_pos _).le), a5⟩
  | false => exact nfCoshV hT hs ha h0 hxa

end Mathri.Sinh
