/-
The obligations of the words of the binary64 `atan`/`asin`/`acos` fast path
(`Mathri.Atan.A64CRWords`): the coefficients near `(-1)^n/(2n+1)`, and the 512-entry
double-double table of `arctan t` on `t = 2^-8·(1 + k/64)`, `k = 1 … 448`, and `t = 1` at `k = 0`.
-/
module

public import Mathri.Atan.F64.CR.Fast
public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats

/-- The point of the `k`-th table entry: `2^(k/64)·(64 + k mod 64)/2^14` (`2^-8·(1 + i/64)` scaled
by octaves), and `1` for `k = 0`. -/
def a64T2 (k : ℕ) : ℚ := if k = 0 then 1 else 2 ^ (k / 64) * ((64 + k % 64 : ℕ) : ℚ) / 16384

/-- A coefficient word within `2^-55` of `c`. -/
def A64Coef (w : ℕ) (c : ℝ) : Prop := Fin64 (d64 w) ∧ |val (d64 w) - c| ≤ 1 / 2 ^ 55

/-- The obligations of the words (proved for the generated words by the kernel's checks). -/
structure A64CRInst (W : A64CRWords) : Prop where
  c3 : A64Coef W.wC3 (-1 / 3)
  c5 : A64Coef W.wC5 (1 / 5)
  c7 : A64Coef W.wC7 (-1 / 7)
  c9 : A64Coef W.wC9 (1 / 9)
  c11 : A64Coef W.wC11 (-1 / 11)
  lenH : W.Th.length = 512
  lenL : W.Tl.length = 512
  tab : ∀ k, k < 512 →
    Fin64 (d64 (W.Th.getD k 0).toNat) ∧ Fin64 (d64 (W.Tl.getD k 0).toNat) ∧
    0 < val (d64 (W.Th.getD k 0).toNat) ∧
    |val (d64 (W.Tl.getD k 0).toNat)| ≤ val (d64 (W.Th.getD k 0).toNat) / 2 ^ 52 ∧
    |val (d64 (W.Th.getD k 0).toNat) + val (d64 (W.Tl.getD k 0).toNat) - Real.arctan (a64T2 k)| ≤
      Real.arctan (a64T2 k) / 2 ^ 100

end Mathri.Atan
