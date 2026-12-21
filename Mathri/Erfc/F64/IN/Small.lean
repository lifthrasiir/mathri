/-
The small path of the binary64 `erfc_in`, `2^-30 ≤ |x|` with `x < 7/16` or `-95/16 < x < 0`:
`erfc_cr`'s pair `(H, L)` (`Mathri.Erfc.c64Small`), then the test and the step toward zero of
`sin_in` (`Mathri.Sin.zStep`) with the width `2·e`, `e` the bound of `erfc_cr`'s test
(`Mathri.Erfc.csE`). `H + L` is within `2·e` of `erfc x`, which is at least `0.535`: the step
gives a strict truncation of `erfc x`, or NaN when its test fails (`csInZ_ok`). No axiom.
-/
module

public import Mathri.Erfc.F64.CR.SmallZiv
public import Mathri.Sin.F64.IN.Near
import Mathri.Erfc.F64.IN.Two

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats FloatLib.Numerics FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin (zStep zStep_ok)
open Mathri.Erf (wTiny64 wBig64 e64KerET e64KerL)
open Mathri.Erf.F64.Data (words)

set_option exponentiation.threshold 2000

/-- The width of the small path's test: twice `erfc_cr`'s bound. -/
noncomputable def csInE (x : Binary64) : Binary64 := csE .nearest x * d64 wTwo

/-- The small path's step: a truncation of `erfc x`, or NaN. -/
noncomputable def csInZ (x : Binary64) : Binary64 :=
  zStep (csInE x) (c64Small .nearest words x).1 (c64Small .nearest words x).2

/-- The small path's step, on the pair `q` of erf's kernel. -/
noncomputable def csInZP (q : Binary64 × Binary64) (x : Binary64) : Binary64 :=
  zStep (csInE x) (c64SmallP .nearest q).1 (c64SmallP .nearest q).2

set_option maxRecDepth 10000 in
/-- **The small path's step is a strict truncation of `erfc x`, or not finite**, for any pair `q`
with the bounds of erf's kernel (the FMA-free and the FMA kernel). -/
theorem csInZP_ok {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) (hx7 : val x < 7 / 16)
    {q : Binary64 × Binary64} (hq : Erf.PairOK (val x) q ∧ |val q.2| ≤ 1 / 2 ^ 11 ∧
      |val q.2| ≤ e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| ∧
      |val q.1 + val q.2 - erf (val x)| ≤
        e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x|) :
    ¬ Fin64 (csInZP q x) ∨ TruncOK (csInZP q x) (erfc (val x)) := by
  obtain ⟨fe, he0, heb, he1000, he59⟩ := csE_spec_le .nearest hx h1 h2
    ((abs_nonneg _).trans hq.2.2.2)
  obtain ⟨fH, fL, hT, hLb, hHb, hL0, hLk, hL11, hs0, hs2⟩ :=
    cs_pairP .nearest hx (A := ExecFloat.Binary.toNatBits x % 2 ^ 63) rfl h2 hx7 hq
  have hET0 : 0 ≤ e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| :=
    (abs_nonneg _).trans hq.2.2.2
  have hcs : 1 / 2 ^ 1000 ≤ val (csE .nearest x) := by
    have : (1 : ℝ) / 2 ^ 98 ≤ val (csE .nearest x) * (1 - 1 / 2 ^ 52) := by
      have : 0 ≤ e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| / 2 ^ 52 := by positivity
      have h5 := add_nonneg hET0 (add_nonneg this this)
      linarith only [heb, h5]
    linarith only [this, he0,
      show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 98 * (1 - 1 / 2 ^ 52) by norm_num]
  obtain ⟨fE, vE⟩ := mul_two_val fe hcs he1000
  unfold csInZP csInE
  generalize e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| = ET at *
  generalize e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| = Lk at *
  have hs' : 0 < erfc (val x) := by linarith only [hs0]
  refine zStep_ok (s := erfc (val x))
    (K := 187 / 100 * (ET + 1 / 2 ^ 100 + (1 / 2 ^ 52 * (1 / 2 ^ 49 + Lk) + 1 / 2 ^ 1074)))
    fH fL fE vE
    (by linarith only [he0, hcs, show (0 : ℝ) < 1 / 2 ^ 1000 by norm_num])
    (by linarith only [he59]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · positivity
  · linarith only [heb, hET0, hL0, he59, he0]
  · linarith only [heb, hET0, hL0, he0]
  · rw [abs_of_pos hs']
    have := mul_le_mul_of_nonneg_left hs0 (by positivity : (0 : ℝ) ≤ 187 / 100 *
      (ET + 1 / 2 ^ 100 + (1 / 2 ^ 52 * (1 / 2 ^ 49 + Lk) + 1 / 2 ^ 1074)))
    linarith only [hT, this, hET0, hL0]
  · rw [abs_of_pos hs']
    linarith only [hL11, hs0]
  · rw [abs_of_pos hs']
    linarith only [hs0, show (1 : ℝ) / 2 ^ 61 ≤ 5352 / 10000 by norm_num]
  · rw [abs_of_pos hs']
    linarith only [hs2, show (2 : ℝ) ≤ 2 ^ 62 by norm_num]

/-- **The small path's step is a strict truncation of `erfc x`, or not finite.** -/
theorem csInZ_ok {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) (hx7 : val x < 7 / 16) :
    ¬ Fin64 (csInZ x) ∨ TruncOK (csInZ x) (erfc (val x)) :=
  csInZP_ok hx h1 h2 hx7 (Erf.e64Ker_specLE .nearest hx h1 h2)

end Mathri.Erfc
