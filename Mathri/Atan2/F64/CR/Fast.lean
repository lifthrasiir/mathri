/-
The fast path of the correctly rounded binary64 `atan2`, on the tail's `A ≤ B` (`B ∈ [1/2, 1)`,
`A/B ≥ 2^-55`), as a Lean model in binary64 arithmetic: the double-double quotient
`Q = A/B` (`Mathri.Atan.a64DivS`), the core `K2` of the binary64 `atan_cr`
(`Mathri.Atan.a64K2`), and `K`, `π/2 - K`, `π/2 + K` or `π - K` by `x > 0` and `inv`, as one
exact Fast2Sum (`a64Comb2Sub`, `a64Comb2Add`). Ziv's test (`Mathri.Atan.a64Sel`) then returns its
rounding, or the accurate path's answer.

`a2Fast_zin`: the double-double is what Ziv's test asks around `a2G xpos inv (arctan (A/B))`;
`a2TailCR_sel`: a property of the accurate path's answer and of `RN(a2G …)` holds of the tail.
-/
module

public import Mathri.Atan.F64.CR.FastSpecAtan
public import Mathri.Atan2.F64.Gen
import Mathri.Atan.F64.RedDivS
import Mathri.Atan.F64.SpecKer

@[expose] public section

namespace Mathri.Atan2

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (A64CRWords A64K2OK ZivIn a64DivS a64K2 a64Comb2Sub a64Comb2Add a64Sel wPI2h wPI2l
  wPIh wPIl)

set_option exponentiation.threshold 2000

/-- `K`, `π/2 - K`, `π/2 + K` or `π - K`, as double-doubles. -/
def a2Quad (k : Binary64 × Binary64) (xpos inv : Bool) : Binary64 × Binary64 :=
  if xpos then (if inv then a64Comb2Sub (d64 wPI2h) (d64 wPI2l) k else k)
  else (if inv then a64Comb2Add (d64 wPI2h) (d64 wPI2l) k else a64Comb2Sub (d64 wPIh) (d64 wPIl) k)

/-- The fast path's double-double on `A`, `B`. -/
def a2Fast (fm : Bool) (W : A64CRWords) (A B : Binary64) (xpos inv : Bool) : Binary64 × Binary64 :=
  let q := a64DivS fm A (d64 wZero64) B
  a2Quad (a64K2 W q.1 q.2) xpos inv

/-- **The tail** of the correctly rounded `atan2`: the fast path, or the accurate path `acc`. -/
def a2TailCR (fm : Bool) (W : A64CRWords) (acc : Binary64 → Binary64 → Bool → Bool → Binary64)
    (A B : Binary64) (xpos inv : Bool) : Binary64 :=
  a64Sel (a2Fast fm W A B xpos inv) (fun _ => acc A B xpos inv) A false

/-- **The fast path's double-double** is what Ziv's test asks around `a2G xpos inv (arctan Q)`. -/
theorem a2Fast_zin {W : A64CRWords} (hK : A64K2OK W) {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B)
    (hB1 : 1 / 2 ≤ val B) (hB2 : val B < 1) (hAB : val A ≤ val B) (hq : 1 / 2 ^ 55 ≤ val A / val B)
    (xpos inv : Bool) :
    ZivIn (a2Fast fm W A B xpos inv) (a2G xpos inv (Real.arctan (val A / val B))) := by
  have hB : 0 < val B := lt_of_lt_of_le (by norm_num) hB1
  have hA : 0 < val A := by
    have : 0 < val A / val B := lt_of_lt_of_le (by positivity) hq
    exact (div_pos_iff_of_pos_right hB).1 this
  obtain ⟨fz, vz⟩ := Mathri.F64.sp64_zero64
  obtain ⟨fqh, fql, hq0, hq1, hql, hQ⟩ := Mathri.Atan.a64DivS_spec67 (fm := fm) fA fz fB
    (by linarith only [hAB, hB2]) (by rw [vz]; simp; positivity) hB1 (by linarith only [hB2]) hq hAB
  rw [vz, add_zero] at hQ
  have hr : 0 < val A / val B := div_pos hA hB
  have k := Mathri.Atan.fk_ker hK fqh fql hq0 hq1 hql hr (by linarith only [hQ, hr])
  unfold a2Fast a2Quad a2G
  dsimp only
  have hp4 := Real.pi_le_four
  cases xpos <;> cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨f1, f2, h3, h4, h5, h6⟩ := Mathri.Atan.sp64_PI_ok
    exact Mathri.Atan.fk_zin_sub k f1 f2 h3 h4 h5 h6 (by linarith only [Real.pi_gt_three]) hp4
  · obtain ⟨f1, f2, h3, h4, h5, h6⟩ := Mathri.Atan.sp64_PI2_ok
    exact Mathri.Atan.fk_zin_add k f1 f2 h3 h4 h5 h6 Mathri.Atan.sp64_pi_ge
      (by linarith only [Real.pi_le_four])
  · exact Mathri.Atan.fk_zin_sum k
  · obtain ⟨f1, f2, h3, h4, h5, h6⟩ := Mathri.Atan.sp64_PI2_ok
    exact Mathri.Atan.fk_zin_sub k f1 f2 h3 h4 h5 h6 Mathri.Atan.sp64_pi_ge
      (by linarith only [Real.pi_le_four])

/-- **The tail**: a property of the accurate path's answer and of every finite binary64 of value
`RN(a2G xpos inv (arctan (A/B)))` holds of `a2TailCR`. -/
private theorem a2TailCR_sel {W : A64CRWords} (hK : A64K2OK W)
    {acc : Binary64 → Binary64 → Bool → Bool → Binary64} {A B : Binary64} (fA : Fin64 A)
    (fB : Fin64 B) (hB1 : 1 / 2 ≤ val B) (hB2 : val B < 1) (hAB : val A ≤ val B)
    (hq : 1 / 2 ^ 55 ≤ val A / val B) (xpos inv : Bool) {P : Binary64 → Prop}
    (hacc : P (acc A B xpos inv))
    (hf : ∀ z : Binary64, Fin64 z →
      val z = Model.roundAt fmt (a2G xpos inv (Real.arctan (val A / val B))) → P z) :
    P (a2TailCR fm W acc A B xpos inv) :=
  Mathri.Atan.fk_sel (sgn := false) (a2Fast_zin hK fA fB hB1 hB2 hAB hq xpos inv) hacc
    (fun z fz vz => hf z fz vz)

end Mathri.Atan2
