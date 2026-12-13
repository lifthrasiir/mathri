/-
The double-double quotient `divA(a, sh, sl) ≈ a/(sh + sl)` of the binary64 `atan_p0`, `asin_p0`
and `acos_p0`, without FMA:

    qh = a/sh,  (p, e) = prod(qh, sh),  ql = (((a - p) - e) - qh·sl)/sh

`a - p` is exact (Sterbenz) and `p + e` is `qh·sh` within `2^-73`, so `qh + ql` is `a/(sh + sl)`
within about `2^-70` relative (stated `2^-67`).
-/
module

public import Mathri.Atan.F64.RedEFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The arithmetic of `divA`, on reals: `S·Q ≈ A`, `P + E ≈ Q·S`, `D2 ≈ A - P - E`,
`M ≈ Q·L`, `D3 ≈ D2 - M`, `S·QL ≈ D3`. -/
private theorem divA_real {A S L Q P E D2 M D3 QL : ℝ} (hA0 : 1 / 2 ^ 56 ≤ A)
    (hS0 : 1 / 2 ≤ S) (hS1 : S ≤ 1) (hL : |L| ≤ S / 2 ^ 51) (hQ0 : 0 ≤ Q)
    (hQ : |S * Q - A| ≤ A / 2 ^ 53 + S / 2 ^ 200)
    (hP : |Q * S - P| ≤ 1 / 2 ^ 23 * (Q * S))
    (hE : |E - (Q * S - P)| ≤ 1 / 2 ^ 73 * (Q * S) + 1 / 2 ^ 190)
    (hD2 : |D2 - (A - P - E)| ≤ |A - P - E| / 2 ^ 53 + 1 / 2 ^ 200)
    (hM : |M - Q * L| ≤ |Q * L| / 2 ^ 53 + 1 / 2 ^ 200)
    (hD3 : |D3 - (D2 - M)| ≤ |D2 - M| / 2 ^ 53 + 1 / 2 ^ 200)
    (hQL : |S * QL - D3| ≤ |D3| / 2 ^ 53 + S / 2 ^ 200) :
    |QL| ≤ Q / 2 ^ 50 ∧ |(Q + QL) * (S + L) - A| ≤ A / 2 ^ 67 := by
  have hS : 0 < S := by linarith only [hS0]
  have hQL0 : |Q * L| ≤ Q * (S / 2 ^ 51) := by
    rw [abs_mul, abs_of_nonneg hQ0]; exact mul_le_mul_of_nonneg_left hL hQ0
  have q := abs_le.1 hQ
  have p := abs_le.1 hP
  have e := abs_le.1 hE
  have b1 : |A - P - E| ≤ A / 2 ^ 53 + A / 2 ^ 70 := abs_le.2 ⟨by linarith only [q, p, e, hA0, hS1],
    by linarith only [q, p, e, hA0, hS1]⟩
  have b1' := abs_le.1 b1
  have d2 := abs_le.1 hD2
  have m := abs_le.1 hM
  have m0 := abs_le.1 hQL0
  have b2 : |D2 - M| ≤ 6 * A / 2 ^ 53 := abs_le.2 ⟨by linarith only [b1, b1', d2, m, m0, hQL0, q, hA0, hS1],
    by linarith only [b1, b1', d2, m, m0, hQL0, q, hA0, hS1]⟩
  have d3 := abs_le.1 hD3
  have b3 : |D3| ≤ 7 * A / 2 ^ 53 := abs_le.2 ⟨by linarith only [b2, abs_le.1 b2, d3, hA0],
    by linarith only [b2, abs_le.1 b2, d3, hA0]⟩
  have tri := abs_sub_abs_le_abs_sub (S * QL) D3
  have hql1 : S * |QL| ≤ S * (Q / 2 ^ 50) := by
    rw [← abs_of_pos hS, ← abs_mul, abs_of_pos hS]
    linarith only [tri, hQL, b3, q, hA0, hS1]
  have hql := le_of_mul_le_mul_left hql1 hS
  have hX : |QL * L| ≤ Q / 2 ^ 50 * (S / 2 ^ 51) := by
    rw [abs_mul]; exact mul_le_mul hql hL (abs_nonneg _) (by positivity)
  have ql := abs_le.1 hQL
  have x := abs_le.1 hX
  refine ⟨hql, ?_⟩
  rw [show (Q + QL) * (S + L) - A = Q * S + S * QL + Q * L + QL * L - A by ring]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith only [q, e, d2, m, d3, ql, x, b1, b2, b3, hQL0, hA0, hS1]
  · linarith only [q, e, d2, m, d3, ql, x, b1, b2, b3, hQL0, hA0, hS1]

theorem a64DivA_spec67 {a sh sl : Binary64} (fa : Fin64 a) (fsh : Fin64 sh) (fsl : Fin64 sl)
    (ha0 : 1 / 2 ^ 56 ≤ val a) (hle : val a ≤ val sh) (hsh0 : 1 / 2 ≤ val sh) (hsh1 : val sh ≤ 1)
    (hsl : |val sl| ≤ val sh / 2 ^ 51) :
    Fin64 (a64DivA fm a sh sl).1 ∧ Fin64 (a64DivA fm a sh sl).2 ∧
    1 / 2 ^ 56 ≤ val (a64DivA fm a sh sl).1 ∧ val (a64DivA fm a sh sl).1 ≤ 1 ∧
    |val (a64DivA fm a sh sl).2| ≤ val (a64DivA fm a sh sl).1 / 2 ^ 50 ∧
    |val (a64DivA fm a sh sl).1 + val (a64DivA fm a sh sl).2 - val a / (val sh + val sl)| ≤
      val a / (val sh + val sl) / 2 ^ 67 := by
  have hS : 0 < val sh := by linarith only [hsh0]
  have hA : 0 < val a := by linarith only [ha0]
  have hr1 : val a / val sh ≤ 1 := (div_le_one hS).2 hle
  have hr0 : val a ≤ val a / val sh :=
    (le_div_iff₀ hS).2 (mul_le_of_le_one_right hA.le hsh1)
  obtain ⟨fq, vq⟩ := div_ok fa fsh hS.ne' (by
    rw [abs_of_pos (div_pos hA hS)]; linarith only [hr1])
  simp only [a64DivA]
  generalize a / sh = qh at fq vq ⊢
  have hq56 : 1 / 2 ^ 56 ≤ val qh := by
    rw [vq]; exact rn_ge (onGrid_pow 56 (by norm_num)) (by linarith only [hr0, ha0])
  have hq1 : val qh ≤ 1 := by rw [vq]; exact rn_le onGrid_one hr1
  have hQ := div_rn_mul (x := val a) hS
  rw [← vq, abs_of_pos hA] at hQ
  have hqp : 0 < val qh := by linarith only [hq56]
  obtain ⟨fp, fe, hP, hE⟩ := prodF_spec fm fq fsh
    (by rw [abs_of_pos hqp]; linarith only [hq56]) (by rw [abs_of_pos hqp]; linarith only [hq1])
    (Or.inr (by rw [abs_of_pos hS]; linarith only [hsh0]))
    (by rw [abs_of_pos hS]; linarith only [hsh1])
  rw [abs_of_pos hqp, abs_of_pos hS] at hP hE
  generalize (a64ProdF fm qh sh).2 = e at fe hP hE ⊢
  generalize (a64ProdF fm qh sh).1 = p at fp hP hE ⊢
  have hP' := abs_le.1 hP
  have hQ' := abs_le.1 hQ
  have hQS0 : 0 ≤ val qh * val sh := (mul_pos hqp hS).le
  have hQS : val qh * val sh ≤ 3 / 2 * val a := by linarith only [hQ', ha0, hsh1]
  obtain ⟨f1, v1⟩ := sub_sterb fa fp (by linarith only [hP', hQ', ha0, hsh1])
    (by linarith only [hP', hQS]) (by linarith only [hle, hsh1])
  have hE' := abs_le.1 hE
  obtain ⟨f2, v2⟩ := sub_ok f1 fe (by
    rw [v1]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hP', hE', hQS, hQS0, hle, hsh1, hA])
  have hD2 := rn_err (val a - val p - val e)
  rw [show val a - val p - val e = val (a - p) - val e by rw [v1], ← v2] at hD2
  rw [v1] at hD2
  have hD2' := abs_le.1 hD2
  have b1 : |val a - val p - val e| ≤ 2 := abs_le.2 ⟨by linarith only [hP', hE', hQS, hle, hsh1, hA],
    by linarith only [hP', hE', hQS0, hle, hsh1, hA]⟩
  have b1' := abs_le.1 b1
  have hQL0 : |val qh * val sl| ≤ 1 := by
    rw [abs_mul, abs_of_pos hqp]
    calc val qh * |val sl| ≤ 1 * 1 :=
          mul_le_mul hq1 (by linarith only [hsl, hsh1]) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨fm, vm⟩ := mul_ok fq fsl (by linarith only [hQL0])
  have hM := rn_err (val qh * val sl)
  rw [← vm] at hM
  have hM' := abs_le.1 hM
  have hQL0' := abs_le.1 hQL0
  have b2 : |val (a - p - e) - val (qh * sl)| ≤ 4 := abs_le.2 ⟨by
    linarith only [hD2', b1, b1', hM', hQL0, hQL0'], by linarith only [hD2', b1, b1', hM', hQL0, hQL0']⟩
  obtain ⟨f3, v3⟩ := sub_ok f2 fm (by linarith only [b2])
  have hD3 := rn_err (val (a - p - e) - val (qh * sl))
  rw [← v3] at hD3
  have hD3a := rn_abs (val (a - p - e) - val (qh * sl))
  rw [← v3] at hD3a
  obtain ⟨f4, v4⟩ := div_ok f3 fsh hS.ne' (by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]; linarith only [hD3a, b2, hsh0])
  have hQL := div_rn_mul (x := val (a - p - e - qh * sl)) hS
  rw [← v4] at hQL
  obtain ⟨hql, herr⟩ := divA_real ha0 hsh0 hsh1 hsl hqp.le hQ hP hE hD2 hM hD3 hQL
  refine ⟨fq, f4, hq56, hq1, hql, ?_⟩
  have hsl' := abs_le.1 hsl
  have hSL : 0 < val sh + val sl := by linarith only [hsl', hS]
  have ee : val qh + val ((a - p - e - qh * sl) / sh) - val a / (val sh + val sl) =
      ((val qh + val ((a - p - e - qh * sl) / sh)) * (val sh + val sl) - val a) /
        (val sh + val sl) := by
    field_simp
  rw [ee, abs_div, abs_of_pos hSL, div_right_comm]
  exact div_le_div_of_nonneg_right herr hSL.le

/-- `a64DivA_spec67` with the bound `2^-65` of the `p0` programs. -/
theorem a64DivA_spec {a sh sl : Binary64} (fa : Fin64 a) (fsh : Fin64 sh) (fsl : Fin64 sl)
    (ha0 : 1 / 2 ^ 56 ≤ val a) (hle : val a ≤ val sh) (hsh0 : 1 / 2 ≤ val sh) (hsh1 : val sh ≤ 1)
    (hsl : |val sl| ≤ val sh / 2 ^ 51) :
    Fin64 (a64DivA fm a sh sl).1 ∧ Fin64 (a64DivA fm a sh sl).2 ∧
    1 / 2 ^ 56 ≤ val (a64DivA fm a sh sl).1 ∧ val (a64DivA fm a sh sl).1 ≤ 1 ∧
    |val (a64DivA fm a sh sl).2| ≤ val (a64DivA fm a sh sl).1 / 2 ^ 50 ∧
    |val (a64DivA fm a sh sl).1 + val (a64DivA fm a sh sl).2 - val a / (val sh + val sl)| ≤
      val a / (val sh + val sl) / 2 ^ 65 := by
  obtain ⟨h1, h2, h3, h4, h5, he⟩ := a64DivA_spec67 (fm := fm) fa fsh fsl ha0 hle hsh0 hsh1 hsl
  exact ⟨h1, h2, h3, h4, h5, a64_le65 he⟩

end Mathri.Atan
