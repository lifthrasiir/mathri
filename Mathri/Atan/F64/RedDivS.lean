/-
The double-double quotient `divS(sh, sl, a) ≈ (sh + sl)/a` of the binary64 `atan_p0`, `asin_p0`
and `acos_p0`, without FMA:

    qh = sh/a,  (p, e) = prod(qh, a),  ql = (((sh - p) - e) + sl)/a

`sh - p` is exact (Sterbenz) and `p + e` is `qh·a` within `2^-73`, so `qh + ql` is `(sh + sl)/a`
within about `2^-70` relative (stated `2^-67`).
-/
module

public import Mathri.Atan.F64.RedEFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The arithmetic of `divS`, on reals: `A·Q ≈ S`, `P + E ≈ Q·A`, `D2 ≈ S - P - E`,
`D3 ≈ D2 + L`, `A·QL ≈ D3`. -/
private theorem divS_real {A S L Q P E D2 D3 QL : ℝ} (hA0 : 1 / 2 ≤ A) (_hA1 : A ≤ 2 ^ 54)
    (hS0 : A / 2 ^ 55 ≤ S) (hL : |L| ≤ S / 2 ^ 51)
    (hQ : |A * Q - S| ≤ S / 2 ^ 53 + A / 2 ^ 200) (_hQ0 : 0 ≤ Q)
    (hP : |Q * A - P| ≤ 1 / 2 ^ 23 * (Q * A))
    (hE : |E - (Q * A - P)| ≤ 1 / 2 ^ 73 * (Q * A) + 1 / 2 ^ 190)
    (hD2 : |D2 - (S - P - E)| ≤ |S - P - E| / 2 ^ 53 + 1 / 2 ^ 200)
    (hD3 : |D3 - (D2 + L)| ≤ |D2 + L| / 2 ^ 53 + 1 / 2 ^ 200)
    (hQL : |A * QL - D3| ≤ |D3| / 2 ^ 53 + A / 2 ^ 200) :
    |S - P - E| ≤ S / 2 ^ 53 + S / 2 ^ 70 ∧ |D2 + L| ≤ S / 2 ^ 50 ∧ |D3| ≤ S / 2 ^ 49 ∧
    A * |QL| ≤ A * (Q / 2 ^ 50) ∧ |A * Q + A * QL - (S + L)| ≤ (S + L) / 2 ^ 67 := by
  have q := abs_le.1 hQ
  have p := abs_le.1 hP
  have e := abs_le.1 hE
  have l := abs_le.1 hL
  have b1 : |S - P - E| ≤ S / 2 ^ 53 + S / 2 ^ 70 := abs_le.2 ⟨by linarith only [q, p, e, hS0, hA0],
    by linarith only [q, p, e, hS0, hA0]⟩
  have d2 := abs_le.1 hD2
  have b1' := abs_le.1 b1
  have b2 : |D2 + L| ≤ S / 2 ^ 50 := abs_le.2 ⟨by linarith only [d2, b1, b1', l, hS0, hA0],
    by linarith only [d2, b1, b1', l, hS0, hA0]⟩
  have d3 := abs_le.1 hD3
  have b2' := abs_le.1 b2
  have b3 : |D3| ≤ S / 2 ^ 49 := abs_le.2 ⟨by linarith only [d3, b2, b2', hS0, hA0],
    by linarith only [d3, b2, b2', hS0, hA0]⟩
  -- a tighter bound on `D3` for `|QL|`
  have b3t : |D3| ≤ 6 * S / 2 ^ 53 := abs_le.2 ⟨by linarith only [d3, b2, d2, b1, b1', l, hS0, hA0],
    by linarith only [d3, b2, d2, b1, b1', l, hS0, hA0]⟩
  have ql := abs_le.1 hQL
  have hAQL : A * |QL| = |A * QL| := by
    rw [abs_mul, abs_of_pos (by linarith only [hA0] : (0 : ℝ) < A)]
  have tri := abs_sub_abs_le_abs_sub (A * QL) D3
  refine ⟨b1, b2, b3, ?_, abs_le.2 ⟨?_, ?_⟩⟩
  · rw [hAQL]
    linarith only [tri, hQL, b3t, b3, q, hS0, hA0]
  · linarith only [ql, b3, d3, b2, d2, b1, q, p, e, l, hS0, hA0]
  · linarith only [ql, b3, d3, b2, d2, b1, q, p, e, l, hS0, hA0]

set_option maxRecDepth 4000 in
theorem a64DivS_spec67 {sh sl a : Binary64} (fsh : Fin64 sh) (fsl : Fin64 sl) (fa : Fin64 a)
    (hsh1 : val sh ≤ 1) (hsl : |val sl| ≤ val sh / 2 ^ 51) (ha0 : 1 / 2 ≤ val a)
    (ha1 : val a ≤ 2 ^ 54) (hq0 : 1 / 2 ^ 55 ≤ val sh / val a) (hle : val sh ≤ val a) :
    Fin64 (a64DivS fm sh sl a).1 ∧ Fin64 (a64DivS fm sh sl a).2 ∧
    1 / 2 ^ 56 ≤ val (a64DivS fm sh sl a).1 ∧ val (a64DivS fm sh sl a).1 ≤ 1 ∧
    |val (a64DivS fm sh sl a).2| ≤ val (a64DivS fm sh sl a).1 / 2 ^ 50 ∧
    |val (a64DivS fm sh sl a).1 + val (a64DivS fm sh sl a).2 - (val sh + val sl) / val a| ≤
      (val sh + val sl) / val a / 2 ^ 67 := by
  have hA : 0 < val a := by linarith only [ha0]
  have hS0 : val a / 2 ^ 55 ≤ val sh := by
    rw [le_div_iff₀ hA] at hq0; linarith only [hq0]
  have hsp : 0 < val sh := by linarith only [hS0, hA]
  have hr1 : val sh / val a ≤ 1 := (div_le_one hA).2 hle
  have hr0 : 0 < val sh / val a := div_pos hsp hA
  obtain ⟨fq, vq⟩ := div_ok fsh fa hA.ne' (by rw [abs_of_pos hr0]; linarith only [hr1])
  simp only [a64DivS]
  generalize sh / a = qh at fq vq ⊢
  have hq56 : 1 / 2 ^ 56 ≤ val qh := by
    rw [vq]; exact rn_ge (onGrid_pow 56 (by norm_num)) (by linarith only [hq0])
  have hq1 : val qh ≤ 1 := by rw [vq]; exact rn_le onGrid_one hr1
  have hQ := div_rn_mul (x := val sh) hA
  rw [← vq, abs_of_pos hsp] at hQ
  have hqp : 0 < val qh := by linarith only [hq56]
  obtain ⟨fp, fe, hP, hE⟩ := prodF_spec fm fq fa
    (by rw [abs_of_pos hqp]; linarith only [hq56]) (by rw [abs_of_pos hqp]; linarith only [hq1])
    (Or.inr (by rw [abs_of_pos hA]; linarith only [ha0])) (by rw [abs_of_pos hA]; linarith only [ha1])
  rw [abs_of_pos hqp, abs_of_pos hA] at hP hE
  generalize (a64ProdF fm qh a).2 = e at fe hP hE ⊢
  generalize (a64ProdF fm qh a).1 = p at fp hP hE ⊢
  have hP' := abs_le.1 hP
  have hQ' := abs_le.1 hQ
  have hQA : val qh * val a ≤ 3 / 2 * val sh := by linarith only [hQ', hS0, hA]
  obtain ⟨f1, v1⟩ := sub_sterb fsh fp (by linarith only [hP', hQ', hS0, hA])
    (by linarith only [hP', hQ', hQA]) (by linarith only [hsh1])
  have hE' := abs_le.1 hE
  obtain ⟨f2, v2⟩ := sub_ok f1 fe (by
    rw [v1]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hP', hE', hQA, hsh1, hsp])
  have hD2 := rn_err (val sh - val p - val e)
  rw [show val sh - val p - val e = val (sh - p) - val e by rw [v1], ← v2] at hD2
  rw [v1] at hD2
  have hsl' := abs_le.1 hsl
  have hD2' := abs_le.1 hD2
  have hQA0 : 0 ≤ val qh * val a := (mul_pos hqp hA).le
  have b1 : |val sh - val p - val e| ≤ 2 := abs_le.2 ⟨by linarith only [hP', hE', hQA, hsh1, hsp],
    by linarith only [hP', hE', hQA0, hsh1, hsp]⟩
  have b1' := abs_le.1 b1
  obtain ⟨f3, v3⟩ := add_ok f2 fsl (by
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hD2', b1, b1', hsl', hsh1, hsp])
  have hD3 := rn_err (val (sh - p - e) + val sl)
  rw [← v3] at hD3
  have hD3a := rn_abs (val (sh - p - e) + val sl)
  rw [← v3] at hD3a
  have b2 : |val (sh - p - e) + val sl| ≤ 4 := abs_le.2 ⟨by linarith only [hD2', b1, b1', hsl', hsh1, hsp],
    by linarith only [hD2', b1, b1', hsl', hsh1, hsp]⟩
  obtain ⟨f4, v4⟩ := div_ok f3 fa hA.ne' (by
    rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]; linarith only [hD3a, b2, ha0])
  have hQL := div_rn_mul (x := val (sh - p - e + sl)) hA
  rw [← v4] at hQL
  obtain ⟨-, -, -, hql, herr⟩ := divS_real ha0 ha1 hS0 hsl hQ hqp.le hP hE hD2 hD3 hQL
  refine ⟨fq, f4, hq56, hq1, le_of_mul_le_mul_left hql hA, ?_⟩
  have ee : val qh + val ((sh - p - e + sl) / a) - (val sh + val sl) / val a =
      (val a * val qh + val a * val ((sh - p - e + sl) / a) - (val sh + val sl)) / val a := by
    field_simp
  rw [ee, abs_div, abs_of_pos hA, div_right_comm]
  exact div_le_div_of_nonneg_right herr hA.le

/-- `a64DivS_spec67` with the bound `2^-65` of the `p0` programs. -/
theorem a64DivS_spec {sh sl a : Binary64} (fsh : Fin64 sh) (fsl : Fin64 sl) (fa : Fin64 a)
    (hsh1 : val sh ≤ 1) (hsl : |val sl| ≤ val sh / 2 ^ 51) (ha0 : 1 / 2 ≤ val a)
    (ha1 : val a ≤ 2 ^ 54) (hq0 : 1 / 2 ^ 55 ≤ val sh / val a) (hle : val sh ≤ val a) :
    Fin64 (a64DivS fm sh sl a).1 ∧ Fin64 (a64DivS fm sh sl a).2 ∧
    1 / 2 ^ 56 ≤ val (a64DivS fm sh sl a).1 ∧ val (a64DivS fm sh sl a).1 ≤ 1 ∧
    |val (a64DivS fm sh sl a).2| ≤ val (a64DivS fm sh sl a).1 / 2 ^ 50 ∧
    |val (a64DivS fm sh sl a).1 + val (a64DivS fm sh sl a).2 - (val sh + val sl) / val a| ≤
      (val sh + val sl) / val a / 2 ^ 65 := by
  obtain ⟨h1, h2, h3, h4, h5, he⟩ := a64DivS_spec67 (fm := fm) fsh fsl fa hsh1 hsl ha0 ha1 hq0 hle
  exact ⟨h1, h2, h3, h4, h5, a64_le65 he⟩

end Mathri.Atan
