/-
The Taylor branch of the binary64 `atan` core as a binary64 program (`Mathri.Atan.a64KerT`):
the error on real numbers (`a64T_real`), then every operation finite and within `u·|exact| + η`
(`a64KerT_spec`).
-/
module

import Mathri.Atan.F64.CoreT
public import Mathri.Atan.F64.Kernel
public import Mathri.Atan.F64.Table

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- **The error of the Taylor branch**, on real numbers. -/
private theorem a64T_real {Q l S P E m mm L : ℝ} (hQ0 : 1 / 2 ^ 56 ≤ Q) (hQ1 : Q ≤ 129 / 2048)
    (hl : |l| ≤ Q / 2 ^ 50) (eS : |S - Q * Q| ≤ u * |Q * Q| + η) (hP : |P - E| ≤ 1 / 2 ^ 52)
    (hE : |E| ≤ 34 / 100) (hser : |Real.arctan Q - (Q + Q * (Q * Q * E))| ≤ Q / 2 ^ 59)
    (em : |m - S * P| ≤ u * |S * P| + η) (emm : |mm - Q * m| ≤ u * |Q * m| + η)
    (eL : |L - (l + mm)| ≤ u * |l + mm| + η) :
    |Q + L - Real.arctan (Q + l)| ≤ Real.arctan (Q + l) / 2 ^ 56 ∧ |L| ≤ Q / 2 ^ 6 := by
  have hQp : 0 < Q := lt_of_lt_of_le (by norm_num) hQ0
  have hsh := a64_shift hQp hQ1 hl
  have hηQ : η ≤ Q / 2 ^ 1000 := by
    have := a64_η
    have : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 56 / 2 ^ 1000 := by norm_num
    have : 1 / 2 ^ 56 / 2 ^ 1000 ≤ Q / 2 ^ 1000 := by linarith only [hQ0]
    linarith only [this]
  have hη0 : 0 ≤ η := by positivity
  clear hQ0
  rw [u_eq] at eS em emm eL
  set s := Q * Q with hs
  have hs0 : 0 ≤ s := mul_self_nonneg Q
  have hs1 : s ≤ 1 / 250 := by
    have := mul_le_mul hQ1 hQ1 hQp.le (by norm_num); rw [← hs] at this
    linarith only [this]
  rw [abs_of_nonneg hs0] at eS
  have hPa : |P| ≤ 35 / 100 := by have := abs_le_of_sub hP; linarith only [this, hE]
  -- `m ≈ s·E`
  have t1 : |(S - s) * P| ≤ (1 / 9007199254740992 * s + η) * (35 / 100) := pm eS hPa
  have t2 : |s * (P - E)| ≤ s * (1 / 2 ^ 52) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left hP hs0
  have t3 : |s * E| ≤ s * (34 / 100) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left hE hs0
  have hSP : |S * P - s * E| ≤ (1 / 9007199254740992 * s + η) * (35 / 100) + s * (1 / 2 ^ 52) := by
    rw [show S * P - s * E = (S - s) * P + s * (P - E) by ring]
    exact (abs_add_le _ _).trans (by linarith only [t1, t2])
  have hSPa : |S * P| ≤ s * (35 / 100) + η := by
    have := abs_le_of_sub hSP; linarith only [this, t3, hs0, hη0]
  have hm : |m - s * E| ≤ s * (3 / 2 ^ 53) + 2 * η := by
    rw [show m - s * E = (m - S * P) + (S * P - s * E) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [em, hSP, hSPa, hs0, hη0]
  have hma : |m| ≤ s * (36 / 100) + 2 * η := by
    have := abs_le_of_sub hm; linarith only [this, t3, hs0]
  -- times `Q`, with `w = Q·s ≤ Q/250`
  have hw : Q * s ≤ Q * (1 / 250) := mul_le_mul_of_nonneg_left hs1 hQp.le
  have hQ1' : Q ≤ 1 := by linarith only [hQ1]
  have hQη : Q * η ≤ η := mul_le_of_le_one_left hη0 hQ1'
  have hQm : |Q * (m - s * E)| ≤ 3 / 2 ^ 53 * (Q * s) + 2 * (Q * η) := by
    rw [abs_mul, abs_of_pos hQp]
    have := mul_le_mul_of_nonneg_left hm hQp.le
    linarith only [this]
  have hQma : |Q * m| ≤ 36 / 100 * (Q * s) + 2 * (Q * η) := by
    rw [abs_mul, abs_of_pos hQp]
    have := mul_le_mul_of_nonneg_left hma hQp.le
    linarith only [this]
  have hmm : |mm - Q * (s * E)| ≤ 1 / 2 ^ 59 * Q := by
    rw [show mm - Q * (s * E) = (mm - Q * m) + Q * (m - s * E) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [emm, hQm, hQma, hw, hQη, hηQ, hη0]
  have hmma : |mm| ≤ Q / 600 := by
    have := abs_le_of_sub emm; linarith only [this, hQma, hw, hQη, hηQ, hη0]
  have hlmm : |l + mm| ≤ Q / 500 := (abs_add_le _ _).trans (by linarith only [hl, hmma, hQp])
  have hLa : |L - (l + mm)| ≤ Q / 2 ^ 61 := by linarith only [eL, hlmm, hηQ, hQp]
  -- the bound
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  have hA := a64_atan_lb (q := Q + l) (by linarith only [hQp, hl1]) (by linarith only [hQ1, hl2, hQp])
  constructor
  · have e : Q + L - Real.arctan (Q + l) = (L - (l + mm)) + (mm - Q * (s * E)) +
        ((Q + Q * (s * E)) - Real.arctan Q) - (Real.arctan (Q + l) - Real.arctan Q - l) := by ring
    rw [e]
    have h1 := abs_sub ((L - (l + mm)) + (mm - Q * (s * E)) + ((Q + Q * (s * E)) - Real.arctan Q))
      (Real.arctan (Q + l) - Real.arctan Q - l)
    have h2 := a64_add3 (L - (l + mm)) (mm - Q * (s * E)) ((Q + Q * (s * E)) - Real.arctan Q)
    rw [abs_sub_comm] at hser
    linarith only [h1, h2, hLa, hmm, hser, hsh, hA, hl1, hQp]
  · have := abs_le_of_sub hLa; linarith only [this, hlmm, hQp]

/-- The coefficients of an instance against `±1/k`, as the Horner steps take them. -/
theorem A64Inst.coefR {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) :
    |val (d64 W.wC3) - -1 / 3| ≤ 1 / 2 ^ 55 ∧ |val (d64 W.wC5) - 1 / 5| ≤ 1 / 2 ^ 55 ∧
    |val (d64 W.wC7) - -1 / 7| ≤ 1 / 2 ^ 55 ∧ |val (d64 W.wC9) - 1 / 9| ≤ 1 / 2 ^ 55 ∧
    |val (d64 W.wC11) - -1 / 11| ≤ 1 / 2 ^ 55 ∧ |val (d64 W.wC13) - 1 / 13| ≤ 1 / 2 ^ 52 := by
  obtain ⟨⟨-, v3⟩, ⟨-, v5⟩, ⟨-, v7⟩, ⟨-, v9⟩, ⟨-, v11⟩, ⟨-, v13⟩⟩ := hI.coef
  obtain ⟨b3, b5, b7, b9, b11, b13⟩ := hI.bnd
  rw [v3, v5, v7, v9, v11, v13]
  have r3 := a64_cast_abs b3; have r5 := a64_cast_abs b5; have r7 := a64_cast_abs b7
  have r9 := a64_cast_abs b9; have r11 := a64_cast_abs b11; have r13 := a64_cast_abs b13
  push_cast at r3 r5 r7 r9 r11 r13
  refine ⟨?_, r5, ?_, ?_, ?_, ?_⟩
  · rw [show (c3 : ℝ) - -1 / 3 = c3 + 1 / 3 by ring]; exact r3
  · rw [show (c7 : ℝ) - -1 / 7 = c7 + 1 / 7 by ring]; exact r7
  · exact r9.trans (by norm_num)
  · rw [show (c11 : ℝ) - -1 / 11 = c11 + 1 / 11 by ring]; exact r11.trans (by norm_num)
  · exact r13.trans (by norm_num)

theorem A64Inst.coefA {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) :
    |val (d64 W.wC3)| ≤ 1 ∧ |val (d64 W.wC5)| ≤ 1 ∧ |val (d64 W.wC7)| ≤ 1 ∧
    |val (d64 W.wC9)| ≤ 1 ∧ |val (d64 W.wC11)| ≤ 1 ∧ |val (d64 W.wC13)| ≤ 1 := by
  obtain ⟨r3, r5, r7, r9, r11, r13⟩ := hI.coefR
  have k : ∀ {x c e : ℝ}, |x - c| ≤ e → |c| + e ≤ 1 → |x| ≤ 1 := fun h h' => by
    have := abs_le_of_sub h; linarith only [h', this]
  exact ⟨k r3 (by norm_num), k r5 (by norm_num), k r7 (by norm_num), k r9 (by norm_num),
    k r11 (by norm_num), k r13 (by norm_num)⟩

set_option maxHeartbeats 400000 in
/-- **The Taylor branch**, `qh ≤ 129/2048`. -/
theorem a64KerT_spec {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) {qh ql : Binary64} (fqh : Fin64 qh) (fql : Fin64 ql)
    (h0 : 1 / 2 ^ 56 ≤ val qh) (h1 : val qh ≤ 129 / 2048) (hl : |val ql| ≤ val qh / 2 ^ 50) :
    Fin64 (a64KerT W qh ql).1 ∧ Fin64 (a64KerT W qh ql).2 ∧
    0 ≤ val (a64KerT W qh ql).1 ∧ val (a64KerT W qh ql).1 ≤ 4 / 5 ∧
    |val (a64KerT W qh ql).2| ≤ val qh / 2 ^ 6 ∧
    |val (a64KerT W qh ql).1 + val (a64KerT W qh ql).2 - Real.arctan (val qh + val ql)| ≤
      Real.arctan (val qh + val ql) / 2 ^ 56 := by
  dsimp only [a64KerT]
  obtain ⟨⟨f3, -⟩, ⟨f5, -⟩, ⟨f7, -⟩, ⟨f9, -⟩, ⟨f11, -⟩, ⟨f13, -⟩⟩ := hI.coef
  obtain ⟨r3, r5, r7, r9, r11, r13⟩ := hI.coefR
  obtain ⟨a3, a5, a7, a9, a11, a13⟩ := hI.coefA
  have hQa : |val qh| ≤ 1 := by rw [abs_of_nonneg (by linarith only [h0])]; linarith only [h1]
  have hla : |val ql| ≤ 1 := by
    refine hl.trans ?_; linarith only [h1]
  -- the operations
  obtain ⟨gS, eS, aS⟩ := rn_mul fqh fqh hQa hQa (by norm_num)
  obtain ⟨gb13, eb13, ab13⟩ := rn_mul gS f13 aS a13 (by norm_num)
  obtain ⟨ga11, ea11, aa11⟩ := rn_add f11 gb13 a11 ab13 (by norm_num)
  obtain ⟨gb11, eb11, ab11⟩ := rn_mul gS ga11 aS aa11 (by norm_num)
  obtain ⟨ga9, ea9, aa9⟩ := rn_add f9 gb11 a9 ab11 (by norm_num)
  obtain ⟨gb9, eb9, ab9⟩ := rn_mul gS ga9 aS aa9 (by norm_num)
  obtain ⟨ga7, ea7, aa7⟩ := rn_add f7 gb9 a7 ab9 (by norm_num)
  obtain ⟨gb7, eb7, ab7⟩ := rn_mul gS ga7 aS aa7 (by norm_num)
  obtain ⟨ga5, ea5, aa5⟩ := rn_add f5 gb7 a5 ab7 (by norm_num)
  obtain ⟨gb5, eb5, ab5⟩ := rn_mul gS ga5 aS aa5 (by norm_num)
  obtain ⟨gP, eP, aP⟩ := rn_add f3 gb5 a3 ab5 (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul gS gP aS aP (by norm_num)
  obtain ⟨gmm, emm, amm⟩ := rn_mul fqh gm hQa am (by norm_num)
  obtain ⟨gL, eL, -⟩ := rn_add fql gmm hla amm (by norm_num)
  refine ⟨fqh, gL, by linarith only [h0], by linarith only [h1], ?_⟩
  clear ab13 aa11 ab11 aa9 ab9 aa7 ab7 aa5 ab5 aP am amm a3 a5 a7 a9 a11 a13
  -- the polynomial, step by step
  set Q := val qh with hQd
  set s := Q * Q with hsd
  have hs0 : 0 ≤ s := mul_self_nonneg Q
  have hs2 : |s| ≤ 1 / 250 := by
    rw [abs_of_nonneg hs0]
    have := mul_le_mul h1 h1 (by linarith only [h0]) (by norm_num); rw [← hsd] at this
    linarith only [this]
  have hs1 : |s| ≤ 1 / 128 := hs2.trans (by norm_num)
  have hSs : |val (qh * qh) - s| ≤ 1 / 2 ^ 60 := by
    have := weaken_η eS; rw [abs_of_nonneg hs0] at this
    rw [abs_of_nonneg hs0] at hs2
    linarith only [this, hs2]
  obtain ⟨p11, q11⟩ := a64_hstep hSs hs1 r13 (by norm_num) r11 (by norm_num) eb13 ea11
  obtain ⟨p9, q9⟩ := a64_hstep hSs hs1 p11 q11 r9 (by norm_num) eb11 ea9
  obtain ⟨p7, q7⟩ := a64_hstep hSs hs1 p9 q9 r7 (by norm_num) eb9 ea7
  obtain ⟨p5, q5⟩ := a64_hstep hSs hs1 p7 q7 r5 (by norm_num) eb7 ea5
  obtain ⟨p3, -⟩ := a64_hstep hSs hs1 p5 q5 r3 (by norm_num) eb5 eP
  have hE : |-1 / 3 + s * (1 / 5 + s * (-1 / 7 + s * (1 / 9 + s * (-1 / 11 + s * (1 / 13)))))| ≤
      34 / 100 := by
    have := pm hs2 q5
    have h3 : |(-1 / 3 : ℝ)| = 1 / 3 := by norm_num
    refine (abs_add_le _ _).trans ?_
    linarith only [this, h3]
  have hser := a64_ser13 (by linarith only [h0]) h1
  unfold a64P13 at hser
  exact (a64T_real h0 h1 hl eS p3 hE hser em emm eL).symm

end Mathri.Atan
