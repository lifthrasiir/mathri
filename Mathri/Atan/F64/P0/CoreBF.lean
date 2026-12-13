/-
The table branch of the binary64 `atan` core as a binary64 program (`Mathri.Atan.a64KerB`):
every operation finite and within `u·|exact| + η`, then `Mathri.Atan.a64B_real` (`a64KerB_spec`), given the table point `t`
and the table entries (`Mathri.Atan.a64TW_spec`, `Mathri.Atan.A64Inst.tab_spec`).
-/
module

public import Mathri.Atan.F64.P0.CoreBR
public import Mathri.Atan.F64.P0.CoreTF
public import Mathri.Atan.F64.CoreW

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- One rounded division by `b ≥ 1/2`. -/
private theorem a64_rn_div {a b : Binary64} {A : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hb0 : 1 / 2 ≤ val b) (hAB : A ≤ 2 ^ 60) :
    Fin64 (a / b) ∧ |val (a / b) - val a / val b| ≤ u * |val a / val b| + η ∧
      |val (a / b)| ≤ 2 * (2 * A) + 1 := by
  have hb0' : 0 < val b := by linarith only [hb0]
  have hq : |val a / val b| ≤ 2 * A := by
    rw [abs_div, abs_of_pos hb0', div_le_iff₀ hb0']
    have := abs_nonneg (val a); nlinarith
  have hf : Fin64 (a / b) := div_fin ha hb hb0'.ne' (hq.trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    calc 2 * A ≤ 2 * 2 ^ 60 := by linarith only [hAB]
      _ ≤ 2 ^ 1023 := by norm_num))
  have he : |val (a / b) - val a / val b| ≤ u * |val a / val b| + η := by
    rw [div_val hb hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have hu : u ≤ 1 := by unfold u; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hη : η ≤ 1 := by unfold η; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have : u * |val a / val b| ≤ 2 * A := (mul_le_of_le_one_left (abs_nonneg _) hu).trans hq
  linarith

set_option maxHeartbeats 400000 in
/-- **The table branch**, given the table point `t = d64 tw` and the table entries. -/
theorem a64KerB_spec {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) {qh ql : Binary64} {tw : BitVec 64}
    (fqh : Fin64 qh) (fql : Fin64 ql) (h0 : 129 / 2048 ≤ val qh) (h1 : val qh ≤ 1)
    (hl : |val ql| ≤ val qh / 2 ^ 50) (ft : Fin64 (d64 tw.toNat))
    (hQt : |val qh - val (d64 tw.toNat)| ≤ val qh / 2 ^ 7)
    (hg : OnGrid (val qh - val (d64 tw.toNat)))
    (ht0 : 1 / 16 < val (d64 tw.toNat)) (ht1 : val (d64 tw.toNat) ≤ 1)
    (fTh : Fin64 (a64Tab W.Th ((tw - BitVec.ofNat 64 wT0) >>> 46)))
    (fTl : Fin64 (a64Tab W.Tl ((tw - BitVec.ofNat 64 wT0) >>> 46)))
    (hTh0 : 0 < val (a64Tab W.Th ((tw - BitVec.ofNat 64 wT0) >>> 46)))
    (hTl : |val (a64Tab W.Tl ((tw - BitVec.ofNat 64 wT0) >>> 46))| ≤
      val (a64Tab W.Th ((tw - BitVec.ofNat 64 wT0) >>> 46)) / 2 ^ 52)
    (hTab : |val (a64Tab W.Th ((tw - BitVec.ofNat 64 wT0) >>> 46)) +
      val (a64Tab W.Tl ((tw - BitVec.ofNat 64 wT0) >>> 46)) - Real.arctan (val (d64 tw.toNat))| ≤
        Real.arctan (val (d64 tw.toNat)) / 2 ^ 100) :
    Fin64 (a64KerB W qh ql tw).1 ∧ Fin64 (a64KerB W qh ql tw).2 ∧
    0 ≤ val (a64KerB W qh ql tw).1 ∧ val (a64KerB W qh ql tw).1 ≤ 4 / 5 ∧
    |val (a64KerB W qh ql tw).2| ≤ val qh / 2 ^ 6 ∧
    |val (a64KerB W qh ql tw).1 + val (a64KerB W qh ql tw).2 - Real.arctan (val qh + val ql)| ≤
      Real.arctan (val qh + val ql) / 2 ^ 56 := by
  dsimp only [a64KerB]
  generalize a64Tab W.Th ((tw - BitVec.ofNat 64 wT0) >>> 46) = Th at *
  generalize a64Tab W.Tl ((tw - BitVec.ofNat 64 wT0) >>> 46) = Tl at *
  generalize d64 tw.toNat = t at *
  obtain ⟨⟨f3, -⟩, ⟨f5, -⟩, ⟨f7, -⟩, -, -, -⟩ := hI.coef
  obtain ⟨r3, r5, r7, -, -, -⟩ := hI.coefR
  obtain ⟨a3, a5, a7, -, -, -⟩ := hI.coefA
  obtain ⟨fOne, vOne⟩ := wOne64_spec
  have hQ0 : 0 < val qh := by linarith only [h0]
  have hQa : |val qh| ≤ 1 := by rw [abs_of_pos hQ0]; exact h1
  have hla : |val ql| ≤ 1 := hl.trans (by linarith only [h1])
  have hta : |val t| ≤ 1 := by rw [abs_of_pos (by linarith only [ht0])]; exact ht1
  -- `n = qh - t`, exact
  have big : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) := by norm_cast
  have fn : Fin64 (qh - t) := sub_fin fqh ft (hQt.trans (by rw [big]; norm_num; linarith only [h1]))
  have hnv : val (qh - t) = val qh - val t := sub_exact fn hg
  have hna : |val (qh - t)| ≤ 1 := by rw [hnv]; exact hQt.trans (by linarith only [h1])
  -- the operations
  obtain ⟨gz, ez, az⟩ := rn_add fn fql hna hla (by norm_num)
  obtain ⟨gp, ep, ap⟩ := rn_mul fqh ft hQa hta (by norm_num)
  obtain ⟨gd, ed, -⟩ := rn_add fOne gp (by rw [vOne]) ap (by norm_num)
  have hd2 : 1 / 2 ≤ val (d64 wOne64 + qh * t) := by
    have e1 := weaken_η ep; have e2 := weaken_η ed
    rw [vOne] at e2
    have hx0 : 0 ≤ val qh * val t := mul_nonneg hQ0.le (by linarith only [ht0])
    have hx1 : val qh * val t ≤ 1 := by
      have := mul_le_mul h1 ht1 (by linarith only [ht0]) (by norm_num); linarith only [this]
    rw [abs_of_nonneg hx0] at e1
    obtain ⟨-, e1'⟩ := abs_le.1 e1
    obtain ⟨e1'', -⟩ := abs_le.1 e1
    have hp1 : |1 + val (qh * t)| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith only [e1', e1'', hx1]
    obtain ⟨e2', -⟩ := abs_le.1 e2
    linarith only [e1', e1'', hp1, e2']
  obtain ⟨gh, eh, ah⟩ := a64_rn_div gz gd az hd2 (by norm_num)
  set h := (qh - t + ql) / (d64 wOne64 + qh * t) with hhd
  obtain ⟨gS, eS, aS⟩ := rn_mul gh gh ah ah (by norm_num)
  obtain ⟨gb7, eb7, ab7⟩ := rn_mul gS f7 aS a7 (by norm_num)
  obtain ⟨ga5, ea5, aa5⟩ := rn_add f5 gb7 a5 ab7 (by norm_num)
  obtain ⟨gb5, eb5, ab5⟩ := rn_mul gS ga5 aS aa5 (by norm_num)
  obtain ⟨gP, eP, aP⟩ := rn_add f3 gb5 a3 ab5 (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul gS gP aS aP (by norm_num)
  obtain ⟨gmm, emm, amm⟩ := rn_mul gh gm ah am (by norm_num)
  obtain ⟨gy, ey, ay⟩ := rn_add gh gmm ah amm (by norm_num)
  have hTl1 : |val Tl| ≤ 1 := by
    have hθ : Real.arctan (val t) ≤ 1 := (Real.arctan_le_self (by linarith only [ht0])).trans ht1
    have hθ0 : 0 ≤ Real.arctan (val t) := Real.arctan_nonneg.2 (by linarith only [ht0])
    obtain ⟨-, hT2⟩ := abs_le.1 hTab
    obtain ⟨hTl1, -⟩ := abs_le.1 hTl
    linarith only [hTl, hθ, hT2, hTl1]
  obtain ⟨gL, eL, -⟩ := rn_add fTl gy hTl1 ay (by norm_num)
  clear az ap ah aS ab7 aa5 ab5 aP am amm ay a3 a5 a7
  -- the real analysis
  rw [hnv] at ez
  rw [vOne] at ed
  have hr := a64_red hQ0 h1 (by linarith only [ht0]) ht1 hl ez ep ed eh
  obtain ⟨-, hHQ⟩ := a64_Hbound h0 hl hQt
  have hh1 : |val h| ≤ 1 / 127 := by
    have := abs_le_of_sub hr
    have : |(val qh - val t + val ql) / (1 + (val qh + val ql) * val t)| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 49 := by
      linarith only [hHQ, h1, h0]
    linarith
  have hy := a64_poly7 hh1 r3 r5 r7 eS eb7 ea5 eb5 eP em emm ey
  obtain ⟨hE, hL, hTh⟩ := a64B_real h0 h1 hl hQt (by linarith only [ht0]) ht1 hTab hTl hr hy eL
  exact ⟨fTh, gL, by exact_mod_cast hTh0.le, hTh, hL, hE⟩

end Mathri.Atan
