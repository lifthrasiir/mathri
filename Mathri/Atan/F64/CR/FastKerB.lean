/-
The table branch of the binary64 `atan` fast-path core as a binary64 program
(`Mathri.Atan.a64K2B`): `n = qh - t` exact, the denominator (`a64K2D_spec`) and the quotient
(`a64K2H_spec`), the Horner steps of `c` (`k2B_c`), the exact Fast2Sum of `Th[j]` and `hh`
(`f2s_spec`) and the three roundings of `L`, then `k2B_real` (`a64K2B_spec`), given the table
point `t` (`a64TW2_spec`) and the table entries (`A64CRInst.tab`).
-/
module

import Mathri.Atan.F64.CR.FastKerBF
public import Mathri.Atan.F64.CR.FastKerD
import Mathri.Atan.F64.CR.FastKerH
import Mathri.Atan.F64.CR.FastKerW
public import Mathri.Atan.F64.CR.FastInst
import Mathri.Atan.F64.CR.FastKerBR
import Mathri.Atan.F64.RedEFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- The table branch on the values of its steps. -/
private theorem a64K2B_core {qh ql t Th Tl C3 C5 C7 C9 C11 n dh dl hh hl S b11 a9 b9 a7 b7 a5 b5 P m c
      s1 s2 r1 r2 L : Binary64}
    (fqh : Fin64 qh) (fql : Fin64 ql) (ft : Fin64 t) (fTh : Fin64 Th) (fTl : Fin64 Tl)
    (f3 : Fin64 C3) (f5 : Fin64 C5) (f7 : Fin64 C7) (f9 : Fin64 C9) (f11 : Fin64 C11)
    (hc3 : |val C3 - -1 / 3| ≤ 1 / 2 ^ 55) (hc5 : |val C5 - 1 / 5| ≤ 1 / 2 ^ 55)
    (hc7 : |val C7 - -1 / 7| ≤ 1 / 2 ^ 55) (hc9 : |val C9 - 1 / 9| ≤ 1 / 2 ^ 55)
    (hc11 : |val C11 - -1 / 11| ≤ 1 / 2 ^ 55)
    (hx0 : 129 / 32768 ≤ val qh) (hx1 : val qh ≤ 1) (hlx : |val ql| ≤ val qh / 2 ^ 50)
    (hxt : |val qh - val t| ≤ val qh / 2 ^ 7) (hg : OnGrid (val qh - val t))
    (ht0 : 1 / 256 < val t) (ht1 : val t ≤ 1)
    (hTab : |val Th + val Tl - Real.arctan (val t)| ≤ Real.arctan (val t) / 2 ^ 100)
    (hTl : |val Tl| ≤ val Th / 2 ^ 52)
    (gn : n = qh - t) (gdh : dh = (a64K2D qh ql t).1) (gdl : dl = (a64K2D qh ql t).2)
    (ghh : hh = (a64K2H n ql dh dl).1) (ghl : hl = (a64K2H n ql dh dl).2) (gS : S = hh * hh)
    (gb11 : b11 = S * C11) (ga9 : a9 = C9 + b11) (gb9 : b9 = S * a9) (ga7 : a7 = C7 + b9)
    (gb7 : b7 = S * a7) (ga5 : a5 = C5 + b7) (gb5 : b5 = S * a5) (gP : P = C3 + b5)
    (gm : m = S * P) (gc : c = hh * m) (gs1 : s1 = (a64F2S Th hh).1) (gs2 : s2 = (a64F2S Th hh).2)
    (gr1 : r1 = hl + c) (gr2 : r2 = Tl + r1) (gL : L = s2 + r2) :
    Fin64 s1 ∧ Fin64 L ∧ 0 ≤ val s1 ∧ val s1 ≤ 4 / 5 ∧
      |val L| ≤ Real.arctan (val qh + val ql) / 2 ^ 14 ∧
      |val s1 + val L - Real.arctan (val qh + val ql)| ≤ Real.arctan (val qh + val ql) / 2 ^ 68 := by
  have hxt' := abs_le.1 hxt
  -- `n = qh - t`, exact
  obtain ⟨fn, vn⟩ := sub_ex fqh ft hg (by linarith only [hxt, hx1])
  rw [← gn] at fn vn
  -- the denominator and the quotient
  obtain ⟨fdh, fdl, hdh0, hdh1, hdl, hD⟩ := a64K2D_spec fqh fql ft hx0 hx1 hlx ht0.le ht1
  rw [← gdh] at fdh hdh0 hdh1 hD
  rw [← gdl] at fdl hdl hD
  have hxp : 0 < val qh := by linarith only [hx0]
  have hl' := abs_le.1 hlx
  have hD1 : 1 ≤ 1 + (val qh + val ql) * val t := by
    have := mul_pos (show 0 < val qh + val ql by linarith only [hl'.1, hxp])
      (show 0 < val t by linarith only [ht0])
    linarith only [this]
  obtain ⟨fhh, fhl, h1, hQN, h2, h3⟩ := a64K2H_spec fn fql fdh fdl hx1
    (by rw [vn]; exact hxt) hlx hdh0 hdh1 hdl hD1 hD
  rw [← ghh] at fhh h1 h2 h3
  rw [← ghl] at fhl h3
  -- the table entry, Fast2Sum
  obtain ⟨hT0, hT1, hTh, -, hTs⟩ := k2B_pre hx0 hx1 hlx hxt ht1 hTab hTl
    (by rw [vn]) h1
  obtain ⟨fs1, fs2, vs1, vsum⟩ := f2s_spec fTh fhh hT0 (by linarith only [hT1]) hTh
  rw [← gs1] at fs1 vs1 vsum
  rw [← gs2] at fs2 vsum
  have hTs0 : 0 ≤ val Th + val hh := by
    have := abs_le.1 hTh; linarith only [this.1, hT0]
  have hs2 : |val s2| ≤ 1 / 2 ^ 52 := by
    have := rn_err (val Th + val hh)
    rw [← vs1, abs_of_nonneg hTs0] at this
    rw [show val s2 = -(val s1 - (val Th + val hh)) by linarith only [vsum], abs_neg]
    linarith only [this, hTs]
  -- `c`
  have hN : |val n + val ql| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 50 :=
    (abs_add_le _ _).trans (by rw [vn]; linarith only [hxt, hlx, hx1])
  have hhh : |val hh| ≤ 1 / 127 := by linarith only [h1, hN]
  have cb3 := abs_le_of_sub hc3; have cb5 := abs_le_of_sub hc5; have cb7 := abs_le_of_sub hc7
  have cb9 := abs_le_of_sub hc9; have cb11 := abs_le_of_sub hc11
  have k3 : |(-1 / 3 : ℝ)| = 1 / 3 := by norm_num
  have k5 : |(1 / 5 : ℝ)| = 1 / 5 := by norm_num
  have k7 : |(-1 / 7 : ℝ)| = 1 / 7 := by norm_num
  have k9 : |(1 / 9 : ℝ)| = 1 / 9 := by norm_num
  have k11 : |(-1 / 11 : ℝ)| = 1 / 11 := by norm_num
  obtain ⟨fS, eS, bS⟩ := rn_mul fhh fhh hhh hhh (by norm_num)
  rw [← gS] at fS eS bS
  obtain ⟨fb11, eb11, bb11⟩ := rn_mul fS f11 bS (B := 1) (by linarith only [cb11, k11])
    (by norm_num)
  rw [← gb11] at fb11 eb11 bb11
  obtain ⟨fa9, ea9, ba9⟩ := rn_add f9 fb11 (A := 1) (by linarith only [cb9, k9]) bb11 (by norm_num)
  rw [← ga9] at fa9 ea9 ba9
  obtain ⟨fb9, eb9, bb9⟩ := rn_mul fS fa9 bS ba9 (by norm_num)
  rw [← gb9] at fb9 eb9 bb9
  obtain ⟨fa7, ea7, ba7⟩ := rn_add f7 fb9 (A := 1) (by linarith only [cb7, k7]) bb9 (by norm_num)
  rw [← ga7] at fa7 ea7 ba7
  obtain ⟨fb7, eb7, bb7⟩ := rn_mul fS fa7 bS ba7 (by norm_num)
  rw [← gb7] at fb7 eb7 bb7
  obtain ⟨fa5, ea5, ba5⟩ := rn_add f5 fb7 (A := 1) (by linarith only [cb5, k5]) bb7 (by norm_num)
  rw [← ga5] at fa5 ea5 ba5
  obtain ⟨fb5, eb5, bb5⟩ := rn_mul fS fa5 bS ba5 (by norm_num)
  rw [← gb5] at fb5 eb5 bb5
  obtain ⟨fP, eP, bP⟩ := rn_add f3 fb5 (A := 1) (by linarith only [cb3, k3]) bb5 (by norm_num)
  rw [← gP] at fP eP bP
  obtain ⟨fm, em, bm⟩ := rn_mul fS fP bS bP (by norm_num)
  rw [← gm] at fm em bm
  obtain ⟨fc, ec, bc⟩ := rn_mul fhh fm hhh bm (by norm_num)
  rw [← gc] at fc ec bc
  obtain ⟨hc, hcb⟩ := k2B_c hhh hc3 hc5 hc7 hc9 hc11 eS eb11 ea9 eb9 ea7 eb7 ea5 eb5 eP em ec
  -- `L`
  have hhl : |val hl| ≤ 1 := by
    have e : val hl = (val hh + val hl - (val n + val ql) / (1 + (val qh + val ql) * val t)) -
        (val hh - (val n + val ql) / (1 + (val qh + val ql) * val t)) := by ring
    rw [e]
    have := abs_sub (val hh + val hl - (val n + val ql) / (1 + (val qh + val ql) * val t))
      (val hh - (val n + val ql) / (1 + (val qh + val ql) * val t))
    linarith only [this, h2, h3, hN, hlx, hx1, abs_nonneg (val n + val ql)]
  obtain ⟨fr1, e1, br1⟩ := rn_add fhl fc hhl bc (by norm_num)
  rw [← gr1] at fr1 e1 br1
  have hTla : |val Tl| ≤ 1 := by linarith only [hTl, hT1]
  obtain ⟨fr2, e2, br2⟩ := rn_add fTl fr1 hTla br1 (by norm_num)
  rw [← gr2] at fr2 e2 br2
  obtain ⟨fL, e3, -⟩ := rn_add fs2 fr2 (hs2.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1)) br2
    (by norm_num)
  rw [← gL] at fL e3
  obtain ⟨hE, hL⟩ := k2B_real hx0 hx1 hlx hxt ht1 hTab hTl hT1 vn h1 hQN h2 h3 hc hcb
    vsum hs2 e1 e2 e3
  refine ⟨fs1, fL, ?_, ?_, hL, hE⟩
  · rw [vs1]; exact rn_ge ⟨0, 0, by simp, by norm_num, by norm_num⟩ hTs0
  · rw [vs1]
    exact (rn_le ⟨51, -6, by norm_num, by norm_num, by norm_num⟩ hTs).trans (by norm_num)

/-- **The table branch** `a64K2B W qh ql (a64TW qh)`, for `qh ≥ 2^-8·(1 + 2^-7)`. -/
theorem a64K2B_spec {W : A64CRWords} (hI : A64CRInst W) {qh ql : Binary64} (fqh : Fin64 qh)
    (fql : Fin64 ql) (h0 : 1 / 2 ^ 56 ≤ val qh) (h1 : val qh ≤ 1)
    (hl : |val ql| ≤ val qh / 2 ^ 50) (hb : ¬ (bits64 qh).toNat < wTay2) :
    Fin64 (a64K2B W qh ql (a64TW qh)).1 ∧ Fin64 (a64K2B W qh ql (a64TW qh)).2 ∧
      0 ≤ val (a64K2B W qh ql (a64TW qh)).1 ∧ val (a64K2B W qh ql (a64TW qh)).1 ≤ 4 / 5 ∧
      |val (a64K2B W qh ql (a64TW qh)).2| ≤ Real.arctan (val qh + val ql) / 2 ^ 14 ∧
      |val (a64K2B W qh ql (a64TW qh)).1 + val (a64K2B W qh ql (a64TW qh)).2 -
        Real.arctan (val qh + val ql)| ≤ Real.arctan (val qh + val ql) / 2 ^ 68 := by
  obtain ⟨k, hk, ft, vt, hidx, hxt, hg, ht0, ht1, hx0⟩ := a64TW2_spec fqh h0 h1 hb
  obtain ⟨fTh, fTl, -, hTl, hTab⟩ := hI.tab k hk
  obtain ⟨f3, r3⟩ := hI.c3
  obtain ⟨f5, r5⟩ := hI.c5
  obtain ⟨f7, r7⟩ := hI.c7
  obtain ⟨f9, r9⟩ := hI.c9
  obtain ⟨f11, r11⟩ := hI.c11
  rw [← vt] at hTab hxt hg ht0 ht1
  unfold a64K2B
  dsimp only
  rw [hidx W.Th hI.lenH, hidx W.Tl hI.lenL]
  exact a64K2B_core fqh fql ft fTh fTl f3 f5 f7 f9 f11 r3 r5 r7 r9 r11 hx0 h1 hl hxt hg ht0 ht1
    hTab hTl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Mathri.Atan
