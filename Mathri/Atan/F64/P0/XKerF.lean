/-
The table branch of the extended binary64 `atan_p0` (`Mathri.Atan.a64KerXB`) as a binary64 program:
every operation finite and within `u·|exact| + η`, then `Mathri.Atan.a64X_red` and
`Mathri.Atan.a64XB_real`, given the table point (`Mathri.Atan.a64TWX_spec`) and the entries
(`Mathri.Atan.a64X_tab`): `Th + L` within `2^-56·arctan a` of `arctan a` (`a64KerXB_spec`).
-/
module

import Mathri.Atan.F64.P0.XKerR
public import Mathri.Atan.F64.P0.XFn
public import Mathri.Atan.F64.P0.CoreTF
import Mathri.Atan.F64.CoreW

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem wordAbs_wTayX : wordAbs wTay = 129 / 2048 := by unfold wordAbs wTay; norm_num

/-- Outside the Taylor branch, `a ≥ 129/2048`. -/
theorem a64_tay_ge {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 56 ≤ val x)
    (h : ¬ (bits64 x).toNat < wTay) : 129 / 2048 ≤ val x := by
  obtain ⟨-, hs, hv⟩ := a64_word_pos fx h0
  rw [F64.sp64_bits] at h
  rw [hv, ← wordAbs_wTayX]
  rcases (show ExecFloat.Binary.toNatBits x = wTay ∨ wTay < ExecFloat.Binary.toNatBits x by omega)
    with e | e
  · rw [e]
  · exact (wordAbs_lt (by unfold wTay; norm_num) e).le

/-- The denominator: within `3u` of `1 + a·t`, and at least `1/2`. -/
private theorem a64XDen_spec {a t : Binary64} (fa : Fin64 a) (ft : Fin64 t) (ha0 : 0 ≤ val a)
    (ha1 : val a ≤ 256) (ht0 : 0 ≤ val t) (ht1 : val t ≤ 256) :
    Fin64 (a64XDen fm a t) ∧
      |val (a64XDen fm a t) - (1 + val a * val t)| ≤ 3 / 2 ^ 53 * (1 + val a * val t) ∧
      1 / 2 ≤ val (a64XDen fm a t) := by
  obtain ⟨fOne, vOne⟩ := wOne64_spec
  have hx0 : 0 ≤ val a * val t := mul_nonneg ha0 ht0
  have hx1 : val a * val t ≤ 2 ^ 16 := by
    have := mul_le_mul ha1 ht1 ht0 (by norm_num); linarith only [this]
  have haA : |val a| ≤ 256 := by rw [abs_of_nonneg ha0]; exact ha1
  have htA : |val t| ≤ 256 := by rw [abs_of_nonneg ht0]; exact ht1
  have key : |val (a64XDen fm a t) - (1 + val a * val t)| ≤ 3 / 2 ^ 53 * (1 + val a * val t) ∧
      Fin64 (a64XDen fm a t) := by
    unfold a64XDen
    cases fm
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨gp, ep, ap⟩ := rn_mul fa ft haA htA (by norm_num)
      obtain ⟨gd, ed, -⟩ := rn_add fOne gp (by rw [vOne]) ap (by norm_num)
      refine ⟨?_, gd⟩
      replace ep := weaken_η ep; replace ed := weaken_η ed
      rw [vOne] at ed
      rw [abs_of_nonneg hx0] at ep
      obtain ⟨e1, e2⟩ := abs_le.1 ep
      have hp1 : |1 + val (a * t)| ≤ 1 + val a * val t + (1 / 9007199254740992 * (val a * val t) +
          1 / 2 ^ 200) := by
        rw [abs_le]; constructor <;> linarith only [e1, e2, hx0]
      have e : val (d64 wOne64 + a * t) - (1 + val a * val t) =
          (val (d64 wOne64 + a * t) - (1 + val (a * t))) + (val (a * t) - val a * val t) := by ring
      rw [e]; refine (abs_add_le _ _).trans ?_
      linarith only [ed, ep, hp1, hx0]
    · simp only [↓reduceIte]
      obtain ⟨gd, ed, -⟩ := rn_fma fa ft fOne haA htA (by rw [vOne]) (by norm_num)
      refine ⟨?_, gd⟩
      replace ed := weaken_η ed
      have e1 : |val a * val t + val (d64 wOne64)| = 1 + val a * val t := by
        rw [vOne, abs_of_nonneg (by linarith only [hx0])]; ring
      rw [e1, vOne, show val a * val t + 1 = 1 + val a * val t by ring] at ed
      linarith only [ed, hx0]
  obtain ⟨k1, k2⟩ := key
  refine ⟨k2, k1, ?_⟩
  obtain ⟨k3, -⟩ := abs_le.1 k1
  linarith only [k3, hx0]

set_option maxHeartbeats 400000 in
/-- **The table branch**: for `129/2048 ≤ a < 255`. -/
theorem a64KerXB_spec {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 56 ≤ val a) (hb : ¬ (bits64 a).toNat < wTay) (hb1 : (bits64 a).toNat < wX255) :
    Fin64 (a64KerXB fm W a).1 ∧ Fin64 (a64KerXB fm W a).2 ∧
      |val (a64KerXB fm W a).1 + val (a64KerXB fm W a).2| ≤ 2 ∧
      |val (a64KerXB fm W a).1 + val (a64KerXB fm W a).2 - Real.arctan (val a)| ≤
        Real.arctan (val a) / 2 ^ 56 ∧ 0 ≤ Real.arctan (val a) := by
  have hQ0 := a64_tay_ge fa h0 hb
  obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, -, hq1⟩ :=
    a64TWX_spec fa h0 (fun h => hb (lt_of_lt_of_le h (by unfold wTay2 wTay; norm_num))) hb1
  obtain ⟨fTh, fTl, hTh0, hTl, hTab⟩ := a64X_tab hk
  have eH : a64Tab F64.XData.Th ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.XData.Th.getD k 0).toNat := hidx _ a64X_lenH
  have eL : a64Tab F64.XData.Tl ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.XData.Tl.getD k 0).toNat := hidx _ a64X_lenL
  dsimp only [a64KerXB]
  rw [eH, eL]
  generalize d64 (F64.XData.Th.getD k 0).toNat = Th at *
  generalize d64 (F64.XData.Tl.getD k 0).toNat = Tl at *
  rw [← htv] at hQt hg ht0 ht1 hTab
  generalize d64 (a64TW a).toNat = t at *
  obtain ⟨⟨f3, -⟩, ⟨f5, -⟩, ⟨f7, -⟩, -, -, -⟩ := hI.coef
  obtain ⟨r3, r5, r7, -, -, -⟩ := hI.coefR
  obtain ⟨a3, a5, a7, -, -, -⟩ := hI.coefA
  have hQp : 0 < val a := by linarith only [hQ0]
  have htp : 0 < val t := by linarith only [ht0]
  -- `n = a - t`, exact
  have big : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) := by norm_cast
  have fn : Fin64 (a - t) := sub_fin fa ft (hQt.trans (by rw [big]; norm_num; linarith only [hq1]))
  have hnv : val (a - t) = val a - val t := sub_exact fn hg
  have hna : |val (a - t)| ≤ 2 := by rw [hnv]; exact hQt.trans (by linarith only [hq1])
  -- the operations
  obtain ⟨gd, ed, hd2⟩ := a64XDen_spec (fm := fm) fa ft hQp.le (by linarith only [hq1]) htp.le ht1
  obtain ⟨gh, eh, ah⟩ := rn_div fn gd hna hd2 (by norm_num)
  obtain ⟨gS, eS, aS⟩ := rn_mul gh gh ah ah (by norm_num)
  obtain ⟨gb7, eb7, ab7⟩ := rn_mul gS f7 aS a7 (by norm_num)
  obtain ⟨ga5, ea5, aa5⟩ := rn_add f5 gb7 a5 ab7 (by norm_num)
  obtain ⟨gb5, eb5, ab5⟩ := rn_mul gS ga5 aS aa5 (by norm_num)
  obtain ⟨gP, eP, aP⟩ := rn_add f3 gb5 a3 ab5 (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul gS gP aS aP (by norm_num)
  obtain ⟨gmm, emm, amm⟩ := rn_mul gh gm ah am (by norm_num)
  obtain ⟨gy, ey, ay⟩ := rn_add gh gmm ah amm (by norm_num)
  have hTl1 : |val Tl| ≤ 1 := by
    have hθ : Real.arctan (val t) ≤ 2 := by
      have := Real.arctan_lt_pi_div_two (val t); have := Real.pi_lt_d2; linarith
    have hθ0 : 0 ≤ Real.arctan (val t) := Real.arctan_nonneg.2 htp.le
    obtain ⟨-, hT2⟩ := abs_le.1 hTab
    obtain ⟨hTl1, -⟩ := abs_le.1 hTl
    linarith only [hTl, hθ, hT2, hTl1]
  obtain ⟨gL, eL, -⟩ := rn_add fTl gy hTl1 ay (by norm_num)
  clear ah aS ab7 aa5 ab5 aP am amm ay a3 a5 a7
  -- the real analysis
  rw [hnv] at eh
  obtain ⟨hr, hH1, hh1⟩ := a64X_red hQp hQt ed eh
  have hy := a64_poly7 hh1 r3 r5 r7 eS eb7 ea5 eb5 eP em emm ey
  obtain ⟨hE, hL, hTh, hA, hA1⟩ := a64XB_real hQ0 hQt hTab hTl hr hH1 hy eL
  refine ⟨fTh, gL, ?_, hE, by linarith only [hA]⟩
  have := abs_le.1 hE
  have h3 := abs_le.1 hL
  rw [abs_le]; constructor <;> linarith only [this.1, this.2, hA1, hA, h3.1, h3.2]

end Mathri.Atan
