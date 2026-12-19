/-
**The binary64 `atan2_p0` with FMA on the extended `atan` table is faithful** (`atan2G_p0X`),
with no axiom. The tiny branch and the clamp are those of `Mathri.Atan2.atan2G_p0` (copied here,
where they are private). The tail (`Mathri.Atan2.a2TailX`) on `A`, `B` with `Q = A/B`:

* below `q0 = RN(Q) < 2^-8·(1 + 2^-7)`, the old core (`Mathri.Atan.sp64_ker` after `a64DivS`);
* otherwise the table point of `q0` (`Mathri.Atan.a64TWX_spec`), two FMAs and one division
  (`Mathri.Atan2.a2X_red`) and the degree-7 polynomial (`Mathri.Atan.a64_poly7`): `Th + L` within
  `2^-56·arctan Q` of `arctan Q` (`Mathri.Atan2.a2XB_real`);

then the combination the selects take (`Mathri.Atan.sp64_out_sum`, `sp64_out_sub`, `sp64_out_add`).
-/
module

public import Mathri.Atan2.F64.P0.XFn
public import Mathri.Atan2.F64.Spec
public import Mathri.Atan.F64.SpecKer
public import Mathri.Atan.F64.Table
import Mathri.Atan2.F64.P0.XKerR
import Mathri.Atan.F64.P0.Core
import Mathri.Atan.F64.P0.CoreB
import Mathri.Atan.F64.P0.CoreTF
import Mathri.Atan.F64.RedDivS
import Mathri.Atan.F64.CoreW
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (A64Words A64Inst A64KerOK KNear wPI2h wPI2l wPIh wPIl wTay2 wX255 wT02 a64TW
  a64Tab a64T2 sp64_ker sp64_out_sum sp64_out_sub sp64_out_add sp64_PI2_ok sp64_PI_ok sp64_pi_ge
  sp64_faith sp64_pi2 sp64_pi sp64_PI2h sp64_PIh a64DivS_spec a64Ker_spec a64TWX_spec a64X_tab
  a64X_lenH a64X_lenL a64_poly7 a64_word_pos wordAbs_wX255)

set_option exponentiation.threshold 2000

/-! ## The general case (copied from `Mathri.Atan2.F64.P0.Spec`) -/

/-- Below `2^-54`, `Q` is within `2^-54` relative of `arctan Q`. -/
private theorem atan_tiny54 {Q : ℝ} (h0 : 0 ≤ Q) (h : Q ≤ 1 / 2 ^ 54) :
    |Q - Real.arctan Q| ≤ Real.arctan Q / 2 ^ 54 := by
  have hQ : |Q| = Q := abs_of_nonneg h0
  have hs : Q ^ 2 ≤ 1 / 2 ^ 108 := by
    calc Q ^ 2 ≤ (1 / 2 ^ 54) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = 1 / 2 ^ 108 := by norm_num
  have hx1 : |Q| < 1 := by rw [hQ]; exact h.trans_lt (by norm_num)
  have he := Mathri.Real.atan_series_err hx1 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, pow_one, Nat.cast_zero, mul_zero, zero_add,
    div_one] at he
  have hs1 : 0 < 1 - Q ^ 2 := by linarith only [hs]
  have he' : |Real.arctan Q - Q| * (1 - Q ^ 2) ≤ |Q| * Q ^ 2 := by rwa [le_div_iff₀ hs1] at he
  have h1 : |Q| * Q ^ 2 ≤ |Q| * (1 / 2 ^ 108) := mul_le_mul_of_nonneg_left hs (abs_nonneg Q)
  have h2 : |Real.arctan Q - Q| * (1 - 1 / 2 ^ 108) ≤ |Real.arctan Q - Q| * (1 - Q ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs]) (abs_nonneg _)
  have h3 : |Q| - |Real.arctan Q - Q| ≤ |Real.arctan Q| := by
    have := abs_sub_abs_le_abs_sub Q (Real.arctan Q)
    rw [abs_sub_comm] at this; linarith only [this]
  rw [abs_of_nonneg (Real.arctan_nonneg.2 h0)] at h3
  rw [abs_sub_comm]
  linarith only [he', h1, h2, h3, abs_nonneg (Real.arctan Q - Q), hQ]

/-- **The clamp**: `RN(π/2)` or `RN(π)` within an ulp of `a2G xpos inv t`, `0 ≤ t ≤ 2^-54`. -/
private theorem clamp_faith (xpos inv : Bool) (himp : xpos = true → inv = true) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1 / 2 ^ 54) :
    Fin64 (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh) ∧
      |val (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh) - a2G xpos inv t| ≤
        ulp (a2G xpos inv t) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have p2 := abs_le.1 sp64_pi2.2
  have p1 := abs_le.1 sp64_pi.2
  unfold a2G
  cases xpos <;> cases inv
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨sp64_PIh.1, ?_⟩
    have hu := ulp_ge_pow (v := Real.pi - t) (E := 1)
      (by rw [abs_of_pos (by linarith only [hpi, h1])]; norm_num; linarith only [hpi, h1])
    rw [show (2 : ℝ) ^ ((1 : ℤ) - 52) = 2 / 2 ^ 52 by norm_num] at hu
    rw [abs_le]; constructor <;> linarith only [p1.1, p1.2, hu, h0, h1]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    refine ⟨sp64_PI2h.1, ?_⟩
    have hu := ulp_ge_pow (v := Real.pi / 2 + t) (E := 0)
      (by rw [abs_of_pos (by linarith only [hpi, h0])]; norm_num; linarith only [hpi, h0])
    rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
    rw [abs_le]; constructor <;> linarith only [p2.1, p2.2, hu, h0, h1]
  · exact absurd (himp rfl) (by simp)
  · simp only [ite_true]
    refine ⟨sp64_PI2h.1, ?_⟩
    have hu := ulp_ge_pow (v := Real.pi / 2 - t) (E := 0)
      (by rw [abs_of_pos (by linarith only [hpi, h1])]; norm_num; linarith only [hpi, h1])
    rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
    rw [abs_le]; constructor <;> linarith only [p2.1, p2.2, hu, h0, h1]

/-- The contract of a faithful tail (as `Mathri.Atan2.TailFaith`). -/
def TailFaithX (tF : Binary64 → Binary64 → Bool → Bool → Binary64) : Prop :=
  ∀ (A B : Binary64) (xpos inv : Bool), Fin64 A → Fin64 B → 1 / 2 ≤ val B → val B < 1 →
    val A ≤ val B → 1 / 2 ^ 55 ≤ val A / val B →
    Fin64 (tF A B xpos inv) ∧
      |val (tF A B xpos inv) - a2G xpos inv (Real.arctan (val A / val B))| ≤
        ulp (a2G xpos inv (Real.arctan (val A / val B)))

/-- **`atan2` within an ulp** for a tail within an ulp, with no axiom. -/
private theorem atan2G_faithX {tF : Binary64 → Binary64 → Bool → Bool → Binary64}
    (hT : TailFaithX tF) : Atan2Spec64 (atan2G (a2Gen (fun a b => a / b) tF)) 0 := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2G_ends _⟩
  obtain ⟨a, b, xpos, inv, fa, fb, ha, hab, -, -, hF, hout⟩ :=
    a2Gen_cases id (fun a b => a / b) tF hy hx hy0 hx0
  have hb : 0 < val b := ha.trans_le hab
  have hQ0 : 0 ≤ val a / val b := div_nonneg ha.le hb.le
  obtain ⟨r, fr, er, hg⟩ : ∃ r : Binary64, Fin64 r ∧
      |val r - a2F (val y) (val x)| ≤ ulp (a2F (val y) (val x)) ∧
      a2Gen (fun a b => a / b) tF (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64) = r := by
    rw [hF]
    rcases hout with ⟨hxp, hinv, hQ, -, hr⟩ | ⟨himp, hQ, hr⟩ |
        ⟨A, B, fA, fB, hB1, hB2, hAB, hQ, hq, hr⟩
    · subst hxp hinv
      replace hQ := hQ.trans (by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 54)
      have hQ1 : |val a / val b| ≤ 2 ^ (1023 : ℤ) := by
        rw [abs_of_nonneg hQ0]
        exact hQ.trans (by
          rw [show (1 : ℝ) / 2 ^ 54 = 2 ^ (-54 : ℤ) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      have fq := div_fin fa fb hb.ne' hQ1
      refine ⟨a / b, fq, ?_, hr⟩
      rw [div_val fb fq]
      simp only [a2G, ite_true, Bool.false_eq_true, ite_false]
      exact sp64_faith (Real.arctan_nonneg.2 hQ0) (atan_tiny54 hQ0 hQ)
    · obtain ⟨f, e⟩ := clamp_faith xpos inv himp (Real.arctan_nonneg.2 hQ0)
        ((Real.arctan_le_self hQ0).trans (hQ.trans (by norm_num)))
      exact ⟨_, f, e, hr⟩
    · obtain ⟨f, e⟩ := hT A B xpos inv fA fB hB1 hB2 hAB hQ.le
      rw [hq] at e
      exact ⟨_, f, e, hr⟩
  obtain ⟨f, e, hu⟩ := shell64_close _ hy hx hy0 hx0 fr hg er
  refine ⟨f, ?_⟩
  rw [zpow_zero, one_mul, hu]; exact e

/-! ## The tail -/

/-- From `wX255` up, `a ≥ 255`. -/
private theorem a2_x255_ge {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 56 ≤ val x)
    (h : ¬ (bits64 x).toNat < wX255) : 255 ≤ val x := by
  obtain ⟨-, hs, hv⟩ := a64_word_pos fx h0
  rw [F64.sp64_bits] at h
  rw [hv, ← wordAbs_wX255]
  rcases (show ExecFloat.Binary.toNatBits x = wX255 ∨ wX255 < ExecFloat.Binary.toNatBits x by
    omega) with e | e
  · rw [e]
  · exact (wordAbs_lt (by unfold wX255; norm_num) e).le

set_option maxHeartbeats 1000000 in
/-- **The table branch** of the core on `A`, `B`, near `arctan (A/B)`. -/
private theorem a2KX_tab {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B)
    (hB1 : 1 / 2 ≤ val B) (hB2 : val B < 1) (hAB : val A ≤ val B) (hA0 : 0 ≤ val A)
    (fq : Fin64 (A / B)) (eq : |val (A / B) - val A / val B| ≤ u * |val A / val B| + η)
    (hq56 : 1 / 2 ^ 56 ≤ val (A / B)) (hb : ¬ (bits64 (A / B)).toNat < wTay2)
    (hb1 : (bits64 (A / B)).toNat < wX255) :
    KNear (let tw := a64TW (A / B)
      let t := d64 tw.toNat
      let j := (tw - BitVec.ofNat 64 wT02) >>> 46
      let z := ExecFloat.Binary.fma (-B) t A / ExecFloat.Binary.fma A t B
      let S := z * z
      (a64Tab Mathri.Atan.F64.XData.Th j, a64Tab Mathri.Atan.F64.XData.Tl j +
        (z + z * (S * (d64 W.wC3 + S * (d64 W.wC5 + S * d64 W.wC7))))))
      (Real.arctan (val A / val B)) := by
  obtain ⟨k, hk, ft, htv, hidx, hqt, -, ht0, ht1, hqq, hq1⟩ := a64TWX_spec fq hq56 hb hb1
  obtain ⟨fTh, fTl, hTh0, hTl, hTab⟩ := a64X_tab hk
  have eH : a64Tab Mathri.Atan.F64.XData.Th ((a64TW (A / B) - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (Mathri.Atan.F64.XData.Th.getD k 0).toNat := hidx _ a64X_lenH
  have eL : a64Tab Mathri.Atan.F64.XData.Tl ((a64TW (A / B) - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (Mathri.Atan.F64.XData.Tl.getD k 0).toNat := hidx _ a64X_lenL
  dsimp only
  rw [eH, eL]
  generalize d64 (Mathri.Atan.F64.XData.Th.getD k 0).toNat = Th at *
  generalize d64 (Mathri.Atan.F64.XData.Tl.getD k 0).toNat = Tl at *
  rw [← htv] at hqt ht0 ht1 hTab
  generalize d64 (a64TW (A / B)).toNat = t at *
  obtain ⟨hQt, hQlo, hQ1⟩ := a2X_Qt hB1 hA0 hAB hqq eq hqt
  obtain ⟨hHA, hH1, htp⟩ := a2X_Hb (lt_of_lt_of_le (by norm_num) hQlo) hQt
  obtain ⟨⟨f3, -⟩, ⟨f5, -⟩, ⟨f7, -⟩, -, -, -⟩ := hI.coef
  obtain ⟨r3, r5, r7, -, -, -⟩ := hI.coefR
  obtain ⟨a3, a5, a7, -, -, -⟩ := hI.coefA
  have hB0 : 0 < val B := by linarith only [hB1]
  -- `t ≥ 1/512`, `A ≥ 1/512`
  have ht512 : 1 / 512 ≤ val t := by
    have := (abs_le.1 hQt).2; linarith only [this, hQlo]
  have hA512 : 1 / 512 ≤ val A := by
    have := (le_div_iff₀ hB0).1 hQlo; linarith only [this, hB1]
  have ht2 : val t ≤ 2 := by have := (abs_le.1 hQt).1; linarith only [this, hQ1]
  -- `n = RN(A - B·t)`, `d = RN(A·t + B)`, `z = RN(n/d)`
  have fnB := neg_fin fB
  have vnB := val_neg fB
  have hnB : |val (-B)| ≤ 1 := by rw [vnB, abs_neg, abs_of_pos hB0]; exact hB2.le
  have hA1 : |val A| ≤ 1 := by rw [abs_of_nonneg hA0]; linarith only [hAB, hB2]
  have hB1' : |val B| ≤ 1 := by rw [abs_of_pos hB0]; exact hB2.le
  have ht2' : |val t| ≤ 2 := by rw [abs_of_pos htp]; exact ht2
  obtain ⟨gn, en, an⟩ := rn_fma fnB ft fA hnB ht2' hA1 (by norm_num)
  obtain ⟨gd, ed, -⟩ := rn_fma fA ft fB hA1 ht2' hB1' (by norm_num)
  rw [vnB] at en
  have hd : 1 / 2 ≤ val (ExecFloat.Binary.fma A t B) := by
    have hAt : 1 / 2 ^ 18 ≤ val A * val t := by
      have := mul_le_mul hA512 ht512 (by norm_num) hA0; linarith only [this]
    have hAt2 : val A * val t ≤ 2 := by
      have := mul_le_mul hA1 ht2' (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at this; linarith only [this, le_abs_self (val A * val t)]
    have e := weaken_η ed
    rw [abs_of_pos (show (0 : ℝ) < val A * val t + val B by linarith only [hAt, hB0])] at e
    linarith only [(abs_le.1 e).1, hAt, hAt2, hB1, hB2]
  generalize ExecFloat.Binary.fma (-B) t A = n at *
  generalize ExecFloat.Binary.fma A t B = d at *
  obtain ⟨gz, ez, az⟩ := rn_div gn gd an hd (by norm_num)
  obtain ⟨hr, hz1⟩ := a2X_red hB1 hA0 htp.le hH1 en ed hd ez
  generalize n / d = z at *
  obtain ⟨gS, eS, aS⟩ := rn_mul gz gz az az (by norm_num)
  obtain ⟨gb7, eb7, ab7⟩ := rn_mul gS f7 aS a7 (by norm_num)
  obtain ⟨ga5, ea5, aa5⟩ := rn_add f5 gb7 a5 ab7 (by norm_num)
  obtain ⟨gb5, eb5, ab5⟩ := rn_mul gS ga5 aS aa5 (by norm_num)
  obtain ⟨gP, eP, aP⟩ := rn_add f3 gb5 a3 ab5 (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul gS gP aS aP (by norm_num)
  obtain ⟨gmm, emm, amm⟩ := rn_mul gz gm az am (by norm_num)
  obtain ⟨gy, ey, ay⟩ := rn_add gz gmm az amm (by norm_num)
  have hTl1 : |val Tl| ≤ 1 := by
    have hθ : Real.arctan (val t) ≤ 2 := by
      have := Real.arctan_lt_pi_div_two (val t); have := Real.pi_lt_d2; linarith
    have hθ0 : 0 ≤ Real.arctan (val t) := Real.arctan_nonneg.2 htp.le
    obtain ⟨-, hT2⟩ := abs_le.1 hTab
    obtain ⟨hTl1, -⟩ := abs_le.1 hTl
    linarith only [hTl, hθ, hT2, hTl1]
  obtain ⟨gL, eL, -⟩ := rn_add fTl gy hTl1 ay (by norm_num)
  clear aS ab7 aa5 ab5 aP am amm ay a3 a5 a7
  have hy := a64_poly7 hz1 r3 r5 r7 eS eb7 ea5 eb5 eP em emm ey
  obtain ⟨hE, hL, hTh, hT0, hT1⟩ := a2XB_real hQlo hQ1 htp hTab hTl hr hHA hH1 hy eL
  refine ⟨fTh, gL, hTh0.le, hTh, hL, hT0, hT1, ?_⟩
  linarith only [hE, hT0]

/-- **The core** `a2KX` on `A`, `B` (the tail's contract), near `arctan (A/B)`. -/
theorem a2KX_near {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B)
    (hB1 : 1 / 2 ≤ val B) (hB2 : val B < 1) (hAB : val A ≤ val B)
    (hQ : 1 / 2 ^ 55 ≤ val A / val B) :
    KNear (a2KX W Mathri.Atan.F64.XData.Th Mathri.Atan.F64.XData.Tl A B)
      (Real.arctan (val A / val B)) := by
  have hK : A64KerOK W := fun _ _ a b c d e => a64Ker_spec hI a b c d e
  have hBp : 0 < val B := by linarith only [hB1]
  have hQp : 0 < val A / val B := lt_of_lt_of_le (by norm_num) hQ
  have hAp : 0 < val A := by
    have := mul_pos hQp hBp
    rwa [div_mul_cancel₀ _ hBp.ne'] at this
  have hA1 : |val A| ≤ 1 := by rw [abs_of_pos hAp]; linarith only [hAB, hB2]
  obtain ⟨fq, eq, -⟩ := rn_div fA fB hA1 hB1 (by norm_num)
  have hQ1 : val A / val B ≤ 1 := (div_le_one hBp).2 hAB
  have eq' := weaken_η eq
  rw [abs_of_pos hQp] at eq'
  have hq56 : 1 / 2 ^ 56 ≤ val (A / B) := by linarith only [(abs_le.1 eq').1, hQ]
  unfold a2KX
  dsimp only
  split_ifs with h
  · obtain ⟨fz, vz⟩ := sp64_zero64
    obtain ⟨f1, f2, h3, h4, h5, h6⟩ := a64DivS_spec (fm := true) fA fz fB
      (by linarith only [hAB, hB2]) (by rw [vz, abs_zero]; positivity) hB1
      (by linarith only [hB2]) hQ hAB
    rw [vz, add_zero] at h6
    exact sp64_ker hK f1 f2 h3 h4 h5 hQp
      (h6.trans (div_le_div_of_nonneg_left hQp.le (by norm_num) (by norm_num)))
  · have hb1 : (bits64 (A / B)).toNat < wX255 := by
      by_contra hc
      have := a2_x255_ge fq hq56 hc
      linarith only [this, (abs_le.1 eq').2, hQ1]
    exact a2KX_tab hI fA fB hB1 hB2 hAB hAp.le fq eq hq56 h hb1

/-- **The tail** keeps the contract. -/
theorem a2TailX_faith {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) : TailFaithX (a2TailX W) := by
  intro A B xpos inv fA fB hB1 hB2 hAB hQ
  have k := a2KX_near hI fA fB hB1 hB2 hAB hQ
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := sp64_PI2_ok
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := sp64_PI_ok
  have hpi : 3 / 2 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  unfold a2TailX a2G
  cases xpos <;> cases inv
  · exact sp64_out_sub k j1 j2 j3 j4 j5 j6 hpi
  · exact sp64_out_add k g1 g2 g3 g4 g5 g6 sp64_pi_ge
  · exact sp64_out_sum k
  · exact sp64_out_sub k g1 g2 g3 g4 g5 g6 sp64_pi_ge

/-- **`atan2_p0` with FMA on the extended table is faithful**, with no axiom. -/
theorem atan2G_p0X {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) :
    Atan2Spec64 (atan2G (a2Gen (fun a b => a / b) (a2TailX W))) 0 :=
  atan2G_faithX (a2TailX_faith hI)

end Mathri.Atan2
