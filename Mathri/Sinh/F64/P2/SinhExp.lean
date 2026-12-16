/-
The path of the binary64 `sinh_p2` on `1/2 ≤ a < 26` (`Mathri.Sinh.h2ShF`) is within 4 ulp of
`sinh a` (`h2Sh_spec`).

The kernel (`h2Ker_spec`) gives `tp·(1 + pp) ≈ e^a/2` and `tm·(1 + pm) ≈ e^-a/2` within
`(65/64)·2^-53` relatively, `tm ≤ tp`. `D = tp - tm` rounded and `Dl = (tp - D) - tm` make
`D + Dl = tp - tm` exactly (`h2F2d`: Sterbenz when `tp ≤ 2·tm`, else `tp/2 ≤ D ≤ tp`), and
`y = D + fma(tp, pp, fma(-tm, pm, Dl))` adds the rest. The kernel's errors add up relative to
`cosh a`, at most `2.2·sinh a` from `1/2` up; with the roundings about `3.3·2^-53` relatively
(`h2Sh_real`).
-/
module

public import Mathri.Sinh.F64.P2.Kernel
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Fast2Diff -/

/-- Half a binary64 value away from the subnormals is on the grid. -/
theorem h2_onGrid_half {v : ℝ} (h : OnGrid v) (hv : 1 / 2 ^ 1000 ≤ |v|) : OnGrid (v / 2) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  rcases eq_or_lt_of_le he with he' | he'
  · exfalso
    subst he'
    rw [abs_mul, abs_of_pos (two_zpow_pos _)] at hv
    have hm' : |(m : ℝ)| ≤ 2 ^ 53 := by
      rw [← Int.cast_abs]; exact_mod_cast hm.le
    have := mul_le_mul_of_nonneg_right hm' (two_zpow_pos (-1074 : ℤ)).le
    have e1 : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) < 1 / 2 ^ 1000 := by norm_num
    have := this.trans_lt e1
    exact absurd hv (not_le.2 this)
  · refine ⟨m, e - 1, ?_, hm, by omega⟩
    rw [zpow_sub₀ (by norm_num), zpow_one]; ring

/-- **Fast2Diff** for `0 < b ≤ a`: `(a - D) - b` with `D = a - b` rounded is exact, the error of
`D`. -/
theorem h2F2d {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (hb0 : 1 / 2 ^ 999 ≤ val b)
    (hba : val b ≤ val a) (ha : val a ≤ 2 ^ 60) :
    Fin64 (a - b) ∧ Fin64 ((a - (a - b)) - b) ∧
      val ((a - (a - b)) - b) = val a - val b - val (a - b) := by
  have hab : |val a - val b| ≤ 2 ^ 64 := by
    rw [abs_of_nonneg (by linarith only [hba])]; linarith only [ha, hb0]
  obtain ⟨fD, vD⟩ := sub_ok fa fb hab
  by_cases h2 : val a ≤ 2 * val b
  · obtain ⟨-, vD'⟩ := sub_sterb fa fb h2 (by linarith only [hba, hb0]) (by linarith only [ha])
    have g1 : OnGrid (val a - val (a - b)) := by
      rw [vD', show val a - (val a - val b) = val b by ring]; exact onGrid_val fb
    have hb1 : |val a - val (a - b)| ≤ 2 ^ 64 := by
      rw [vD', show val a - (val a - val b) = val b by ring,
        abs_of_nonneg (by linarith only [hb0] : (0 : ℝ) ≤ val b)]
      linarith only [hba, ha]
    obtain ⟨f1, v1⟩ := sub_ex fa fD g1 hb1
    have g2 : OnGrid (val (a - (a - b)) - val b) := by
      rw [v1, vD', show val a - (val a - val b) - val b = 0 by ring]; exact onGrid_zero
    obtain ⟨f2, v2⟩ := sub_ex f1 fb g2 (by rw [v1, vD']; norm_num)
    exact ⟨fD, f2, by rw [v2, v1, vD']; ring⟩
  · rw [not_le] at h2
    have gh := h2_onGrid_half (onGrid_val fa) (by
      rw [abs_of_nonneg (by linarith only [hba, hb0])]
      have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 999 := by norm_num
      linarith only [this, hb0, hba])
    have hD1 : val a / 2 ≤ val (a - b) := by
      rw [vD]; exact rn_ge gh (by linarith only [h2])
    have hD2 : val (a - b) ≤ val a := by
      rw [vD]; exact rn_le (onGrid_val fa) (by linarith only [hb0])
    obtain ⟨f1, v1⟩ := sub_sterb fa fD (by linarith only [hD1]) (by linarith only [hD2, hD1])
      (by linarith only [ha])
    have g2 : OnGrid (val (a - (a - b)) - val b) := by
      rw [v1, vD]
      have := add_err_onGrid (onGrid_val fa) (onGrid_neg (onGrid_val fb))
      rw [← sub_eq_add_neg] at this
      have e : val a - Model.roundAt fmt (val a - val b) - val b =
          val a - val b - Model.roundAt fmt (val a - val b) := by ring
      rw [e]; exact this
    have hg2 : |val (a - (a - b)) - val b| ≤ 2 ^ 64 := by
      rw [v1]
      have : 0 ≤ val a - val (a - b) := by linarith only [hD2]
      rw [abs_le]; constructor <;> linarith only [hD1, hD2, ha, hb0, hba]
    obtain ⟨f2, v2⟩ := sub_ex f1 fb g2 hg2
    exact ⟨fD, f2, by rw [v2, v1]; ring⟩

/-! ## The path -/

set_option maxHeartbeats 1000000 in
/-- The roundings of the path, on real numbers: each hypothesis is one operation. -/
private theorem h2Sh_real {A B P M D Dl I O y Ep Em : ℝ} (hB0 : 0 < B) (hBA : B ≤ A)
    (hP : |P| ≤ 1 / 700) (hM : |M| ≤ 1 / 700)
    (hEp : |A * (1 + P) - Ep| ≤ 65 / 64 / 2 ^ 53 * Ep)
    (hEm : |B * (1 + M) - Em| ≤ 65 / 64 / 2 ^ 53 * Em)
    (hE1 : 1 / 2 ≤ Ep - Em) (hco : Ep + Em ≤ 11 / 5 * (Ep - Em))
    (eD : |D - (A - B)| ≤ 1 / 9007199254740992 * |A - B| + 1 / 2 ^ 200) (hDl : Dl = A - B - D)
    (eI : |I - (-B * M + Dl)| ≤ 1 / 9007199254740992 * |-B * M + Dl| + 1 / 2 ^ 200)
    (eO : |O - (A * P + I)| ≤ 1 / 9007199254740992 * |A * P + I| + 1 / 2 ^ 200)
    (ey : |y - (D + O)| ≤ 1 / 9007199254740992 * |D + O| + 1 / 2 ^ 200) :
    |y - (Ep - Em)| ≤ 7 / 2 / 2 ^ 53 * (Ep - Em) := by
  have hA0 : 0 < A := lt_of_lt_of_le hB0 hBA
  have hAP : |A * P| ≤ A / 700 := by
    rw [abs_mul, abs_of_pos hA0]; nlinarith only [hP, hA0]
  have hBM : |-B * M| ≤ B / 700 := by
    rw [abs_mul, abs_neg, abs_of_pos hB0]; nlinarith only [hM, hB0]
  have hBM' : |B * M| ≤ B / 700 := by rw [← abs_neg, ← neg_mul]; exact hBM
  have hA1 : A * 699 / 700 ≤ A * (1 + P) := by
    have := (abs_le.1 hAP).1; linarith only [this]
  have hB1 : B * 699 / 700 ≤ B * (1 + M) := by
    have := (abs_le.1 hBM').1; linarith only [this]
  have hAB : A + B ≤ 10016 / 10000 * (Ep + Em) := by
    have := (abs_le.1 hEp).2; have := (abs_le.1 hEm).2
    linarith
  rw [abs_of_nonneg (by linarith only [hBA] : 0 ≤ A - B)] at eD
  have hDl' : |Dl| ≤ (A - B) / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [hDl, abs_sub_comm]; linarith only [eD]
  have hX1 : |-B * M + Dl| ≤ B / 700 + ((A - B) / 2 ^ 53 + 1 / 2 ^ 200) :=
    (abs_add_le _ _).trans (add_le_add hBM hDl')
  have hI : |I| ≤ |-B * M + Dl| + (1 / 9007199254740992 * |-B * M + Dl| + 1 / 2 ^ 200) := by
    have := abs_le_of_sub eI; linarith only [this]
  have hX2 : |A * P + I| ≤ A / 700 + |I| := (abs_add_le _ _).trans (add_le_add hAP le_rfl)
  have e1 : D + O - (A * (1 + P) - B * (1 + M)) = (I - (-B * M + Dl)) + (O - (A * P + I)) := by
    rw [hDl]; ring
  have e2 : A * (1 + P) - B * (1 + M) - (Ep - Em) = (A * (1 + P) - Ep) - (B * (1 + M) - Em) := by
    ring
  have hY := abs_sub (A * (1 + P) - Ep) (B * (1 + M) - Em)
  rw [← e2] at hY
  have hD := abs_add_le (I - (-B * M + Dl)) (O - (A * P + I))
  rw [← e1] at hD
  have hSO : |D + O| ≤ |A * (1 + P) - B * (1 + M) - (Ep - Em)| + (Ep - Em) +
      |D + O - (A * (1 + P) - B * (1 + M))| := by
    have e3 : D + O - (A * (1 + P) - B * (1 + M)) + (A * (1 + P) - B * (1 + M) - (Ep - Em)) +
        (Ep - Em) = D + O := by ring
    have := abs_add_le (D + O - (A * (1 + P) - B * (1 + M)) +
      (A * (1 + P) - B * (1 + M) - (Ep - Em))) (Ep - Em)
    have := abs_add_le (D + O - (A * (1 + P) - B * (1 + M)))
      (A * (1 + P) - B * (1 + M) - (Ep - Em))
    rw [e3, abs_of_nonneg (by linarith only [hE1] : 0 ≤ Ep - Em)] at *
    linarith
  have e4 : y - (Ep - Em) = (y - (D + O)) + (D + O - (A * (1 + P) - B * (1 + M))) +
      (A * (1 + P) - B * (1 + M) - (Ep - Em)) := by ring
  rw [e4]
  have h5 := abs_add_le ((y - (D + O)) + (D + O - (A * (1 + P) - B * (1 + M))))
    (A * (1 + P) - B * (1 + M) - (Ep - Em))
  have h6 := abs_add_le (y - (D + O)) (D + O - (A * (1 + P) - B * (1 + M)))
  linarith only [hEp, hEm, hE1, hco, eI, eO, ey, hA0, hAB, hX1, hI, hX2, hY, hD, hSO, h5, h6]

/-- `cosh a ≤ 2.2·sinh a` from `a = 1/2` up. -/
private theorem h2_coth {a : ℝ} (h : 1 / 2 ≤ a) :
    Real.exp a / 2 + Real.exp (-a) / 2 ≤ 11 / 5 * (Real.exp a / 2 - Real.exp (-a) / 2) := by
  have he := Real.exp_one_gt_d9
  have h2 : Real.exp 1 ≤ Real.exp (2 * a) := Real.exp_le_exp.2 (by linarith only [h])
  have e : Real.exp (2 * a) * Real.exp (-a) = Real.exp a := by rw [← Real.exp_add]; ring_nf
  have h0 := Real.exp_pos (-a)
  have := mul_le_mul_of_nonneg_right h2 h0.le
  rw [e] at this
  have : 2.7182818283 * Real.exp (-a) ≤ Real.exp 1 * Real.exp (-a) :=
    mul_le_mul_of_nonneg_right he.le h0.le
  linarith

set_option maxHeartbeats 1000000 in
/-- **The path** on finite `1/2 ≤ a < 26`: within 4 ulp of `sinh a`. -/
theorem h2Sh_spec {W : H2Words} {inv : ℚ} {M : ℕ} {l2l c3 c4 c5 : ℚ}
    (hI : H2KerInst W inv M l2l c3 c4 c5) {a : Binary64} (ha : Fin64 a) (ha0 : 1 / 2 ≤ val a)
    (ha1 : val a < 26) :
    Fin64 (h2ShF W a) ∧ |val (h2ShF W a) - Real.sinh (val a)| ≤ 4 * ulp (Real.sinh (val a)) := by
  obtain ⟨ftp, ftm, fpp, fpm, tm0, tmp, tpb, tml, app, apm, kp, km⟩ :=
    h2Ker_spec hI ha (by linarith only [ha0]) ha1
  set r := h2KerF W a with hr
  set tp := r.1
  set tm := r.2.1
  set pp := r.2.2.1
  set pq := r.2.2.2
  have atp : |val tp| ≤ 2 ^ 37 := by rw [abs_of_pos (by linarith only [tm0, tmp])]; exact tpb
  have atm : |val tm| ≤ 2 ^ 37 := by rw [abs_of_pos tm0]; linarith only [tmp, tpb]
  obtain ⟨fD, fDl, vDl⟩ := h2F2d ftp ftm (le_trans (by norm_num) tml) tmp
    (by linarith only [tpb])
  obtain ⟨-, eD, aD⟩ := rn_sub ftp ftm atp atm (by norm_num)
  set D := tp - tm
  set Dl := tp - D - tm
  have aDl : |val Dl| ≤ 1 := by
    rw [vDl, show val tp - val tm - val D = -(val D - (val tp - val tm)) by ring, abs_neg]
    have := weaken_η eD
    have h2 : |val tp - val tm| ≤ 2 ^ 38 := (abs_sub _ _).trans (by linarith only [atp, atm])
    linarith only [this, h2]
  have fntm := neg_fin ftm
  have antm : |val (-tm)| ≤ 2 ^ 37 := by rw [val_neg ftm, abs_neg]; exact atm
  obtain ⟨fI, eI, aI⟩ := rn_fma fntm fpm fDl antm apm aDl (by norm_num)
  rw [val_neg ftm] at eI
  set I := ExecFloat.Binary.fma (-tm) pq Dl
  have aI' : |val I| ≤ 2 ^ 37 := aI.trans (by norm_num)
  obtain ⟨fO, eO, aO⟩ := rn_fma ftp fpp fI atp app aI' (by norm_num)
  set O := ExecFloat.Binary.fma tp pp I
  have aD' : |val D| ≤ 2 ^ 40 := aD.trans (by norm_num)
  have aO' : |val O| ≤ 2 ^ 40 := aO.trans (by norm_num)
  obtain ⟨fy, ey, -⟩ := rn_add fD fO aD' aO' (by norm_num)
  have hy : h2ShF W a = D + O := rfl
  rw [hy]
  have hs : Real.sinh (val a) = Real.exp (val a) / 2 - Real.exp (-val a) / 2 := by
    rw [Real.sinh_eq]; ring
  have hs1 : 1 / 2 ≤ Real.exp (val a) / 2 - Real.exp (-val a) / 2 := by
    rw [← hs]
    exact ha0.trans (Real.self_le_sinh_iff.2 (by linarith only [ha0]))
  have h := h2Sh_real tm0 tmp app apm kp km hs1 (h2_coth ha0) (weaken_η eD) (by rw [vDl])
    (weaken_η eI) (weaken_η eO) (weaken_η ey)
  refine ⟨fy, ?_⟩
  rw [hs]
  have hu := ulp_ge (Real.exp (val a) / 2 - Real.exp (-val a) / 2)
  rw [abs_of_pos (by linarith only [hs1])] at hu
  have : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [this] at hu
  linarith only [h, hu, hs1]

end Mathri.Sinh
