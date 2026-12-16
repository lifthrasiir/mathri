/-
The path of the binary64 `sinh_p2` without FMA on `1/2 ≤ a < 26` (`Mathri.Sinh.h2nShF`) is within
4 ulp of `sinh a` (`h2nSh_spec`).

The kernel (`h2nKer_spec`) gives `tp·(1 + pp) ≈ e^a/2` and `tm·(1 + pm) ≈ e^-a/2` as with FMA;
`D + Dl = tp - tm` exactly (`Mathri.Sinh.h2F2d`), and `y = D + (tp·pp + (Dl - tm·pm))` adds the
rest. As with FMA (`Mathri.Sinh.h2Sh_spec`) the errors add up relative to `cosh a`, at most
`2.2·sinh a` from `1/2` up; the two products cost `0.007·2^-53·sinh a` more (`h2nSh_real`).
-/
module

public import Mathri.Sinh.F64.P2.NoFma.Kernel
public import Mathri.Sinh.F64.P2.SinhExp
import Mathri.Sinh.F64.P2.NoFma.Err
import Mathri.F64.Err
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- The roundings of the path, on real numbers: each hypothesis is one operation, `I` and `O` a
product and a sum. -/
private theorem h2nSh_real {A B P M D Dl I O y Ep Em : ℝ} (hB0 : 0 < B) (hBA : B ≤ A)
    (hP : |P| ≤ 1 / 700) (hM : |M| ≤ 1 / 700)
    (hEp : |A * (1 + P) - Ep| ≤ 65 / 64 / 2 ^ 53 * Ep)
    (hEm : |B * (1 + M) - Em| ≤ 65 / 64 / 2 ^ 53 * Em)
    (hE1 : 1 / 2 ≤ Ep - Em) (hco : Ep + Em ≤ 11 / 5 * (Ep - Em))
    (eD : |D - (A - B)| ≤ 1 / 9007199254740992 * |A - B| + 1 / 2 ^ 200) (hDl : Dl = A - B - D)
    (eI : |I - (Dl - B * M)| ≤ 1 / 9007199254740992 * |Dl - B * M| +
      (1 / 2 ^ 52 * |B * M| + 1 / 2 ^ 198))
    (eO : |O - (A * P + I)| ≤ 1 / 9007199254740992 * |A * P + I| +
      (1 / 2 ^ 52 * |A * P| + 1 / 2 ^ 198))
    (ey : |y - (D + O)| ≤ 1 / 9007199254740992 * |D + O| + 1 / 2 ^ 200) :
    |y - (Ep - Em)| ≤ 7 / 2 / 2 ^ 53 * (Ep - Em) := by
  have hA0 : 0 < A := lt_of_lt_of_le hB0 hBA
  have hAP : |A * P| ≤ A / 700 := by
    rw [abs_mul, abs_of_pos hA0]; nlinarith only [hP, hA0]
  have hBM : |B * M| ≤ B / 700 := by
    rw [abs_mul, abs_of_pos hB0]; nlinarith only [hM, hB0]
  have hA1 : A * 699 / 700 ≤ A * (1 + P) := by
    have := (abs_le.1 hAP).1; linarith only [this]
  have hB1 : B * 699 / 700 ≤ B * (1 + M) := by
    have := (abs_le.1 hBM).1; linarith only [this]
  have hAB : A + B ≤ 10016 / 10000 * (Ep + Em) := by
    have := (abs_le.1 hEp).2; have := (abs_le.1 hEm).2
    linarith
  rw [abs_of_nonneg (by linarith only [hBA] : 0 ≤ A - B)] at eD
  have hDl' : |Dl| ≤ (A - B) / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [hDl, abs_sub_comm]; linarith only [eD]
  have hX1 : |Dl - B * M| ≤ ((A - B) / 2 ^ 53 + 1 / 2 ^ 200) + B / 700 :=
    (abs_sub _ _).trans (add_le_add hDl' hBM)
  have hI : |I| ≤ |Dl - B * M| + (1 / 9007199254740992 * |Dl - B * M| +
      (1 / 2 ^ 52 * |B * M| + 1 / 2 ^ 198)) := by
    have := abs_le_of_sub eI; linarith only [this]
  have hX2 : |A * P + I| ≤ A / 700 + |I| := (abs_add_le _ _).trans (add_le_add hAP le_rfl)
  have e1 : D + O - (A * (1 + P) - B * (1 + M)) = (I - (Dl - B * M)) + (O - (A * P + I)) := by
    rw [hDl]; ring
  have e2 : A * (1 + P) - B * (1 + M) - (Ep - Em) = (A * (1 + P) - Ep) - (B * (1 + M) - Em) := by
    ring
  have hY := abs_sub (A * (1 + P) - Ep) (B * (1 + M) - Em)
  rw [← e2] at hY
  have hD := abs_add_le (I - (Dl - B * M)) (O - (A * P + I))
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
  linarith only [hEp, hEm, hE1, hco, eI, eO, ey, hA0, hB0, hAB, hX1, hI, hX2, hY, hD, hSO, h5, h6,
    hAP, hBM]

/-- `cosh a ≤ 2.2·sinh a` from `a = 1/2` up. -/
private theorem h2n_coth {a : ℝ} (h : 1 / 2 ≤ a) :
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
theorem h2nSh_spec {W : H2Words} {inv : ℚ} {N : ℕ} {l2l c5 : ℚ}
    (hI : H2nKerInst W inv N l2l c5) {a : Binary64} (ha : Fin64 a) (ha0 : 1 / 2 ≤ val a)
    (ha1 : val a < 26) :
    Fin64 (h2nShF W a) ∧ |val (h2nShF W a) - Real.sinh (val a)| ≤ 4 * ulp (Real.sinh (val a)) := by
  obtain ⟨ftp, ftm, fpp, fpm, tm0, tmp, tpb, tml, app, apm, kp, km⟩ :=
    h2nKer_spec hI ha (by linarith only [ha0]) ha1
  set r := h2nKerF W a with hr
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
  obtain ⟨fI, eI, aI⟩ := h2nMsub ftm fpm fDl atm apm aDl (by norm_num)
  set I := Dl - tm * pq
  have aI' : |val I| ≤ 2 ^ 37 := aI.trans (by norm_num)
  obtain ⟨fO, eO, aO⟩ := h2nMadd ftp fpp fI atp app aI' (by norm_num)
  set O := tp * pp + I
  have aD' : |val D| ≤ 2 ^ 40 := aD.trans (by norm_num)
  have aO' : |val O| ≤ 2 ^ 40 := aO.trans (by norm_num)
  obtain ⟨fy, ey, -⟩ := rn_add fD fO aD' aO' (by norm_num)
  have hy : h2nShF W a = D + O := rfl
  rw [hy]
  have hs : Real.sinh (val a) = Real.exp (val a) / 2 - Real.exp (-val a) / 2 := by
    rw [Real.sinh_eq]; ring
  have hs1 : 1 / 2 ≤ Real.exp (val a) / 2 - Real.exp (-val a) / 2 := by
    rw [← hs]
    exact ha0.trans (Real.self_le_sinh_iff.2 (by linarith only [ha0]))
  have h := h2nSh_real tm0 tmp app apm kp km hs1 (h2n_coth ha0) (weaken_η eD) (by rw [vDl])
    eI eO (weaken_η ey)
  refine ⟨fy, ?_⟩
  rw [hs]
  have hu := ulp_ge (Real.exp (val a) / 2 - Real.exp (-val a) / 2)
  rw [abs_of_pos (by linarith only [hs1])] at hu
  have : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [this] at hu
  linarith only [h, hu, hs1]

end Mathri.Sinh
