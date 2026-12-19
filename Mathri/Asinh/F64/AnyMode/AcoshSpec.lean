/-
The reduction of the binary64 `acosh` program of every mode (`Mathri.Asinh.acmR`) against
`√(x² - 1)`, for `1 + 2^-52 ≤ x ≤ 2^25`: `x - 1` exact (`Mathri.Asinh.sub1_exact`), `u + u`,
`r + r`, `sh - bg` exact, the other steps rounded in the mode `m`; the real lemmas of
`Mathri.Asinh.AnyMode.AcoshErr` (`acm_s`, `acm_sum`) and of `asinh` (`asm_r`, `asm_newton`,
`asm_rl`).
-/
module

public import Mathri.Asinh.F64.AnyMode.AcoshFn
import Mathri.Asinh.F64.AnyMode.AcoshErr
import Mathri.Asinh.F64.AnyMode.AsinhErr
import Mathri.Asinh.F64.AcoshRedSpec
import Mathri.Asinh.F64.RedSpec
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.FastSum
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Exp2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem b1023 {x : ℝ} (h : |x| ≤ 2 ^ 200) : |x| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

private theorem w52' : (1 : ℝ) / 4503599627370496 = 1 / 2 ^ 52 := by norm_num

/-- **`p + v`** as `sh + sl` in the mode `m`, for `p, v ≥ 0`, `v ≥ 2^-60`. -/
private theorem acmTwo_spec (m : Mode) {p v : Binary64} (fp : Fin64 p) (fv : Fin64 v)
    (hp0 : 0 ≤ val p) (hp1 : val p ≤ 2 ^ 60) (hv0 : 1 / 2 ^ 60 ≤ val v) (hv1 : val v ≤ 2 ^ 60) :
    Fin64 (acmTwo m p v).1 ∧ Fin64 (acmTwo m p v).2 ∧
      |val (acmTwo m p v).1 - (val v + val p)| ≤ 1 / 2 ^ 52 * |val v + val p| + 1 / 2 ^ 199 ∧
      |val (acmTwo m p v).2 - (val v + val p - val (acmTwo m p v).1)| ≤
        1 / 2 ^ 52 * |val v + val p - val (acmTwo m p v).1| + 1 / 2 ^ 199 := by
  have key : ∀ {bg sm : Binary64}, Fin64 bg → Fin64 sm → val bg + val sm = val v + val p →
      |val sm| ≤ |val bg| → 1 / 2 ^ 60 ≤ val bg → val bg ≤ 2 ^ 60 →
      Fin64 (ExecFloat.Binary.add bg sm m) ∧
        Fin64 (ExecFloat.Binary.sub sm (ExecFloat.Binary.sub (ExecFloat.Binary.add bg sm m) bg m) m) ∧
        |val (ExecFloat.Binary.add bg sm m) - (val v + val p)| ≤
          1 / 2 ^ 52 * |val v + val p| + 1 / 2 ^ 199 ∧
        |val (ExecFloat.Binary.sub sm (ExecFloat.Binary.sub (ExecFloat.Binary.add bg sm m) bg m) m) -
            (val v + val p - val (ExecFloat.Binary.add bg sm m))| ≤
          1 / 2 ^ 52 * |val v + val p - val (ExecFloat.Binary.add bg sm m)| + 1 / 2 ^ 199 := by
    intro bg sm fb fs hsum hle hb1 hb
    have hP : |val bg + val sm| ≤ 2 ^ 62 := by
      rw [hsum, abs_of_nonneg (by linarith only [hp0, hv0])]; linarith only [hp1, hv1]
    obtain ⟨fsh, vsh⟩ := addM_spec m fb fs (b1023 (hP.trans (by norm_num)))
    have eS := weakM (show |val (ExecFloat.Binary.add bg sm m) - (val bg + val sm)| ≤
      2 * F64.u * |val bg + val sm| + 2 * η by rw [vsh]; exact roundAtM_err m _)
    rw [w52', hsum] at eS
    have hbg : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val bg| := by
      rw [abs_of_nonneg (by linarith only [hb1])]; exact le_trans (by norm_num) hb1
    have g := onGrid_neg (f2s_first_onGrid m (onGrid_val fb) (onGrid_val fs) hle hbg)
    rw [← vsh, neg_sub] at g
    have bsh : |val (ExecFloat.Binary.add bg sm m)| ≤ 2 ^ 63 := by
      have := abs_le_of_sub eS
      rw [abs_of_nonneg (by linarith only [hp0, hv0] : (0 : ℝ) ≤ val v + val p)] at this
      linarith only [this, hp1, hv1]
    obtain ⟨fd, vd⟩ := subM_exact m fsh fb (b1023 (by
      have := abs_sub (val (ExecFloat.Binary.add bg sm m)) (val bg)
      rw [abs_of_nonneg (by linarith only [hb1] : (0 : ℝ) ≤ val bg)] at this
      linarith only [this, bsh, hb])) g
    obtain ⟨fl, el⟩ := subM_err m fs fd (b1023 (by
      rw [vd]; have := abs_sub (val sm) (val (ExecFloat.Binary.add bg sm m) - val bg)
      have := abs_sub (val (ExecFloat.Binary.add bg sm m)) (val bg)
      rw [abs_of_nonneg (by linarith only [hb1] : (0 : ℝ) ≤ val bg)] at this
      linarith only [‹|val sm - _| ≤ _›, this, bsh, hb, hle,
        abs_of_nonneg (by linarith only [hb1] : (0 : ℝ) ≤ val bg)]))
    have el' := weakM el
    rw [w52', vd, show val sm - (val (ExecFloat.Binary.add bg sm m) - val bg) =
      val v + val p - val (ExecFloat.Binary.add bg sm m) by linarith only [hsum]] at el'
    exact ⟨fsh, fl, eS, el'⟩
  unfold acmTwo
  by_cases hc : p < v
  · simp only [hc, ↓reduceIte]
    have h1 := (lt_iff fp fv).1 hc
    exact key fv fp rfl (by rw [abs_of_nonneg hp0, abs_of_nonneg (by linarith only [hv0])]; exact h1.le)
      hv0 hv1
  · simp only [hc, ↓reduceIte]
    have h1 : val v ≤ val p := by
      by_contra h; push Not at h; exact hc ((lt_iff fp fv).2 h)
    exact key fp fv (by ring) (by rw [abs_of_nonneg hp0, abs_of_nonneg (by linarith only [hv0])]; exact h1)
      (by linarith only [hv0, h1]) hp1

/-- `√(2u + u²)` as `(r, rl)` in the mode `m`, from `u`. -/
noncomputable def acmU (m : Mode) (u : Binary64) : Binary64 × Binary64 :=
  let a2h := ExecFloat.Binary.mul u u m
  let a2l := ExecFloat.Binary.fma u u (-a2h) m
  let s := acmTwo m a2h (ExecFloat.Binary.add u u m)
  let r := ExecFloat.Binary.sqrt s.1 m
  (r, ExecFloat.Binary.div
    (ExecFloat.Binary.add (ExecFloat.Binary.fma (-r) r s.1 m) (ExecFloat.Binary.add s.2 a2l m) m)
    (ExecFloat.Binary.add r r m) m)

theorem acmR_eq (m : Mode) (x : Binary64) :
    acmR m x = acmU m (ExecFloat.Binary.sub x (d64 wOne64) m) := rfl

set_option maxHeartbeats 1000000 in
/-- **`√(2u + u²)`** as `r + rl` in the mode `m`, for `2^-52 ≤ u ≤ 2^25` with `u + 1` a
binary64. -/
theorem acmU_spec (m : Mode) {u : Binary64} (fu : Fin64 u) (hU0 : 1 / 2 ^ 52 ≤ val u)
    (hX1 : val u + 1 ≤ 2 ^ 25) (hX : OnGrid (val u + 1)) :
    Fin64 (acmU m u).1 ∧ Fin64 (acmU m u).2 ∧ val (acmU m u).1 ≤ val u + 1 ∧
      |val (acmU m u).1 - √(2 * val u + val u ^ 2)| ≤ √(2 * val u + val u ^ 2) / 2 ^ 49 ∧
      |val (acmU m u).1 + val (acmU m u).2 - √(2 * val u + val u ^ 2)| ≤
        √(2 * val u + val u ^ 2) / 2 ^ 95 ∧
      |val (acmU m u).2| ≤ 6 * √(2 * val u + val u ^ 2) / 2 ^ 51 := by
  set U := val u with hUd
  have hU : 0 < U := lt_of_lt_of_le (by norm_num) hU0
  have hU1 : U ≤ 2 ^ 25 := by linarith only [hX1]
  have hSX : 2 * U + U ^ 2 ≤ 2 ^ 50 - 1 := by
    have := pow_le_pow_left₀ (by linarith only [hU]) hX1 2
    norm_num at this; nlinarith only [this]
  have hY : U ^ 2 ≤ 2 ^ 50 := by
    have := pow_le_pow_left₀ hU.le hU1 2; rw [← pow_mul] at this; exact this
  have hY0 : 0 ≤ U ^ 2 := sq_nonneg U
  unfold acmU
  dsimp only
  -- `a2h`, `a2l`, `v`
  obtain ⟨fP, eP0⟩ := mulM_err m fu fu (b1023 (by
    rw [← sq, abs_of_nonneg hY0]; exact hY.trans (by norm_num)))
  have eP := weakM eP0
  rw [w52', ← sq, ← hUd] at eP
  set P := val (ExecFloat.Binary.mul u u m)
  have hP0 : 0 ≤ P := by
    have := (abs_le.1 eP).1; rw [abs_of_nonneg hY0] at this
    have hY' : 1 / 2 ^ 104 ≤ U ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hU0 2; rw [div_pow, ← pow_mul] at this
      norm_num at this ⊢; exact this
    linarith only [this, hY']
  have hP1 : P ≤ 2 ^ 51 := by
    have := (abs_le.1 eP).2; rw [abs_of_nonneg hY0] at this; linarith only [this, hY]
  have bAP : |U * U + -P| ≤ 1 := by
    rw [show U * U + -P = -(P - U ^ 2) by ring, abs_neg]
    rw [abs_of_nonneg hY0] at eP; linarith only [eP, hY]
  obtain ⟨fQ, vQ⟩ := fmaM_val m fu fu (neg_fin fP) (by
    rw [val_neg fP]; exact bAP.trans (by norm_num))
  rw [val_neg fP] at vQ
  have eQ := weakM (show |val (ExecFloat.Binary.fma u u (-ExecFloat.Binary.mul u u m) m) -
    (U * U + -P)| ≤ 2 * F64.u * |U * U + -P| + 2 * η by rw [vQ]; exact roundAtM_err m _)
  rw [w52', show U * U + -P = U ^ 2 - P by ring] at eQ
  set Q := val (ExecFloat.Binary.fma u u (-ExecFloat.Binary.mul u u m) m)
  obtain ⟨fV, vV⟩ := addM_spec m fu fu (b1023 (by
    rw [abs_of_pos (by linarith only [hU])]; linarith only [hU1]))
  rw [show U + U = 2 * U by ring, roundAtM_of_onGrid m (onGrid_two_mul (onGrid_val fu))] at vV
  -- `sh`, `sl`
  obtain ⟨fsh, fsl, eS1, eS2⟩ := acmTwo_spec m fP fV hP0 (hP1.trans (by norm_num))
    (by rw [vV]; linarith only [hU0]) (by rw [vV]; linarith only [hU1])
  rw [vV] at eS1 eS2
  set S1 := val (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1
  set S2 := val (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).2
  have hVY : 1 / 2 ^ 60 ≤ 2 * U + U ^ 2 := by linarith only [hU0, hY0]
  obtain ⟨hsum, bS2, bQ⟩ := acm_sum hY0 hY (by linarith only [hU]) (by linarith only [hU1]) hVY
    eP eQ eS1 eS2
  have hs0 := acm_s hY0 (by linarith only [hU]) hVY eP eS1 le_rfl
  have hS51 : 2 * U + U ^ 2 ≤ 2 ^ 51 := by linarith only [hU1, hY]
  have hS10 : 0 ≤ S1 := by
    obtain ⟨s1, -⟩ := abs_le.1 hs0; linarith only [s1, hVY]
  -- `r`
  obtain ⟨fr, vr⟩ := sqrtM_spec m fsh hS10
  have eR := weakM (show |val (ExecFloat.Binary.sqrt (acmTwo m (ExecFloat.Binary.mul u u m)
    (ExecFloat.Binary.add u u m)).1 m) - √S1| ≤ 2 * F64.u * |√S1| + 2 * η by
      rw [vr]; exact roundAtM_err m _)
  rw [w52'] at eR
  set R := val (ExecFloat.Binary.sqrt (acmTwo m (ExecFloat.Binary.mul u u m)
    (ExecFloat.Binary.add u u m)).1 m)
  set q := √(2 * U + U ^ 2) with hqd
  have hqS : q ^ 2 = 2 * U + U ^ 2 := Real.sq_sqrt (by positivity)
  have hq : 1 / 2 ^ 26 ≤ q := by
    rw [hqd]; apply Real.le_sqrt_of_sq_le; linarith only [hU0, hY0]
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hqU : q ≤ U + 1 := by
    rw [hqd]; apply Real.sqrt_le_iff.2; constructor
    · linarith only [hU]
    · nlinarith only []
  obtain ⟨hRq, h13⟩ := asm_r hq hqS (Real.sqrt_nonneg S1) (Real.sq_sqrt hS10) hs0 eR le_rfl
  have hRX : R ≤ U + 1 := by
    rw [vr]
    have hS1X : S1 ≤ (U + 1) ^ 2 := by
      obtain ⟨-, s2⟩ := abs_le.1 hs0; nlinarith only [s2, hSX]
    have := Model.roundAt_mono fmt (Real.sqrt_le_iff.2 ⟨by linarith only [hU], hS1X⟩) m
    rwa [roundAtM_of_onGrid m hX] at this
  obtain ⟨r1, r2⟩ := abs_le.1 hRq
  have hR0 : 0 < R := by linarith only [r1, hq0]
  have hR26 : R ≤ 2 ^ 26 := by linarith only [hRX, hU1]
  -- `e`, `n`, `E2`
  obtain ⟨fe, ve⟩ := fmaM_val m (neg_fin fr) fr fsh (by
    rw [val_neg fr, show -R * R + S1 = S1 - R ^ 2 by ring]
    exact b1023 (h13.trans (by linarith only [hS51])))
  rw [val_neg fr] at ve
  have ee := weakM (show |val (ExecFloat.Binary.fma
      (-ExecFloat.Binary.sqrt (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)
      (ExecFloat.Binary.sqrt (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)
      (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m) - (-R * R + S1)| ≤
    2 * F64.u * |-R * R + S1| + 2 * η by rw [ve]; exact roundAtM_err m _)
  rw [w52', show -R * R + S1 = S1 - R ^ 2 by ring] at ee
  obtain ⟨fn, en⟩ := addM_err m fsl fQ (b1023 (by
    have := abs_add_le S2 Q; linarith only [this, bS2, bQ]))
  have en' := weakM en
  rw [w52'] at en'
  have bE : |val (ExecFloat.Binary.fma
      (-ExecFloat.Binary.sqrt (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)
      (ExecFloat.Binary.sqrt (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)
      (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)| ≤ 2 ^ 2 := by
    have := abs_le_of_sub ee; linarith only [this, h13, hS51]
  have bN : |val (ExecFloat.Binary.add (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).2
      (ExecFloat.Binary.fma u u (-ExecFloat.Binary.mul u u m) m) m)| ≤ 2 ^ 3 := by
    have := abs_le_of_sub en'; have := abs_add_le S2 Q
    linarith only [‹|val _| ≤ |S2 + Q| + _›, this, bS2, bQ]
  obtain ⟨fE2, eE2⟩ := addM_err m fe fn (b1023 (by
    have := abs_add_le (val (ExecFloat.Binary.fma
      (-ExecFloat.Binary.sqrt (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)
      (ExecFloat.Binary.sqrt (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)
      (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)) (val (ExecFloat.Binary.add
        (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).2
        (ExecFloat.Binary.fma u u (-ExecFloat.Binary.mul u u m) m) m))
    linarith only [this, bE, bN]))
  have eE2' := weakM eE2
  rw [w52'] at eE2'
  -- `r + r`, `rl`
  obtain ⟨fRR, vRR⟩ := addM_spec m fr fr (b1023 (by
    rw [abs_of_pos (by linarith only [hR0])]; linarith only [hR26]))
  rw [show R + R = 2 * R by ring, roundAtM_of_onGrid m (onGrid_two_mul (onGrid_val fr))] at vRR
  have bE2 : |val (ExecFloat.Binary.add (ExecFloat.Binary.fma
      (-ExecFloat.Binary.sqrt (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)
      (ExecFloat.Binary.sqrt (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)
      (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m) (ExecFloat.Binary.add
        (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).2
        (ExecFloat.Binary.fma u u (-ExecFloat.Binary.mul u u m) m) m) m)| ≤ 2 ^ 5 := by
    have := abs_le_of_sub eE2'
    have := abs_add_le (val (ExecFloat.Binary.fma
      (-ExecFloat.Binary.sqrt (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)
      (ExecFloat.Binary.sqrt (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)
      (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).1 m)) (val (ExecFloat.Binary.add
        (acmTwo m (ExecFloat.Binary.mul u u m) (ExecFloat.Binary.add u u m)).2
        (ExecFloat.Binary.fma u u (-ExecFloat.Binary.mul u u m) m) m))
    linarith only [‹|val _| ≤ |_ + _| + _›, this, bE, bN]
  have hRR : 1 / 2 ^ 26 ≤ 2 * R := by linarith only [r1, hq]
  have h2R : (0 : ℝ) < 2 * R := by linarith only [hR0]
  obtain ⟨frl, erl⟩ := divM_err m fE2 fRR (by rw [vRR]; exact h2R.ne') (b1023 (by
    rw [vRR, abs_div, abs_of_pos h2R, div_le_iff₀ h2R]
    have := mul_le_mul_of_nonneg_left hRR (by norm_num : (0 : ℝ) ≤ 2 ^ 200)
    linarith only [this, bE2]))
  have erl' := weakM erl
  rw [w52', vRR, show 2 * R = R + R by ring] at erl'
  obtain ⟨k, hrl⟩ := asm_rl hq hqS hsum hs0 hRq h13 ee en' eE2' erl' le_rfl
  have hnew := asm_newton hq0 hRq
  have key : ∀ x : ℝ, |x - (q ^ 2 - R ^ 2) / (2 * R)| ≤ q / 2 ^ 96 → |R + x - q| ≤ q / 2 ^ 95 :=
    fun x hx => by
      have := abs_add_le (R + (q ^ 2 - R ^ 2) / (2 * R) - q) (x - (q ^ 2 - R ^ 2) / (2 * R))
      rw [show R + (q ^ 2 - R ^ 2) / (2 * R) - q + (x - (q ^ 2 - R ^ 2) / (2 * R)) = R + x - q by
        ring] at this
      linarith only [this, hnew, hx, hq0]
  exact ⟨fr, frl, hRX, hRq, key _ k, hrl⟩

end Mathri.Asinh
