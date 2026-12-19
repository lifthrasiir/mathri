/-
The reduction of the binary64 `asinh` program of every mode (`Mathri.Asinh.asmT`) against
`a + √(1 + a²)`, for `2^-26 ≤ a ≤ 2^25`: `sh - bg` and `th - r` exact
(`Mathri.F64.f2s_first_onGrid`), `r + r` exact, the other steps rounded in the mode `m`; then the
real lemmas of `Mathri.Asinh.AnyMode.AsinhErr` (`asm_s`, `asm_r`, `asm_newton`, `asm_rl`, `asm_t`).
-/
module

public import Mathri.Asinh.F64.AnyMode.AsinhFn
import Mathri.Asinh.F64.AnyMode.AsinhErr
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

/-- **`1 + p`** as `sh + sl` in the mode `m`: `sh` the rounding of `1 + p`, and `sl` the
rounding of the exact `1 + p - sh`. -/
private theorem asmOne_spec (m : Mode) {p : Binary64} (fp : Fin64 p) (hp0 : 0 ≤ val p)
    (hp1 : val p ≤ 2 ^ 60) :
    Fin64 (asmOne m p).1 ∧ Fin64 (asmOne m p).2 ∧
      |val (asmOne m p).1 - (1 + val p)| ≤ 1 / 2 ^ 52 * |1 + val p| + 1 / 2 ^ 199 ∧
      |val (asmOne m p).2 - (1 + val p - val (asmOne m p).1)| ≤
        1 / 2 ^ 52 * |1 + val p - val (asmOne m p).1| + 1 / 2 ^ 199 := by
  obtain ⟨f1, v1⟩ := w1_spec
  have key : ∀ {bg sm : Binary64}, Fin64 bg → Fin64 sm → val bg + val sm = 1 + val p →
      |val sm| ≤ |val bg| → 1 ≤ val bg → val bg ≤ 2 ^ 60 →
      Fin64 (ExecFloat.Binary.add bg sm m) ∧
        Fin64 (ExecFloat.Binary.sub sm (ExecFloat.Binary.sub (ExecFloat.Binary.add bg sm m) bg m) m) ∧
        |val (ExecFloat.Binary.add bg sm m) - (1 + val p)| ≤
          1 / 2 ^ 52 * |1 + val p| + 1 / 2 ^ 199 ∧
        |val (ExecFloat.Binary.sub sm (ExecFloat.Binary.sub (ExecFloat.Binary.add bg sm m) bg m) m) -
            (1 + val p - val (ExecFloat.Binary.add bg sm m))| ≤
          1 / 2 ^ 52 * |1 + val p - val (ExecFloat.Binary.add bg sm m)| + 1 / 2 ^ 199 := by
    intro bg sm fb fs hsum hle hb1 hb
    have hP : |val bg + val sm| ≤ 2 ^ 62 := by
      rw [hsum, abs_of_nonneg (by linarith only [hp0])]; linarith only [hp1]
    obtain ⟨fsh, vsh⟩ := addM_spec m fb fs (b1023 (hP.trans (by norm_num)))
    have eS := weakM (show |val (ExecFloat.Binary.add bg sm m) - (val bg + val sm)| ≤
      2 * u * |val bg + val sm| + 2 * η by rw [vsh]; exact roundAtM_err m _)
    rw [w52', hsum] at eS
    have hbg : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val bg| := by
      rw [abs_of_nonneg (by linarith only [hb1])]; exact le_trans (by norm_num) hb1
    have g := onGrid_neg (f2s_first_onGrid m (onGrid_val fb) (onGrid_val fs) hle hbg)
    rw [← vsh, neg_sub] at g
    have bsh : |val (ExecFloat.Binary.add bg sm m)| ≤ 2 ^ 63 := by
      have := abs_le_of_sub eS
      rw [abs_of_nonneg (by linarith only [hp0] : (0 : ℝ) ≤ 1 + val p)] at this
      linarith only [this, hp1]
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
      1 + val p - val (ExecFloat.Binary.add bg sm m) by linarith only [hsum]] at el'
    exact ⟨fsh, fl, eS, el'⟩
  unfold asmOne
  by_cases hc : p < d64 wOne64
  · simp only [hc, ↓reduceIte]
    have h1 := (lt_iff fp f1).1 hc
    rw [v1] at h1
    exact key f1 fp (by rw [v1]) (by rw [v1, abs_one, abs_of_nonneg hp0]; exact h1.le)
      (by rw [v1]) (by rw [v1]; norm_num)
  · simp only [hc, ↓reduceIte]
    have h1 : 1 ≤ val p := by
      by_contra h; push Not at h; exact hc ((lt_iff fp f1).2 (by rw [v1]; exact h))
    exact key fp f1 (by rw [v1]; ring) (by rw [v1, abs_one, abs_of_nonneg hp0]; exact h1) h1 hp1

/-- `√(1 + a²)` as `(r, rl)` in the mode `m`. -/
noncomputable def asmR (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let a2h := ExecFloat.Binary.mul a a m
  let a2l := ExecFloat.Binary.fma a a (-a2h) m
  let s := asmOne m a2h
  let r := ExecFloat.Binary.sqrt s.1 m
  (r, ExecFloat.Binary.div
    (ExecFloat.Binary.add (ExecFloat.Binary.fma (-r) r s.1 m) (ExecFloat.Binary.add s.2 a2l m) m)
    (ExecFloat.Binary.add r r m) m)

theorem asmT_eq (m : Mode) (a : Binary64) : asmT m a =
    (ExecFloat.Binary.add (asmR m a).1 a m,
      ExecFloat.Binary.add (ExecFloat.Binary.sub a
        (ExecFloat.Binary.sub (ExecFloat.Binary.add (asmR m a).1 a m) (asmR m a).1 m) m)
        (asmR m a).2 m) := rfl

/-- The sum `S1 + (S2 + Q)` of `sh`, `sl` and `a2l` against `1 + a²`. -/
private theorem asm_sum {A P Q S1 S2 : ℝ} (hA2 : A ^ 2 ≤ 2 ^ 50) (hP0 : 0 ≤ P)
    (eP : |P - A ^ 2| ≤ 1 / 2 ^ 52 * |A ^ 2| + 1 / 2 ^ 199)
    (eQ : |Q - (A ^ 2 - P)| ≤ 1 / 2 ^ 52 * |A ^ 2 - P| + 1 / 2 ^ 199)
    (eS1 : |S1 - (1 + P)| ≤ 1 / 2 ^ 52 * |1 + P| + 1 / 2 ^ 199)
    (eS2 : |S2 - (1 + P - S1)| ≤ 1 / 2 ^ 52 * |1 + P - S1| + 1 / 2 ^ 199) :
    |S1 + (S2 + Q) - (1 + A ^ 2)| ≤ (1 + A ^ 2) / 2 ^ 100 ∧ |S2| ≤ 2 ∧ |Q| ≤ 2 := by
  have ha0 : 0 ≤ A ^ 2 := sq_nonneg A
  rw [abs_of_nonneg ha0] at eP
  rw [abs_of_nonneg (by linarith only [hP0] : (0 : ℝ) ≤ 1 + P)] at eS1
  obtain ⟨p1, p2⟩ := abs_le.1 eP
  have dP : |A ^ 2 - P| ≤ 1 / 2 ^ 52 * A ^ 2 + 1 / 2 ^ 199 := by
    rw [abs_sub_comm]; exact eP
  have dS : |1 + P - S1| ≤ 1 / 2 ^ 52 * (1 + P) + 1 / 2 ^ 199 := by
    rw [abs_sub_comm]; exact eS1
  have k3 := mul_le_mul_of_nonneg_left dP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have k2 := mul_le_mul_of_nonneg_left dS (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have e : S1 + (S2 + Q) - (1 + A ^ 2) = (S2 - (1 + P - S1)) + (Q - (A ^ 2 - P)) := by ring
  have bQ := abs_le_of_sub eQ
  have bS2 := abs_le_of_sub eS2
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    have := abs_add_le (S2 - (1 + P - S1)) (Q - (A ^ 2 - P))
    linarith only [this, eS2, eQ, k2, k3, p2, ha0, hA2]
  · linarith only [bS2, dS, k2, p2, ha0, hA2]
  · linarith only [bQ, dP, k3, ha0, hA2]

set_option maxHeartbeats 1000000 in
/-- **`√(1 + a²)`** as `r + rl` in the mode `m`. -/
theorem asmR_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a)
    (ha1 : val a ≤ 2 ^ 25) :
    Fin64 (asmR m a).1 ∧ Fin64 (asmR m a).2 ∧ val a ≤ val (asmR m a).1 ∧
      |val (asmR m a).1 - √(1 + val a ^ 2)| ≤ √(1 + val a ^ 2) / 2 ^ 49 ∧
      |val (asmR m a).1 + val (asmR m a).2 - √(1 + val a ^ 2)| ≤ √(1 + val a ^ 2) / 2 ^ 95 ∧
      |val (asmR m a).2| ≤ 6 * √(1 + val a ^ 2) / 2 ^ 51 := by
  set A := val a with hAd
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) ha0
  have hA2 : A ^ 2 ≤ 2 ^ 50 := by
    have := pow_le_pow_left₀ hA.le ha1 2; rw [← pow_mul] at this; exact this
  have ha0' : 0 ≤ A ^ 2 := sq_nonneg A
  unfold asmR
  dsimp only
  -- `a2h`, `a2l`
  obtain ⟨fP, eP0⟩ := mulM_err m fa fa (b1023 (by
    rw [← sq, abs_of_nonneg ha0']; exact hA2.trans (by norm_num)))
  have eP := weakM eP0
  rw [w52', ← sq, ← hAd] at eP
  set P := val (ExecFloat.Binary.mul a a m)
  have hP0 : 0 ≤ P := by
    have hA2' : 1 / 2 ^ 52 ≤ A ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) ha0 2; rw [div_pow, ← pow_mul] at this
      norm_num at this ⊢; exact this
    rw [abs_of_nonneg ha0'] at eP; have := (abs_le.1 eP).1; linarith only [this, hA2']
  have hP1 : P ≤ 2 ^ 51 := by
    rw [abs_of_nonneg ha0'] at eP; have := (abs_le.1 eP).2; linarith only [this, hA2]
  have bAP : |A * A + -P| ≤ 1 := by
    rw [show A * A + -P = -(P - A ^ 2) by ring, abs_neg]
    rw [abs_of_nonneg ha0'] at eP; linarith only [eP, hA2]
  obtain ⟨fQ, vQ⟩ := fmaM_val m fa fa (neg_fin fP) (by
    rw [val_neg fP]; exact bAP.trans (by norm_num))
  rw [val_neg fP] at vQ
  have eQ := weakM (show |val (ExecFloat.Binary.fma a a (-ExecFloat.Binary.mul a a m) m) -
    (A * A + -P)| ≤ 2 * u * |A * A + -P| + 2 * η by rw [vQ]; exact roundAtM_err m _)
  rw [w52', show A * A + -P = A ^ 2 - P by ring] at eQ
  set Q := val (ExecFloat.Binary.fma a a (-ExecFloat.Binary.mul a a m) m)
  -- `sh`, `sl`
  obtain ⟨fsh, fsl, eS1, eS2⟩ := asmOne_spec m fP hP0 (hP1.trans (by norm_num))
  set S1 := val (asmOne m (ExecFloat.Binary.mul a a m)).1
  set S2 := val (asmOne m (ExecFloat.Binary.mul a a m)).2
  obtain ⟨hsum, bS2, bQ⟩ := asm_sum hA2 hP0 eP eQ eS1 eS2
  obtain ⟨hs0, hS1a⟩ := asm_s hA2 eP eS1 le_rfl
  have hS10 : 0 ≤ S1 := by linarith only [hS1a, ha0']
  -- `r`
  obtain ⟨fr, vr⟩ := sqrtM_spec m fsh hS10
  have eR := weakM (show |val (ExecFloat.Binary.sqrt (asmOne m (ExecFloat.Binary.mul a a m)).1 m) -
    √S1| ≤ 2 * u * |√S1| + 2 * η by rw [vr]; exact roundAtM_err m _)
  rw [w52'] at eR
  set R := val (ExecFloat.Binary.sqrt (asmOne m (ExecFloat.Binary.mul a a m)).1 m)
  set q := √(1 + A ^ 2) with hqd
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by linarith only [ha0'])
  have hqS : q ^ 2 = 1 + A ^ 2 := Real.sq_sqrt (by positivity)
  have hqA : q ≤ 1 + A := by nlinarith only [hqS, hq1, hA]
  obtain ⟨hRq, h13⟩ := asm_r (le_trans (by norm_num) hq1) hqS (Real.sqrt_nonneg S1) (Real.sq_sqrt hS10) hs0 eR le_rfl
  have hRA : A ≤ R := by
    rw [vr]
    have := Model.roundAt_mono fmt ((Real.le_sqrt' hA).2 (show A ^ 2 ≤ S1 by
      linarith only [hS1a])) m
    rwa [roundAtM_of_onGrid m (onGrid_val fa)] at this
  obtain ⟨r1, r2⟩ := abs_le.1 hRq
  have hR0 : 0 < R := by linarith only [hRA, hA]
  have hR26 : R ≤ 2 ^ 26 := by linarith only [r2, hqA, ha1, hq1]
  -- `e`, `n`, `E2`
  obtain ⟨fe, ve⟩ := fmaM_val m (neg_fin fr) fr fsh (by
    rw [val_neg fr, show -R * R + S1 = S1 - R ^ 2 by ring]
    exact b1023 (h13.trans (by linarith only [hA2])))
  rw [val_neg fr] at ve
  have ee := weakM (show |val (ExecFloat.Binary.fma
      (-ExecFloat.Binary.sqrt (asmOne m (ExecFloat.Binary.mul a a m)).1 m)
      (ExecFloat.Binary.sqrt (asmOne m (ExecFloat.Binary.mul a a m)).1 m)
      (asmOne m (ExecFloat.Binary.mul a a m)).1 m) - (-R * R + S1)| ≤
    2 * u * |-R * R + S1| + 2 * η by rw [ve]; exact roundAtM_err m _)
  rw [w52', show -R * R + S1 = S1 - R ^ 2 by ring] at ee
  obtain ⟨fn, en⟩ := addM_err m fsl fQ (b1023 (by
    have := abs_add_le S2 Q; linarith only [this, bS2, bQ]))
  have en' := weakM en
  rw [w52'] at en'
  have bE : |val (ExecFloat.Binary.fma
      (-ExecFloat.Binary.sqrt (asmOne m (ExecFloat.Binary.mul a a m)).1 m)
      (ExecFloat.Binary.sqrt (asmOne m (ExecFloat.Binary.mul a a m)).1 m)
      (asmOne m (ExecFloat.Binary.mul a a m)).1 m)| ≤ 2 ^ 2 := by
    have := abs_le_of_sub ee; linarith only [this, h13, hA2]
  have bN : |val (ExecFloat.Binary.add (asmOne m (ExecFloat.Binary.mul a a m)).2
      (ExecFloat.Binary.fma a a (-ExecFloat.Binary.mul a a m) m) m)| ≤ 2 ^ 3 := by
    have := abs_le_of_sub en'; have := abs_add_le S2 Q
    linarith only [‹|val _| ≤ |S2 + Q| + _›, this, bS2, bQ]
  obtain ⟨fE2, eE2⟩ := addM_err m fe fn (b1023 (by
    have := abs_add_le (val (ExecFloat.Binary.fma
      (-ExecFloat.Binary.sqrt (asmOne m (ExecFloat.Binary.mul a a m)).1 m)
      (ExecFloat.Binary.sqrt (asmOne m (ExecFloat.Binary.mul a a m)).1 m)
      (asmOne m (ExecFloat.Binary.mul a a m)).1 m)) (val (ExecFloat.Binary.add
        (asmOne m (ExecFloat.Binary.mul a a m)).2
        (ExecFloat.Binary.fma a a (-ExecFloat.Binary.mul a a m) m) m))
    linarith only [this, bE, bN]))
  have eE2' := weakM eE2
  rw [w52'] at eE2'
  -- `r + r`, `rl`
  obtain ⟨fRR, vRR⟩ := addM_spec m fr fr (b1023 (by
    rw [abs_of_pos (by linarith only [hR0])]; linarith only [hR26]))
  rw [show R + R = 2 * R by ring, roundAtM_of_onGrid m (onGrid_two_mul (onGrid_val fr))] at vRR
  have bE2 : |val (ExecFloat.Binary.add (ExecFloat.Binary.fma
      (-ExecFloat.Binary.sqrt (asmOne m (ExecFloat.Binary.mul a a m)).1 m)
      (ExecFloat.Binary.sqrt (asmOne m (ExecFloat.Binary.mul a a m)).1 m)
      (asmOne m (ExecFloat.Binary.mul a a m)).1 m) (ExecFloat.Binary.add
        (asmOne m (ExecFloat.Binary.mul a a m)).2
        (ExecFloat.Binary.fma a a (-ExecFloat.Binary.mul a a m) m) m) m)| ≤ 2 ^ 5 := by
    have := abs_le_of_sub eE2'
    have := abs_add_le (val (ExecFloat.Binary.fma
      (-ExecFloat.Binary.sqrt (asmOne m (ExecFloat.Binary.mul a a m)).1 m)
      (ExecFloat.Binary.sqrt (asmOne m (ExecFloat.Binary.mul a a m)).1 m)
      (asmOne m (ExecFloat.Binary.mul a a m)).1 m)) (val (ExecFloat.Binary.add
        (asmOne m (ExecFloat.Binary.mul a a m)).2
        (ExecFloat.Binary.fma a a (-ExecFloat.Binary.mul a a m) m) m))
    linarith only [‹|val _| ≤ |_ + _| + _›, this, bE, bN]
  have hRR : 1 / 2 ^ 26 ≤ 2 * R := by linarith only [hRA, ha0]
  have h2R : (0 : ℝ) < 2 * R := by linarith only [hR0]
  obtain ⟨frl, erl⟩ := divM_err m fE2 fRR (by rw [vRR]; exact h2R.ne') (b1023 (by
    rw [vRR, abs_div, abs_of_pos h2R, div_le_iff₀ h2R]
    have := mul_le_mul_of_nonneg_left hRR (by norm_num : (0 : ℝ) ≤ 2 ^ 200)
    linarith only [this, bE2]))
  have erl' := weakM erl
  rw [w52', vRR, show 2 * R = R + R by ring] at erl'
  obtain ⟨k, hrl⟩ := asm_rl (le_trans (by norm_num) hq1) hqS hsum hs0 hRq h13 ee en' eE2' erl' le_rfl
  have hnew := asm_newton (by linarith only [hq1]) hRq
  have key : ∀ x : ℝ, |x - (q ^ 2 - R ^ 2) / (2 * R)| ≤ q / 2 ^ 96 → |R + x - q| ≤ q / 2 ^ 95 :=
    fun x hx => by
      have := abs_add_le (R + (q ^ 2 - R ^ 2) / (2 * R) - q) (x - (q ^ 2 - R ^ 2) / (2 * R))
      rw [show R + (q ^ 2 - R ^ 2) / (2 * R) - q + (x - (q ^ 2 - R ^ 2) / (2 * R)) = R + x - q by
        ring] at this
      linarith only [this, hnew, hx, hq1]
  exact ⟨fr, frl, hRA, hRq, key _ k, hrl⟩

end Mathri.Asinh
