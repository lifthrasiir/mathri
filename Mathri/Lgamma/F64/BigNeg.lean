/-
`lgamma` from `-184` down: `t = x - rint(x)` (`1/2` from `2^51` on), `E = log|t| - log Γ(1+t) -
log Γ(1-t)` (`lgEN_spec`), and `lgBigN = -lgBig(-x, E)` faithful to `lgam x` (`lgBigN_spec`).
-/
module

public import Mathri.Lgamma.F64.BigSpec
public import Mathri.Lgamma.F64.Tiny
public import Mathri.Lgamma.F64.L1
public import Mathri.Tgamma.F64.Red
import Mathri.Lgamma.F64.BigOps
import Mathri.Lgamma.F64.Wrap
import Mathri.Tgamma.F64.NegErr
import Mathri.Tgamma.F64.NegLog
import Mathri.Tgamma.F64.DD
import Mathri.F64.EFT
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Pow (Close64 infOf64)
open Mathri.Tgamma (wMagic wHalf64 tg_consts tg_rint sub_rint_exact gg_ge_one gamma_refl rerr)

set_option exponentiation.threshold 2000

/-- `2^51`. -/
def w2p51 : Nat := 0x4320000000000000

/-- `t = x - rint(x)` below `2^51` in magnitude, `1/2` from there on. -/
noncomputable def lgEt (x : Binary64) : Binary64 :=
  if decide (absX x < f64w w2p51) then x - ((x + f64w wMagic) - f64w wMagic) else f64w wHalf64

/-- `E = log|t| - log Γ(1+t) - log Γ(1-t)`. -/
noncomputable def lgEN (nf : Bool) (L : L64Words) (t : Binary64) : Binary64 :=
  let g1 := lgGc t
  let g2 := lgGc (-t)
  let Lt := lnK nf L (absX t)
  (Lt.1 - (g1.1 + g2.1)) + (Lt.2 - (g1.2 + g2.2))

/-- `lgamma(x)` for `x ≤ -184`. -/
noncomputable def lgBigN (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 :=
  -(lgBig nf L true (-x) (lgEN nf L (lgEt x)))

private theorem c51 : Fin64 (f64w w2p51) ∧ val (f64w w2p51) = ((2 ^ 51 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

/-- **The reduction**: `t = x - n`, `0 < |t| ≤ 1/2`, on the grid of `2^-45`. -/
theorem lgEt_spec {x : Binary64} (fx : Fin64 x) (h1 : val x ≤ -184) (hni : ∀ j : ℤ, val x ≠ j) :
    ∃ n : ℤ, Fin64 (lgEt x) ∧ val (lgEt x) = val x - n ∧ val x - n ≠ 0 ∧ |val x - n| ≤ 1 / 2 ∧
      ∃ N : ℤ, val (lgEt x) = N * 2 ^ (-45 : ℤ) := by
  obtain ⟨fa, va⟩ := absX_spec fx
  obtain ⟨f5, v5⟩ := c51
  push_cast at v5
  obtain ⟨K, hK⟩ := exists_int_of_le (onGrid_val fx) 7 (by
    rw [abs_of_neg (by linarith only [h1])]; norm_num; linarith only [h1])
  unfold lgEt
  by_cases hb : |val x| < 2 ^ 51
  · rw [ite_eq_left (by rw [(ltd fa f5).2 (by rw [va, v5]; exact hb)])]
    obtain ⟨M, hM, -, -, fr, vr⟩ := tg_rint fx hb.le
    obtain ⟨ft, vt⟩ := sub_rint_exact fx fr vr hM
    refine ⟨M, ft, vt, fun h => hni M (by linarith only [h]), hM, K - M * 2 ^ 45, ?_⟩
    rw [vt, hK]; push_cast
    rw [sub_mul, mul_assoc,
      show (35184372088832 : ℝ) * 2 ^ (-45 : ℤ) = 1 by norm_num, mul_one]
  · rw [ite_eq_right (by rw [decide_eq_true_iff, lt_iff fa f5, va, v5]; exact hb)]
    obtain ⟨⟨-, -⟩, -, -, ⟨fh, vh⟩⟩ := tg_consts
    obtain ⟨J, hJ⟩ := exists_int_of_le (onGrid_val fx) 51 (not_lt.1 hb)
    rw [show (51 : ℤ) - 52 = -1 by norm_num] at hJ
    have hodd : J % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one J with h | h
      · exfalso
        apply hni (J / 2)
        rw [hJ]
        have : J = 2 * (J / 2) := by omega
        conv_lhs => rw [this]
        push_cast; rw [mul_comm (2 : ℝ), mul_assoc]; norm_num
      · exact h
    have hJ2 : J = 2 * (J / 2) + 1 := by omega
    have hx : val x = (J / 2 : ℤ) + 1 / 2 := by
      rw [hJ]; conv_lhs => rw [hJ2]
      push_cast; norm_num; ring
    refine ⟨J / 2, fh, ?_, ?_, ?_, 2 ^ 44, ?_⟩
    · rw [vh, hx]; norm_num
    · rw [hx]; norm_num
    · rw [hx]; norm_num
    · rw [vh]; norm_num

/-- `0 ≤ log(Γ(1+t)Γ(1-t)) ≤ log(π/2)`. -/
private theorem log_gg {t : ℝ} (h0 : t ≠ 0) (h1 : |t| ≤ 1 / 2) :
    0 ≤ Real.log (Real.Gamma (1 + t) * Real.Gamma (1 - t)) ∧
      Real.log (Real.Gamma (1 + t) * Real.Gamma (1 - t)) ≤ 5709 / 10000 := by
  have g1 := gg_ge_one h0 h1
  have g2 := gg_le h0 h1
  refine ⟨Real.log_nonneg g1, ?_⟩
  have := Real.log_le_sub_one_of_pos (by linarith only [g1] :
    0 < Real.Gamma (1 + t) * Real.Gamma (1 - t))
  have := Real.pi_lt_d4
  linarith only [this, g2, ‹Real.log _ ≤ _›]

/-- `log|t|` between `-31.2` and `-0.69` for `t` on the grid of `2^-45`, `0 < |t| ≤ 1/2`. -/
private theorem log_t {T : ℝ} (h0 : T ≠ 0) (h1 : |T| ≤ 1 / 2) {N : ℤ} (hN : T = N * 2 ^ (-45 : ℤ)) :
    -(312 / 10) ≤ Real.log |T| ∧ Real.log |T| ≤ -(69 / 100) := by
  have hT0 : 0 < |T| := abs_pos.2 h0
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  constructor
  · have hN0 : N ≠ 0 := by rintro rfl; apply h0; rw [hN]; simp
    have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
    have hT : (2 : ℝ) ^ (-45 : ℤ) ≤ |T| := by
      rw [hN, abs_mul, abs_of_pos (two_zpow_pos _)]
      nlinarith only [hN1, two_zpow_pos (-45 : ℤ)]
    have := Real.log_le_log (two_zpow_pos _) hT
    have e : Real.log ((2 : ℝ) ^ (-45 : ℤ)) = -45 * Real.log 2 := by rw [Real.log_zpow]; norm_num
    rw [e] at this
    norm_num at hl2'
    linarith only [this, hl2']
  · have := Real.log_le_log hT0 h1
    rw [one_div, Real.log_inv] at this
    norm_num at hl2
    linarith only [this, hl2]

set_option maxHeartbeats 400000 in
/-- **`E`** within `9·2^-50` of `log|t| - log(Γ(1+t)Γ(1-t))`, `|E| ≤ 32`. -/
theorem lgEN_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {t : Binary64} (ft : Fin64 t)
    (ht0 : val t ≠ 0) (ht : |val t| ≤ 1 / 2) {N : ℤ} (hN : val t = N * 2 ^ (-45 : ℤ)) :
    Fin64 (lgEN nf L t) ∧
      |val (lgEN nf L t) - (Real.log |val t| -
        Real.log (Real.Gamma (1 + val t) * Real.Gamma (1 - val t)))| ≤ 9 / 2 ^ 50 ∧
      |val (lgEN nf L t)| ≤ 32 := by
  have hη : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  obtain ⟨lT1, lT2⟩ := log_t ht0 ht hN
  obtain ⟨lG1, lG2⟩ := log_gg ht0 ht
  have hT1 : 0 < 1 + val t := by have := (abs_le.1 ht).1; linarith only [this]
  have hT2 : 0 < 1 - val t := by have := (abs_le.1 ht).2; linarith only [this]
  have hlog := Real.log_mul (Real.Gamma_pos_of_pos hT1).ne' (Real.Gamma_pos_of_pos hT2).ne'
  rw [hlog] at lG1 lG2 ⊢
  -- the cells
  have hN' : val t = ((N * 2 ^ 63 : ℤ) : ℝ) * 2 ^ (-108 : ℤ) := by
    rw [hN]; push_cast; rw [mul_assoc]; congr 1; norm_num
  obtain ⟨fa1, fb1, e1, bb1⟩ := lgGc_spec ft ht hN'
  have fn := neg_fin ft
  have vn := val_neg ft
  obtain ⟨fa2, fb2, e2, bb2⟩ := lgGc_spec fn (by rw [vn, abs_neg]; exact ht)
    (N := -(N * 2 ^ 63)) (by rw [vn, hN']; push_cast; ring)
  rw [vn, ← sub_eq_add_neg] at e2
  -- the logarithm
  obtain ⟨fq, vq⟩ := absX_spec ft
  obtain ⟨fH, fLo, eL, bLo, -, -⟩ := lnK_spec nf hL fq (by rw [vq]; exact abs_pos.2 ht0)
    (by rw [vq]; intro h; rw [h] at ht; norm_num at ht)
  rw [vq, abs_of_neg (show Real.log |val t| < 0 by linarith only [lT2])] at eL bLo
  unfold lgEN
  dsimp only
  set g1 := lgGc t
  set g2 := lgGc (-t)
  set Lt := lnK nf L (absX t)
  set A := Real.log (Real.Gamma (1 + val t))
  set B := Real.log (Real.Gamma (1 - val t))
  set ℓ := Real.log |val t|
  have e1' := abs_le.1 e1
  have e2' := abs_le.1 e2
  have b1' := abs_le.1 bb1
  have b2' := abs_le.1 bb2
  have eL' := abs_le.1 eL
  have bLo' := abs_le.1 bLo
  -- S1 = a1 + a2
  have z1 : |val g1.1 + val g2.1| ≤ 61 / 100 := by
    rw [abs_le]; constructor <;> linarith only [e1'.1, e1'.2, e2'.1, e2'.2, b1'.1, b1'.2, b2'.1,
      b2'.2, lG1, lG2]
  obtain ⟨fS1, -⟩ := addW fa1 fa2 (by
    have : |val g1.1| ≤ 3 := by
      have := lgam1_small ht
      unfold lgam at this; rw [abs_of_pos (Real.Gamma_pos_of_pos hT1)] at this
      rw [abs_le] at this ⊢; constructor <;> linarith only [this.1, this.2, e1'.1, e1'.2, b1'.1, b1'.2, ht]
    have : |val g2.1| ≤ 3 := by
      have := lgam1_small (x := -val t) (by rw [abs_neg]; exact ht)
      unfold lgam at this
      rw [← sub_eq_add_neg, abs_of_pos (Real.Gamma_pos_of_pos hT2), abs_neg] at this
      rw [abs_le] at this ⊢; constructor <;> linarith only [this.1, this.2, e2'.1, e2'.2, b2'.1, b2'.2, ht]
    linarith)
  have eS1 := rerr (val g1.1 + val g2.1)
  rw [← add_val fS1] at eS1
  set S1 := g1.1 + g2.1
  have eS1' := abs_le.1 eS1
  -- D1 = H - S1
  have z2 : |val Lt.1 - val S1| ≤ 32 := by
    rw [abs_le]; constructor <;> linarith only [eS1'.1, eS1'.2, z1, (abs_le.1 z1).1, (abs_le.1 z1).2,
      eL'.1, eL'.2, bLo'.1, bLo'.2, lT1, lT2, hη]
  obtain ⟨fD1, -⟩ := subW fH fS1 (by
    have : |val Lt.1| ≤ 33 := by
      rw [abs_le]; constructor <;> linarith only [eL'.1, eL'.2, bLo'.1, bLo'.2, lT1, lT2]
    have : |val S1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [eS1'.1, eS1'.2, z1, (abs_le.1 z1).1, (abs_le.1 z1).2, hη]
    linarith)
  have eD1 := rerr (val Lt.1 - val S1)
  rw [← sub_val fD1] at eD1
  set D1 := Lt.1 - S1
  have eD1' := abs_le.1 eD1
  -- S2 = b1 + b2
  obtain ⟨fS2, -⟩ := addW fb1 fb2 (by linarith only [bb1, bb2])
  have eS2 := rerr (val g1.2 + val g2.2)
  rw [← add_val fS2] at eS2
  set S2 := g1.2 + g2.2
  have eS2' := abs_le.1 eS2
  have z3 : |val g1.2 + val g2.2| ≤ 1 / 2 ^ 5 := by
    rw [abs_le]; constructor <;> linarith only [b1'.1, b1'.2, b2'.1, b2'.2]
  -- D2 = Lo - S2
  have z4 : |val Lt.2 - val S2| ≤ 1 / 10 := by
    rw [abs_le]; constructor <;> linarith only [eS2'.1, eS2'.2, z3, (abs_le.1 z3).1, (abs_le.1 z3).2,
      bLo'.1, bLo'.2, lT1, hη]
  obtain ⟨fD2, -⟩ := subW fLo fS2 (by
    have : |val S2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [eS2'.1, eS2'.2, z3, (abs_le.1 z3).1, (abs_le.1 z3).2, hη]
    linarith only [this, bLo, lT1])
  have eD2 := rerr (val Lt.2 - val S2)
  rw [← sub_val fD2] at eD2
  set D2 := Lt.2 - S2
  have eD2' := abs_le.1 eD2
  -- E = D1 + D2
  have z5 : |val D1 + val D2| ≤ 318 / 10 := by
    rw [abs_le]; constructor <;> linarith only [eD1'.1, eD1'.2, eD2'.1, eD2'.2, z2, z4, eS1'.1,
      eS1'.2, eS2'.1, eS2'.2, z1, z3, e1'.1, e1'.2, e2'.1, e2'.2, eL'.1, eL'.2, lT1, lT2, lG1, lG2, hη]
  obtain ⟨fE, -⟩ := addW fD1 fD2 (by
    have := abs_le_of_sub eD1; have := abs_le_of_sub eD2
    linarith)
  have eE := rerr (val D1 + val D2)
  rw [← add_val fE] at eE
  have eE' := abs_le.1 eE
  have fin : |val (D1 + D2) - (ℓ - (A + B))| ≤ 9 / 2 ^ 50 := by
    rw [abs_le]; constructor <;> linarith only [eE'.1, eE'.2, eD1'.1, eD1'.2, eD2'.1, eD2'.2, z5, z2,
      z4, eS1'.1, eS1'.2, eS2'.1, eS2'.2, z1, z3, e1'.1, e1'.2, e2'.1, e2'.2, eL'.1, eL'.2, lT1, hη]
  refine ⟨fE, fin, ?_⟩
  have := abs_le_of_sub fin
  have : |ℓ - (A + B)| ≤ 31.2 + 0.5709 := by
    rw [abs_le]; constructor <;> linarith only [lT1, lT2, lG1, lG2]
  linarith

/-- Negation keeps `Close64` (for a positive target). -/
theorem close64_negz {z : Binary64} {F : ℝ} (hF : 0 < F) (h : Close64 z F 0) :
    Close64 (-z) (-F) 0 := by
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · refine Or.inl ⟨neg_fin hf, ?_⟩
    rw [val_neg hf, ulp_neg, show -val z - -F = -(val z - F) by ring, abs_neg]
    exact hb
  · refine Or.inr ⟨?_, by rw [abs_neg, ulp_neg]; exact hb⟩
    rw [hi]
    unfold infOf64
    rw [ite_eq_right (not_lt.2 hF.le), ite_eq_left (by linarith only [hF])]
    decide +kernel

/-- `log|Γ(x)|` for `x = n + t` negative: `log G - log|t| - log y - log Γ(y)`, `y = -x`. -/
private theorem lgam_refl {Y t : ℝ} {n : ℤ} (hx : -Y = n + t) (ht0 : t ≠ 0) (ht : |t| ≤ 1 / 2)
    (hY : 0 < Y) :
    lgam (-Y) = Real.log (Real.Gamma (1 + t) * Real.Gamma (1 - t)) - Real.log |t| - Real.log Y -
      lgam Y := by
  have hT1 : 0 < 1 + t := by have := (abs_le.1 ht).1; linarith only [this]
  have hT2 : 0 < 1 - t := by have := (abs_le.1 ht).2; linarith only [this]
  have hG : 0 < Real.Gamma (1 + t) * Real.Gamma (1 - t) :=
    mul_pos (Real.Gamma_pos_of_pos hT1) (Real.Gamma_pos_of_pos hT2)
  have hGY := Real.Gamma_pos_of_pos hY
  have h1 : |(-1 : ℝ) ^ n| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  unfold lgam
  rw [gamma_refl hx ht0 (by linarith only [ht]) hY, abs_div, abs_mul ((-1 : ℝ) ^ n), h1, one_mul,
    abs_of_pos hG, abs_mul t, abs_of_pos (mul_pos hY hGY),
    Real.log_div hG.ne' (by positivity), Real.log_mul (abs_pos.2 ht0).ne' (by positivity),
    Real.log_mul hY.ne' hGY.ne', abs_of_pos hGY]
  ring

/-- **From `-184` down**: `lgBigN` is faithful to `lgam x`. -/
theorem lgBigN_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h1 : val x ≤ -184) (hni : ∀ j : ℤ, val x ≠ j) :
    Close64 (lgBigN nf L x) (lgam (val x)) 0 := by
  obtain ⟨n, ft, vt, ht0, ht, N, hN⟩ := lgEt_spec fx h1 hni
  obtain ⟨fE, eE, bE⟩ := lgEN_spec nf hL ft (by rw [vt]; exact ht0) (by rw [vt]; exact ht) hN
  rw [vt] at eE
  have fy := neg_fin fx
  have vy := val_neg fx
  have h2 : val (-x) < 2 ^ 1015 := by
    rw [vy]
    by_contra hc
    obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fx) 52 (by
      rw [abs_of_neg (by linarith only [h1])]
      have : (2 : ℝ) ^ (52 : ℤ) ≤ 2 ^ 1015 := by norm_num
      linarith only [this, not_lt.1 hc])
    exact hni k (by rw [hk]; norm_num)
  have hY : 184 ≤ val (-x) := by rw [vy]; linarith only [h1]
  have hst := bg_stir hY
  have hx : -val (-x) = n + (val x - n) := by rw [vy]; ring
  have hr := lgam_refl hx ht0 ht (by linarith only [hY])
  rw [vy, neg_neg] at hr
  have hlog : Real.log (val (-x)) * 1 = Real.log (val (-x)) := mul_one _
  have hΦ : |bgPhi true (val (-x)) (val (lgEN nf L (lgEt x))) - -lgam (val x)| ≤ 1 / 2 ^ 46 := by
    have e : bgPhi true (val (-x)) (val (lgEN nf L (lgEt x))) - -lgam (val x) =
        (bgPhi false (val (-x)) 0 - lgam (val (-x))) +
          (val (lgEN nf L (lgEt x)) - (Real.log |val x - n| -
            Real.log (Real.Gamma (1 + (val x - n)) * Real.Gamma (1 - (val x - n))))) := by
      rw [hr, vy]; unfold bgPhi bgS; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [hst, eE]
  have hc := lgBig_close nf hL true fy fE hY h2 bE hΦ
  have hF : 0 < -lgam (val x) := by
    obtain ⟨Φ1, -⟩ := bgPhi_lb true hY h2.le bE
    have k1 : 1 ≤ Real.log (val (-x)) := by
      rw [Real.le_log_iff_exp_le (by linarith only [hY])]
      linarith only [Real.exp_one_lt_d9, hY]
    have k2 := (abs_le.1 hΦ).2
    linarith only [Φ1, k1, k2]
  unfold lgBigN
  have := close64_negz hF hc
  rwa [neg_neg] at this

end Mathri.Lgamma
