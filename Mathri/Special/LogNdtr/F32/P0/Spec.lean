/-
`mathri_log_ndtrf_p0` (`Mathri.Special.LogNdtr.lnFn`) keeps its promise in round-to-nearest, for any binary64
`erfc`, `log(1 + ·)` and `log` within 1, 1 and 2 ulp: the binary64 `y` that is rounded is within
`2^-26·|log Φ(x)|` of `log Φ(x)` (`near_neg`, `near_pos`, `far_spec`; the kernels are far closer, `2^-33` and
`2^-31`), which makes `rnd(y)` faithful.
-/
module

public import Mathri.Special.LogNdtr.F32.P0.Far
public import Mathri.Special.LogNdtr.F32.P0.Ends
import Mathri.Erf.F32.Poly
import Mathri.F64.ModeDiv
import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Decode
import FloatLib.Tactic.FloatDecide
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.LogNdtr

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.F32 (inf32 ninf32 zero32)
open FloatLib.Floats.Formats.Flocq (bpow bpow_binaryRadix)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The last rounding of a `y` near `F`. -/
theorem rnd_near {y : Binary64} {F : ℝ} (h : NearF y F) :
    F32.Fin32 (rndM .nearest y) ∧ |F32.val (rndM .nearest y) - F| ≤ F32.ulp F := by
  obtain ⟨yf, ye, ym, -⟩ := h
  obtain ⟨f, v⟩ := rnd_spec_max yf ym
  refine ⟨f, ?_⟩
  have hw : |F32.val (rndM .nearest y) - val y| ≤ |Model.roundAt F32.fmt (val y) - val y| := by
    have : F32.val (rndM .nearest y) = Model.roundAt F32.fmt (val y) := v
    rw [this]
  refine F32.faithful_of_le hw ((ye.trans ?_).trans (F32.half_ulp_rel F))
  have : (1 : ℝ) / 2 ^ 26 ≤ 2 ^ (-25 : ℤ) := by norm_num
  exact mul_le_mul_of_nonneg_right this (abs_nonneg F)

theorem wa_top : F32.wordAbs32 0x41640000 = 57 / 4 := by unfold F32.wordAbs32; norm_num
theorem wa_far : F32.wordAbs32 0x41f00000 = 30 := by unfold F32.wordAbs32; norm_num
theorem wa_last : F32.wordAbs32 0x5fb504f2 = 11863282 * 2 ^ 41 := by
  unfold F32.wordAbs32; norm_num
theorem wa_end : F32.wordAbs32 0x5fb504f3 = 11863283 * 2 ^ 41 := by
  unfold F32.wordAbs32; norm_num
theorem wa_out : F32.wordAbs32 0x5fb504f4 = 11863284 * 2 ^ 41 := by
  unfold F32.wordAbs32; norm_num

private theorem lt_w {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) {v : ℝ}
    (hv : F32.wordAbs32 c = v) (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ c) : |F32.val x| ≤ v := by
  have hcmp := F32.word_cmp32 hx hc
  rw [hv] at hcmp
  rcases h.lt_or_eq with h' | h'
  · exact (hcmp.1 h').le
  · exact (hcmp.2.1 h').le

private theorem ge_w {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) {v : ℝ}
    (hv : F32.wordAbs32 c = v) (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : v ≤ |F32.val x| := by
  have hcmp := F32.word_cmp32 hx hc
  rw [hv] at hcmp
  rcases h.lt_or_eq with h' | h'
  · exact (hcmp.2.2 h').le
  · exact (hcmp.2.1 h'.symm).ge

/-- `log Φ` is monotone enough: below `-0x1.6a09e8p+64` it is at most `-2^128`. -/
private theorem out_real {a : ℝ} (ha : 11863284 * 2 ^ 41 ≤ a) : logNdtrR (-a) ≤ -2 ^ 128 := by
  have h30 : 30 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := by linarith only [h30]
  have h := logNdtr_far h30
  set v := 1 / a ^ 2 with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 / 900 := by
    rw [hv]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [h30])
  have hG1 : 9 / 10 ≤ farG v := by
    unfold farG; have := sq_nonneg v; linarith only [this, hv1]
  have hG2 : farG v ≤ 1 := by
    unfold farG; have := mul_nonneg hv0.le (by linarith only [hv1] : 0 ≤ 1 - 3 * v)
    rw [pow_two]; linarith only [this]
  have hr0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hK1 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [Real.one_le_sqrt]; linarith only [Real.pi_gt_three]
  have hq0 : 0 < (√(2 * Real.pi))⁻¹ / a := by positivity
  have hq1 : (√(2 * Real.pi))⁻¹ / a ≤ 1 / 30 := by
    rw [div_le_iff₀ ha0]; linarith only [hK1, h30]
  have hqp : 0 < (√(2 * Real.pi))⁻¹ / a * farG v := mul_pos hq0 (by linarith only [hG1])
  have hqu : (√(2 * Real.pi))⁻¹ / a * farG v ≤ 1 / 30 := by
    have := mul_le_mul hq1 hG2 (by linarith only [hG1]) (by norm_num); linarith only [this]
  have hneg := Real.log_le_sub_one_of_pos hqp
  have h3 := (abs_le.1 h).2
  have h6 : (1 : ℝ) / 10 ^ 7 ≤ 1 / 10 := by norm_num
  have h4 : (11863284 * 2 ^ 41) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  have h5 : (2 : ℝ) ^ 128 ≤ (11863284 * 2 ^ 41) ^ 2 / 2 := by norm_num
  linarith only [h3, hneg, hqu, h4, h5, h6]

/-- **Every finite input.** -/
theorem lnF_fin {E L1 L : Binary64 → Binary64} (hE : Mathri.Erfc.ErfcSpec64 E 0)
    (hL1 : Mathri.Log1p.Log1pSpec64 L1 0) (hL : Mathri.Log.LogSpec64 L 1) {x : Binary32}
    (hx : F32.Fin32 x) :
    (-2 ^ 128 < logNdtrR (F32.val x) → F32.Fin32 (lnF E L1 L x) ∧
      |F32.val (lnF E L1 L x) - logNdtrR (F32.val x)| ≤ F32.ulp (logNdtrR (F32.val x))) ∧
    (logNdtrR (F32.val x) ≤ -2 ^ 128 → lnF E L1 L x = ninf32) := by
  have hw := F32.bits32_lt x
  have haf := F32.abs_fin hx
  have hav := F32.val_abs hx
  have hab := F32.toNatBits_abs32 x
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  have hmask : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.word_abs_toNat _ hw, BitVec.toNat_ofNat]; omega
  have hA : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 31) : Binary32) =
      ExecFloat.Binary.abs x := by
    rw [← hab, ExecFloat.Binary.ofNatBits_toNatBits]
  unfold lnF
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this)]
  -- a `y` near the value serves both claims
  have near : ∀ y : Binary64, NearF y (logNdtrR (F32.val x)) →
      (-2 ^ 128 < logNdtrR (F32.val x) → F32.Fin32 (rndM .nearest y) ∧
        |F32.val (rndM .nearest y) - logNdtrR (F32.val x)| ≤ F32.ulp (logNdtrR (F32.val x))) ∧
      (logNdtrR (F32.val x) ≤ -2 ^ 128 → rndM .nearest y = ninf32) := fun y hy =>
    ⟨fun _ => rnd_near hy, fun h => absurd hy.2.2.2 (not_lt.2 h)⟩
  unfold valF
  dsimp only
  rw [hmask, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 32), hA]
  by_cases hp : ExecFloat.Binary.toNatBits x < 0x80000000
  · rw [ite_eq_left hp]
    have hx0 := s1 hp
    rw [abs_of_nonneg hx0] at hav
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wTop
    · rw [ite_eq_left ht]
      have hb := lt_w hx (by norm_num) wa_top ht.le
      rw [abs_of_nonneg hx0] at hb
      have h := near_pos hE hL1 haf (by rw [hav]; exact hx0) (by rw [hav]; linarith only [hb])
      rw [hav] at h
      exact near _ h
    · rw [ite_eq_right ht]
      unfold wTop at ht
      have hb := ge_w hx (by norm_num) wa_top (by omega)
      rw [abs_of_nonneg hx0] at hb
      obtain ⟨t1, t2⟩ := top_real hb
      have hz : rndM .nearest (f64w wNTiny) = ExecFloat.Binary.ofNatBits 0x80000000 := by
        float_decide [rndM, f64w, wNTiny]
      obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
      rw [hz]
      refine ⟨fun _ => ⟨zf, ?_⟩, fun h => ?_⟩
      · rw [zv, Rat.cast_zero, zero_sub, abs_neg, abs_of_neg t2]
        obtain ⟨c, hc, hcv, -, -⟩ := F32.ulp_spec (logNdtrR (F32.val x))
        have h1 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
        have h2 : (1 : ℝ) / 2 ^ 150 ≤ 2 ^ (-149 : ℤ) := by norm_num
        rw [hcv]
        calc -logNdtrR (F32.val x) ≤ 1 / 2 ^ 150 := by linarith only [t1]
          _ ≤ 2 ^ (-149 : ℤ) := h2
          _ ≤ 2 ^ c := h1
      · have h2 : (1 : ℝ) / 2 ^ 150 < 2 ^ 128 := by norm_num
        linarith only [t1, h, h2]
  · rw [ite_eq_right hp]
    have hx0 := s2 (by omega)
    rw [abs_of_nonpos hx0] at hav
    have hxe : F32.val x = -(-F32.val x) := (neg_neg _).symm
    by_cases hf : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wFar
    · rw [ite_eq_left hf]
      have hb := lt_w hx (by norm_num) wa_far hf.le
      rw [abs_of_nonpos hx0] at hb
      have h := near_neg hE hL haf (by rw [hav]; linarith only [hx0])
        (by rw [hav]; linarith only [hb])
      rw [hav, neg_neg] at h
      exact near _ h
    · rw [ite_eq_right hf]
      unfold wFar at hf
      have hb := ge_w hx (by norm_num) wa_far (by omega)
      rw [abs_of_nonpos hx0] at hb
      by_cases he : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wEnd
      · rw [ite_eq_left he]
        unfold wEnd at he
        have hh := lt_w hx (by norm_num) wa_last (by omega)
        rw [abs_of_nonpos hx0] at hh
        have h := far_spec hL haf (by rw [hav]; exact hb) (by rw [hav]; exact hh)
        rw [hav, neg_neg] at h
        exact near _ h
      · rw [ite_eq_right he]
        unfold wEnd at he
        by_cases hq : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x5fb504f3
        · rw [ite_eq_left (by rw [hq]; rfl)]
          have hav2 : -F32.val x = 11863283 * 2 ^ 41 := by
            have := (F32.word_cmp32 hx (c := 0x5fb504f3) (by norm_num)).2.1 hq
            rwa [wa_end, abs_of_nonpos hx0] at this
          obtain ⟨b1, b2⟩ := far_bounds (a := 11863283 * 2 ^ 41) (by norm_num) (by norm_num)
          rw [← hav2, neg_neg, hav2] at b1 b2
          have n1 : ((11863283 : ℝ) * 2 ^ 41) ^ 2 / 2 + 100 < 2 ^ 128 := by norm_num
          have n2 : (2 : ℝ) ^ 127 ≤ ((11863283 : ℝ) * 2 ^ 41) ^ 2 / 2 := by norm_num
          have hz : rndM .nearest (f64w wNMax) = ExecFloat.Binary.ofNatBits 0xff7fffff := by
            float_decide [rndM, f64w, wNMax]
          obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0xff7fffff) (q := -(16777215 * 2 ^ 104))
            (by decide +kernel)
          rw [hz]
          refine ⟨fun _ => ⟨zf, ?_⟩, fun h => absurd h (not_le.2 (by linarith only [b1, n1]))⟩
          have hul := F32.ulp_ge_pow (v := logNdtrR (F32.val x)) (E := 127) (by
            have hz2 : (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 := by norm_cast
            rw [hz2, abs_of_nonpos (by linarith only [b2, n2, show (0 : ℝ) < 2 ^ 127 by positivity])]
            linarith only [b2, n2])
          refine le_trans ?_ hul
          rw [zv]; push_cast
          rw [abs_le]
          have n4 : -(2 ^ 104 : ℝ) ≤ -(16777215 * 2 ^ 104) + ((11863283 : ℝ) * 2 ^ 41) ^ 2 / 2 := by
            norm_num
          have n5 : -(16777215 * 2 ^ 104) + ((11863283 : ℝ) * 2 ^ 41) ^ 2 / 2 + 100 ≤ 2 ^ 104 := by
            norm_num
          constructor
          · linarith only [b2, n4]
          · linarith only [b1, n5]
        · rw [ite_eq_right (by
            intro h
            have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
            unfold wEnd at this
            omega)]
          have hb2 := ge_w hx (by norm_num) wa_out (by omega)
          rw [abs_of_nonpos hx0] at hb2
          have h := out_real hb2
          rw [neg_neg] at h
          refine ⟨fun h' => absurd h (not_le.2 h'), fun _ => ?_⟩
          float_decide [rndM, f64w, wNBig, ninf32]

/-- The non-finite inputs. -/
theorem lnF_special (E L1 L : Binary64 → Binary64) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (lnF E L1 L x) = true) ∧
    lnF E L1 L inf32 = zero32 ∧ lnF E L1 L ninf32 = ninf32 := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold lnF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold lnF inf32 zero32; simp +decide only [ite_true, ite_false]
  · unfold lnF ninf32; simp +decide only [ite_true, ite_false]

/-- **`mathri_log_ndtrf_p0` keeps its promise**, from those of the three programs it calls. -/
theorem lnFn_spec {E L1 L : Mathri.IR.Fn1D} (hE : Mathri.Erfc.ErfcSpec64 E.run 0)
    (hL1 : Mathri.Log1p.Log1pSpec64 L1.run 0) (hL : Mathri.Log.LogSpec64 L.run 1) (name : String) :
    LogNdtrSpec32 (lnFn E L1 L name).run 0 := by
  rw [show (lnFn E L1 L name).run = lnF E.run L1.run L.run from funext (lnFn_run E L1 L name)]
  obtain ⟨s1, s2, s3⟩ := lnF_special E.run L1.run L.run
  refine ⟨fun x hx h => ?_, fun x hx h => (lnF_fin hE hL1 hL hx).2 h, s1, s2, s3⟩
  rw [zpow_zero, one_mul]
  exact (lnF_fin hE hL1 hL hx).1 h

end Mathri.Special.LogNdtr
