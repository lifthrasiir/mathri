/-
`mathri_expintf_p0` (`Mathri.Special.Expint.eiFn`) keeps its promise in round-to-nearest, for any binary64 `log`
within 2 ulp: the binary64 `y` that is rounded is within `2^-26·|Ei(x)|` of `Ei(x)` (`pos_spec` for `x > 0`,
the kernels of `E₁` for `x < 0`), which makes `rnd(y)` faithful.
-/
module

public import Mathri.Special.Expint.F32.P0.Kernel
import Mathri.Special.ExpintE1.F32.P0.Spec
import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Decode
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Special.Expint

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 zero32)
open Mathri.Special.ExpintE1 (expintE1R)

theorem wa_quarter : F32.wordAbs32 0x3e800000 = 1 / 4 := by unfold F32.wordAbs32; norm_num
theorem wa_half : F32.wordAbs32 0x3f000000 = 1 / 2 := by unfold F32.wordAbs32; norm_num
theorem wa_far : F32.wordAbs32 0x41400000 = 12 := by unfold F32.wordAbs32; norm_num
theorem wa_over : F32.wordAbs32 0x42ba7e90 = 12222096 / 131072 := by
  unfold F32.wordAbs32; norm_num
theorem wa_last : F32.wordAbs32 0x42ba7e8f = 12222095 / 131072 := by
  unfold F32.wordAbs32; norm_num

/-- The last rounding of a `y` near `F`. -/
theorem rnd_near {y : Binary64} {F : ℝ} (hF2 : (1 + 1 / 2 ^ 25) * |F| ≤ F32.maxR) (yf : Fin64 y)
    (ye : |val y - F| ≤ 1 / 2 ^ 26 * |F|) :
    F32.Fin32 (rndM .nearest y) ∧ |F32.val (rndM .nearest y) - F| ≤ F32.ulp F := by
  have ym : |val y| ≤ F32.maxR := by
    have := abs_sub_abs_le_abs_sub (val y) F
    linarith only [this, ye, hF2, abs_nonneg F]
  obtain ⟨f, v⟩ := rnd_spec_max yf ym
  refine ⟨f, ?_⟩
  have hw : |F32.val (rndM .nearest y) - val y| ≤ |Model.roundAt F32.fmt (val y) - val y| := by
    have : F32.val (rndM .nearest y) = Model.roundAt F32.fmt (val y) := v
    rw [this]
  refine F32.faithful_of_le hw ((ye.trans ?_).trans (F32.half_ulp_rel F))
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg F)

/-- Comparisons of a positive binary32 with a word. -/
private theorem word_cmp {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hsg : ExecFloat.Binary.toNatBits x < 2 ^ 31) (c : ℕ) (hc : 2 ^ 23 ≤ c) :
    (ExecFloat.Binary.toNatBits x ≤ c → F32.val x ≤ F32.wordAbs32 c) ∧
      (c ≤ ExecFloat.Binary.toNatBits x → F32.wordAbs32 c ≤ F32.val x) := by
  have h := F32.word_cmp32 hx hc
  rw [Nat.mod_eq_of_lt hsg, abs_of_pos hp] at h
  constructor <;> intro h'
  · rcases h'.lt_or_eq with h' | h'
    · exact (h.1 h').le
    · exact (h.2.1 h').le
  · rcases h'.lt_or_eq with h' | h'
    · exact (h.2.2 h').le
    · exact (h.2.1 h'.symm).ge

/-- **The kernel for `x > 0`.** -/
theorem pos_spec {L : Binary64 → Binary64} (hL : Mathri.Log.LogSpec64 L 1) {x : Binary32}
    (hx : F32.Fin32 x) (hp : 0 < F32.val x) (hsg : ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    (Fin64 (posM L (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (posM L (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - expintR (F32.val x)| ≤
        1 / 2 ^ 26 * |expintR (F32.val x)| ∧
      (1 + 1 / 2 ^ 25) * |expintR (F32.val x)| ≤ F32.maxR) ∨
    (posM L (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = f64w wBig ∧
      2 ^ 128 ≤ expintR (F32.val x)) := by
  have hcmp := word_cmp hx hp hsg
  have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  have hm : (1 + 1 / 2 ^ 25 : ℝ) * 2 ^ 100 ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; norm_num
  have small : ∀ {F : ℝ}, |F| ≤ 2 ^ 100 → (1 + 1 / 2 ^ 25) * |F| ≤ F32.maxR := fun h =>
    (mul_le_mul_of_nonneg_left h (by positivity)).trans hm
  unfold posM
  dsimp only
  rw [hU, ExecFloat.Binary.ofNatBits_toNatBits]
  by_cases h1 : ExecFloat.Binary.toNatBits x < wFar
  · left
    rw [ite_eq_left h1]
    unfold wFar at h1
    have h12 := (hcmp 0x41400000 (by norm_num)).1 h1.le
    rw [wa_far] at h12
    by_cases h2 : ExecFloat.Binary.toNatBits x < wQuarter
    · rw [ite_eq_left h2]
      unfold wQuarter at h2
      have h3 := (hcmp 0x3e800000 (by norm_num)).1 h2.le
      rw [wa_quarter] at h3
      obtain ⟨f, e, b⟩ := ser_spec hL hx hp h12 (Or.inl h3)
      exact ⟨f, e, small b⟩
    · rw [ite_eq_right h2]
      unfold wQuarter at h2
      have h3 := (hcmp 0x3e800000 (by norm_num)).2 (by omega)
      rw [wa_quarter] at h3
      by_cases h4 : ExecFloat.Binary.toNatBits x < wHalf
      · rw [ite_eq_left h4]
        unfold wHalf at h4
        have h5 := (hcmp 0x3f000000 (by norm_num)).1 h4.le
        rw [wa_half] at h5
        obtain ⟨f, e, b⟩ := zero_spec32 hx h3 h5
        exact ⟨f, e, small b⟩
      · rw [ite_eq_right h4]
        unfold wHalf at h4
        have h5 := (hcmp 0x3f000000 (by norm_num)).2 (by omega)
        rw [wa_half] at h5
        obtain ⟨f, e, b⟩ := ser_spec hL hx hp h12 (Or.inr h5)
        exact ⟨f, e, small b⟩
  · rw [ite_eq_right h1]
    unfold wFar at h1
    have h12 := (hcmp 0x41400000 (by norm_num)).2 (by omega)
    rw [wa_far] at h12
    by_cases h2 : ExecFloat.Binary.toNatBits x < wOver
    · left
      rw [ite_eq_left h2]
      unfold wOver at h2
      have h3 := (hcmp 0x42ba7e8f (by norm_num)).1 (by omega)
      rw [wa_last] at h3
      obtain ⟨f, e⟩ := large_spec hx h12 (h3.trans (by norm_num))
      have hge := abs_ei_ge hp
      have h0 : 0 ≤ expintR (F32.val x) := by
        have hz0 := zq_mem
        have h4 := expintR_sub_ge (by linarith only [hz0.1] : (0 : ℝ) < zq)
          (by linarith only [hz0.2.1, h12] : (zq : ℝ) ≤ F32.val x)
        have h5 := (abs_le.1 ei_zq).1
        have h6 : (1 : ℝ) / 2 ^ 58 ≤ 1 := by norm_num
        linarith only [h4, h5, h6, h12, hz0.2.1]
      rw [abs_of_nonneg h0]
      exact ⟨f, e, expintR_under hp h3⟩
    · right
      rw [ite_eq_right h2]
      unfold wOver at h2
      have h3 := (hcmp 0x42ba7e90 (by norm_num)).2 (by omega)
      rw [wa_over] at h3
      exact ⟨rfl, expintR_over h3⟩

/-- **Every finite nonzero input.** -/
theorem eiF_fin {L : Binary64 → Binary64} (hL : Mathri.Log.LogSpec64 L 1) {x : Binary32}
    (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0) :
    (expintR (F32.val x) < 2 ^ 128 → F32.Fin32 (eiF L x) ∧
      |F32.val (eiF L x) - expintR (F32.val x)| ≤ F32.ulp (expintR (F32.val x))) ∧
    (2 ^ 128 ≤ expintR (F32.val x) → eiF L x = inf32) := by
  have hw := F32.bits32_lt x
  obtain ⟨s1, s2, -, s4⟩ := F32.val_word_sign x hx
  have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  have hnz : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    intro hz
    have := congrArg BitVec.toNat hz
    rw [F32.word_abs_toNat _ hw] at this
    exact hx0 (s4 this)
  unfold eiF
  dsimp only
  rw [ite_eq_right hnz, F32.word_abs_toNat _ hw, ite_eq_left (by
    have := F32.fin_ax hx; rwa [F32.ax_toNat] at this), hU]
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x80000000
  · rw [ite_eq_left hs]
    have hp : 0 < F32.val x := lt_of_le_of_ne (s1 hs) hx0.symm
    rcases pos_spec hL hx hp (by omega) with ⟨f, e, b⟩ | ⟨e, b⟩
    · refine ⟨fun _ => rnd_near b f e, fun h => ?_⟩
      have hm : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
      linarith only [h, b, hm, le_abs_self (expintR (F32.val x)), abs_nonneg (expintR (F32.val x))]
    · refine ⟨fun h => absurd b (not_le.2 h), fun _ => ?_⟩
      rw [e]; float_decide [rndM, f64w, wBig, inf32]
  · rw [ite_eq_right hs]
    have hneg : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) hx0
    have haf := F32.abs_fin hx
    have hav := F32.val_abs hx
    rw [abs_of_neg hneg] at hav
    have hap : 0 < F32.val (ExecFloat.Binary.abs x) := by rw [hav]; exact neg_pos.2 hneg
    have h31 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 2 ^ 31 := by
      rw [F32.toNatBits_abs32]; exact Nat.mod_lt _ (by norm_num)
    have hF : expintR (F32.val x) = -expintE1R (F32.val (ExecFloat.Binary.abs x)) := by
      rw [← expintR_neg hap, hav, neg_neg]
    have hE := Mathri.Special.ExpintE1.expintE1R_pos hap
    have h128 : (0 : ℝ) < 2 ^ 128 := by positivity
    refine ⟨fun _ => ?_, fun h => by rw [hF] at h; linarith only [h, hE, h128]⟩
    have hmask : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) := by
      apply BitVec.eq_of_toNat_eq
      rw [F32.word_abs_toNat _ hw, BitVec.toNat_ofNat, F32.toNatBits_abs32]; omega
    rw [hF, hmask]
    rcases Mathri.Special.ExpintE1.valF_spec hL haf hap h31 with ⟨f, e, b⟩ | ⟨e, b⟩
    · refine rnd_near ?_ (neg_fin f) ?_
      · rw [abs_neg, abs_of_pos hE]
        have hm : (1 + 1 / 2 ^ 25 : ℝ) * 2 ^ 120 ≤ F32.maxR := by
          rw [F32.maxR, F32.posMax_eq]; norm_num
        exact (mul_le_mul_of_nonneg_left b (by positivity)).trans hm
      · rw [val_neg f, abs_neg, abs_of_pos hE, ← neg_sub', abs_neg]; exact e
    · rw [e]
      have hz : rndM .nearest (-(f64w Mathri.Special.ExpintE1.wTiny)) = ExecFloat.Binary.ofNatBits 0x80000000 := by
        float_decide [rndM, f64w, Mathri.Special.ExpintE1.wTiny]
      obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
      rw [hz]
      refine ⟨zf, ?_⟩
      rw [zv, Rat.cast_zero, zero_sub, neg_neg, abs_of_pos hE]
      obtain ⟨c, hc, hcv, -, -⟩ := F32.ulp_spec (-expintE1R (F32.val (ExecFloat.Binary.abs x)))
      have h6 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
      have h7 : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
      rw [hcv]
      calc _ ≤ 1 / 2 ^ 149 := b
        _ = 2 ^ (-149 : ℤ) := h7
        _ ≤ 2 ^ c := h6

/-- The other inputs. -/
theorem eiF_ends (L : Binary64 → Binary64) : ExpintEnds32 (eiF L) := by
  have hne : ∀ x : Binary32, ∀ c : BitVec 32,
      (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false → ExecFloat.Binary.isNaN x = true →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
    intro x c hc hx hxc
    have : x = ExecFloat.Binary.ofNatBits c.toNat := by
      rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [this, hc] at hx; exact Bool.false_ne_true hx
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    unfold eiF
    dsimp only
    rw [ite_eq_right (fun hz => by
        have := congrArg BitVec.toNat hz
        rw [F32.word_abs_toNat _ (F32.bits32_lt x)] at this
        have e : (0#32).toNat = 0 := rfl
        omega), F32.word_abs_toNat _ (F32.bits32_lt x),
      ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_right (hne x _ (by decide) hx), ite_eq_right (hne x _ (by decide) hx)]
    decide
  · unfold eiF inf32; simp +decide only [ite_true, ite_false]
  · unfold eiF ninf32 nzero32; simp +decide only [ite_true, ite_false]
  · have hw := F32.word_zero hx h0
    unfold eiF
    dsimp only
    rw [ite_eq_left (BitVec.eq_of_toNat_eq (by
      rw [F32.word_abs_toNat _ (F32.bits32_lt x), hw]; rfl))]
    rfl

/-- **`mathri_expintf_p0` keeps its promise**, from that of the `log` it calls. -/
theorem eiFn_spec {L : Mathri.IR.Fn1D} (hL : Mathri.Log.LogSpec64 L.run 1) (name : String) :
    ExpintSpec32 (eiFn L name).run 0 := by
  rw [show (eiFn L name).run = eiF L.run from funext (eiFn_run L name)]
  refine ⟨fun x hx h0 hl => ?_, fun x hx h0 h => (eiF_fin hL hx h0).2 h, eiF_ends L.run⟩
  rw [zpow_zero, one_mul]
  exact (eiF_fin hL hx h0).1 hl

end Mathri.Special.Expint
