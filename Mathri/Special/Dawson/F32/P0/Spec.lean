/-
`mathri_dawsonf_p0` (`Mathri.Special.Dawson.shellFn` around `valIR`) keeps its promise in round-to-nearest:
the kernel is within `2^-26·F` of `F` (`Mathri.Special.Dawson.kval_spec`), which makes its rounding faithful,
and `F` is odd.
-/
module

public import Mathri.Special.Dawson.F32.Near
import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Dawson

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.F32 (inf32 ninf32 zero32)
open Mathri.Special.Dawson.F32.Data (Q words)

/-- The word of `|x|`. -/
theorem mask_abs (x : Binary32) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) := by
  apply BitVec.eq_of_toNat_eq
  rw [F32.word_abs_toNat _ (F32.bits32_lt x), BitVec.toNat_ofNat, F32.toNatBits_abs32]; omega

/-- The model on a finite nonzero `x`. -/
theorem shellF_fin (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    shellF m (valM m Q words) x = rndM m (sgnF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (kval m (ExecFloat.Binary.abs x))) := by
  have hw := F32.bits32_lt x
  have hnz : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    intro hz
    have := congrArg BitVec.toNat hz
    rw [F32.word_abs_toNat _ hw] at this
    exact h0 ((F32.val_word_sign x hx).2.2.2 this)
  unfold shellF
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this),
    ite_eq_right hnz, mask_abs]
  rfl

/-- The sign of `x` on `y ≈ F(|x|)`. -/
theorem sgn_spec {x : Binary32} (hx : F32.Fin32 x) {y : Binary64} (hy : Fin64 y) :
    Fin64 (sgnF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) y) ∧
      |val (sgnF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) y) - dawsonR (F32.val x)| =
        |val y - dawsonR (|F32.val x|)| ∧
      |val (sgnF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) y)| = |val y| := by
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  unfold sgnF
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x)]
  by_cases h : ExecFloat.Binary.toNatBits x < 0x80000000
  · rw [ite_eq_left h, abs_of_nonneg (s1 h)]; exact ⟨hy, rfl, rfl⟩
  · rw [ite_eq_right h, abs_of_nonpos (s2 (by omega)), dawsonR_neg, val_neg hy, abs_neg]
    refine ⟨neg_fin hy, ?_, rfl⟩
    rw [show -val y - dawsonR (F32.val x) = -(val y - -dawsonR (F32.val x)) by ring, abs_neg]

theorem abs_dawsonR (x : ℝ) : |dawsonR x| = dawsonR |x| := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [abs_of_neg h, dawsonR_neg, abs_of_neg]
    have := dawsonR_pos (neg_pos.2 h); rw [dawsonR_neg] at this; linarith only [this]
  · rw [h, abs_zero, dawsonR_zero, abs_zero]
  · rw [abs_of_pos h, abs_of_pos (dawsonR_pos h)]

/-- `F ≤ 1` on the nonnegative reals: `F(x) ≤ x`, and from `1/2` on the constant `1` is a barrier. -/
theorem dawsonR_le_one {x : ℝ} (hx : 0 ≤ x) : dawsonR x ≤ 1 := by
  have hid : ∀ t : ℝ, 0 ≤ t → |dawsonR t| ≤ t := by
    intro t ht
    have hb := barrier (a := 0) (b := t) (p := fun _ => 0) (p' := fun _ => 0)
      (B := fun s => s) (B' := fun _ => 1) (fun s _ => hasDerivAt_const s 0)
      (fun s _ => hasDerivAt_id s) (fun s _ => by
        have : 0 ≤ 2 * s * s := by nlinarith only [mul_self_nonneg s]
        simp only [mul_zero, add_zero, zero_sub, abs_neg, abs_one]; linarith only [this])
      (by simp [dawsonR_zero]) (x := t) ⟨ht, le_rfl⟩
    simpa only [zero_sub, abs_neg] using hb
  rcases le_total x (1 / 2) with h | h
  · linarith only [(le_abs_self _).trans (hid x hx), h]
  · have hb := barrier (a := 1 / 2) (b := x) (p := fun _ => 0) (p' := fun _ => 0)
      (B := fun _ => 1) (B' := fun _ => 0) (fun s _ => hasDerivAt_const s 0)
      (fun s _ => hasDerivAt_const s 1) (fun s hs => by
        simp only [mul_zero, add_zero, zero_sub, abs_neg, abs_one, zero_add]
        linarith only [hs.1])
      (by
        have := hid (1 / 2) (by norm_num)
        simp only [zero_sub, abs_neg]; linarith only [this]) (x := x) ⟨h, le_rfl⟩
    simp only [zero_sub, abs_neg] at hb
    exact (le_abs_self _).trans hb

/-- **`mathri_dawsonf_p0` on every finite input.** -/
theorem p0_fin {x : Binary32} (hx : F32.Fin32 x) :
    F32.Fin32 (shellF .nearest (valM .nearest Q words) x) ∧
      |F32.val (shellF .nearest (valM .nearest Q words) x) - dawsonR (F32.val x)| ≤
        F32.ulp (dawsonR (F32.val x)) := by
  by_cases h0 : F32.val x = 0
  · have hz : shellF .nearest (valM .nearest Q words) x = x := by
      have hw := F32.word_zero hx h0
      unfold shellF
      dsimp only
      rw [F32.word_abs_toNat _ (F32.bits32_lt x),
        ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this),
        ite_eq_left (BitVec.eq_of_toNat_eq (by
          rw [F32.word_abs_toNat _ (F32.bits32_lt x), hw]; rfl))]
    rw [hz, h0, dawsonR_zero, sub_self, abs_zero]
    exact ⟨hx, le_trans (by positivity) (F32.ulp_ge _)⟩
  · have haf := F32.abs_fin hx
    have hav := F32.val_abs hx
    have hap : 0 < F32.val (ExecFloat.Binary.abs x) := by rw [hav]; exact abs_pos.2 h0
    have h31 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 2 ^ 31 := by
      rw [F32.toNatBits_abs32]; exact Nat.mod_lt _ (by norm_num)
    obtain ⟨kf, ke⟩ := kval_spec .nearest haf hap h31
    obtain ⟨sf, se, sa⟩ := sgn_spec hx kf
    rw [shellF_fin .nearest hx h0]
    set y := sgnF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (kval .nearest (ExecFloat.Binary.abs x))
    rw [hav] at ke hap
    have hFp := dawsonR_pos hap
    have hM : (4 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    have hF2 := dawsonR_le_one hap.le
    have hy : |val y| ≤ F32.maxR := by
      rw [sa]
      have := abs_sub_abs_le_abs_sub (val (kval .nearest (ExecFloat.Binary.abs x)))
        (dawsonR |F32.val x|)
      rw [abs_of_pos hFp] at this
      linarith only [this, ke, hF2, hM, hFp]
    obtain ⟨f, v⟩ := rnd_spec_max sf hy
    refine ⟨f, ?_⟩
    have hw : |F32.val (rndM .nearest y) - val y| ≤ |Model.roundAt F32.fmt (val y) - val y| := by
      have : F32.val (rndM .nearest y) = Model.roundAt F32.fmt (val y) := v
      rw [this]
    refine F32.faithful_of_le hw ((se.le.trans ?_).trans (F32.half_ulp_rel _))
    rw [abs_dawsonR]
    refine ke.trans (mul_le_mul_of_nonneg_right ?_ hFp.le)
    norm_num

/-- The non-finite inputs. -/
theorem shellF_special (m : Mode) (K : BitVec 32 → Binary64) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (shellF m K x) = true) ∧
    shellF m K inf32 = zero32 ∧ shellF m K ninf32 = nzero32 := by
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
    unfold shellF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold shellF inf32 zero32; simp +decide only [ite_true, ite_false]
  · unfold shellF ninf32 nzero32; simp +decide only [ite_true, ite_false]

/-- A finite zero gives itself, in every mode. -/
theorem shellF_zero (m : Mode) (K : BitVec 32 → Binary64) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x = 0) : shellF m K x = x := by
  have hw := F32.word_zero hx h0
  unfold shellF
  dsimp only
  rw [F32.word_abs_toNat _ (F32.bits32_lt x),
    ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this),
    ite_eq_left (BitVec.eq_of_toNat_eq (by
      rw [F32.word_abs_toNat _ (F32.bits32_lt x), hw]; rfl))]

/-- **`mathri_dawsonf_p0` keeps its promise.** -/
theorem p0Fn_spec (name : String) : DawsonSpec32 (shellFn (valIR Q words) name).run 0 := by
  rw [show (shellFn (valIR Q words) name).run = shellF .nearest (valM .nearest Q words) from by
    funext x
    rw [← IR.Fn1.runM_nearest]
    exact shellFn_runM .nearest (fun ax ux x => valIR_evalM .nearest Q words ax _) name x]
  obtain ⟨s1, s2, s3⟩ := shellF_special .nearest (valM .nearest Q words)
  refine ⟨fun x hx => ?_, s1, s2, s3, fun x hx h0 => shellF_zero _ _ hx h0⟩
  rw [zpow_zero, one_mul]
  exact p0_fin hx

end Mathri.Special.Dawson

