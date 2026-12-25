/-
`mathri_shif_p0` (`Mathri.Special.Shi.shellFn` around `valIR`) keeps its promise in round-to-nearest: the kernel
is within `2^-26·Shi` of `Shi` (`Mathri.Special.Shi.val_spec`), which makes its rounding faithful, and `Shi` is
odd.

`shell_fin` and `shellF_special` serve every odd function with this shell.
-/
module

public import Mathri.Special.Shi.F32.P0.Kernel
import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Decode
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Special.Shi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.F32 (inf32 ninf32)
open Mathri.Special.Dawson (sgnF)

/-- The word of `|x|`. -/
theorem mask_abs (x : Binary32) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) := by
  apply BitVec.eq_of_toNat_eq
  rw [F32.word_abs_toNat _ (F32.bits32_lt x), BitVec.toNat_ofNat, F32.toNatBits_abs32]; omega

/-- The model on a finite nonzero `x`. -/
theorem shellF_fin (m : Mode) (K : BitVec 32 → Binary64) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) :
    shellF m K x = rndM m (sgnF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (K (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x))))) := by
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

/-- The non-finite inputs. -/
theorem shellF_special (m : Mode) (K : BitVec 32 → Binary64) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (shellF m K x) = true) ∧
    shellF m K inf32 = inf32 ∧ shellF m K ninf32 = ninf32 := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    unfold shellF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (fun h => by
      have := congrArg BitVec.toNat h
      rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf] at this
      omega)]
    decide
  · unfold shellF inf32; simp +decide only [ite_true, ite_false]
  · unfold shellF ninf32; simp +decide only [ite_true, ite_false]

/-- **The shell on every finite input**, around a kernel for the odd function `F`, that returns
`2^200` where `F` overflows. -/
theorem shell_fin {F : ℝ → ℝ} (hodd : ∀ x, F (-x) = -F x) (hpos : ∀ x, 0 < x → 0 < F x)
    {K : BitVec 32 → Binary64}
    (hK : ∀ a : Binary32, F32.Fin32 a → 0 < F32.val a → ExecFloat.Binary.toNatBits a < 2 ^ 31 →
      (Fin64 (K (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a))) ∧
        |val (K (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a))) - F (F32.val a)| ≤
          1 / 2 ^ 26 * F (F32.val a) ∧ (1 + 1 / 2 ^ 25) * F (F32.val a) ≤ F32.maxR) ∨
      (K (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) = f64w wBig ∧ 2 ^ 128 ≤ F (F32.val a)))
    {x : Binary32} (hx : F32.Fin32 x) :
    (|F (F32.val x)| < 2 ^ 128 → F32.Fin32 (shellF .nearest K x) ∧
      |F32.val (shellF .nearest K x) - F (F32.val x)| ≤ F32.ulp (F (F32.val x))) ∧
    (2 ^ 128 ≤ F (F32.val x) → shellF .nearest K x = inf32) ∧
    (F (F32.val x) ≤ -2 ^ 128 → shellF .nearest K x = ninf32) := by
  have hF0 : F 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith only [this]
  by_cases h0 : F32.val x = 0
  · rw [shellF_zero _ _ hx h0, h0, hF0]
    have h128 : (0 : ℝ) < 2 ^ 128 := by positivity
    refine ⟨fun _ => ⟨hx, ?_⟩, fun h => absurd h (not_le.2 h128), fun h => ?_⟩
    · rw [sub_self, abs_zero]; exact le_trans (by positivity) (F32.ulp_ge _)
    · linarith only [h, h128]
  · have haf := F32.abs_fin hx
    have hav := F32.val_abs hx
    have hap : 0 < F32.val (ExecFloat.Binary.abs x) := by rw [hav]; exact abs_pos.2 h0
    have h31 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 2 ^ 31 := by
      rw [F32.toNatBits_abs32]; exact Nat.mod_lt _ (by norm_num)
    have hk := hK _ haf hap h31
    rw [shellF_fin .nearest K hx h0]
    set k := K (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)))
    rw [hav] at hk hap
    have hFp := hpos _ hap
    have habs : |F (F32.val x)| = F |F32.val x| := by
      rcases le_total 0 (F32.val x) with h | h
      · rw [abs_of_nonneg h] at hFp ⊢; exact abs_of_pos hFp
      · rw [abs_of_nonpos h] at hFp ⊢; rw [← abs_of_pos hFp, hodd, abs_neg]
    obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
    have hsg : (F32.val x = |F32.val x| ∧
          sgnF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) k = k) ∨
        (F32.val x = -|F32.val x| ∧
          sgnF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) k = -k) := by
      unfold sgnF
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x)]
      by_cases h : ExecFloat.Binary.toNatBits x < 0x80000000
      · left; rw [ite_eq_left h, abs_of_nonneg (s1 h)]; exact ⟨rfl, rfl⟩
      · right; rw [ite_eq_right h, abs_of_nonpos (s2 (by omega)), neg_neg]; exact ⟨rfl, rfl⟩
    rcases hk with ⟨kf, ke, km⟩ | ⟨kb, kv⟩
    · -- in range
      set b := |F32.val x|
      have hlt : F b < 2 ^ 128 := by
        have hm : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
        linarith only [km, hm, hFp]
      have near : ∀ y : Binary64, Fin64 y → |val y - F (F32.val x)| = |val k - F b| →
          |val y| = |val k| → F32.Fin32 (rndM .nearest y) ∧
            |F32.val (rndM .nearest y) - F (F32.val x)| ≤ F32.ulp (F (F32.val x)) := by
        intro y yf ye ya
        have ym : |val y| ≤ F32.maxR := by
          rw [ya]
          have := abs_sub_abs_le_abs_sub (val k) (F b)
          rw [abs_of_pos hFp] at this
          linarith only [this, ke, km, hFp]
        obtain ⟨f, v⟩ := rnd_spec_max yf ym
        refine ⟨f, ?_⟩
        have hw : |F32.val (rndM .nearest y) - val y| ≤ |Model.roundAt F32.fmt (val y) - val y| := by
          have : F32.val (rndM .nearest y) = Model.roundAt F32.fmt (val y) := v
          rw [this]
        refine F32.faithful_of_le hw ((ye.le.trans ?_).trans (F32.half_ulp_rel _))
        rw [habs]
        exact ke.trans (mul_le_mul_of_nonneg_right (by norm_num) hFp.le)
      refine ⟨fun _ => ?_, fun h => ?_, fun h => ?_⟩
      · rcases hsg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]; exact near k kf (by rw [h1]) rfl
        · rw [h2]
          refine near (-k) (neg_fin kf) ?_ (by rw [val_neg kf, abs_neg])
          rw [h1, hodd, val_neg kf, show -val k - -F b = -(val k - F b) by ring, abs_neg]
      · have := le_abs_self (F (F32.val x)); rw [habs] at this; linarith only [h, this, hlt]
      · have := neg_abs_le (F (F32.val x)); rw [habs] at this; linarith only [h, this, hlt]
    · -- overflow
      have h128 : (0 : ℝ) < 2 ^ 128 := by positivity
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [habs] at h; exact absurd kv (not_le.2 h)
      · rcases hsg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2, kb]; float_decide [rndM, f64w, wBig, inf32]
        · rw [h1, hodd] at h; linarith only [h, h128, hFp]
      · rcases hsg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at h; linarith only [h, h128, hFp]
        · rw [h2, kb]; float_decide [rndM, f64w, wBig, ninf32]

/-- **`mathri_shif_p0` keeps its promise.** -/
theorem p0Fn_spec (name : String) : ShiSpec32 (shellFn valIR name).run 0 := by
  rw [show (shellFn valIR name).run = shellF .nearest (valM .nearest) from by
    funext x
    rw [← IR.Fn1.runM_nearest]
    exact shellFn_runM .nearest (fun ax ux x => valIR_evalM .nearest ax _) name x]
  obtain ⟨s1, s2, s3⟩ := shellF_special .nearest (valM .nearest)
  have h := fun {x : Binary32} (hx : F32.Fin32 x) => shell_fin (F := shiR) shiR_neg
    (fun x hx => hx.trans_le (le_shiR hx.le)) (fun a ha hp h31 => val_spec .nearest ha hp h31) hx
  refine ⟨fun x hx hl => ?_, fun x hx => (h hx).2, s1, s2, s3, fun x hx h0 => shellF_zero _ _ hx h0⟩
  rw [zpow_zero, one_mul]
  exact (h hx).1 hl

end Mathri.Special.Shi
