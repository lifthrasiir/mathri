/-
`mathri_expint_e1f_p0` (`Mathri.Special.ExpintE1.e1Fn`) keeps its promise in round-to-nearest, for any binary64
`log` within 2 ulp: the binary64 `y` that is rounded is within `2^-26·E₁(x)` of `E₁(x)` (`near_spec`,
`large_spec`), which makes `rnd(y)` faithful.
-/
module

public import Mathri.Special.ExpintE1.F32.P0.Kernel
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

namespace Mathri.Special.ExpintE1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 zero32)

theorem wa_far : F32.wordAbs32 0x40800000 = 4 := by unfold F32.wordAbs32; norm_num
theorem wa_end : F32.wordAbs32 0x43000000 = 128 := by unfold F32.wordAbs32; norm_num

/-- The last rounding of a `y` near `F`. -/
private theorem rnd_near {y : Binary64} {F : ℝ} (hF : 0 < F) (hF2 : F ≤ 2 ^ 120) (yf : Fin64 y)
    (ye : |val y - F| ≤ 1 / 2 ^ 26 * F) :
    F32.Fin32 (rndM .nearest y) ∧ |F32.val (rndM .nearest y) - F| ≤ F32.ulp F := by
  have ym : |val y| ≤ F32.maxR := by
    have := abs_sub_abs_le_abs_sub (val y) F
    rw [abs_of_pos hF] at this
    have hm : (2 : ℝ) * 2 ^ 120 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    linarith only [this, ye, hF2, hm, hF]
  obtain ⟨f, v⟩ := rnd_spec_max yf ym
  refine ⟨f, ?_⟩
  have hw : |F32.val (rndM .nearest y) - val y| ≤ |Model.roundAt F32.fmt (val y) - val y| := by
    have : F32.val (rndM .nearest y) = Model.roundAt F32.fmt (val y) := v
    rw [this]
  refine F32.faithful_of_le hw ((ye.trans ?_).trans (F32.half_ulp_rel F))
  rw [abs_of_pos hF]
  exact mul_le_mul_of_nonneg_right (by norm_num) hF.le

/-- **The kernel**, by the word of `x > 0`: near `E₁(x)`, or `2^-200` where `E₁(x)` is at most
`2^-149`. -/
theorem valF_spec {L : Binary64 → Binary64} (hL : Mathri.Log.LogSpec64 L 1) {x : Binary32}
    (hx : F32.Fin32 x) (hp : 0 < F32.val x) (hsg : ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    (Fin64 (valF L (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (valF L (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - expintE1R (F32.val x)| ≤
        1 / 2 ^ 26 * expintE1R (F32.val x) ∧ expintE1R (F32.val x) ≤ 2 ^ 120) ∨
    (valF L (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = f64w wTiny ∧
      expintE1R (F32.val x) ≤ 1 / 2 ^ 149) := by
  have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  have hcmp : ∀ c : ℕ, 2 ^ 23 ≤ c → (ExecFloat.Binary.toNatBits x ≤ c → F32.val x ≤ F32.wordAbs32 c) ∧
      (c ≤ ExecFloat.Binary.toNatBits x → F32.wordAbs32 c ≤ F32.val x) := by
    intro c hc
    have h := F32.word_cmp32 hx hc
    rw [Nat.mod_eq_of_lt hsg, abs_of_pos hp] at h
    constructor <;> intro h'
    · rcases h'.lt_or_eq with h' | h'
      · exact (h.1 h').le
      · exact (h.2.1 h').le
    · rcases h'.lt_or_eq with h' | h'
      · exact (h.2.2 h').le
      · exact (h.2.1 h'.symm).ge
  unfold valF
  dsimp only
  rw [hU, ExecFloat.Binary.ofNatBits_toNatBits]
  by_cases h1 : ExecFloat.Binary.toNatBits x < wFar
  · left
    rw [ite_eq_left h1]
    unfold wFar at h1
    have h4 := (hcmp 0x40800000 (by norm_num)).1 h1.le
    rw [wa_far] at h4
    obtain ⟨f, e⟩ := near_spec hL hx hp h4
    exact ⟨f, e, e1_le hx hp h4⟩
  · rw [ite_eq_right h1]
    unfold wFar at h1
    have h4 := (hcmp 0x40800000 (by norm_num)).2 (by omega)
    rw [wa_far] at h4
    by_cases h2 : ExecFloat.Binary.toNatBits x < wEnd
    · left
      rw [ite_eq_left h2]
      unfold wEnd at h2
      have h5 := (hcmp 0x43000000 (by norm_num)).1 h2.le
      rw [wa_end] at h5
      obtain ⟨f, e⟩ := large_spec hx h4 h5
      refine ⟨f, e, ?_⟩
      refine (expintE1R_le hp).trans ((div_le_self (Real.exp_pos _).le (by linarith only [h4])).trans ?_)
      exact (Real.exp_le_one_iff.2 (by linarith only [hp])).trans (by norm_num)
    · right
      rw [ite_eq_right h2]
      unfold wEnd at h2
      have h5 := (hcmp 0x43000000 (by norm_num)).2 (by omega)
      rw [wa_end] at h5
      exact ⟨rfl, tail_real h5⟩

/-- **Every finite positive input.** -/
theorem e1F_fin {L : Binary64 → Binary64} (hL : Mathri.Log.LogSpec64 L 1) {x : Binary32}
    (hx : F32.Fin32 x) (hp : 0 < F32.val x) :
    F32.Fin32 (e1F L x) ∧ |F32.val (e1F L x) - expintE1R (F32.val x)| ≤
      F32.ulp (expintE1R (F32.val x)) := by
  have hw := F32.bits32_lt x
  obtain ⟨-, s2, -, s4⟩ := F32.val_word_sign x hx
  have hsg : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; linarith only [s2 (by omega), hp]
  have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  have hnz : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    intro hz
    have := congrArg BitVec.toNat hz
    rw [F32.word_abs_toNat _ hw] at this
    exact hp.ne' (s4 this)
  have hE := expintE1R_pos hp
  unfold e1F
  dsimp only
  rw [ite_eq_right hnz, hU, ite_eq_left (by
    have := F32.fin_ax hx; rwa [F32.ax_toNat, Nat.mod_eq_of_lt hsg] at this)]
  rcases valF_spec hL hx hp hsg with ⟨f, e, b⟩ | ⟨e, b⟩
  · exact rnd_near hE b f e
  · rw [e]
    have hz : rndM .nearest (f64w wTiny) = ExecFloat.Binary.ofNatBits 0x00000000 := by
      float_decide [rndM, f64w, wTiny]
    obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0x00000000) (q := 0) (by decide +kernel)
    rw [hz]
    refine ⟨zf, ?_⟩
    rw [zv, Rat.cast_zero, zero_sub, abs_neg, abs_of_pos hE]
    obtain ⟨c, hc, hcv, -, -⟩ := F32.ulp_spec (expintE1R (F32.val x))
    have h6 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
    have h7 : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
    rw [hcv]
    calc expintE1R (F32.val x) ≤ 1 / 2 ^ 149 := b
      _ = 2 ^ (-149 : ℤ) := h7
      _ ≤ 2 ^ c := h6

/-- The other inputs. -/
theorem e1F_ends (L : Binary64 → Binary64) : ExpintE1Ends32 (e1F L) := by
  have hne : ∀ x : Binary32, ∀ c : BitVec 32,
      (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false → ExecFloat.Binary.isNaN x = true →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
    intro x c hc hx hxc
    have : x = ExecFloat.Binary.ofNatBits c.toNat := by
      rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [this, hc] at hx; exact Bool.false_ne_true hx
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_, fun x hx h0 => ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (F32.bits32_lt x)
    unfold e1F
    dsimp only
    rw [ite_eq_right (fun hz => by
        have := congrArg BitVec.toNat hz
        rw [F32.word_abs_toNat _ (F32.bits32_lt x)] at this
        have e : (0#32).toNat = 0 := rfl
        omega), hU,
      ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_right (hne x _ (by decide) hx)]
    decide
  · unfold e1F inf32 zero32; simp +decide only [ite_true, ite_false]
  · unfold e1F ninf32; simp +decide only [ite_false]
  · have hw := F32.word_zero hx h0
    unfold e1F
    dsimp only
    rw [ite_eq_left (BitVec.eq_of_toNat_eq (by
      rw [F32.word_abs_toNat _ (F32.bits32_lt x), hw]; rfl))]
    rfl
  · have hw := F32.bits32_lt x
    obtain ⟨s1, -, -, s4⟩ := F32.val_word_sign x hx
    have hsg : 0x80000000 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; linarith only [s1 (by omega), h0]
    have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
      rw [BitVec.toNat_ofNat]; omega
    unfold e1F
    dsimp only
    rw [ite_eq_right (fun hz => by
        have := congrArg BitVec.toNat hz
        rw [F32.word_abs_toNat _ hw] at this
        exact h0.ne (s4 this)), hU,
      ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_right (fun h => by
        have := congrArg BitVec.toNat h
        rw [hU, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this
        omega)]
    decide

/-- **`mathri_expint_e1f_p0` keeps its promise**, from that of the `log` it calls. -/
theorem e1Fn_spec {L : Mathri.IR.Fn1D} (hL : Mathri.Log.LogSpec64 L.run 1) (name : String) :
    ExpintE1Spec32 (e1Fn L name).run 0 := by
  rw [show (e1Fn L name).run = e1F L.run from funext (e1Fn_run L name)]
  refine ⟨fun x hx hp => ?_, e1F_ends L.run⟩
  rw [zpow_zero, one_mul]
  exact e1F_fin hL hx hp

end Mathri.Special.ExpintE1
