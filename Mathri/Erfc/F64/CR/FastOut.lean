/-
The test and the result of the fast path of the binary64 `erfc_cr` on `7/16 ≤ x < 26.5`
(`Mathri.Erfc.cfFast_spec`): `e = H·zE_i`, `lb = H + (Lo - e)`, `ub = H + (Lo + e)`; when they
agree, `lb` is `V = 2^K·erfc x` rounded in the mode, and `lb·2^(600-K)·2^-600` is `erfc x` rounded.
-/
module

public import Mathri.Erfc.F64.CR.FastBig
import Mathri.Erfc.F64.Fin
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Erf (dq isFinW erfTab decodes_dq zivLb zivUb ziv_spec)
open Mathri.Erfc.F64.CR.FastData (cells words zE)

set_option exponentiation.threshold 2000

/-- The fast path's bound `e = H·zE_i`. -/
noncomputable def cfEb (m : Mode) (H : Binary64) (ax : BitVec 64) : Binary64 :=
  mul64M m H (f64w (erfTab zE (c64Idx ax)))

/-- The test on reals: `ρ·V` and the roundings of the test within `e·(1 - 2^-52)`. -/
theorem ziv_real2 {H Lo V r z eb : ℝ} (hH : 1 / 2 ^ 12 ≤ H) (hH2 : H ≤ 3)
    (hLo : |Lo| ≤ H / 2 ^ 13)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2 ^ 40) (hV : |H + Lo - V| ≤ (r + 1 / 2 ^ 62) * V) (hV0 : 0 ≤ V)
    (hz : (r + 5 / 2 ^ 64) * (1 + 1 / 2 ^ 11) ≤ z * (1 - 1 / 2 ^ 50)) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (heb : |eb - H * z| ≤ 1 / 2 ^ 52 * |H * z| + 1 / 2 ^ 1074) :
    (r + 1 / 2 ^ 62) * V + H / 2 ^ 13 / 2 ^ 52 + 1 / 2 ^ 1074 ≤ eb * (1 - 1 / 2 ^ 52) := by
  have H0 : 0 ≤ H := le_trans (by norm_num) hH
  have hrV : r * V ≤ V / 2 ^ 40 := by have := mul_le_mul_of_nonneg_right hr hV0; linarith only [this]
  have hVH : V ≤ H * (1 + 1 / 2 ^ 12) := by
    have := (abs_le.1 hV).1; linarith only [this, hrV, (abs_le.1 hLo).2, hV0]
  have hrV2 : r * V ≤ r * (H * (1 + 1 / 2 ^ 12)) := mul_le_mul_of_nonneg_left hVH hr0
  have hzH := mul_le_mul_of_nonneg_left hz H0
  have hHz0 : 0 ≤ H * z := mul_nonneg H0 hz0
  rw [abs_of_nonneg hHz0] at heb
  have heb1 := (abs_le.1 heb).1
  have hHz : H * z ≤ 3 * 1 := mul_le_mul hH2 hz1 hz0 (by norm_num)
  have hrH : 0 ≤ r * H := mul_nonneg hr0 H0
  have hp : eb * (1 / 2 ^ 52) ≤ (H * z + 1 / 2 ^ 52 * (H * z) + 1 / 2 ^ 1074) / 2 ^ 52 := by
    have := (abs_le.1 heb).2; linarith only [this]
  have hT : (1 : ℝ) / 2 ^ 1074 * 3 ≤ H / 2 ^ 70 := by linarith only [hH]
  linarith only [hzH, hrV2, hVH, heb1, hp, hT, hHz, hHz0, H0, hrH]

/-- **The fast path's result**, for any cell path `Bf` with the promise `CfBigSpec`: when the test
passes, `r·2^-K` is `erfc x` rounded in the mode. -/
theorem cfFast_specG {Bf : Mode → C64Words → Binary64 → BitVec 64 →
    BitVec 64 × Binary64 × Binary64}
    (hBf : CfBigSpec Bf) (m : Mode) {x : Binary64} (fx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : w716 ≤ A) (h2 : A < wFast)
    (heq : let B := Bf m words x (BitVec.ofNat 64 A)
      zivLb m B.2.1 B.2.2 (cfEb m B.2.1 (BitVec.ofNat 64 A)) =
        zivUb m B.2.1 B.2.2 (cfEb m B.2.1 (BitVec.ofNat 64 A))) :
    let B := Bf m words x (BitVec.ofNat 64 A)
    let r := c64Scale m (B.1 >>> 8) (zivLb m B.2.1 B.2.2 (cfEb m B.2.1 (BitVec.ofNat 64 A)))
    Fin64 r ∧ val r = Model.roundAt fmt (erfc (val x)) m := by
  intro B r
  obtain ⟨fH, fLo, hH1, hH2, hLo, -, hK, hET0, hz, V, hV1, hV, hVe⟩ := hBf m fx hA hpos h1 h2
  generalize hed : cells.getD (A / 2 ^ 48 - 0x3fdc) ⟨0, 0, [], 0, 0, 0, 0, 0⟩ = e at *
  simp only [cfZivOK, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨⟨hzf, hz0⟩, hz1⟩, hlo8⟩, hETl⟩, hzz⟩ := hz
  obtain ⟨fz, vz⟩ := of_decodes (decodes_dq hzf)
  have hlo6 : (1 / 2 ^ 6 : ℝ) ≤ e.lo := by
    have : ((1 / 2 ^ 6 : ℚ) : ℝ) ≤ e.lo := by exact_mod_cast hlo8
    push_cast at this; exact this
  have hlo0 : (0 : ℝ) < e.lo := lt_of_lt_of_le (by norm_num) hlo6
  have hr0 : (0 : ℝ) ≤ e.ET / e.lo := div_nonneg hET0 hlo0.le
  have hr : (e.ET / e.lo : ℝ) ≤ 1 / 2 ^ 40 := by
    have : ((e.ET : ℚ) : ℝ) ≤ ((e.lo / 2 ^ 40 : ℚ) : ℝ) := by exact_mod_cast hETl
    push_cast at this
    rw [div_le_iff₀ hlo0]; linarith only [this]
  have hzz' : ((e.ET / e.lo + 5 / 2 ^ 64) * (1 + 1 / 2 ^ 11) : ℚ) ≤
      ((dq (erfTab zE (c64Idx (BitVec.ofNat 64 A))) * (1 - 1 / 2 ^ 50) : ℚ) : ℝ) := by
    exact_mod_cast hzz
  push_cast at hzz'
  rw [← vz] at hzz'
  have hz0' : (0 : ℝ) ≤ val (f64w (erfTab zE (c64Idx (BitVec.ofNat 64 A)))) := by
    rw [vz]; exact_mod_cast hz0
  have hz1' : val (f64w (erfTab zE (c64Idx (BitVec.ofNat 64 A)))) ≤ 1 := by
    rw [vz]; exact_mod_cast hz1
  -- `e = H·zE`
  have hHb : |val B.2.1| ≤ 3 := by rw [abs_of_nonneg (by linarith only [hH1])]; exact hH2
  have hzb : |val (f64w (erfTab zE (c64Idx (BitVec.ofNat 64 A))))| ≤ 1 := by
    rw [abs_of_nonneg hz0']; exact hz1'
  obtain ⟨feb, eeb, -⟩ := rm_mul (m := m) fH fz hHb hzb (by norm_num)
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hη : 2 * η = 1 / 2 ^ 1074 := by norm_num
  rw [hu, hη] at eeb
  have hcfEb : cfEb m B.2.1 (BitVec.ofNat 64 A) =
      ExecFloat.Binary.mul B.2.1 (f64w (erfTab zE (c64Idx (BitVec.ofNat 64 A)))) m := rfl
  rw [← hcfEb] at feb eeb
  have hzlo : 5 / 2 ^ 64 ≤ val (f64w (erfTab zE (c64Idx (BitVec.ofNat 64 A)))) := by
    linarith only [hzz', hr0, hz0']
  have hHz : 1 / 2 ^ 12 * (5 / 2 ^ 64) ≤
      val B.2.1 * val (f64w (erfTab zE (c64Idx (BitVec.ofNat 64 A)))) :=
    mul_le_mul hH1 hzlo (by norm_num) (by linarith only [hH1])
  have he0 : 0 ≤ val (cfEb m B.2.1 (BitVec.ofNat 64 A)) := by
    have := (abs_le.1 eeb).1
    have h3 : val B.2.1 * val (f64w (erfTab zE (c64Idx (BitVec.ofNat 64 A)))) ≤ 3 * 1 :=
      mul_le_mul hH2 hz1' hz0' (by norm_num)
    rw [abs_of_nonneg (by linarith only [hHz])] at this
    linarith only [this, hHz, h3]
  have he := ziv_real2 hH1 hH2 hLo hr0 hr hV (by linarith only [hV1]) hzz' hz0' hz1' eeb
  have hb1000 : (3 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have hebb : val (cfEb m B.2.1 (BitVec.ofNat 64 A)) ≤ 2 ^ 1000 := by
    have := (abs_le.1 eeb).2
    have h3 : val B.2.1 * val (f64w (erfTab zE (c64Idx (BitVec.ofNat 64 A)))) ≤ 3 * 1 :=
      mul_le_mul hH2 hz1' hz0' (by norm_num)
    rw [abs_of_nonneg (by linarith only [hHz])] at this
    linarith only [this, h3, hb1000]
  obtain ⟨flb, vlb⟩ := ziv_spec m fH fLo feb hV hLo he0 he (hHb.trans hb1000)
    (by linarith only [hH2, hb1000]) hebb heq
  -- the scaling
  set lb := zivLb m B.2.1 B.2.2 (cfEb m B.2.1 (BitVec.ofNat 64 A))
  have g8 : OnGrid ((1 : ℝ) / 2 ^ 8) := by
    have h := onGrid_of_int 1 (-8) (by norm_num) (by norm_num); convert h using 1; norm_num
  have g4 : OnGrid (4 : ℝ) := by
    have h := onGrid_of_int 1 2 (by norm_num) (by norm_num); convert h using 1; norm_num
  have hV3 : V ≤ 4 := by
    have := (abs_le.1 hV).1
    have h2 : (e.ET / e.lo + 1 / 2 ^ 62 : ℝ) * V ≤ V / 2 ^ 30 := by
      have := mul_le_mul_of_nonneg_right (show (e.ET / e.lo + 1 / 2 ^ 62 : ℝ) ≤ 1 / 2 ^ 30 by
        linarith only [hr]) (show (0 : ℝ) ≤ V by linarith only [hV1])
      linarith only [this]
    linarith only [this, h2, hH2, (abs_le.1 hLo).2, hH1]
  have hl1 : 1 / 2 ^ 8 ≤ val lb := by
    rw [vlb]
    calc (1 : ℝ) / 2 ^ 8 = Model.roundAt fmt (1 / 2 ^ 8) m := (roundAtM_of_onGrid m g8).symm
      _ ≤ _ := Model.roundAt_mono fmt hV1 m
  have hl2 : val lb ≤ 4 := by
    rw [vlb]
    calc _ ≤ Model.roundAt fmt 4 m := Model.roundAt_mono fmt hV3 m
      _ = 4 := roundAtM_of_onGrid m g4
  have hK' : (B.1 >>> 8).toNat ≤ 1013 := hK
  have hKn : (B.1 >>> 8).toNat ≤ 1200 := le_trans hK' (by norm_num)
  obtain ⟨fr, vr⟩ := c64Scale_val m flb hKn (le_trans (by norm_num) hl1) hl2
  refine ⟨fr, ?_⟩
  rw [vr, vlb, ← hVe]
  set K := (B.1 >>> 8).toNat
  have hp : (0 : ℝ) < 2 ^ (-(K : ℤ)) := two_zpow_pos _
  have hK0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 8 * 2 ^ (-(K : ℤ)) := by
    have h1 : (2 : ℝ) ^ (-1013 : ℤ) ≤ 2 ^ (-(K : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 8 * 2 ^ (-1013 : ℤ) := by norm_num
    have h3 : (1 : ℝ) / 2 ^ 8 * 2 ^ (-1013 : ℤ) ≤ 1 / 2 ^ 8 * 2 ^ (-(K : ℤ)) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    exact h2.trans h3
  have hV0 : (0 : ℝ) < V := lt_of_lt_of_le (by norm_num) hV1
  have hVa : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V| := by
    rw [abs_of_pos hV0]; exact le_trans (by norm_num) hV1
  have hVK : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V * 2 ^ (-(K : ℤ))| :=
    (hK0.trans (mul_le_mul_of_nonneg_right hV1 hp.le)).trans (le_abs_self _)
  have hRa : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Model.roundAt fmt V m| := by
    rw [← vlb]; exact (le_trans (by norm_num) hl1).trans (le_abs_self _)
  have hRK : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Model.roundAt fmt V m * 2 ^ (-(K : ℤ))| := by
    rw [← vlb]; exact (hK0.trans (mul_le_mul_of_nonneg_right hl1 hp.le)).trans (le_abs_self _)
  rw [roundAtM_of_onGrid m (onGrid_scale (onGrid_roundAtM m V) _ hRa hRK),
    roundAtM_mul_two_zpow m _ hVa hVK]

/-- **The fast path's result**: when the test passes, `r·2^-K` is `erfc x` rounded in the mode. -/
theorem cfFast_spec (m : Mode) {x : Binary64} (fx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : w716 ≤ A) (h2 : A < wFast)
    (heq : let B := cfBigM m words x (BitVec.ofNat 64 A)
      zivLb m B.2.1 B.2.2 (cfEb m B.2.1 (BitVec.ofNat 64 A)) =
        zivUb m B.2.1 B.2.2 (cfEb m B.2.1 (BitVec.ofNat 64 A))) :
    let B := cfBigM m words x (BitVec.ofNat 64 A)
    let r := c64Scale m (B.1 >>> 8) (zivLb m B.2.1 B.2.2 (cfEb m B.2.1 (BitVec.ofNat 64 A)))
    Fin64 r ∧ val r = Model.roundAt fmt (erfc (val x)) m :=
  cfFast_specG cfBigM_specS m fx hA hpos h1 h2 heq

end Mathri.Erfc
