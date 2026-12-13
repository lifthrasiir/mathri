/-
The kernel of the correctly rounded binary64 `hypot` is correctly rounded (`hk_spec`), on `X ≥ Y`
with `2^-480 ≤ Y`, `X ≤ 2^424` and exponent fields at most 26 apart.
-/
module

public import Mathri.Hypot.F64.CR.Hard
public import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000 in
/-- The words of `X`, `Y` and `lo < hi`: exponent fields `fy ≤ fx ≤ fc ≤ fx + 1`. -/
theorem hk_fields {X Y lo : Binary64} {h lr : ℝ} (fX : Fin64 X) (fY : Fin64 Y) (flo : Fin64 lo)
    (hY : 2 ^ (-480 : ℤ) ≤ val Y) (hYX : val Y ≤ val X) (hX : val X ≤ 2 ^ (424 : ℤ))
    (hXh : val X ≤ h) (hlr : h - 45 / 2 ^ 106 * h ≤ lr) (vlo : val lo = Model.roundAt fmt lr)
    (hlo : val lo < 2 * val X) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ val X ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ val Y ∧
      (2 : ℝ) ^ (-1022 : ℤ) ≤ val lo ∧
      ExecFloat.Binary.toNatBits Y / 2 ^ 52 ≤ ExecFloat.Binary.toNatBits X / 2 ^ 52 ∧
      ExecFloat.Binary.toNatBits X / 2 ^ 52 ≤ ExecFloat.Binary.toNatBits lo / 2 ^ 52 ∧
      ExecFloat.Binary.toNatBits lo / 2 ^ 52 ≤ ExecFloat.Binary.toNatBits X / 2 ^ 52 + 1 ∧
      543 ≤ ExecFloat.Binary.toNatBits X / 2 ^ 52 ∧ ExecFloat.Binary.toNatBits X / 2 ^ 52 ≤ 1447 := by
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-480 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have nY := hn.trans hY
  have nX := nY.trans hYX
  obtain ⟨-, x1, -, xlo, xhi⟩ := word_of fX nX
  obtain ⟨-, -, -, ylo, yhi⟩ := word_of fY nY
  generalize ExecFloat.Binary.toNatBits X / 2 ^ 52 = fx at x1 xlo xhi
  generalize ExecFloat.Binary.toNatBits Y / 2 ^ 52 = fy at ylo yhi
  have hlt : ∀ {a b : ℤ}, (2 : ℝ) ^ a < 2 ^ b → a < b := fun h =>
    (zpow_lt_zpow_iff_right₀ (by norm_num)).1 h
  -- `lo ≥ 2^(fx - 1023)`
  have hX0 : 0 ≤ val X := (two_zpow_pos _).le.trans xlo
  have hlo0 : (2 : ℝ) ^ ((fx : ℤ) - 1023) ≤ val lo := by
    rw [vlo]
    refine roundAt_ge_pow (by omega) ?_
    have hp := two_zpow_pos ((fx : ℤ) - 1023)
    linarith only [hlr, hXh, xlo, hp, hX0]
  have nlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val lo :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans hlo0
  obtain ⟨-, -, -, clo, chi⟩ := word_of flo nlo
  generalize ExecFloat.Binary.toNatBits lo / 2 ^ 52 = fc at clo chi
  refine ⟨nX, nY, nlo, ?_, ?_, ?_, ?_, ?_⟩
  · have := hlt (ylo.trans_lt (hYX.trans_lt xhi)); omega
  · have := hlt (hlo0.trans_lt chi); omega
  · have h2 : 2 * val X < 2 ^ ((fx : ℤ) - 1021) := by
      rw [show (fx : ℤ) - 1021 = (fx : ℤ) - 1022 + 1 by ring, zpow_add_one₀ (by norm_num)]
      linarith only [xhi]
    have := hlt (clo.trans_lt (hlo.trans h2)); omega
  · have := hlt (hY.trans_lt (hYX.trans_lt xhi)); omega
  · have := hlt (xlo.trans_lt (hX.trans_lt (zpow_lt_zpow_right₀ (by norm_num)
      (show (424 : ℤ) < 425 by norm_num)))); omega

set_option maxRecDepth 8000 in
/-- **The kernel is correctly rounded.** -/
theorem hk_spec (nf : Bool) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y) (hY : 2 ^ (-480 : ℤ) ≤ val Y)
    (hYX : val Y ≤ val X) (hX : val X ≤ 2 ^ (424 : ℤ))
    (hde : ExecFloat.Binary.toNatBits X / 2 ^ 52 - ExecFloat.Binary.toNatBits Y / 2 ^ 52 ≤ 26) :
    Fin64 (hkF nf X Y) ∧
      val (hkF nf X Y) = Model.roundAt fmt (Real.sqrt (val X ^ 2 + val Y ^ 2)) := by
  obtain ⟨fl, fh, lr, hr, vlo, vhi, l1, l2, l3, l4⟩ := root_spec nf fX fY hY hYX hX
  have hY0 : 0 ≤ val Y := (two_zpow_pos _).le.trans hY
  have hX0 : 0 ≤ val X := hY0.trans hYX
  set h := Real.sqrt (val X ^ 2 + val Y ^ 2) with hhdef
  have hS : h ^ 2 = val X ^ 2 + val Y ^ 2 := Real.sq_sqrt (by positivity)
  have hXh : val X ≤ h := by
    rw [hhdef]; exact Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (val Y)])
  have hYX2 : val Y ^ 2 ≤ val X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
  have hh2 : h ^ 2 ≤ 2 * val X ^ 2 := by rw [hS]; linarith only [hYX2]
  have hh32 : h ≤ 3 / 2 * val X := by
    have : h ^ 2 ≤ (3 / 2 * val X) ^ 2 := by nlinarith only [hh2, sq_nonneg (val X)]
    exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by norm_num)).1 this
  have hh0 : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le (two_zpow_pos _) (hY.trans hYX)) hXh
  have hlh : val (rLo nf X Y) ≤ val (rHi nf X Y) := by
    rw [vlo, vhi]; exact Model.roundAt_mono fmt (by linarith only [l1, l2])
  unfold hkF
  by_cases hlt : rLo nf X Y < rHi nf X Y
  swap
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact hlt)]
    have heq : val (rLo nf X Y) = val (rHi nf X Y) :=
      le_antisymm hlh (not_lt.1 (fun h' => hlt ((lt_iff fl fh).2 h')))
    exact ⟨fl, (pick_eq vlo (heq.trans vhi) l1 l2).symm⟩
  rw [ite_eq_left (decide_eq_true hlt)]
  have hlt' := (lt_iff fl fh).1 hlt
  -- `lo < 2X`
  have hlo2 : val (rLo nf X Y) < 2 * val X := by
    have : val (rHi nf X Y) ≤ 2 * val X := by
      rw [vhi, ← roundAt_of_onGrid (onGrid_two_mul (onGrid_val fX))]
      exact Model.roundAt_mono fmt (by linarith only [l4, hh32, hh0, hX0])
    linarith only [this, hlt']
  obtain ⟨nX, nY, nlo, gyx, gxc, gc1, gx0, gx1⟩ :=
    hk_fields fX fY fl hY hYX hX hXh l3 vlo hlo2
  obtain ⟨x63, -, xv, xlo, xhi⟩ := word_of fX nX
  obtain ⟨y63, -, yv, -, -⟩ := word_of fY nY
  obtain ⟨c63, -, cv, clo, chi⟩ := word_of fl nlo
  unfold hkHard
  generalize hwX : ExecFloat.Binary.toNatBits X = wX at *
  generalize hwY : ExecFloat.Binary.toNatBits Y = wY at *
  generalize hwc : ExecFloat.Binary.toNatBits (rLo nf X Y) = wc at *
  -- the identity
  have hid := d_real (wX % 2 ^ 52 + 2 ^ 52) (wY % 2 ^ 52 + 2 ^ 52) (wc % 2 ^ 52 + 2 ^ 52)
    (wX / 2 ^ 52) (wY / 2 ^ 52) (wc / 2 ^ 52) gyx gxc gc1
  rw [← xv, ← yv, ← cv, ← hS] at hid
  have hD := hardD_eq (sigW_toNat wX (by omega)) (sigW_toNat wY (by omega))
    (sigW_toNat wc (by omega)) (fld_toNat wX (by omega)) (fld_toNat wY (by omega))
    (fld_toNat wc (by omega)) gyx (by omega) gxc
  rw [hD]
  generalize ((4 * (((wX % 2 ^ 52 + 2 ^ 52 : ℕ)) : ℤ) ^ 2 - ((2 * ((wc % 2 ^ 52 + 2 ^ 52 : ℕ) : ℤ) + 1) *
      (((wc / 2 ^ 52 - wX / 2 ^ 52 : ℕ) : ℤ) + 1)) ^ 2) * 4 ^ (wX / 2 ^ 52 - wY / 2 ^ 52) +
      4 * (((wY % 2 ^ 52 + 2 ^ 52 : ℕ)) : ℤ) ^ 2) = D at hid ⊢
  -- the pick
  set E : ℤ := ((wc / 2 ^ 52 : ℕ) : ℤ) - 1023 with hE
  have hq : (2 : ℝ) ^ (((wc / 2 ^ 52 : ℕ) : ℤ) - 1076) = 2 ^ (E - 53) := by rw [hE]; ring_nf
  rw [hq] at hid
  have hE1 : (2 : ℝ) ^ (((wc / 2 ^ 52 : ℕ) : ℤ) - 1022) = 2 ^ (E + 1) := by rw [hE]; ring_nf
  rw [hE1] at chi
  have hw : hr - lr < 2 ^ (E - 53) := by
    have h1 : val X < 2 ^ (E + 1) := by
      refine xhi.trans_le (zpow_le_zpow_right₀ (by norm_num) ?_); rw [hE]; omega
    have h2 : (2 : ℝ) ^ (E + 1) = 2 ^ 54 * 2 ^ (E - 53) := by
      rw [show (2 : ℝ) ^ 54 = 2 ^ (54 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; ring_nf
    have hp := two_zpow_pos (E - 53)
    rw [h2] at h1
    generalize (2 : ℝ) ^ (E - 53) = Q at h1 hp ⊢
    linarith only [l3, l4, h1, hh32, hX0, hp, hh0]
  obtain ⟨hlm, hmr, hbelow, habove⟩ := pick_lt (by omega) (onGrid_val fl) clo chi
    vlo vhi l1 l2 hw hlt'
  set m := val (rLo nf X Y) + 2 ^ (E - 53) with hmdef
  have hm0 : 0 ≤ m := by
    have := two_zpow_pos (E - 53)
    have := two_zpow_pos (-1022 : ℤ)
    linarith only [nlo, this, ‹(0 : ℝ) < 2 ^ (E - 53)›]
  have hDb : |D| < 2 ^ 63 := by
    refine d_bound (X := val X) (by omega) xhi hX0 ?_
    have := mid_sq hh0 l1 l2 hlm hmr (by linarith only [l3, l4]) hh2
    rw [hid, abs_mul, abs_of_pos (two_zpow_pos _)] at this
    exact this
  obtain ⟨s0, s1⟩ := dsign hDb
  obtain ⟨p0, p1, p2⟩ := sign_pick hh0.le hm0 (two_zpow_pos _) hid
  rcases lt_trichotomy D 0 with hneg | hz | hpos
  · rw [ite_eq_right (by rw [s0]; exact hneg.ne), ite_eq_right (by rw [s1]; exact not_le.2 hneg)]
    exact ⟨fl, (hbelow (p2 (by exact_mod_cast hneg))).symm⟩
  · rw [ite_eq_left (s0.2 hz)]
    have hm := p0 (by exact_mod_cast hz)
    obtain ⟨fq, vq⟩ := halfUlp_val c63 (by omega)
    have fs : Fin64 (rLo nf X Y + ExecFloat.Binary.ofNatBits (halfUlpW (BitVec.ofNat 64 wc)).toNat) :=
      add_fin fl fq (by
        rw [vq, hq, abs_of_nonneg (by positivity)]
        have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (1022 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by rw [hE]; omega)
        have h3 : (2 : ℝ) ^ (E - 53) ≤ 2 ^ (E + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h4 : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
          rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
        rw [h4]
        generalize (2 : ℝ) ^ (1022 : ℤ) = C at this h4 ⊢
        linarith only [this, h3, chi])
    refine ⟨fs, ?_⟩
    rw [add_val fs, vq, hq, ← hmdef, hm]
  · rw [ite_eq_right (by rw [s0]; exact hpos.ne'), ite_eq_left (s1.2 hpos.le)]
    exact ⟨fh, (habove (p1 (by exact_mod_cast hpos))).symm⟩

end Mathri.Hypot.F64
