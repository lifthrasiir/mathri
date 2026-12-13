/-
The scaled branches of the correctly rounded binary64 `hypot`, on `X ≥ Y` with `X` normal:

    field of X > 1423: hk(X·2^-600, Y·2^-600)·2^600, exact scalings; the last product
                       overflows to `+∞` exactly from the threshold up (`big_good`)
    field of X < 623:  Xs = X·2^600, Ys = Y·2^600, exact even for a subnormal `Y`; the clamp on
                       the scaled fields, or hk(Xs, Ys)·2^-600 (`tiny_good`)
-/
module

public import Mathri.Hypot.F64.CR.Clamp
public import Mathri.Hypot.F64.CR.Kernel
public import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `2^600`. -/
def up : Binary64 := ExecFloat.Binary.ofNatBits 0x6570000000000000

/-- `2^-600`. -/
def dn : Binary64 := ExecFloat.Binary.ofNatBits 0x1A70000000000000

private theorem up_val : Fin64 up ∧ val up = 2 ^ (600 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x6570000000000000) (q := 2 ^ 600) (by decide +kernel)
  exact ⟨f, by rw [up, v]; push_cast; rw [zpow_ofNat]⟩

set_option exponentiation.threshold 1000 in
private theorem dn_val : Fin64 dn ∧ val dn = 2 ^ (-600 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x1A70000000000000) (q := 1 / 2 ^ 600) (by decide +kernel)
  exact ⟨f, by rw [dn, v, zpow_neg, zpow_ofNat]; push_cast; ring⟩

private theorem zmul (a b : ℤ) : (2 : ℝ) ^ a * 2 ^ b = 2 ^ (a + b) := (zpow_add₀ (by norm_num) a b).symm

theorem zle {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h

theorem sqrt_scale (a b : ℝ) (k : ℤ) :
    Real.sqrt ((a * 2 ^ k) ^ 2 + (b * 2 ^ k) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) * 2 ^ k := by
  rw [show (a * 2 ^ k) ^ 2 + (b * 2 ^ k) ^ 2 = (a ^ 2 + b ^ 2) * ((2 : ℝ) ^ k) ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (two_zpow_pos k).le]

private theorem posMax_le : (Model.posMaxFinite fmt).toReal ≤ 2 ^ (1024 : ℤ) := by
  rw [posMax_eq, show (2 : ℝ) ^ (1024 : ℤ) = 2 ^ (53 : ℤ) * 2 ^ (971 : ℤ) by rw [zmul]; norm_num]
  exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le

set_option maxRecDepth 8000 in
/-- The inputs of large values, scaled down by `2^600`: exact, and in the kernel's range. -/
theorem big_pre {X Y : Binary64} (tX : ExecFloat.Binary.toNatBits X < 0x7ff0000000000000)
    (tYX : ExecFloat.Binary.toNatBits Y ≤ ExecFloat.Binary.toNatBits X)
    (hf : 1423 < ExecFloat.Binary.toNatBits X / 2 ^ 52)
    (hg : ExecFloat.Binary.toNatBits X / 2 ^ 52 - ExecFloat.Binary.toNatBits Y / 2 ^ 52 ≤ 26) :
    Fin64 (X * dn) ∧ Fin64 (Y * dn) ∧ val (X * dn) = val X * 2 ^ (-600 : ℤ) ∧
      val (Y * dn) = val Y * 2 ^ (-600 : ℤ) ∧ 2 ^ (-480 : ℤ) ≤ val (Y * dn) ∧
      val (Y * dn) ≤ val (X * dn) ∧ val (X * dn) ≤ 2 ^ (424 : ℤ) ∧
      ExecFloat.Binary.toNatBits (X * dn) / 2 ^ 52 - ExecFloat.Binary.toNatBits (Y * dn) / 2 ^ 52 ≤ 26 := by
  obtain ⟨fX, -, X1, X2⟩ := word_val X tX
  obtain ⟨fY, -, Y1, Y2⟩ := word_val Y (by omega)
  have hYX := val_mono tX tYX
  have X2' := X2 (by omega)
  have Y2' := Y2 (by omega)
  have hfx : ExecFloat.Binary.toNatBits X / 2 ^ 52 ≤ 2046 := by omega
  generalize ExecFloat.Binary.toNatBits X / 2 ^ 52 = fx at *
  generalize ExecFloat.Binary.toNatBits Y / 2 ^ 52 = fy at *
  obtain ⟨fd, vd⟩ := dn_val
  have kX : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X := (zle (by omega)).trans X2'
  have kY : (2 : ℝ) ^ (-1022 : ℤ) ≤ val Y := (zle (by omega)).trans Y2'
  have p600 := two_zpow_pos (-600 : ℤ)
  -- the scaled values and their fields
  have sX1 : (2 : ℝ) ^ ((fx : ℤ) - 600 - 1023) ≤ val X * 2 ^ (-600 : ℤ) := by
    rw [show (fx : ℤ) - 600 - 1023 = (fx : ℤ) - 1023 + -600 by ring, ← zmul]
    exact mul_le_mul_of_nonneg_right X2' p600.le
  have sX2 : val X * 2 ^ (-600 : ℤ) < 2 ^ ((fx : ℤ) - 600 - 1022) := by
    rw [show (fx : ℤ) - 600 - 1022 = (fx : ℤ) - 1022 + -600 by ring, ← zmul]
    exact mul_lt_mul_of_pos_right X1 p600
  have sY1 : (2 : ℝ) ^ ((fy : ℤ) - 600 - 1023) ≤ val Y * 2 ^ (-600 : ℤ) := by
    rw [show (fy : ℤ) - 600 - 1023 = (fy : ℤ) - 1023 + -600 by ring, ← zmul]
    exact mul_le_mul_of_nonneg_right Y2' p600.le
  have sY2 : val Y * 2 ^ (-600 : ℤ) < 2 ^ ((fy : ℤ) - 600 - 1022) := by
    rw [show (fy : ℤ) - 600 - 1022 = (fy : ℤ) - 1022 + -600 by ring, ← zmul]
    exact mul_lt_mul_of_pos_right Y1 p600
  have kXs : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X * 2 ^ (-600 : ℤ) := (zle (by omega)).trans sX1
  have kYs : (2 : ℝ) ^ (-480 : ℤ) ≤ val Y * 2 ^ (-600 : ℤ) := (zle (by omega)).trans sY1
  have hXs : val X * 2 ^ (-600 : ℤ) ≤ 2 ^ (424 : ℤ) := sX2.le.trans (zle (by omega))
  obtain ⟨fXs, vXs⟩ := scale_exact fX fd vd kX kXs (hXs.trans (zle (by norm_num)))
  obtain ⟨fYs, vYs⟩ := scale_exact fY fd vd kY ((zle (by norm_num)).trans kYs)
    ((mul_le_mul_of_nonneg_right hYX p600.le).trans (hXs.trans (zle (by norm_num))))
  obtain ⟨-, eX⟩ := field_of_val fXs (by rw [vXs]; exact kXs) (by rw [vXs]; exact sX1)
    (by rw [vXs]; exact sX2)
  obtain ⟨-, eY⟩ := field_of_val fYs (by rw [vYs]; exact (zle (by norm_num)).trans kYs)
    (by rw [vYs]; exact sY1) (by rw [vYs]; exact sY2)
  refine ⟨fXs, fYs, vXs, vYs, by rw [vYs]; exact kYs,
    by rw [vXs, vYs]; exact mul_le_mul_of_nonneg_right hYX p600.le, by rw [vXs]; exact hXs, by omega⟩

set_option maxRecDepth 8000 in
/-- **Large inputs**: scaled down by `2^600`, and back up, through the overflow. -/
theorem big_good (nf : Bool) {X Y : Binary64} (tX : ExecFloat.Binary.toNatBits X < 0x7ff0000000000000)
    (tYX : ExecFloat.Binary.toNatBits Y ≤ ExecFloat.Binary.toNatBits X)
    (hf : 1423 < ExecFloat.Binary.toNatBits X / 2 ^ 52)
    (hg : ExecFloat.Binary.toNatBits X / 2 ^ 52 - ExecFloat.Binary.toNatBits Y / 2 ^ 52 ≤ 26) :
    Good (hkF nf (X * dn) (Y * dn) * up) (Real.sqrt (val X ^ 2 + val Y ^ 2)) := by
  obtain ⟨fXs, fYs, vXs, vYs, kYs, hYXs, hXs, hgs⟩ := big_pre tX tYX hf hg
  obtain ⟨-, X0, -, -⟩ := word_val X tX
  obtain ⟨fu, vu⟩ := up_val
  have p600 := two_zpow_pos (-600 : ℤ)
  obtain ⟨fz, vz⟩ := hk_spec nf fXs fYs kYs hYXs hXs hgs
  rw [vXs, vYs, sqrt_scale] at vz
  have kXs : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X * 2 ^ (-600 : ℤ) :=
    (zle (by norm_num)).trans (vXs ▸ kYs.trans hYXs)
  have kX : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X :=
    kXs.trans (mul_le_of_le_one_right X0 (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)))
  -- `h`, and `RN(h)` from the scaled `RN`
  set h := Real.sqrt (val X ^ 2 + val Y ^ 2) with hdef
  have hXh : val X ≤ h := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (val Y)])
  have hs1 : val X * 2 ^ (-600 : ℤ) ≤ h * 2 ^ (-600 : ℤ) := mul_le_mul_of_nonneg_right hXh p600.le
  have e600 : h * 2 ^ (-600 : ℤ) * 2 ^ (600 : ℤ) = h := by rw [mul_assoc, zmul]; norm_num
  have hR := roundAt_mul_two_zpow (v := h * 2 ^ (-600 : ℤ)) 600
    (by rw [abs_of_nonneg (by linarith only [kXs, hs1, two_zpow_pos (-1022 : ℤ)])]
        exact kXs.trans hs1)
    (by rw [e600, abs_of_nonneg (by linarith only [kX, hXh, two_zpow_pos (-1022 : ℤ)])]
        exact kX.trans hXh)
  rw [e600, ← vz] at hR
  have z0 : 0 < val (hkF nf (X * dn) (Y * dn)) := by
    rw [vz]
    have := Model.roundAt_mono fmt hs1
    rw [← vXs, roundAt_of_onGrid (onGrid_val fXs), vXs] at this
    exact lt_of_lt_of_le (lt_of_lt_of_le (two_zpow_pos _) kXs) this
  rcases mul_ovf fz fu (by rw [vu]; exact mul_pos z0 (two_zpow_pos _)) with ⟨f, v⟩ | ⟨e, gt⟩
  · refine good_fin f ?_
    rw [v, vu, ← hR, roundAt_of_onGrid (onGrid_roundAt h)]
  · refine .inr ⟨by rw [e]; rfl, le_of_not_gt fun hc => ?_⟩
    rw [vu, ← hR] at gt
    exact absurd (rn_le_max hc) (not_le.2 gt)

set_option maxRecDepth 8000 in
/-- The inputs of small values, scaled up by `2^600`: exact, in the kernel's range, their field
gap as the program reads it, and the clamp on that gap. -/
theorem tiny_pre {X Y : Binary64} (tX : ExecFloat.Binary.toNatBits X < 0x7ff0000000000000)
    (tYX : ExecFloat.Binary.toNatBits Y ≤ ExecFloat.Binary.toNatBits X)
    (hX52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits X)
    (hf : ExecFloat.Binary.toNatBits X / 2 ^ 52 < 623) (hY1 : 1 ≤ ExecFloat.Binary.toNatBits Y) :
    Fin64 (X * up) ∧ Fin64 (Y * up) ∧ val (X * up) = val X * 2 ^ (600 : ℤ) ∧
      val (Y * up) = val Y * 2 ^ (600 : ℤ) ∧ 2 ^ (-480 : ℤ) ≤ val (Y * up) ∧
      val (Y * up) ≤ val (X * up) ∧ val (X * up) ≤ 2 ^ (424 : ℤ) ∧
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (X * up)) >>> 52) -
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (Y * up)) >>> 52)).toNat =
        ExecFloat.Binary.toNatBits (X * up) / 2 ^ 52 - ExecFloat.Binary.toNatBits (Y * up) / 2 ^ 52 ∧
      (27 ≤ ExecFloat.Binary.toNatBits (X * up) / 2 ^ 52 - ExecFloat.Binary.toNatBits (Y * up) / 2 ^ 52 →
        Model.roundAt fmt (Real.sqrt (val (X * up) ^ 2 + val (Y * up) ^ 2)) = val (X * up)) := by
  obtain ⟨fX, X0, X1, X2⟩ := word_val X tX
  obtain ⟨fY, Y0, -, -⟩ := word_val Y (by omega)
  have hYX := val_mono tX tYX
  have kY := val_ge_tiny Y (by omega) hY1
  have X2' := X2 hX52
  have hfx1 : 1 ≤ ExecFloat.Binary.toNatBits X / 2 ^ 52 := by omega
  generalize ExecFloat.Binary.toNatBits X / 2 ^ 52 = fx at *
  obtain ⟨fu, vu⟩ := up_val
  have p600 := two_zpow_pos (600 : ℤ)
  have sX1 : (2 : ℝ) ^ ((fx : ℤ) + 600 - 1023) ≤ val X * 2 ^ (600 : ℤ) := by
    rw [show (fx : ℤ) + 600 - 1023 = (fx : ℤ) - 1023 + 600 by ring, ← zmul]
    exact mul_le_mul_of_nonneg_right X2' p600.le
  have sX2 : val X * 2 ^ (600 : ℤ) < 2 ^ ((fx : ℤ) + 600 - 1022) := by
    rw [show (fx : ℤ) + 600 - 1022 = (fx : ℤ) - 1022 + 600 by ring, ← zmul]
    exact mul_lt_mul_of_pos_right X1 p600
  have hXs : val X * 2 ^ (600 : ℤ) ≤ 2 ^ (200 : ℤ) := sX2.le.trans (zle (by omega))
  have hYXs : val Y * 2 ^ (600 : ℤ) ≤ val X * 2 ^ (600 : ℤ) := mul_le_mul_of_nonneg_right hYX p600.le
  have kYs : (2 : ℝ) ^ (-474 : ℤ) ≤ val Y * 2 ^ (600 : ℤ) := by
    rw [show (-474 : ℤ) = -1074 + 600 by norm_num, ← zmul]
    exact mul_le_mul_of_nonneg_right kY p600.le
  obtain ⟨fXs, vXs⟩ := scale_up fX X0 fu vu (by norm_num) (hXs.trans (zle (by norm_num)))
  obtain ⟨fYs, vYs⟩ := scale_up fY Y0 fu vu (by norm_num)
    (hYXs.trans (hXs.trans (zle (by norm_num))))
  have nXs : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (X * up) := by rw [vXs]; exact (zle (by omega)).trans sX1
  have nYs : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (Y * up) := by rw [vYs]; exact (zle (by norm_num)).trans kYs
  -- the scaled fields
  obtain ⟨w63, eX⟩ := field_of_val fXs nXs (by rw [vXs]; exact sX1) (by rw [vXs]; exact sX2)
  obtain ⟨v63, v52, -⟩ := pos_word fYs nYs
  obtain ⟨-, -, Ys1, Ys2⟩ := word_val (Y * up) (pos_bits fYs ((two_zpow_pos _).trans_le nYs))
  have Ys2' := Ys2 v52
  have hfy : ExecFloat.Binary.toNatBits (Y * up) / 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (X * up) / 2 ^ 52 := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
      (Ys2'.trans_lt ((vYs ▸ vXs ▸ hYXs : val (Y * up) ≤ val (X * up)).trans_lt (vXs ▸ sX2)))
    omega
  have hw : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (X * up)) >>> 52) -
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (Y * up)) >>> 52)).toNat =
      ExecFloat.Binary.toNatBits (X * up) / 2 ^ 52 - ExecFloat.Binary.toNatBits (Y * up) / 2 ^ 52 := by
    rw [BitVec.toNat_sub, fld_toNat _ (by omega), fld_toNat _ (by omega)]
    omega
  refine ⟨fXs, fYs, vXs, vYs, by rw [vYs]; exact (zle (by norm_num)).trans kYs,
    by rw [vXs, vYs]; exact hYXs, by rw [vXs]; exact hXs.trans (zle (by norm_num)), hw, fun hc' => ?_⟩
  have hY' : val (Y * up) < 2 ^ ((((ExecFloat.Binary.toNatBits (X * up) / 2 ^ 52 : ℕ) : ℤ) - 1023) - 26) :=
    Ys1.trans_le (zle (by omega))
  exact (clamp_rn (onGrid_val fXs) (by rw [eX] ; rw [vXs]; exact sX1) (by rw [vYs]; positivity) hY').2

set_option maxRecDepth 8000 in
/-- **Small inputs**: scaled up by `2^600`, then the clamp on the scaled fields, or the kernel
and back down. -/
theorem tiny_good (nf : Bool) {X Y : Binary64} (tX : ExecFloat.Binary.toNatBits X < 0x7ff0000000000000)
    (tYX : ExecFloat.Binary.toNatBits Y ≤ ExecFloat.Binary.toNatBits X)
    (hX52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits X)
    (hf : ExecFloat.Binary.toNatBits X / 2 ^ 52 < 623) (hY1 : 1 ≤ ExecFloat.Binary.toNatBits Y) :
    Good (if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (X * up)) >>> 52) -
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (Y * up)) >>> 52)).toNat < (27#64).toNat then
        hkF nf (X * up) (Y * up) * dn else X)
      (Real.sqrt (val X ^ 2 + val Y ^ 2)) := by
  obtain ⟨fXs, fYs, vXs, vYs, kYs, hYXs, hXs, hw, hcl⟩ := tiny_pre tX tYX hX52 hf hY1
  obtain ⟨fX, X0, -, X2⟩ := word_val X tX
  have kX : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X := (zle (by omega)).trans (X2 hX52)
  obtain ⟨fd, vd⟩ := dn_val
  have p600 := two_zpow_pos (600 : ℤ)
  have hX1 : val X ≤ val X * 2 ^ (600 : ℤ) :=
    le_mul_of_one_le_right X0 (one_le_zpow₀ (by norm_num) (by norm_num))
  rw [hw, show (27#64).toNat = 27 from rfl]
  -- `h` and the scaled `h`
  set h := Real.sqrt (val X ^ 2 + val Y ^ 2) with hdef
  have hXh : val X ≤ h := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (val Y)])
  have hs1 : val X * 2 ^ (600 : ℤ) ≤ h * 2 ^ (600 : ℤ) := mul_le_mul_of_nonneg_right hXh p600.le
  have e600 : h * 2 ^ (600 : ℤ) * 2 ^ (-600 : ℤ) = h := by rw [mul_assoc, zmul]; norm_num
  have kh : (2 : ℝ) ^ (-1022 : ℤ) ≤ h := kX.trans hXh
  have hR := roundAt_mul_two_zpow (v := h * 2 ^ (600 : ℤ)) (-600)
    (by rw [abs_of_nonneg (mul_nonneg (by rw [hdef]; exact Real.sqrt_nonneg _) p600.le)]
        exact kX.trans (hX1.trans hs1))
    (by rw [e600, abs_of_nonneg (by linarith only [kh, two_zpow_pos (-1022 : ℤ)])]; exact kh)
  rw [e600] at hR
  have hss : Real.sqrt (val (X * up) ^ 2 + val (Y * up) ^ 2) = h * 2 ^ (600 : ℤ) := by
    rw [vXs, vYs, sqrt_scale]
  split_ifs with hc
  · obtain ⟨fz, vz⟩ := hk_spec nf fXs fYs kYs hYXs hXs (by omega)
    rw [hss] at vz
    have zX : val X * 2 ^ (600 : ℤ) ≤ val (hkF nf (X * up) (Y * up)) := by
      rw [vz]
      have := Model.roundAt_mono fmt hs1
      rw [← vXs, roundAt_of_onGrid (onGrid_val fXs), vXs] at this; exact this
    have zX' : val X ≤ val (hkF nf (X * up) (Y * up)) * 2 ^ (-600 : ℤ) := by
      have := mul_le_mul_of_nonneg_right zX (two_zpow_pos (-600 : ℤ)).le
      rwa [mul_assoc, zmul, show (600 : ℤ) + -600 = 0 by norm_num, zpow_zero, mul_one] at this
    have zmax : val (hkF nf (X * up) (Y * up)) * 2 ^ (-600 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
      have := mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((abs_val_le_max fz).trans posMax_le))
        (two_zpow_pos (-600 : ℤ)).le
      rw [zmul] at this
      exact this.trans (zle (by norm_num))
    obtain ⟨f, v⟩ := scale_exact fz fd vd (kX.trans (hX1.trans zX)) (kX.trans zX') zmax
    exact good_fin f (by rw [v, vz, hR])
  · have hc2 := hcl (by omega)
    rw [hss, vXs] at hc2
    refine good_fin fX ?_
    rw [hR, hc2, mul_assoc, zmul]; norm_num

end Mathri.Hypot.F64
