/-
The reduction of `exp_cr`'s fast path in the caller's mode (`Mathri.Exp.acZ`): for a finite
binary64 `x` with `|x| < 708` and any mode `m`,

    s = fma(x, INV, SH)  is  SH + k  with  |k - x·4096/log 2| ≤ 1 + 2^-32
    z                    within 2^-63 of  zt = x - k·log 2/4096,  |zt| ≤ 1/5900

(`acRed_spec`). `s` lands on either integer next to `x·INV` (`roundAtM_between`); `zh` and `z` are
two roundings in `m`, within `2u·|zh|` each (`zh` need not be exact: in a directed mode `k ≠ 0` for
tiny `x`).
-/
module

public import Mathri.Exp.F64.CR.AnyFn
public import Mathri.Exp.F64.Red
import Mathri.Exp.F64.AnyMode.Red
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The constants against `log 2` (as `ef64_consts`). -/
private theorem ac_consts {inv : ℚ} {M : ℕ} {l2l : ℚ}
    (hinv : 4096 / Mathri.Real.ln2Lo - 1 / 2 ^ 43 ≤ inv ∧
      inv ≤ 4096 / Mathri.Real.ln2Hi + 1 / 2 ^ 43)
    (hl2 : Mathri.Real.ln2Hi / 4096 - 1 / 2 ^ 120 ≤ (M : ℚ) / 2 ^ 65 + l2l ∧
      (M : ℚ) / 2 ^ 65 + l2l ≤ Mathri.Real.ln2Lo / 4096 + 1 / 2 ^ 120) :
    |(inv : ℝ) - 4096 / Real.log 2| ≤ 1 / 2 ^ 43 ∧
      |(M : ℝ) / 2 ^ 65 + l2l - Real.log 2 / 4096| ≤ 1 / 2 ^ 120 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have hl0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have a1 : 4096 / (Mathri.Real.ln2Hi : ℝ) ≤ 4096 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) Mathri.Real.log2_pos l2
  have a2 : 4096 / Real.log 2 ≤ 4096 / (Mathri.Real.ln2Lo : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hl0 l1
  have i1 : 4096 / (Mathri.Real.ln2Lo : ℝ) - 1 / 2 ^ 43 ≤ inv := by
    have := (Rat.cast_le (K := ℝ)).2 hinv.1; push_cast at this; exact this
  have i2 : (inv : ℝ) ≤ 4096 / (Mathri.Real.ln2Hi : ℝ) + 1 / 2 ^ 43 := by
    have := (Rat.cast_le (K := ℝ)).2 hinv.2; push_cast at this; exact this
  have j1 : (Mathri.Real.ln2Hi : ℝ) / 4096 - 1 / 2 ^ 120 ≤ (M : ℝ) / 2 ^ 65 + l2l := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.1; push_cast at this; exact this
  have j2 : (M : ℝ) / 2 ^ 65 + l2l ≤ (Mathri.Real.ln2Lo : ℝ) / 4096 + 1 / 2 ^ 120 := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.2; push_cast at this; exact this
  constructor
  · rw [abs_le]; constructor
    · linarith only [i1, a2]
    · linarith only [i2, a1]
  · rw [abs_le]; constructor
    · linarith only [j1, l2]
    · linarith only [j2, l1]

private theorem big1023' {a : ℝ} (h : |a| ≤ 2 ^ 60) : |a| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- `s = fma(x, INV, SH)` in the mode `m` is `SH + k`, `k` an integer within `1` of `x·INV`, and
`kd = s - SH` is `k` exactly. -/
theorem ac_s (m : Mode) {E : E64eWords} {x : Binary64} {C : ℝ} (hx : Fin64 x)
    (hc : Fin64 (d64 E.wInv)) (hCv : val (d64 E.wInv) = C) (hXC : |val x * C| ≤ 4190000) :
    ∃ k : ℤ, |(k : ℝ)| ≤ 4190001 ∧ |(k : ℝ) - val x * C| ≤ 1 ∧
      Fin64 (acKd E m x) ∧ val (acKd E m x) = k ∧
      (ExecFloat.Binary.toNatBits (acS E m x) : ℤ) % 4503599627370496 = 2251799813685248 + k := by
  obtain ⟨hSf, hSv⟩ := wSH52_spec
  set p := val x * C with hpd
  set SH : ℝ := 6755399441055744 with hSHd
  obtain ⟨hsf, hsv⟩ := fmaM_val m hx hc hSf (by
    rw [hCv, hSv]; refine big1023' ((abs_add_le _ _).trans ?_)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744)]
    linarith only [hXC])
  rw [hCv, hSv, ← hpd] at hsv
  have hs : acS E m x = ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52) m := rfl
  rw [← hs] at hsf hsv
  -- the integers around `p`
  set n0 : ℤ := ⌊p⌋ with hn0
  have hn0a : (n0 : ℝ) ≤ p := Int.floor_le _
  have hn0b : p < n0 + 1 := Int.lt_floor_add_one _
  have hpa' := abs_le.1 hXC
  have hn0lo : -4190001 < n0 := by
    have : (-4190001 : ℝ) < n0 := by linarith only [hn0b, hpa'.1]
    exact_mod_cast this
  have hn0hi : n0 ≤ 4190000 := by
    have : (n0 : ℝ) ≤ 4190000 := by linarith only [hn0a, hpa'.2]
    exact_mod_cast this
  have g0 : OnGrid (SH + n0) := by
    have := onGrid_int (6755399441055744 + n0) (by rw [abs_lt]; constructor <;> omega)
    rw [hSHd]; push_cast at this; exact this
  have g1 : OnGrid (SH + ((n0 + 1 : ℤ) : ℝ)) := by
    have := onGrid_int (6755399441055744 + (n0 + 1)) (by rw [abs_lt]; constructor <;> omega)
    rw [hSHd]; push_cast at this ⊢; exact this
  obtain ⟨hs0, hs1⟩ := roundAtM_between m g0 g1
    (by linarith only [hn0a] : SH + (n0 : ℝ) ≤ p + SH) (by push_cast; linarith only [hn0b])
  rw [← hsv] at hs0 hs1
  have hn0r : (-4190001 : ℝ) < n0 := by exact_mod_cast hn0lo
  have hsbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val (acS E m x)| := by
    rw [abs_of_nonneg (by rw [hSHd] at hs0; linarith only [hs0, hn0r])]
    rw [hSHd] at hs0; norm_num; linarith only [hs0, hn0r]
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val hsf) 52 hsbig
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hN
  set k : ℤ := N - 6755399441055744 with hkd
  have hsk : val (acS E m x) = SH + k := by rw [hN, hkd, hSHd]; push_cast; ring
  have hk0 : n0 ≤ k := by
    have : (n0 : ℝ) ≤ k := by rw [hsk] at hs0; linarith only [hs0]
    exact_mod_cast this
  have hk1 : k ≤ n0 + 1 := by
    have : (k : ℝ) ≤ n0 + 1 := by rw [hsk] at hs1; push_cast at hs1; linarith only [hs1]
    exact_mod_cast this
  have hkr0 : (n0 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkr1 : (k : ℝ) ≤ n0 + 1 := by exact_mod_cast hk1
  have hkp : |(k : ℝ) - p| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hkr0, hkr1, hn0a, hn0b]
  have hka : |(k : ℝ)| ≤ 4190001 := by
    have := abs_le_of_sub hkp; linarith only [this, hXC]
  have hkl : -4190001 ≤ k := by
    have : (-4190001 : ℝ) ≤ k := (abs_le.1 hka).1
    exact_mod_cast this
  have hkh : k ≤ 4190001 := by
    have : (k : ℝ) ≤ 4190001 := (abs_le.1 hka).2
    exact_mod_cast this
  have e : val (acS E m x) - val (d64 wSH52) = k := by rw [hsk, hSv, hSHd]; ring
  obtain ⟨hkdf, hkdv⟩ := subM_exact m hsf hSf (by
    rw [e]; exact big1023' (hka.trans (by norm_num)))
    (by rw [e]; exact onGrid_int k (by rw [abs_lt]; constructor <;> omega))
  rw [e] at hkdv
  refine ⟨k, hka, hkp, hkdf, hkdv, ?_⟩
  have := toNatBits_mod_normal (acS E m x) hsf N 0 (by rw [hN, zpow_zero, mul_one])
    (by omega) (by omega) (by norm_num)
  rw [this]; omega

/-- The real part of the reduction: `zt = x - k·log 2/4096`. -/
private theorem ac_zt {X L Y : ℝ} {k : ℤ} (hL1 : 6931 / 10000 < L) (hL2 : L < 6932 / 10000)
    (hY : X = L * Y) (hk : |(k : ℝ) - 4096 * Y| ≤ 1 + 1 / 2 ^ 30) :
    |X - k * L / 4096| ≤ 1 / 5900 := by
  have e : X - k * L / 4096 = L / 4096 * (4096 * Y - k) := by rw [hY]; ring
  rw [e, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L / 4096), abs_sub_comm]
  have := mul_le_mul (show L / 4096 ≤ 6932 / 10000 / 4096 by linarith only [hL2]) hk
    (abs_nonneg _) (by norm_num)
  linarith only [this]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The reduction in any mode.** -/
theorem acRed_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l : ℚ} (hR : Ef64RedInst E inv M l2l)
    (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 708) :
    ∃ k : ℤ, -4403200 ≤ k ∧ k ≤ 4194304 ∧
      (ExecFloat.Binary.toNatBits (acS E m x) : ℤ) % 4503599627370496 = 2251799813685248 + k ∧
      Fin64 (acZ E m x) ∧ |val (acZ E m x) - (val x - k * Real.log 2 / 4096)| ≤ 1 / 2 ^ 63 ∧
      |val x - k * Real.log 2 / 4096| ≤ 1 / 5900 := by
  set X := val x with hXd
  set L := Real.log 2 with hLd
  have hL1 : 6931 / 10000 < L := by have := Real.log_two_gt_d9; linarith only [this]
  have hL2 : L < 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
  have hdec := hR.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, d2⟩, d3⟩ := hdec
  obtain ⟨fI, vI⟩ := of_decodes d1
  obtain ⟨fH, vH⟩ := of_decodes d2
  obtain ⟨fL, vL⟩ := of_decodes d3
  push_cast at vH
  obtain ⟨hinv, hl2⟩ := ac_consts hR.inv hR.l2
  rw [← hLd] at hinv hl2
  have hl2l : |(l2l : ℝ)| ≤ 1 / 2 ^ 67 := by
    have := (Rat.cast_le (K := ℝ)).2 hR.l2l_le; push_cast at this; exact this
  have hXa : |X| ≤ 708 := hxa.le
  have h4L : 4096 / L < 59097 / 10 := by
    rw [div_lt_iff₀ (by linarith only [hL1])]; linarith only [hL1]
  have h4L0 : 0 < 4096 / L := div_pos (by norm_num) (by linarith only [hL1])
  have hIa : |(inv : ℝ)| ≤ 5910 := by
    have := abs_le.1 hinv
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, h4L, h4L0]
  have hXC : |X * inv| ≤ 4190000 := (pm hXa hIa).trans (by norm_num)
  obtain ⟨k, hka, hkXC, hkdf, hkdv, hmod⟩ := ac_s m hx fI vI hXC
  -- k against X/L
  set Y := X / L with hYd
  have hY : X = L * Y := by rw [hYd]; field_simp
  have hXY : X * (4096 / L) = 4096 * Y := by rw [hYd]; ring
  have hk : |(k : ℝ) - 4096 * Y| ≤ 1 + 1 / 2 ^ 30 := by
    have h1 : |X * inv - X * (4096 / L)| ≤ 708 * (1 / 2 ^ 43) := by
      rw [← mul_sub]; exact pm hXa hinv
    have e : (k : ℝ) - 4096 * Y = ((k : ℝ) - X * inv) + (X * inv - X * (4096 / L)) := by
      rw [← hXY]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hkXC, h1]
  have hk1 : -4403200 ≤ k := by
    have : (-4403200 : ℝ) ≤ k := by have := (abs_le.1 hka).1; linarith only [this]
    exact_mod_cast this
  have hk2 : k ≤ 4194304 := by
    have : (k : ℝ) ≤ 4194304 := by have := (abs_le.1 hka).2; linarith only [this]
    exact_mod_cast this
  have hzt := ac_zt hL1 hL2 hY hk
  -- zh
  have hkdn : val (-(acKd E m x)) = -k := by rw [val_neg hkdf, hkdv]
  have hdh : |(k : ℝ) * (L / 4096 - (M : ℝ) / 2 ^ 65)| ≤ 4190001 * (1 / 2 ^ 67 + 1 / 2 ^ 120) := by
    refine pm hka ?_
    have e : L / 4096 - (M : ℝ) / 2 ^ 65 = -((M : ℝ) / 2 ^ 65 + l2l - L / 4096) + l2l := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith only [hl2, hl2l]
  have hdl : |(k : ℝ) * (L / 4096 - ((M : ℝ) / 2 ^ 65 + l2l))| ≤ 4190001 * (1 / 2 ^ 120) := by
    refine pm hka ?_; rw [abs_sub_comm]; exact hl2
  have ezh : -(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X =
      (X - k * L / 4096) + k * (L / 4096 - (M : ℝ) / 2 ^ 65) := by ring
  have hzha : |-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X| ≤ 1 / 5899 := by
    rw [ezh]; refine (abs_add_le _ _).trans ?_; linarith only [hzt, hdh]
  obtain ⟨fzh, vzh⟩ := fmaM_val m (neg_fin hkdf) fH hx (by
    rw [hkdn, vH]; exact big1023' (hzha.trans (by norm_num)))
  rw [hkdn, vH] at vzh
  have hzh : acZh E m x = ExecFloat.Binary.fma (-(acKd E m x)) (d64 E.wL2H) x m := rfl
  rw [← hzh] at fzh vzh
  have ezh' := weakM (by
    have := roundAtM_err m (-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X)
    rwa [← vzh] at this)
  have hzhv : |val (acZh E m x)| ≤ 1 / 5898 := by
    have := abs_le_of_sub ezh'
    have h2 := mul_le_mul_of_nonneg_left hzha (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, hzha, h2]
  -- z
  have hkl : |(k : ℝ) * l2l| ≤ 4190001 * (1 / 2 ^ 67) := pm hka hl2l
  obtain ⟨fz, vz⟩ := fmaM_val m (neg_fin hkdf) fL fzh (by
    rw [hkdn, vL]; refine big1023' ((abs_add_le _ _).trans ?_)
    rw [show -(k : ℝ) * l2l = -((k : ℝ) * l2l) by ring, abs_neg]
    linarith only [hkl, hzhv])
  rw [hkdn, vL] at vz
  have hz : acZ E m x = ExecFloat.Binary.fma (-(acKd E m x)) (d64 E.wL2L) (acZh E m x) m := rfl
  rw [← hz] at fz vz
  have ez' := weakM (by
    have := roundAtM_err m (-(k : ℝ) * l2l + val (acZh E m x))
    rwa [← vz] at this)
  have hsa : |-(k : ℝ) * l2l + val (acZh E m x)| ≤ 1 / 5897 := by
    refine (abs_add_le _ _).trans ?_
    rw [show -(k : ℝ) * l2l = -((k : ℝ) * l2l) by ring, abs_neg]
    linarith only [hkl, hzhv]
  refine ⟨k, hk1, hk2, hmod, fz, ?_, hzt⟩
  have e : val (acZ E m x) - (X - k * L / 4096) =
      (val (acZ E m x) - (-(k : ℝ) * l2l + val (acZh E m x))) +
        (val (acZh E m x) - (-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X)) +
        k * (L / 4096 - ((M : ℝ) / 2 ^ 65 + l2l)) := by ring
  rw [e]
  have a1 := abs_add_le ((val (acZ E m x) - (-(k : ℝ) * l2l + val (acZh E m x))) +
    (val (acZh E m x) - (-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X)))
    (k * (L / 4096 - ((M : ℝ) / 2 ^ 65 + l2l)))
  have a2 := abs_add_le (val (acZ E m x) - (-(k : ℝ) * l2l + val (acZh E m x)))
    (val (acZh E m x) - (-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X))
  have b1 := mul_le_mul_of_nonneg_left hsa (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
  have b2 := mul_le_mul_of_nonneg_left hzha (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
  linarith only [a1, a2, ez', ezh', b1, b2, hdl]

end Mathri.Exp
