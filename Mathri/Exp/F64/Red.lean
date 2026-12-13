/-
The reduction of the binary64 `exp` kernel (`Mathri.Exp.efKer64`): for a finite binary64 `x` with
`-1075·log 2 < x < 1024·log 2`,

    s  = RN(RN(x·INV) + SH)      is SH + k with |x·4096/log 2 - k| ≤ 1/2 + 2^-29 (`SH = 1.5·2^52`)
    kd = s - SH                  exactly k
    zh = fma(-kd, L2H, x)        exactly x - k·L2H
    z  = fma(-kd, L2L, zh)       within 2^-67 + 2^-96 of x - k·log 2/4096

and the word of `s` ends in `k` as that of `exp2`'s `s` does (`ef64_red`). `zh` is exact because
`L2H` is a multiple of `2^-65` and `x` one of `2^-66` unless `k = 0`. The obligations on the
constants (`Ef64RedInst`) are checked against the enclosure of `log 2`.
-/
module

public import Mathri.Exp.F64.Fn
public import Mathri.Exp2.F64.Err
public import Mathri.F64.Bits
public import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations on `INV ≈ 4096/log 2` and `L2H + L2L ≈ log 2/4096`, with `L2H = M/2^65`. -/
structure Ef64RedInst (E : E64eWords) (inv : ℚ) (M : ℕ) (l2l : ℚ) : Prop where
  dec : (decodes E.wInv inv && decodes E.wL2H ((M : ℚ) / 2 ^ 65) && decodes E.wL2L l2l) = true
  M_lt : M < 2 ^ 53
  inv : 4096 / Mathri.Real.ln2Lo - 1 / 2 ^ 43 ≤ inv ∧ inv ≤ 4096 / Mathri.Real.ln2Hi + 1 / 2 ^ 43
  l2 : Mathri.Real.ln2Hi / 4096 - 1 / 2 ^ 120 ≤ (M : ℚ) / 2 ^ 65 + l2l ∧
    (M : ℚ) / 2 ^ 65 + l2l ≤ Mathri.Real.ln2Lo / 4096 + 1 / 2 ^ 120
  l2l_le : |l2l| ≤ 1 / 2 ^ 67

theorem wSH52_spec : Fin64 (d64 wSH52) ∧ val (d64 wSH52) = 6755399441055744 := by
  have := of_decodes (w := wSH52) (q := 6755399441055744) (by decide +kernel)
  exact_mod_cast this

/-- The constants against `log 2`. -/
private theorem ef64_consts {inv : ℚ} {M : ℕ} {l2l : ℚ}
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

set_option maxHeartbeats 1000000 in
/-- `s = RN(RN(x·INV) + SH)` is `SH + k` with `k` the integer nearest to `RN(x·INV)`. -/
private theorem ef64_s {x c : Binary64} {X C : ℝ} (hx : Fin64 x) (hc : Fin64 (c)) (hXv : val x = X)
    (hCv : val c = C) (hX : |X| ≤ 746) (hC : |C| ≤ 5910) :
    ∃ k : ℤ, |(k : ℝ)| ≤ 4408863 ∧ |(k : ℝ) - X * C| ≤ 1 / 2 + 1 / 2 ^ 30 ∧
      Fin64 (x * c + d64 wSH52 - d64 wSH52) ∧ val (x * c + d64 wSH52 - d64 wSH52) = k ∧
      (ExecFloat.Binary.toNatBits (x * c + d64 wSH52) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  obtain ⟨hSf, hSv⟩ := wSH52_spec
  have hXC : |X * C| ≤ 4408860 := (pm hX hC).trans (by norm_num)
  obtain ⟨gp, ep, -⟩ := rn_mul hx hc (hXv ▸ hX) (hCv ▸ hC) (by norm_num)
  rw [hXv, hCv] at ep
  have ep' := weaken_η ep
  set p := val (x * c) with hpd
  have hp : |p - X * C| ≤ 1 / 2 ^ 30 := by
    have : 1 / 9007199254740992 * |X * C| ≤ 1 / 9007199254740992 * 4408860 :=
      mul_le_mul_of_nonneg_left hXC (by norm_num)
    linarith only [ep', this]
  have hpa : |p| ≤ 4408861 := by have := abs_le_of_sub hp; linarith only [this, hXC]
  set SH : ℝ := 6755399441055744 with hSHd
  have hsf : Fin64 (x * c + d64 wSH52) := add_fin gp hSf (by
    rw [hSv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744),
      show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    norm_num; linarith only [hpa])
  have hsv : val (x * c + d64 wSH52) = Model.roundAt fmt (p + SH) := by
    rw [add_val hsf, hSv]
  -- the nearest integer
  set k0 : ℤ := ⌊p + 1 / 2⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ p + 1 / 2 := Int.floor_le _
  have hk0b : p + 1 / 2 < k0 + 1 := Int.lt_floor_add_one _
  have hpa' := abs_le.1 hpa
  have hk0lo : -4408863 < k0 := by
    have : (-4408863 : ℝ) < k0 := by linarith only [hk0b, hpa'.1]
    exact_mod_cast this
  have hk0hi : k0 < 4408863 := by
    have : (k0 : ℝ) < 4408863 := by linarith only [hk0a, hpa'.2]
    exact_mod_cast this
  have hg : OnGrid (SH + k0) := by
    have := onGrid_int (6755399441055744 + k0) (by rw [abs_lt]; constructor <;> omega)
    rw [hSHd]; push_cast at this; exact this
  have hnear := round_nearest hg (p + SH)
  have hgz : |SH + k0 - (p + SH)| ≤ 1 / 2 := by
    rw [show SH + k0 - (p + SH) = k0 - p by ring, abs_le]
    constructor <;> linarith only [hk0a, hk0b]
  rw [← hsv] at hnear
  have hs1 : |val (x * c + d64 wSH52) - (p + SH)| ≤ 1 / 2 := hnear.trans hgz
  -- `s` is an integer
  have hsbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val (x * c + d64 wSH52)| := by
    have := (abs_le.1 hs1).1
    have h52 : (2 : ℝ) ^ (52 : ℤ) = 4503599627370496 := by norm_num
    rw [h52, abs_of_nonneg (by rw [hSHd] at this; linarith only [this, hpa'.1])]
    rw [hSHd] at this; linarith only [this, hpa'.1]
  obtain ⟨n, hn⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (p + SH)) 52 hsbig
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hn
  set k : ℤ := n - 6755399441055744 with hkd
  have hsk : val (x * c + d64 wSH52) = SH + k := by rw [hn, hkd, hSHd]; push_cast; ring
  have hkp : |(k : ℝ) - p| ≤ 1 / 2 := by
    rw [hsk, show SH + k - (p + SH) = (k : ℝ) - p by ring] at hs1; exact hs1
  have hka : |(k : ℝ)| ≤ 4408863 := by
    have := abs_le_of_sub hkp; linarith only [this, hpa]
  have hk1 : -4408863 ≤ k := by
    have : (-4408863 : ℝ) ≤ k := (abs_le.1 hka).1
    exact_mod_cast this
  have hk2 : k ≤ 4408863 := by
    have : (k : ℝ) ≤ 4408863 := (abs_le.1 hka).2
    exact_mod_cast this
  -- kd = s - SH = k, exactly
  have hkdf : Fin64 (x * c + d64 wSH52 - d64 wSH52) := sub_fin hsf hSf (by
    rw [hsk, hSv, show SH + k - 6755399441055744 = (k : ℝ) by rw [hSHd]; ring,
      show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    refine hka.trans ?_; norm_num)
  have hkdv : val (x * c + d64 wSH52 - d64 wSH52) = k := by
    have e : val (x * c + d64 wSH52) - val (d64 wSH52) = k := by rw [hsk, hSv, hSHd]; ring
    rw [sub_exact hkdf (by rw [e]; exact onGrid_int k (by rw [abs_lt]; constructor <;> omega)), e]
  refine ⟨k, hka, ?_, hkdf, hkdv, ?_⟩
  · have e : (k : ℝ) - X * C = ((k : ℝ) - p) + (p - X * C) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hkp, hp]
  · have := toNatBits_mod_normal (x * c + d64 wSH52) hsf n 0
      (by rw [hn, zpow_zero, mul_one]) (by omega) (by omega) (by norm_num)
    rw [this]; omega

set_option maxRecDepth 20000 in
/-- `x - k·L2H` is a binary64 value: `L2H` is a multiple of `2^-65`, and `x` one of `2^-66`
unless `k = 0`. -/
theorem ef64_zh_grid {X : ℝ} (hX : OnGrid X) (k : ℤ) (M : ℕ)
    (hlt : |-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X| < 1 / 8192)
    (hbig : k ≠ 0 → 1 / 16384 ≤ |X|) :
    OnGrid (-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X) := by
  by_cases hk0 : k = 0
  · rw [hk0]; simpa using hX
  obtain ⟨n, hn⟩ := exists_int_of_le hX (-14)
    (by rw [show (2 : ℝ) ^ (-14 : ℤ) = 1 / 16384 by norm_num]; exact hbig hk0)
  rw [show (-14 : ℤ) - 52 = -66 by norm_num] at hn
  set N : ℤ := n - 2 * k * M with hN
  have h66 : (2 : ℝ) ^ (-66 : ℤ) = 1 / 2 ^ 66 := by norm_num
  have e : -(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X = N * 2 ^ (-66 : ℤ) := by
    rw [hn, hN, h66]; push_cast; ring
  refine ⟨N, -66, e, ?_, by norm_num⟩
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-66 : ℤ)), h66] at hlt
  have hN53 : |(N : ℝ)| < 2 ^ 53 := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 66)
    norm_num at this hlt; linarith only [this, hlt]
  rw [← Int.cast_abs] at hN53; exact_mod_cast hN53

/-- The real part of the reduction: `z = x - k·log 2/4096` and the bounds on it. -/
private theorem ef64_zt {X L Y : ℝ} {k : ℤ} (hL1 : 6931 / 10000 < L) (hL2 : L < 6932 / 10000)
    (hY : X = L * Y) (hk : |(k : ℝ) - 4096 * Y| ≤ 1 / 2 + 1 / 2 ^ 29) :
    |X - k * L / 4096| ≤ 6932 / 10000 / 4096 * (1 / 2 + 1 / 2 ^ 29) ∧
      (k ≠ 0 → 1 / 16384 ≤ |X|) := by
  have e : X - k * L / 4096 = L / 4096 * (4096 * Y - k) := by rw [hY]; ring
  constructor
  · rw [e, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L / 4096), abs_sub_comm]
    exact mul_le_mul (by linarith only [hL2]) hk (abs_nonneg _) (by norm_num)
  · intro hk0
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have h1 : 1 / 2 - 1 / 2 ^ 29 ≤ |4096 * Y| := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) (4096 * Y); linarith only [this, hk1, hk]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4096)] at h1
    rw [hY, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L)]
    have := mul_le_mul hL1.le (show (1 / 2 - 1 / 2 ^ 29) / 4096 ≤ |Y| by linarith only [h1])
      (by norm_num) (by linarith only [hL1])
    linarith only [this]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The integer `k` of the reduction, with `kd = k`, and the real bounds on `x - k·log 2/4096`. -/
theorem ef64_k {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l : ℚ} (hR : Ef64RedInst E inv M l2l)
    {x : Binary64} (hx : Fin64 x) (hlo : -1075 * Real.log 2 < val x)
    (hhi : val x < 1024 * Real.log 2) :
    ∃ k : ℤ, -4403200 ≤ k ∧ k ≤ 4194304 ∧ |(k : ℝ)| ≤ 4408863 ∧
      Fin64 (x * d64 E.wInv + d64 wSH52 - d64 wSH52) ∧
      val (x * d64 E.wInv + d64 wSH52 - d64 wSH52) = k ∧
      |val x - k * Real.log 2 / 4096| ≤ 6932 / 10000 / 4096 * (1 / 2 + 1 / 2 ^ 29) ∧
      (k ≠ 0 → 1 / 16384 ≤ |val x|) ∧
      |(k : ℝ) - 4096 * (val x / Real.log 2)| ≤ 1 / 2 + 1 / 2 ^ 29 ∧
      (ExecFloat.Binary.toNatBits (x * d64 E.wInv + d64 wSH52) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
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
  obtain ⟨hinv, hl2⟩ := ef64_consts hR.inv hR.l2
  rw [← hLd] at hinv hl2
  have hl2l : |(l2l : ℝ)| ≤ 1 / 2 ^ 67 := by
    have := (Rat.cast_le (K := ℝ)).2 hR.l2l_le; push_cast at this; exact this
  have hXa : |X| ≤ 746 := by
    rw [abs_le]; constructor
    · have := mul_lt_mul_of_neg_left hL2 (by norm_num : (-1075 : ℝ) < 0)
      linarith only [this, hlo]
    · have := mul_lt_mul_of_pos_left hL2 (by norm_num : (0 : ℝ) < 1024)
      linarith only [this, hhi]
  have h4L : 4096 / L < 59097 / 10 := by
    rw [div_lt_iff₀ (by linarith only [hL1])]; linarith only [hL1]
  have h4L0 : 0 < 4096 / L := div_pos (by norm_num) (by linarith only [hL1])
  have hIa : |(inv : ℝ)| ≤ 5910 := by
    have := abs_le.1 hinv
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, h4L, h4L0]
  obtain ⟨k, hka, hkXC, hkdf, hkdv, hmod⟩ := ef64_s hx fI rfl vI hXa hIa
  set kd := x * d64 E.wInv + d64 wSH52 - d64 wSH52 with hkdd
  -- k against X/L
  set Y := X / L with hYd
  have hY : X = L * Y := by rw [hYd]; field_simp
  have hXY : X * (4096 / L) = 4096 * Y := by rw [hYd]; ring
  have hk : |(k : ℝ) - 4096 * Y| ≤ 1 / 2 + 1 / 2 ^ 29 := by
    have h1 : |X * inv - X * (4096 / L)| ≤ 746 * (1 / 2 ^ 43) := by
      rw [← mul_sub]; exact pm hXa hinv
    have e : (k : ℝ) - 4096 * Y = ((k : ℝ) - X * inv) + (X * inv - X * (4096 / L)) := by
      rw [← hXY]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hkXC, h1]
  have hYlo : -1075 < Y := by rw [hYd, lt_div_iff₀ (by linarith only [hL1])]; exact hlo
  have hYhi : Y < 1024 := by rw [hYd, div_lt_iff₀ (by linarith only [hL1])]; exact hhi
  have hk1 : -4403200 ≤ k := by
    have : (-4403201 : ℝ) < k := by have := (abs_le.1 hk).1; linarith only [this, hYlo]
    have : (-4403201 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 4194304 := by
    have : (k : ℝ) < 4194305 := by have := (abs_le.1 hk).2; linarith only [this, hYhi]
    have : k < (4194305 : ℤ) := by exact_mod_cast this
    omega
  obtain ⟨hzt, hbig⟩ := ef64_zt hL1 hL2 hY hk
  exact ⟨k, hk1, hk2, hka, hkdf, hkdv, hzt, hbig, hk, hmod⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
theorem ef64_red {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l : ℚ} (hR : Ef64RedInst E inv M l2l)
    {x : Binary64} (hx : Fin64 x) (hlo : -1075 * Real.log 2 < val x)
    (hhi : val x < 1024 * Real.log 2) :
    ∃ k : ℤ, -4403200 ≤ k ∧ k ≤ 4194304 ∧
      Fin64 (ExecFloat.Binary.fma (-(x * d64 E.wInv + d64 wSH52 - d64 wSH52)) (d64 E.wL2L)
        (ExecFloat.Binary.fma (-(x * d64 E.wInv + d64 wSH52 - d64 wSH52)) (d64 E.wL2H) x)) ∧
      |val (ExecFloat.Binary.fma (-(x * d64 E.wInv + d64 wSH52 - d64 wSH52)) (d64 E.wL2L)
        (ExecFloat.Binary.fma (-(x * d64 E.wInv + d64 wSH52 - d64 wSH52)) (d64 E.wL2H) x)) -
          (val x - k * Real.log 2 / 4096)| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 96 ∧
      |val x - k * Real.log 2 / 4096| ≤ 6932 / 10000 / 4096 * (1 / 2 + 1 / 2 ^ 29) ∧
      |(k : ℝ) - 4096 * (val x / Real.log 2)| ≤ 1 / 2 + 1 / 2 ^ 29 ∧
      (ExecFloat.Binary.toNatBits (x * d64 E.wInv + d64 wSH52) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  obtain ⟨k, hk1, hk2, hka, hkdf, hkdv, hzt, hbig, hk, hmod⟩ := ef64_k hR hx hlo hhi
  set X := val x with hXd
  set L := Real.log 2 with hLd
  set kd := x * d64 E.wInv + d64 wSH52 - d64 wSH52 with hkdd
  have hdec := hR.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨-, d2⟩, d3⟩ := hdec
  obtain ⟨fH, vH⟩ := of_decodes d2
  obtain ⟨fL, vL⟩ := of_decodes d3
  push_cast at vH
  obtain ⟨-, hl2⟩ := ef64_consts hR.inv hR.l2
  rw [← hLd] at hl2
  have hl2l : |(l2l : ℝ)| ≤ 1 / 2 ^ 67 := by
    have := (Rat.cast_le (K := ℝ)).2 hR.l2l_le; push_cast at this; exact this
  -- zh = x - k·L2H, exactly
  have hkdn : val (-kd) = -k := by rw [val_neg hkdf, hkdv]
  have hdl : |(k : ℝ) * (L / 4096 - ((M : ℝ) / 2 ^ 65 + l2l))| ≤ 4408863 * (1 / 2 ^ 120) := by
    refine pm hka ?_; rw [abs_sub_comm]; exact hl2
  have hdh : |(k : ℝ) * (L / 4096 - (M : ℝ) / 2 ^ 65)| ≤ 4408863 * (1 / 2 ^ 67 + 1 / 2 ^ 120) := by
    refine pm hka ?_
    have e : L / 4096 - (M : ℝ) / 2 ^ 65 = -((M : ℝ) / 2 ^ 65 + l2l - L / 4096) + l2l := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith only [hl2, hl2l]
  have ezh : -(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X =
      (X - k * L / 4096) + k * (L / 4096 - (M : ℝ) / 2 ^ 65) := by ring
  have hzha : |-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X| < 1 / 8192 := by
    rw [ezh]; refine lt_of_le_of_lt (abs_add_le _ _) ?_; linarith only [hzt, hdh]
  have hzhf : Fin64 (ExecFloat.Binary.fma (-kd) (d64 E.wL2H) x) :=
    fma_fin (neg_fin hkdf) fH hx (by
      rw [hkdn, vH]; refine hzha.le.trans ?_
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hzhv : val (ExecFloat.Binary.fma (-kd) (d64 E.wL2H) x) =
      -(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X := by
    rw [fma_exact hzhf (by rw [hkdn, vH]; exact ef64_zh_grid (onGrid_val hx) k M hzha hbig), hkdn,
      vH]
  -- z
  set zh := ExecFloat.Binary.fma (-kd) (d64 E.wL2H) x with hzhd
  have ez : -(k : ℝ) * l2l + (-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X) =
      (X - k * L / 4096) + k * (L / 4096 - ((M : ℝ) / 2 ^ 65 + l2l)) := by ring
  have hza : |-(k : ℝ) * l2l + (-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X)| ≤ 1 / 8192 := by
    rw [ez]; refine (abs_add_le _ _).trans ?_; linarith only [hzt, hdl]
  have hzf : Fin64 (ExecFloat.Binary.fma (-kd) (d64 E.wL2L) zh) :=
    fma_fin (neg_fin hkdf) fL hzhf (by
      rw [hkdn, vL, hzhv]; refine hza.trans ?_
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hzv := fma_val hzf
  rw [hkdn, vL, hzhv] at hzv
  have hr := rnd_m13 hza
  rw [← hzv] at hr
  refine ⟨k, hk1, hk2, hzf, ?_, hzt, ?_, hmod⟩
  · have e : val (ExecFloat.Binary.fma (-kd) (d64 E.wL2L) zh) - (X - k * L / 4096) =
        (val (ExecFloat.Binary.fma (-kd) (d64 E.wL2L) zh) -
          (-(k : ℝ) * l2l + (-(k : ℝ) * ((M : ℝ) / 2 ^ 65) + X))) +
          k * (L / 4096 - ((M : ℝ) / 2 ^ 65 + l2l)) := by rw [ez]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hr, hdl]
  · exact hk

end Mathri.Exp
