/-
The kernel of `cosh_p2` and `sinh_p2` (`Mathri.Sinh.h2KerF`) on `0 ≤ a < 26`: `tp·(1 + pp)` is
within `(65/64)·2^-53` of `e^a/2` relatively, `tm·(1 + pm)` of `e^-a/2`, and `tm ≤ tp`
(`h2Ker_spec`).

`exp_p1`'s reduction (`Mathri.Exp.efP1_red`) gives `n` in the low bits of `s` and `z` near
`zt = a - n·log 2/256`. The words `sb - 256` and `KM - sb` end in `n - 256` and `-n - 256`, so the
table (`Mathri.Exp2.p1T_spec`) gives `tp ≈ 2^((n - 256)/256)` and `tm ≈ 2^((-n - 256)/256)`, each
within `2^-53` relatively; with `e^±zt` from the polynomials (`h2Pm_spec`) they make `e^±a/2`.
-/
module

public import Mathri.Sinh.F64.P2.Fn
public import Mathri.Exp.F64.P1.Kernel
import Mathri.Sinh.F64.P2.KerPoly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The obligations of the kernel: `exp_p1`'s and `C5`. -/
structure H2KerInst (W : H2Words) (inv : ℚ) (M : ℕ) (l2l c3 c4 c5 : ℚ) : Prop where
  p1 : Ef64P1Inst W.V inv M l2l c3 c4
  c5d : decodes W.wC5 c5 = true
  c5 : |c5 - 1 / 120| ≤ 1 / 2 ^ 50

/-! ## The words of the table -/

private theorem h2_wp (sbn : ℕ) (hs : sbn < 2 ^ 64) (n : ℤ) (hn1 : -259072 ≤ n)
    (hn2 : n ≤ 259072) (hmod : (sbn : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    BitVec.ofNat 64 sbn - 256#64 = BitVec.ofNat 64 (sbn - 256) ∧
      ((sbn - 256 : ℕ) : ℤ) % 4503599627370496 = 2251799813685248 + (n - 256) := by
  have h256 : 256 ≤ sbn := by omega
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem h2_wm (sbn : ℕ) (hs : sbn < 2 ^ 64) (n : ℤ) (hn1 : -259072 ≤ n)
    (hn2 : n ≤ 259072) (hmod : (sbn : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    ((wKM - BitVec.ofNat 64 sbn).toNat : ℤ) % 4503599627370496 = 2251799813685248 + (-n - 256) := by
  have hK : wKM.toNat = 0x866fffffffffff00 := by decide
  rw [BitVec.toNat_sub, hK, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Int.natCast_mod,
    Int.emod_emod_of_dvd _ (by norm_num)]
  have hd := Nat.mod_add_div sbn 4503599627370496
  have hr : ((sbn % 4503599627370496 : ℕ) : ℤ) = 2251799813685248 + n := by
    rw [Int.natCast_mod]; exact hmod
  have hq : sbn / 4503599627370496 < 4096 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; simpa using hs
  generalize sbn % 4503599627370496 = r at hd hr
  generalize sbn / 4503599627370496 = q at hd hq
  subst hd
  have e : 2 ^ 64 - (r + 4503599627370496 * q) + 9687242798473936640 =
      (4503599627370496 - 256 - r) + 4503599627370496 * (4096 + 2150 - q) := by omega
  have hm : (4503599627370496 - 256 - r + 4503599627370496 * (4096 + 2150 - q)) %
      4503599627370496 = 4503599627370496 - 256 - r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have := Int.natCast_mod (4503599627370496 - 256 - r + 4503599627370496 * (4096 + 2150 - q))
    4503599627370496
  rw [hm] at this
  rw [e]
  omega

/-! ## One half -/

/-- A table value `t` within `2^-53` of `G` relatively, times `1 + p` with `p` within `2^-60` of
`e^ζ - 1`: within `(65/64)·2^-53` of `G·e^ζ` relatively. -/
private theorem h2Half {t G p ζ : ℝ} (ht0 : 0 < t) (ht : |t - G| ≤ t / 2 ^ 53)
    (hp : |p - (Real.exp ζ - 1)| ≤ 1 / 2 ^ 60) (hpa : |p| ≤ 1 / 700) (hζ : |ζ| ≤ 13540 / 10 ^ 7) :
    |t * (1 + p) - G * Real.exp ζ| ≤ 65 / 64 / 2 ^ 53 * (G * Real.exp ζ) := by
  have hG : t * (1 - 1 / 2 ^ 53) ≤ G := by have := (abs_le.1 ht).2; linarith only [this]
  have hG0 : 0 ≤ G := le_trans (mul_nonneg ht0.le (by norm_num)) hG
  have hE : 1 - 13540 / 10 ^ 7 ≤ Real.exp ζ := by
    have := Real.add_one_le_exp ζ; have := (abs_le.1 hζ).1; linarith
  have hGE : G * (1 - 13540 / 10 ^ 7) ≤ G * Real.exp ζ := mul_le_mul_of_nonneg_left hE hG0
  have e : t * (1 + p) - G * Real.exp ζ = (t - G) * (1 + p) + G * (p - (Real.exp ζ - 1)) := by ring
  rw [e]
  have h1 : |(t - G) * (1 + p)| ≤ t / 2 ^ 53 * (1 + 1 / 700) := by
    rw [abs_mul]
    exact mul_le_mul ht ((abs_add_le _ _).trans (by rw [abs_one]; linarith only [hpa]))
      (abs_nonneg _) (by positivity)
  have h2 : |G * (p - (Real.exp ζ - 1))| ≤ G * (1 / 2 ^ 60) := by
    rw [abs_mul, abs_of_nonneg hG0]; exact mul_le_mul_of_nonneg_left hp hG0
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, hG, hGE, hG0]

/-- A table entry by its word: within `2^-53` of `2^(m/256)` relatively, positive, and bounded. -/
theorem h2Tab {t : Binary64} {T : ℝ} {m k : ℤ} {j : ℕ} (hm : m = 256 * k + j)
    (vt : val t = T * 2 ^ k) (h1 : 1 ≤ T) (h2 : T ≤ 1995 / 1000)
    (hT : |T - (2 : ℝ) ^ ((j : ℝ) / 256)| ≤ T / 2 ^ 53) :
    0 < val t ∧ |val t - (2 : ℝ) ^ ((m : ℝ) / 256)| ≤ val t / 2 ^ 53 ∧
      val t ≤ 2 * 2 ^ k ∧ 2 ^ k ≤ val t := by
  have hk := two_zpow_pos k
  have e : (2 : ℝ) ^ ((m : ℝ) / 256) = 2 ^ ((j : ℝ) / 256) * 2 ^ k := by
    rw [hm, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]; push_cast; ring_nf
  rw [e, vt]
  refine ⟨mul_pos (by linarith only [h1]) hk, ?_, ?_, ?_⟩
  · rw [← sub_mul, abs_mul, abs_of_pos hk, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by rw [← div_eq_mul_inv]; exact hT) hk.le
  · nlinarith
  · nlinarith

/-! ## The kernel -/

set_option maxHeartbeats 1000000 in
/-- **The kernel** on finite `0 ≤ a < 26`. -/
theorem h2Ker_spec {W : H2Words} {inv : ℚ} {M : ℕ} {l2l c3 c4 c5 : ℚ}
    (hI : H2KerInst W inv M l2l c3 c4 c5) {a : Binary64} (ha : Fin64 a) (ha0 : 0 ≤ val a)
    (ha1 : val a < 26) :
    let r := h2KerF W a
    Fin64 r.1 ∧ Fin64 r.2.1 ∧ Fin64 r.2.2.1 ∧ Fin64 r.2.2.2 ∧
      0 < val r.2.1 ∧ val r.2.1 ≤ val r.1 ∧ val r.1 ≤ 2 ^ 37 ∧ 1 / 2 ^ 39 ≤ val r.2.1 ∧
      |val r.2.2.1| ≤ 1 / 700 ∧ |val r.2.2.2| ≤ 1 / 700 ∧
      |val r.1 * (1 + val r.2.2.1) - Real.exp (val a) / 2| ≤
        65 / 64 / 2 ^ 53 * (Real.exp (val a) / 2) ∧
      |val r.2.1 * (1 + val r.2.2.2) - Real.exp (-val a) / 2| ≤
        65 / 64 / 2 ^ 53 * (Real.exp (-val a) / 2) := by
  intro r
  obtain ⟨⟨inv0, M0, l2l0, hI0⟩, hR, htab⟩ := hI.p1
  have haa : |val a| < 700 := by rw [abs_of_nonneg ha0]; linarith only [ha1]
  obtain ⟨n, hn1, hn2, hzf, hzd, hzt, hmod⟩ := efP1_red hR ha haa
  set s := ExecFloat.Binary.fma a (d64 W.V.wInv) (d64 wSH52) with hsd
  set z := efP1Z W.V a s with hzd'
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Mathri.Real.log2_pos
  have hL1 : 6931 / 10000 < L := by have := Real.log_two_gt_d9; linarith only [this]
  have hL2 : L < 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
  set zt := val a - n * L / 256 with hztd
  -- 0 ≤ n ≤ 9700
  have hnr := abs_le.1 hzt
  have hn0 : 0 ≤ n := by
    by_contra hc
    have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have : (n : ℝ) * L ≤ -1 * L := mul_le_mul_of_nonneg_right this hL0.le
    linarith only [this, hnr.2, ha0, hL1, hztd]
  have hn9 : n ≤ 9700 := by
    by_contra hc
    have : (9701 : ℝ) ≤ n := by exact_mod_cast (show 9701 ≤ n by omega)
    have : 9701 * L ≤ (n : ℝ) * L := mul_le_mul_of_nonneg_right this hL0.le
    linarith only [this, hnr.1, ha1, hL1, hztd]
  -- the words
  set sbn := ExecFloat.Binary.toNatBits s with hsbn
  have hs64 : sbn < 2 ^ 64 := toNatBits_lt64 s
  obtain ⟨wpe, wpm⟩ := h2_wp sbn hs64 n hn1 hn2 hmod
  have wmm := h2_wm sbn hs64 n hn1 hn2 hmod
  obtain ⟨kp, jp, hjp, hnp, -, -, ftp, vtp, hp1, hp2, -, hTp⟩ :=
    p1T_spec htab (sbn - 256) (by omega) (n - 256) (by omega) (by omega) wpm
  obtain ⟨km, jm, hjm, hnm, -, -, ftm, vtm, hm1, hm2, -, hTm⟩ :=
    p1T_spec htab _ (BitVec.isLt _) (-n - 256) (by omega) (by omega) wmm
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at ftm vtm
  rw [← wpe] at ftp vtp
  have er1 : r.1 = p1TF W.V.T (BitVec.ofNat 64 sbn - 256#64) := rfl
  have er2 : r.2.1 = p1TF W.V.T (wKM - BitVec.ofNat 64 sbn) := rfl
  rw [← er1] at ftp vtp
  rw [← er2] at ftm vtm
  obtain ⟨tp0, tpe, tpu, tpl⟩ := h2Tab hnp vtp hp1 hp2 hTp
  obtain ⟨tm0, tme, tmu, tml⟩ := h2Tab hnm vtm hm1 hm2 hTm
  -- the polynomials
  have hdec := hI0.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d2, d3⟩, d4⟩ := hdec
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes hI.c5d
  have h3 : |val (d64 W.V.E.wC3) - 1 / 6| ≤ 1 / 2 ^ 50 := by
    rw [v3]
    have := (Rat.cast_le (K := ℝ)).2 (abs_le.1 hI0.c3).1
    have := (Rat.cast_le (K := ℝ)).2 (abs_le.1 hI0.c3).2
    push_cast at *; rw [abs_le]; constructor <;> linarith
  have h4 : |val (d64 W.V.E.wC4) - 1 / 24| ≤ 1 / 2 ^ 50 := by
    rw [v4]
    have := (Rat.cast_le (K := ℝ)).2 (abs_le.1 hI0.c4).1
    have := (Rat.cast_le (K := ℝ)).2 (abs_le.1 hI0.c4).2
    push_cast at *; rw [abs_le]; constructor <;> linarith
  have h5 : |val (d64 W.wC5) - 1 / 120| ≤ 1 / 2 ^ 50 := by
    rw [v5]
    have := (Rat.cast_le (K := ℝ)).2 (abs_le.1 hI.c5).1
    have := (Rat.cast_le (K := ℝ)).2 (abs_le.1 hI.c5).2
    push_cast at *; rw [abs_le]; constructor <;> linarith
  have hz : |val z| ≤ 13541 / 10 ^ 7 := by
    have := abs_le_of_sub hzd; linarith only [this, hzt]
  obtain ⟨fpp, fpm, epp, epm, app, apm⟩ := h2Pm_spec f2 (by rw [v2]; norm_num) f3 h3 f4 h4 f5 h5
    hzf hz hzt hzd
  -- the scales against `e^±a/2`
  set Gp := (2 : ℝ) ^ (((n - 256 : ℤ) : ℝ) / 256) with hGp
  set Gm := (2 : ℝ) ^ (((-n - 256 : ℤ) : ℝ) / 256) with hGm
  have eGp : Gp * Real.exp zt = Real.exp (val a) / 2 := by
    rw [hGp, Mathri.Real.two_rpow_eq, ← Real.exp_add, hztd, ← hLd]
    rw [show ((n - 256 : ℤ) : ℝ) / 256 * L + (val a - n * L / 256) = val a - L by push_cast; ring,
      Real.exp_sub, hLd, Real.exp_log (by norm_num)]
  have eGm : Gm * Real.exp (-zt) = Real.exp (-val a) / 2 := by
    rw [hGm, Mathri.Real.two_rpow_eq, ← Real.exp_add, hztd, ← hLd]
    rw [show ((-n - 256 : ℤ) : ℝ) / 256 * L + -(val a - n * L / 256) = -val a - L by
      push_cast; ring, Real.exp_sub, hLd, Real.exp_log (by norm_num)]
  have hzt' : |-zt| ≤ 13540 / 10 ^ 7 := by rw [abs_neg]; exact hzt
  refine ⟨ftp, ftm, fpp, fpm, tm0, ?_, ?_, ?_, app, apm, ?_, ?_⟩
  · -- tm ≤ tp
    rcases eq_or_lt_of_le hn0 with h0 | h0
    · subst h0
      have e1 : kp = -1 ∧ jp = 0 := by omega
      have e2 : km = -1 ∧ jm = 0 := by omega
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl⟩ := e2
      rw [vtp, vtm]
    · have hG : Gm * (1 + 1 / 200) ≤ Gp := by
        have e : Gp = Gm * (2 : ℝ) ^ ((2 * n : ℤ) / (256 : ℝ)) := by
          rw [hGp, hGm, ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
        have h1 : (1 : ℝ) / 128 ≤ ((2 * n : ℤ) : ℝ) / 256 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast h0
          push_cast; linarith only [this]
        have h2 : (2 : ℝ) ^ ((1 : ℝ) / 128) ≤ 2 ^ (((2 * n : ℤ) : ℝ) / 256) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        have h3 : 1 + 1 / 200 ≤ (2 : ℝ) ^ ((1 : ℝ) / 128) := by
          rw [Mathri.Real.two_rpow_eq]
          have := Real.add_one_le_exp (1 / 128 * Real.log 2)
          rw [← hLd] at this ⊢; linarith only [this, hL1]
        rw [e]
        exact mul_le_mul_of_nonneg_left (h3.trans h2) (Real.rpow_nonneg (by norm_num) _)
      have a1 := (abs_le.1 tpe).1
      have a2 := (abs_le.1 tme).2
      linarith only [a1, a2, hG, tm0]
  · have : kp ≤ 36 := by omega
    have : (2 : ℝ) ^ kp ≤ 2 ^ (36 : ℤ) := zpow_le_zpow_right₀ (by norm_num) this
    norm_num at this ⊢; linarith only [this, tpu]
  · have : -39 ≤ km := by omega
    have : (2 : ℝ) ^ (-39 : ℤ) ≤ 2 ^ km := zpow_le_zpow_right₀ (by norm_num) this
    norm_num at this ⊢; linarith only [this, tml]
  · rw [← eGp]; exact h2Half tp0 tpe epp app hzt
  · rw [← eGm]; exact h2Half tm0 tme epm apm hzt'

end Mathri.Sinh
