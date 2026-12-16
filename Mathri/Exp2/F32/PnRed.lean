/-
The fast path of the binary32 `exp2f_p6` and `exp2f_p16`, on `|x| < 125`, all in binary32: that of
`exp2f_p1` (`Mathri.Exp2.F32.P1.Red`, `e2pFast`) on any kernel within `ε ≤ 2^-8` of `2^r`:

    t = x + 1.5·2^23                 -- 1.5·2^23 + k, k = round(x) ∈ [-125, 125]
    r = x - (t - 1.5·2^23)           -- x - k, exact, |r| ≤ 1/2
    s = ofBits((bits(t) + 127 - 0x4b400000) << 23)    -- 2^k, a normal power of two
    p·s                              -- p = K(r) ≈ 2^r (the kernel), exact

Below `125` in magnitude `k ≥ -125`, so `p ∈ [1/2, 2)` makes `p·2^k` a normal number and the
product exact for any such kernel (`p1` needs `p ≥ 1` at `k = -126`, which a loose kernel need not
give). The result is within the kernel's relative error of `2^x = 2^k·2^r` (`e2pFastL_spec`).
-/
module

public import Mathri.Exp2.F32.P1.Red
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **The reduction** on `|x| < 125`: `t = 1.5·2^23 + k` and `r = x - k` exactly, with `|k| ≤ 125`
and `|r| ≤ 1/2`. -/
private theorem e2pRedL_spec {x : Binary32} (hx : Fin32 x) (h : |val x| < 125) :
    ∃ k : ℤ, |k| ≤ 125 ∧ Fin32 (x + Mathri.Pi.c15) ∧ val (x + Mathri.Pi.c15) = 12582912 + k ∧
      Fin32 (x - (x + Mathri.Pi.c15 - Mathri.Pi.c15)) ∧
      val (x - (x + Mathri.Pi.c15 - Mathri.Pi.c15)) = val x - k ∧ |val x - k| ≤ 1 / 2 := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  have hx' := abs_lt.1 h
  obtain ⟨n, hn, hd, hlo, hhi⟩ := Mathri.Pi.round_int (y := val x + 12582912) 0 le_rfl
    (by norm_num; linarith only [hx'.1]) (by norm_num; linarith only [hx'.2])
  rw [zpow_zero, mul_one, mul_one] at hn
  have htf : Fin32 (x + Mathri.Pi.c15) := add_fin hx c15f (by
    rw [c15v, abs_le]; constructor <;> linarith only [hx'.1, hx'.2])
  have htv : val (x + Mathri.Pi.c15) = n := by rw [add_val htf, c15v, hn]
  set k : ℤ := n - 12582912 with hkd
  have hd' := abs_le.1 hd
  have hkr : (k : ℝ) = n - 12582912 := by rw [hkd]; push_cast; ring
  have hxk : |val x - k| ≤ 1 / 2 := by
    rw [abs_le, hkr]; constructor <;> linarith only [hd'.1, hd'.2]
  have hk : |k| ≤ 125 := by
    have h1 : (k : ℝ) < 126 := by rw [hkr]; linarith only [hd'.2, hx'.2]
    have h2 : (-126 : ℝ) < k := by rw [hkr]; linarith only [hd'.1, hx'.1]
    have h1' : k < 126 := by exact_mod_cast h1
    have h2' : -126 < k := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have hk' := abs_le.1 hk
  have hkR : |(k : ℝ)| ≤ 125 := by exact_mod_cast hk
  -- `t - 1.5·2^23 = k`
  have hkf : Fin32 (x + Mathri.Pi.c15 - Mathri.Pi.c15) := sub_fin htf c15f (by
    rw [htv, c15v, show (n : ℝ) - 12582912 = k by rw [hkr]]
    exact hkR.trans (by norm_num))
  have hkv : val (x + Mathri.Pi.c15 - Mathri.Pi.c15) = k := by
    have hg := onGrid_of_int k 0 (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    rw [zpow_zero, mul_one] at hg
    rw [sub_exact hkf (by rw [htv, c15v, ← hkr]; exact hg), htv, c15v, hkr]
  -- `r = x - k`, a grid point
  have hgrid : OnGrid (val x - k) := by
    by_cases hx2 : 1 / 2 ≤ |val x|
    · obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val hx) (-1) (by norm_num; exact hx2)
      have e : val x - k = ((m - k * 2 ^ 24 : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by
        rw [hm]; push_cast; norm_num; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have hb := hxk
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-24 : ℤ))] at hb
      have : |((m - k * 2 ^ 24 : ℤ) : ℝ)| < 2 ^ 24 := by
        have e2 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
        rw [e2] at hb
        generalize |((m - k * 2 ^ 24 : ℤ) : ℝ)| = z at hb ⊢
        have : z ≤ 2 ^ 23 := by
          have := mul_le_mul_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2 ^ 24)
          rw [mul_assoc, show (1 / 2 ^ 24 * 2 ^ 24 : ℝ) = 1 by norm_num] at this
          linarith only [this]
        linarith only [this]
      exact_mod_cast this
    · push Not at hx2
      have hk0 : k = 0 := by
        have h1 : (k : ℝ) < 1 := by linarith only [(abs_le.1 hxk).1, (abs_lt.1 hx2).2]
        have h2 : (-1 : ℝ) < k := by linarith only [(abs_le.1 hxk).2, (abs_lt.1 hx2).1]
        have h1' : k < 1 := by exact_mod_cast h1
        have h2' : -1 < k := by exact_mod_cast h2
        omega
      rw [hk0]; simpa using onGrid_val hx
  have hrf : Fin32 (x - (x + Mathri.Pi.c15 - Mathri.Pi.c15)) := sub_fin hx hkf (by
    rw [hkv]; exact hxk.trans (by norm_num))
  have hrv : val (x - (x + Mathri.Pi.c15 - Mathri.Pi.c15)) = val x - k := by
    rw [sub_exact hrf (by rw [hkv]; exact hgrid), hkv]
  exact ⟨k, hk, htf, by rw [htv, hkr]; ring, hrf, hrv, hxk⟩

/-- `2^(1/2) ≤ 3/2` and `7/10 ≤ 2^(-1/2)`. -/
private theorem two_rpow_half' : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 ∧ 7 / 10 ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) := by
  have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) * 2 ^ (1 / 2 : ℝ) = 2 := by
    rw [← Mathri.Real.two_rpow_add]; norm_num
  have h2 : (2 : ℝ) ^ (-1 / 2 : ℝ) * 2 ^ (-1 / 2 : ℝ) = 1 / 2 := by
    rw [← Mathri.Real.two_rpow_add, show (-1 / 2 + -1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num,
      Mathri.Real.two_rpow_int]; norm_num
  have p1 := Mathri.Real.two_rpow_pos (1 / 2)
  have p2 := Mathri.Real.two_rpow_pos (-1 / 2)
  constructor <;> nlinarith

/-- **The fast path** on `|x| < 125`: within the kernel's relative error `ε ≤ 2^-8` of `2^x`. -/
theorem e2pFastL_spec {K : Binary32 → Binary32} {ε : ℝ} (hε : ε ≤ 1 / 2 ^ 8)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1 / 2 →
      Fin32 (K r) ∧ |val (K r) - (2 : ℝ) ^ val r| ≤ ε * (2 : ℝ) ^ val r)
    {x : Binary32} (hx : Fin32 x) (h : |val x| < 125) :
    Fin32 (e2pFast K x) ∧ |val (e2pFast K x) - (2 : ℝ) ^ val x| ≤ ε * (2 : ℝ) ^ val x := by
  obtain ⟨k, hk, htf, htv, hrf, hrv, hxk⟩ := e2pRedL_spec hx h
  have hk126 : |k| ≤ 126 := hk.trans (by norm_num)
  obtain ⟨hsf, hsv⟩ := e2pScale_spec htf htv hk126
  set r := x - (x + Mathri.Pi.c15 - Mathri.Pi.c15) with hr
  set R := val x - k with hRd
  obtain ⟨hpf, hp⟩ := hK r hrf (by rw [hrv]; exact hxk)
  rw [hrv] at hp
  set p := K r with hpd
  have hR := abs_le.1 hxk
  obtain ⟨hs1, hs2⟩ := two_rpow_half'
  have hT0 := Mathri.Real.two_rpow_pos R
  have hT1 : (2 : ℝ) ^ R ≤ 3 / 2 := (Mathri.Real.two_rpow_le hR.2).trans hs1
  have hT2 : 7 / 10 ≤ (2 : ℝ) ^ R :=
    hs2.trans (Mathri.Real.two_rpow_le (by linarith only [hR.1]))
  have hεT : ε * (2 : ℝ) ^ R ≤ 3 / 2 / 2 ^ 8 := by
    calc ε * (2 : ℝ) ^ R ≤ 1 / 2 ^ 8 * (3 / 2) := mul_le_mul hε hT1 hT0.le (by norm_num)
      _ = 3 / 2 / 2 ^ 8 := by ring
  have hp' := abs_le.1 hp
  have hplo : 1 / 2 ≤ val p := by linarith only [hp'.1, hεT, hT2]
  have hphi : val p < 2 := by linarith only [hp'.2, hεT, hT1]
  have hk' := abs_le.1 hk
  have hgrid : OnGrid (val p * 2 ^ k) :=
    mul_pow2_onGrid hpf hplo hphi hk126 (fun h1 => absurd h1 (by omega))
  have h2k : (2 : ℝ) ^ k ≤ 2 ^ (126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2k0 : (0 : ℝ) < 2 ^ k := by positivity
  have hmf : Fin32 (p * e2pScale (x + Mathri.Pi.c15)) := mul_fin hpf hsf (by
    rw [hsv, abs_mul, abs_of_pos (by linarith only [hplo] : (0 : ℝ) < val p), abs_of_pos h2k0]
    calc val p * 2 ^ k ≤ 2 * 2 ^ (126 : ℤ) := mul_le_mul hphi.le h2k h2k0.le (by norm_num)
      _ = 2 ^ (127 : ℤ) := by norm_num)
  have hmv : val (p * e2pScale (x + Mathri.Pi.c15)) = val p * 2 ^ k := by
    rw [mul_val hmf, hsv, roundAt_of_onGrid hgrid]
  have hfast : e2pFast K x = p * e2pScale (x + Mathri.Pi.c15) := rfl
  rw [hfast]
  refine ⟨hmf, ?_⟩
  have hx2 : (2 : ℝ) ^ val x = 2 ^ k * 2 ^ R := by
    rw [← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add, hRd]; ring_nf
  rw [hmv, hx2, show val p * 2 ^ k - 2 ^ k * 2 ^ R = 2 ^ k * (val p - 2 ^ R) by ring, abs_mul,
    abs_of_pos h2k0]
  calc (2 : ℝ) ^ k * |val p - 2 ^ R| ≤ 2 ^ k * (ε * 2 ^ R) := mul_le_mul_of_nonneg_left hp h2k0.le
    _ = ε * (2 ^ k * 2 ^ R) := by ring

end Mathri.Exp2
