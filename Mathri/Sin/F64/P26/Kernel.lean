/-
The binary64 kernel within `2^26` ulps (`p = 26`). With `q = RN(rh + rl)` from the short
Cody–Waite reduction (`d1CWF5`, within `2^-52·|r|`) and the table's leading words only,

    z = q·q;  y = fma(sh, fma(z, -1/2, 1), ch·fma(q·z, -1/6, q))

that is `S·(1 - q²/2) + C·(q - q³/6)`: degree 2 for `cos`, 3 for `sin`. The truncation,
`q⁴/24·|S| + |q|⁵/120`, dominates (`d5K_real`: within `2^-29·|S| + 2^-31·|q|`); `d1_rel` then gives
about `2^-27.2·|sin x|`: within `2^26` ulps.
-/
module

public import Mathri.Sin.F64.P9.Kernel
import Mathri.Sin.F32.CR.Poly
public import Mathri.F64.Err
import Mathri.Real.CosTaylor
import Mathri.Sin.OddPolyApprox

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats

/-- `cos v` to degree 2, with its remainder. -/
theorem cos_taylor2 (v : ℝ) : |Real.cos v - (1 - v ^ 2 / 2)| ≤ |v| ^ 4 / 24 := by
  have h := Mathri.Real.abs_cos_sub_taylor_le v 3
  rw [show 3 + 1 = 2 * 1 + 2 by norm_num, Mathri.Real.cos_taylor_even] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2
  ring

/-- `sin v` to degree 3, with its degree-5 remainder. -/
theorem sin_taylor3 (v : ℝ) : |Real.sin v - (v - v ^ 3 / 6)| ≤ |v| ^ 5 / 120 := by
  have h := Mathri.Real.abs_sin_sub_taylor_le v 4
  rw [Finset.sum_range_succ, show 4 = 2 * 1 + 2 by norm_num, Mathri.Kernel.sin_taylor_odd] at h
  have h4 : iteratedDeriv (2 * 1 + 2) Real.sin 0 = 0 := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [FloatLib.Numerics.Enclosure.sinCoefficient]
  rw [h4] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2
  ring

/-- `1` as a word. -/
def wONE : Nat := 0x3ff0000000000000

theorem d5_one :
    Fin64 (ExecFloat.Binary.ofNatBits wONE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wONE : Binary64) = ((1 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

set_option maxHeartbeats 2000000 in
/-- The kernel's rounding and truncation errors, on real numbers: each hypothesis is one
operation. -/
private theorem d5K_real {S C SH SL CH CL h z m t c1 p y s1 εt : ℝ}
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hCH : |CH| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCL : |CL| ≤ 1 / 2 ^ 52) (hεt1 : εt ≤ 1 / 2 ^ 60)
    (htS : |SH + SL - S| ≤ εt * |S|) (htC : |CH + CL - C| ≤ εt)
    (hh : |h| ≤ 1 / 79) (hs1 : |s1 + 1 / 6| ≤ 1 / 2 ^ 55)
    (ez : |z - h * h| ≤ u * |h * h| + η) (em : |m - h * z| ≤ u * |h * z| + η)
    (et : |t - (m * s1 + h)| ≤ u * |m * s1 + h| + η)
    (ec : |c1 - (z * (-1 / 2) + 1)| ≤ u * |z * (-1 / 2) + 1| + η)
    (ep : |p - CH * t| ≤ u * |CH * t| + η) (ey : |y - (SH * c1 + p)| ≤ u * |SH * c1 + p| + η) :
    |y - (S * Real.cos h + C * Real.sin h)| ≤ 1 / 2 ^ 29 * |S| + 1 / 2 ^ 31 * |h| + 1 / 2 ^ 118 := by
  replace ez := weaken_η ez; replace em := weaken_η em; replace et := weaken_η et
  replace ec := weaken_η ec; replace ep := weaken_η ep; replace ey := weaken_η ey
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hA0 : 0 ≤ |S| := abs_nonneg S
  -- the table against `sin a`, `cos a`
  have hBA : |SH| ≤ 2 * |S| := by
    have h1 := abs_le_of_sub htS
    have h2 : |SH| ≤ |SH + SL| + |SL| := by
      have := abs_sub (SH + SL) SL; rwa [add_sub_cancel_right] at this
    have : εt * |S| ≤ 1 / 2 ^ 60 * |S| := mul_le_mul_of_nonneg_right hεt1 hA0
    linarith only [h1, h2, this, hSL, hA0, abs_nonneg SH]
  have hSS : |SH - S| ≤ 1 / 2 ^ 50 * |S| := by
    have e : SH - S = (SH + SL - S) - SL := by ring
    have : εt * |S| ≤ 1 / 2 ^ 60 * |S| := mul_le_mul_of_nonneg_right hεt1 hA0
    rw [e]; exact (abs_sub _ _).trans (by linarith only [htS, this, hSL, hBA, hA0])
  have hCC : |CH - C| ≤ 1 / 2 ^ 51 := by
    have e : CH - C = (CH + CL - C) - CL := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith only [htC, hεt1, hCL])
  -- powers of `h`
  have hhh : |h * h| = h * h := abs_mul_self h
  have hh20 : 0 ≤ h * h := mul_self_nonneg h
  have hh2 : h * h ≤ 1 / 6241 := by
    rw [← abs_mul_abs_self]; have := mul_le_mul hh hh hH0 (by norm_num); linarith only [this]
  have hh4 : h * h * (h * h) ≤ 1 / 38950081 := by
    have := mul_le_mul hh2 hh2 hh20 (by norm_num); linarith only [this]
  have hh3 : |h * h * h| ≤ 1 / 6241 * |h| := by
    rw [abs_mul, hhh]; exact mul_le_mul_of_nonneg_right hh2 hH0
  rw [hhh] at ez
  -- the magnitudes
  have hzb : |z| ≤ 1 / 6000 := by have := abs_le_of_sub ez; rw [hhh] at this; linarith only [this, hh2]
  have hzhh : |z - h * h| ≤ 1 / 2 ^ 60 := by linarith only [ez, hh2]
  have hhz : |h * z| ≤ 1 / 6000 * |h| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hzb hH0
  have hmz : |m - h * z| ≤ 1 / 2 ^ 53 * (1 / 6000 * |h|) + 1 / 2 ^ 200 := by linarith only [em, hhz]
  have hmb : |m| ≤ 1 / 5000 * |h| + 1 / 2 ^ 200 := by have := abs_le_of_sub em; linarith only [this, hhz, hH0]
  have hs1b : |s1| ≤ 1 / 5 := by
    rw [abs_le] at hs1 ⊢; constructor <;> linarith [hs1.1, hs1.2]
  have hms : |m * s1| ≤ 1 / 25000 * |h| + 1 / 2 ^ 200 := by
    rw [abs_mul]; have := mul_le_mul hmb hs1b (abs_nonneg _) (by positivity); linarith only [this]
  have hmsh : |m * s1 + h| ≤ 25001 / 25000 * |h| + 1 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [hms])
  have htb : |t| ≤ 2 * |h| + 1 / 2 ^ 198 := by have := abs_le_of_sub et; linarith only [this, hmsh, hH0]
  have hct : |CH * t| ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hCH
  have hzm : |z * (-1 / 2)| ≤ 1 / 12000 := by rw [abs_mul]; norm_num; linarith only [hzb]
  have hc1in : |z * (-1 / 2) + 1| ≤ 1 + 1 / 12000 := by
    have := abs_add_le (z * (-1 / 2)) 1; rw [abs_one] at this; linarith only [this, hzm]
  have hc1b : |c1| ≤ 10002 / 10000 := by have := abs_le_of_sub ec; linarith only [this, hc1in]
  have hSc : |SH * c1| ≤ 2 * |S| * (10002 / 10000) := by
    rw [abs_mul]; exact mul_le_mul hBA hc1b (abs_nonneg _) (by positivity)
  have hpb : |p| ≤ 3 * |h| + 1 / 2 ^ 197 := by have := abs_le_of_sub ep; linarith only [this, hct, htb, hH0]
  have hyin : |SH * c1 + p| ≤ 21 / 10 * |S| + 3 * |h| + 1 / 2 ^ 197 :=
    (abs_add_le _ _).trans (by linarith only [hSc, hpb, hA0])
  -- the terms
  have T1 : |y - (SH * c1 + p)| ≤ 1 / 2 ^ 51 * |S| + 1 / 2 ^ 51 * |h| + 1 / 2 ^ 190 := by
    linarith only [ey, hyin, hA0, hH0]
  have T2 : |SH * (c1 - (1 - h * h / 2))| ≤ 1 / 2 ^ 51 * |S| + 1 / 2 ^ 197 := by
    have e : c1 - (1 - h * h / 2) = (c1 - (z * (-1 / 2) + 1)) - (z - h * h) / 2 := by ring
    have hin : |c1 - (1 - h * h / 2)| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 198 := by
      rw [e]; refine (abs_sub _ _).trans ?_; rw [abs_div, abs_two]; linarith only [ec, hzhh, hc1in]
    rw [abs_mul]
    have := mul_le_mul hBA hin (abs_nonneg _) (by positivity)
    linarith only [this, hA0, hS]
  have T3 : |(SH - S) * (1 - h * h / 2)| ≤ 1 / 2 ^ 50 * |S| := by
    rw [abs_mul]
    have h1 : |1 - h * h / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hh2, hh20]
    have := mul_le_mul hSS h1 (abs_nonneg _) (by positivity); linarith only [this]
  have T4 : |S * ((1 - h * h / 2) - Real.cos h)| ≤ 1 / 900000000 * |S| := by
    rw [abs_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ hA0
    have := cos_taylor2 h
    rw [abs_sub_comm, show h ^ 2 = h * h by ring,
      show |h| ^ 4 = |h| * |h| * (|h| * |h|) by ring, abs_mul_abs_self] at this
    linarith only [this, hh4]
  have T5 : |p - CH * t| ≤ 1 / 2 ^ 52 * |h| + 1 / 2 ^ 197 := by linarith only [ep, hct, htb]
  have T6 : |CH * (t - (h - h * h * h / 6))| ≤ 1 / 2 ^ 51 * |h| + 1 / 2 ^ 196 := by
    have e : t - (h - h * h * h / 6) = (t - (m * s1 + h)) + (m - h * z) * s1 +
        h * (z - h * h) * s1 + h * h * h * (s1 + 1 / 6) := by ring
    have i2 : |(m - h * z) * s1| ≤ 1 / 2 ^ 60 * |h| + 1 / 2 ^ 200 := by
      rw [abs_mul]; have := mul_le_mul hmz hs1b (abs_nonneg _) (by positivity); linarith only [this, hH0]
    have i3 : |h * (z - h * h) * s1| ≤ 1 / 2 ^ 60 * |h| := by
      rw [abs_mul, abs_mul]
      have := mul_le_mul (mul_le_mul_of_nonneg_left hzhh hH0) hs1b (abs_nonneg _) (by positivity)
      linarith only [this, hH0]
    have i4 : |h * h * h * (s1 + 1 / 6)| ≤ 1 / 2 ^ 60 * |h| := by
      rw [abs_mul]; have := mul_le_mul hh3 hs1 (abs_nonneg _) (by positivity); linarith only [this, hH0]
    have hin : |t - (h - h * h * h / 6)| ≤ 1 / 2 ^ 51 * |h| + 1 / 2 ^ 196 := by
      rw [e]; exact (abs_add4 _ _ _ _).trans (by linarith only [et, hmsh, i2, i3, i4, hH0])
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hCH).trans hin
  have T7 : |(CH - C) * (h - h * h * h / 6)| ≤ 1 / 2 ^ 50 * |h| := by
    have h1 : |h - h * h * h / 6| ≤ 2 * |h| := by
      refine (abs_sub _ _).trans ?_; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith only [hh3, hH0]
    rw [abs_mul]; have := mul_le_mul hCC h1 (abs_nonneg _) (by norm_num); linarith only [this, hH0]
  have T8 : |C * ((h - h * h * h / 6) - Real.sin h)| ≤ 1 / 4000000000 * |h| := by
    have := sin_taylor3 h
    rw [abs_sub_comm, show h ^ 3 = h * h * h by ring,
      show |h| ^ 5 = |h| * (|h| * |h| * (|h| * |h|)) by ring, abs_mul_abs_self] at this
    have h5 : |h| * (h * h * (h * h)) ≤ |h| * (1 / 38950081) := mul_le_mul_of_nonneg_left hh4 hH0
    rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _) hC).trans ?_
    linarith only [this, h5, hA0, hH0]
  have e : y - (S * Real.cos h + C * Real.sin h) =
      (y - (SH * c1 + p)) + SH * (c1 - (1 - h * h / 2)) + (SH - S) * (1 - h * h / 2) +
        S * ((1 - h * h / 2) - Real.cos h) + (p - CH * t) + CH * (t - (h - h * h * h / 6)) +
        (CH - C) * (h - h * h * h / 6) + C * ((h - h * h * h / 6) - Real.sin h) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add T1 T2)) T3)) T4)) T5)) T6)) T7)) T8) |>.trans ?_
  linarith only [hA0, hH0]

/-- The kernel from `q = RN(rh + rl)`. -/
def d5KQ (S1 MH ONE sh ch q : Binary64) : Binary64 :=
  let z := q * q
  ExecFloat.Binary.fma sh (ExecFloat.Binary.fma z MH ONE) (ch * ExecFloat.Binary.fma (q * z) S1 q)

/-- The `p = 26` kernel. -/
def d5KS (S1 MH ONE sh ch rh rl : Binary64) : Binary64 := d5KQ S1 MH ONE sh ch (rh + rl)

set_option maxHeartbeats 2000000 in
/-- The kernel program against `sin(a + q)`. -/
private theorem d5K_round {S1 MH ONE sh ch q : Binary64} {SL CL S C εt : ℝ}
    (fS1 : Fin64 S1) (fMH : Fin64 MH) (fONE : Fin64 ONE) (fsh : Fin64 sh) (fch : Fin64 ch)
    (fq : Fin64 q) (hS1 : |val S1 + 1 / 6| ≤ 1 / 2 ^ 55) (hMH : val MH = -1 / 2)
    (hONE : val ONE = 1) (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hSH : |val sh| ≤ 1) (hCH : |val ch| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |val sh|) (hCL : |CL| ≤ 1 / 2 ^ 52) (hεt1 : εt ≤ 1 / 2 ^ 60)
    (htS : |val sh + SL - S| ≤ εt * |S|) (htC : |val ch + CL - C| ≤ εt)
    (hq : |val q| ≤ 1 / 79) :
    Fin64 (d5KQ S1 MH ONE sh ch q) ∧
      |val (d5KQ S1 MH ONE sh ch q) - (S * Real.cos (val q) + C * Real.sin (val q))| ≤
        1 / 2 ^ 29 * |S| + 1 / 2 ^ 31 * |val q| + 1 / 2 ^ 118 := by
  dsimp only [d5KQ]
  have hq1 : |val q| ≤ 1 := hq.trans (by norm_num)
  have bS1 : |val S1| ≤ 1 := by rw [abs_le] at hS1 ⊢; constructor <;> linarith [hS1.1, hS1.2]
  have bMH : |val MH| ≤ 1 := by rw [hMH]; norm_num
  have bONE : |val ONE| ≤ 1 := by rw [hONE]; norm_num
  obtain ⟨fz, ez, bz⟩ := rn_mul fq fq hq1 hq1 (by norm_num)
  obtain ⟨fm, em, bm⟩ := rn_mul fq fz hq1 bz (by norm_num)
  obtain ⟨fc1, ec1, bc1⟩ := rn_fma fz fMH fONE bz bMH bONE (by norm_num)
  obtain ⟨ft, et, bt⟩ := rn_fma fm fS1 fq bm bS1 hq1 (by norm_num)
  obtain ⟨fp, ep, bp⟩ := rn_mul fch ft hCH bt (by norm_num)
  obtain ⟨fy, ey, -⟩ := rn_fma fsh fc1 fp hSH bc1 bp (by norm_num)
  rw [hMH, hONE] at ec1
  exact ⟨fy, d5K_real hS hC hCH hSL hCL hεt1 htS htC hq hS1 ez em et ec1 ep ey⟩

/-- The `p = 26` kernel at the table entry `i mod 256`: words `4i` and `4i + 2` only. -/
def d5Ker (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  d5KS (ExecFloat.Binary.ofNatBits wS1) (ExecFloat.Binary.ofNatBits wNH)
    (ExecFloat.Binary.ofNatBits wONE)
    (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat) rh rl

/-- **The `p = 26` kernel is within `15·2^-31·|sin X|`** (`2^-27.09`), from a reduction within
`2^-52·|r|`. -/
theorem d5Ker_rel {T : D1Tab} (hok : T.ok = true) :
    D1KerRel (d5Ker T.ws) (1 / 2 ^ 52) (15 / 2 ^ 31) := by
  intro i K rh rl X r hi frh frl hh hl _ hX hr hred hlow
  have hlen : T.ws.length = 1024 := by
    simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
    exact hok.1
  have hj : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  obtain ⟨⟨f0, -, f2, -⟩, hS, hC⟩ := d1Tab_spec hok hj
  have hK : (K % 256).toNat = i.toNat % 256 := by omega
  obtain ⟨hsK, hcK⟩ := sincos_mod256 K
  rw [hK] at hsK hcK
  rw [← hsK] at hS; rw [← hcK] at hC
  obtain ⟨hSH, hSL, -, htS⟩ := hS
  obtain ⟨hCH, hCL, -, htC⟩ := hC
  obtain ⟨⟨fS1, vS1⟩, -⟩ := d1_coeffs
  obtain ⟨-, -, -, -, ⟨fMH, vMH⟩⟩ := d1PHF_consts
  obtain ⟨fONE, vONE⟩ := d5_one
  have e0 := d1_idx4 i 0 (by norm_num)
  have e2 := d1_idx4 i 2 (by norm_num)
  simp only [add_zero] at e0 e2
  rw [BitVec.add_zero] at e0
  unfold d5Ker d5KS
  simp only [hlen, e0, e2]
  simp only [add_zero] at f0 hSH hSL htS
  -- q = RN(rh + rl)
  have hl1 : |val rl| ≤ 1 := by
    have : 1 / 2 ^ 50 * |val rh| ≤ 1 / 2 ^ 50 := by
      rw [mul_comm]; exact mul_le_of_le_one_left (by norm_num) (hh.trans (by norm_num))
    linarith
  obtain ⟨fq, eq, -⟩ := rn_add frh frl (hh.trans (by norm_num : (1 : ℝ) / 80 ≤ 1)) hl1 (by norm_num)
  replace eq := weaken_η eq
  have hsum : |val rh + val rl| ≤ 1 / 80 + 1 / 2 ^ 55 := by
    have : 1 / 2 ^ 50 * |val rh| ≤ 1 / 2 ^ 50 * (1 / 80) := mul_le_mul_of_nonneg_left hh (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)
  have hq : |val (rh + rl)| ≤ 1 / 79 := by have := abs_le_of_sub eq; linarith
  obtain ⟨fy, hk⟩ := d5K_round fS1 fMH fONE f0 f2 fq
    (by rw [vS1]; unfold d1S1; push_cast; norm_num [abs_le]) (by rw [vMH]; push_cast; ring)
    (by rw [vONE]; push_cast; ring)
    (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hSH hCH hSL hCL le_rfl htS htC hq
  rw [← Real.sin_add] at hk
  have hk' : |val (d5KQ (ExecFloat.Binary.ofNatBits wS1) (ExecFloat.Binary.ofNatBits wNH)
      (ExecFloat.Binary.ofNatBits wONE)
      (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256)) 0).toNat)
      (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 2) 0).toNat) (rh + rl)) -
        Real.sin (K * Real.pi / 128 + (val (rh + rl) + 0))| ≤
      1 / 2 ^ 29 * |Real.sin (K * Real.pi / 128)| + 1 / 2 ^ 31 * |val (rh + rl)| + 1 / 2 ^ 118 := by
    rwa [add_zero]
  have hred' : |val (rh + rl) + 0 - r| ≤ 1 / 2 ^ 51 * |r| + 1 / 2 ^ 120 := by
    rw [add_zero]
    have h1 : |val rh + val rl| ≤ |r| + (1 / 2 ^ 52 * |r| + 1 / 2 ^ 125) := abs_le_of_sub hred
    have e : val (rh + rl) - r = (val (rh + rl) - (val rh + val rl)) + (val rh + val rl - r) := by
      ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith [abs_nonneg r]
  have hrel := d1_rel (ε := 1 / 2 ^ 51) (by norm_num) (by norm_num) hk' le_rfl
    (by rw [abs_zero]; positivity) hX hr hred' (by norm_num) (by norm_num) le_rfl hlow
  exact ⟨fy, hrel.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

/-- **The `p = 26` kernel is within `2^26` ulps**, from a reduction within `2^-52·|r|`. -/
theorem d5Ker_ok {T : D1Tab} (hok : T.ok = true) : D1KerOK (d5Ker T.ws) 26 (1 / 2 ^ 52) :=
  d1KerRel_ok (d5Ker_rel hok) (by norm_num)

end Mathri.Sin
