/-
The kernel of the first stage of the correctly rounded binary64 trigonometric functions: the table's
leading part exactly, and a tail in plain binary64. With a row `sh + sl ≈ sin a`, `ch + cl ≈ cos a`
of the faithful family's table, `a = Kπ/128`, the reduced argument `rh + rl` and `r` its rounding (or
`rh` alone where `rl` is below an ulp of it):

    z = r·r;  r3 = r·z;  z4 = z·z
    v = fma(r3, fma(z, fma(z, S7, S5), S3), rl)          sin(rh + rl) - rh
    c = z·fma(z4, C6, fma(z, C4, -1/2))                  cos(rh + rl) - 1
    p = ch·rh;  pe = fma(ch, rh, -p)                     exact
    h = sh + p;  he = (sh - h) + p                       exact
    l = fma(ch, v, fma(sh, c, (he + sl) + fma(cl, rh, pe)))

`qk_rel`: `h + l` is within `168·2^-69 ≈ 2^-61.6` of `sin(a + rh + rl)`, relatively. The rows and the
polynomials (`qkSide`, `qkPoly`) are apart because `tan` runs two rows on the same polynomials.
-/
module

import Mathri.Sin.F64.Kernel
public import Mathri.Sin.F64.CR.QuickReal
import Mathri.Sin.F64.Core
public import Mathri.Sin.F64.CR.Fast
public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

def wqC4 : Nat := 0x3fa5555555549ad3
def wqC6 : Nat := 0xbf56c165cada5f64

/-- The two polynomials: `(v, c)`. -/
def qkPoly (r rl : Binary64) : Binary64 × Binary64 :=
  let z := r * r
  let r3 := r * z
  let z4 := z * z
  (ExecFloat.Binary.fma r3 (ExecFloat.Binary.fma z (ExecFloat.Binary.fma z
      (ExecFloat.Binary.ofNatBits wS3) (ExecFloat.Binary.ofNatBits wS2))
      (ExecFloat.Binary.ofNatBits wS1)) rl,
    z * ExecFloat.Binary.fma z4 (ExecFloat.Binary.ofNatBits wqC6)
      (ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wqC4) (ExecFloat.Binary.ofNatBits wNH)))

/-- One row on the polynomials `(v, c)`: `(h, l)`. -/
def qkSide (sh sl ch cl rh v c : Binary64) : Binary64 × Binary64 :=
  let p := ch * rh
  let pe := ExecFloat.Binary.fma ch rh (-p)
  let h := sh + p
  let he := (sh - h) + p
  (h, ExecFloat.Binary.fma ch v (ExecFloat.Binary.fma sh c
    ((he + sl) + ExecFloat.Binary.fma cl rh pe)))

set_option maxRecDepth 10000 in
theorem qk_coeffs :
    (Fin64 (ExecFloat.Binary.ofNatBits wqC4 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wqC4 : Binary64) = (qkC4 : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wqC6 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wqC6 : Binary64) = (qkC6 : ℝ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

/-- **The polynomials of the program**, for `r` within `1.5·2^-53` of `ρ`. -/
theorem qkPoly_spec {r rl : Binary64} {ρ : ℝ} (fr : Fin64 r) (frl : Fin64 rl)
    (hρ1 : |ρ| ≤ 1 / 81) (hl : |val rl| ≤ 1)
    (hr : |val r - ρ| ≤ 3 / 2 * (1 / 9007199254740992) * |ρ| + 1 / 2 ^ 190) :
    Fin64 (qkPoly r rl).1 ∧ Fin64 (qkPoly r rl).2 ∧
      |val (qkPoly r rl).2 - (Real.cos ρ - 1)| ≤
        18 / 5 * (1 / 9007199254740992) * (ρ * ρ) + 1 / 2 ^ 180 ∧
      |val (qkPoly r rl).2| ≤ 5001 / 10000 * (ρ * ρ) + 1 / 2 ^ 180 ∧
      |val (qkPoly r rl).1 - (Real.sin ρ - ρ + val rl)| ≤
        1 / 9007199254740992 * (17 / 10 * (|ρ| * (ρ * ρ)) + |val rl|) + 1 / 2 ^ 180 ∧
      |val (qkPoly r rl).1| ≤
        1669 / 10000 * (|ρ| * (ρ * ρ)) + (1 + 1 / 2 ^ 50) * |val rl| + 1 / 2 ^ 180 := by
  obtain ⟨⟨fS1, vS1⟩, ⟨fS2, vS2⟩, ⟨fS3, vS3⟩, -, -⟩ := d1_coeffs
  obtain ⟨-, -, -, -, ⟨fNH, vNH⟩⟩ := d1PHF_consts
  obtain ⟨⟨fC4, vC4⟩, ⟨fC6, vC6⟩⟩ := qk_coeffs
  replace vNH : val (ExecFloat.Binary.ofNatBits wNH : Binary64) = -1 / 2 := by rw [vNH]; norm_num
  have h1 : ρ * ρ ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have br : |val r| ≤ 1 := by
    have := abs_le_of_sub hr; linarith only [this, hρ1]
  have e1 : (d1S1 : ℝ) = qkS3 := by unfold d1S1 qkS3; push_cast; norm_num
  have e2 : (d1S2 : ℝ) = qkS5 := by unfold d1S2 qkS5; push_cast; norm_num
  have e3 : (d1S3 : ℝ) = qkS7 := by unfold d1S3 qkS7; push_cast; norm_num
  rw [e1] at vS1; rw [e2] at vS2; rw [e3] at vS3
  have b1 : |val (ExecFloat.Binary.ofNatBits wS1 : Binary64)| ≤ 1 := by
    rw [vS1]; unfold qkS3; push_cast; norm_num [abs_le]
  have b2 : |val (ExecFloat.Binary.ofNatBits wS2 : Binary64)| ≤ 1 := by
    rw [vS2]; unfold qkS5; push_cast; norm_num [abs_le]
  have b3 : |val (ExecFloat.Binary.ofNatBits wS3 : Binary64)| ≤ 1 := by
    rw [vS3]; unfold qkS7; push_cast; norm_num [abs_le]
  have b4 : |val (ExecFloat.Binary.ofNatBits wqC4 : Binary64)| ≤ 1 := by
    rw [vC4]; unfold qkC4; push_cast; norm_num [abs_le]
  have b6 : |val (ExecFloat.Binary.ofNatBits wqC6 : Binary64)| ≤ 1 := by
    rw [vC6]; unfold qkC6; push_cast; norm_num [abs_le]
  have bN : |val (ExecFloat.Binary.ofNatBits wNH : Binary64)| ≤ 1 := by rw [vNH]; norm_num
  obtain ⟨fz, ez, bz⟩ := rn_mul fr fr br br (by norm_num)
  obtain ⟨f3, e3, g3⟩ := rn_mul fr fz br bz (by norm_num)
  obtain ⟨f4, e4, g4⟩ := rn_mul fz fz bz bz (by norm_num)
  obtain ⟨fp1, ep1, bp1⟩ := rn_fma fz fS3 fS2 bz b3 b2 (by norm_num)
  obtain ⟨fp2, ep2, bp2⟩ := rn_fma fz fp1 fS1 bz bp1 b1 (by norm_num)
  obtain ⟨fv, ev, -⟩ := rn_fma f3 fp2 frl g3 bp2 hl (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := rn_fma fz fC4 fNH bz b4 bN (by norm_num)
  obtain ⟨fq, eq, bq⟩ := rn_fma f4 fC6 fq1 g4 b6 bq1 (by norm_num)
  obtain ⟨fc, ec, -⟩ := rn_mul fz fq bz bq (by norm_num)
  rw [vS3, vS2] at ep1; rw [vS1] at ep2; rw [vC4, vNH] at eq1; rw [vC6] at eq
  obtain ⟨c1, c2⟩ := qk_c rfl h1 hr (weaken_η ez) (weaken_η e4) (weaken_η eq1) (weaken_η eq)
    (weaken_η ec)
  obtain ⟨v1, v2⟩ := qk_v rfl h1 hr (weaken_η ez) (weaken_η e3) (weaken_η ep1) (weaken_η ep2)
    (weaken_η ev)
  exact ⟨fv, fc, c1, c2, v1, v2⟩

/-- **One row of the program** (`qk_real`). -/
theorem qkSide_spec {sh sl ch cl rh v c : Binary64} {S C ρ L : ℝ}
    (fsh : Fin64 sh) (fsl : Fin64 sl) (fch : Fin64 ch) (fcl : Fin64 cl) (frh : Fin64 rh)
    (fv : Fin64 v) (fc : Fin64 c)
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hSH : |val sh| ≤ 1) (hCH : |val ch| ≤ 1)
    (hSL : |val sl| ≤ 1 / 2 ^ 52 * |val sh|) (hCL : |val cl| ≤ 1 / 2 ^ 52)
    (htS : |val sh + val sl - S| ≤ 1 / 2 ^ 100 * |S|) (htC : |val ch + val cl - C| ≤ 1 / 2 ^ 100)
    (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|) (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|)
    (hh : |val rh| ≤ 1 / 80) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hρ : ρ = val rh + L) (hρ1 : |ρ| ≤ 1 / 81) (hL : |L| ≤ 1 / 2)
    (hc : |val c - (Real.cos ρ - 1)| ≤ 18 / 5 * (1 / 9007199254740992) * (ρ * ρ) + 1 / 2 ^ 180)
    (hcb : |val c| ≤ 5001 / 10000 * (ρ * ρ) + 1 / 2 ^ 180)
    (hv : |val v - (Real.sin ρ - ρ + L)| ≤
      1 / 9007199254740992 * (17 / 10 * (|ρ| * (ρ * ρ)) + |L|) + 1 / 2 ^ 180)
    (hvb : |val v| ≤ 1669 / 10000 * (|ρ| * (ρ * ρ)) + (1 + 1 / 2 ^ 50) * |L| + 1 / 2 ^ 180) :
    Fin64 (qkSide sh sl ch cl rh v c).1 ∧ Fin64 (qkSide sh sl ch cl rh v c).2 ∧
      |val (qkSide sh sl ch cl rh v c).1 + val (qkSide sh sl ch cl rh v c).2 -
          (S * Real.cos ρ + C * Real.sin ρ)| ≤
        1 / 9007199254740992 * (563 / 100 * (|S| * (ρ * ρ)) + 221 / 100 * (|ρ| * (ρ * ρ)) +
          41 / 10 * |L|) + 1 / 2 ^ 97 * (|S| + |ρ|) + 1 / 2 ^ 170 ∧
      |val (qkSide sh sl ch cl rh v c).2| ≤ 502 / 1000 * (|S| * (ρ * ρ)) +
        168 / 1000 * (|ρ| * (ρ * ρ)) + 101 / 100 * |L| + 1 / 2 ^ 47 * (|S| + |ρ|) + 1 / 2 ^ 170 := by
  dsimp only [qkSide]
  have h1 : ρ * ρ ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hX0 := mul_self_nonneg ρ
  have hP1 : |ρ| * (ρ * ρ) ≤ 1 := by
    have := mul_le_mul hρ1 h1 hX0 (by norm_num); linarith only [this]
  have brh : |val rh| ≤ 1 := hh.trans (by norm_num)
  have bsl : |val sl| ≤ 1 := by linarith only [hSL, hSH]
  have bcl : |val cl| ≤ 1 := hCL.trans (by norm_num)
  have bv : |val v| ≤ 1 := by linarith only [hvb, hP1, hL]
  have bc : |val c| ≤ 1 := by linarith only [hcb, h1]
  obtain ⟨fp, ep, bp⟩ := rn_mul fch frh hCH brh (by norm_num)
  have fnp : Fin64 (-(ch * rh)) := neg_fin fp
  have bnp : |val (-(ch * rh))| ≤ 2 * (1 * 1) + 1 := by rw [val_neg fp, abs_neg]; exact bp
  obtain ⟨fpe, -, bpe⟩ := rn_fma fch frh fnp hCH brh bnp (by norm_num)
  obtain ⟨fs0, es0, bs0⟩ := rn_add fsh fp hSH bp (by norm_num)
  obtain ⟨fd, -, bd⟩ := rn_sub fsh fs0 hSH bs0 (by norm_num)
  obtain ⟨fse, -, bse⟩ := rn_add fd fp bd bp (by norm_num)
  have hsmall : |val (ch * rh)| < 1 / 64 := by
    have hchrh : |val ch * val rh| ≤ 1 / 80 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hCH).trans hh
    have := abs_le_of_sub (weaken_η ep)
    linarith only [this, hchrh]
  obtain ⟨hpe, hse⟩ := d1_eft fsh fch frh fp fpe fs0 fd fse hch0 hrh0 hsh0 hsmall
  obtain ⟨fa1, ea1, ba1⟩ := rn_add fse fsl bse bsl (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := rn_fma fcl frh fpe bcl brh bpe (by norm_num)
  obtain ⟨flo, elo, blo⟩ := rn_add fa1 fa2 ba1 ba2 (by norm_num)
  obtain ⟨fm, em, bm⟩ := rn_fma fsh fc flo hSH bc blo (by norm_num)
  obtain ⟨fl, el, -⟩ := rn_fma fch fv fm hCH bv bm (by norm_num)
  exact ⟨fs0, fl, qk_real hS hC hCH hSL hCL htS htC hρ rfl h1 hc hcb hv hvb (weaken_η ep) hpe
    (weaken_η es0) hse (weaken_η ea1) (weaken_η ea2) (weaken_η elo) (weaken_η em) (weaken_η el)⟩

/-! ## The error, relative -/

/-- Within `π/(2N)·(1 + 2^-10)` of `kπ/N`, `|sin|` is at least `0.99·|r|`. -/
theorem qk_sin_ge_of {N : ℤ} (hN : 64 ≤ N) (k : ℤ) {r : ℝ}
    (hr : |r| ≤ Real.pi / N / 2 * (1 + 1 / 2 ^ 10)) :
    99 / 100 * |r| ≤ |Real.sin (k * Real.pi / N + r)| := by
  have hN' : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith only [hN']
  have hpN : Real.pi / N ≤ Real.pi / 64 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hN'
  have hpN0 : 0 < Real.pi / N := div_pos Real.pi_pos hN0
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hr0 := abs_nonneg r
  set w := k * Real.pi / N + r with hw
  set m := round (w / Real.pi) with hm
  have hy : |w - m * Real.pi| ≤ Real.pi / 2 := by
    have h := abs_sub_round (w / Real.pi)
    rw [← hm] at h
    have e : w - m * Real.pi = (w / Real.pi - m) * Real.pi := by field_simp
    rw [e, abs_mul, abs_of_pos hpi]
    linarith only [mul_le_mul_of_nonneg_right h hpi.le]
  have hs : |Real.sin w| = Real.sin |w - m * Real.pi| := by
    have h1 : |Real.sin w| = |Real.sin (w - m * Real.pi)| := by
      rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [h1]
    set y := w - m * Real.pi
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [hy, hpi]))
    · rw [abs_of_nonpos h0] at hy ⊢
      rw [Real.sin_neg]
      exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 (by linarith only [hy, hpi]))
  have hz : 997 / 1000 * |r| ≤ |w - m * Real.pi| := by
    have e : w - m * Real.pi = ((k - N * m : ℤ) : ℝ) * (Real.pi / N) + r := by
      rw [hw]; push_cast; field_simp; ring
    rw [e]
    by_cases hn : k - N * m = 0
    · rw [hn, Int.cast_zero, zero_mul, zero_add]; linarith only [hr0]
    · have h1 : (1 : ℝ) ≤ |((k - N * m : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
      have h2 : Real.pi / N ≤ |((k - N * m : ℤ) : ℝ) * (Real.pi / N)| := by
        rw [abs_mul, abs_of_pos hpN0]
        exact le_mul_of_one_le_left hpN0.le h1
      have h3 := abs_sub_abs_le_abs_sub (((k - N * m : ℤ) : ℝ) * (Real.pi / N)) (-r)
      rw [sub_neg_eq_add, abs_neg] at h3
      generalize |((k - N * m : ℤ) : ℝ) * (Real.pi / N)| = A at h2 h3
      generalize |((k - N * m : ℤ) : ℝ) * (Real.pi / N) + r| = B at h3 ⊢
      linarith only [h2, h3, hr, hr0, hpN0]
  have hr1 : |r| ≤ 1 / 31 := by linarith only [hr, hpN, hpi4]
  have ht0 : 0 ≤ 997 / 1000 * |r| := by positivity
  have hmono : Real.sin (997 / 1000 * |r|) ≤ Real.sin |w - m * Real.pi| :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht0, hpi]) hy hz
  have hlow := Real.sin_ge_sub_cube ht0
  have hcube : (997 / 1000 * |r|) ^ 3 ≤ 1 / 961 * |r| := by
    have h2 : |r| * |r| ≤ 1 / 31 * (1 / 31) := mul_le_mul hr1 hr1 hr0 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h2 hr0
    have e : (997 / 1000 * |r|) ^ 3 = (997 / 1000) ^ 3 * (|r| * |r| * |r|) := by ring
    rw [e]
    have h4 : 0 ≤ |r| * |r| * |r| := by positivity
    linarith only [h3, h4]
  rw [hs]
  linarith only [hmono, hlow, hcube, hr0]

/-- Within `π/256·(1 + 2^-10)` of `Kπ/128`, `|sin|` is at least `0.99·|r|`. -/
theorem qk_sin_ge (k : ℤ) {r : ℝ} (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) :
    99 / 100 * |r| ≤ |Real.sin (k * Real.pi / 128 + r)| := by
  have h := qk_sin_ge_of (N := 128) (by norm_num) k (r := r)
    (hr.trans (le_of_eq (by push_cast; ring)))
  exact_mod_cast h

/-- **The first stage's error, relative**: `h + l` within `168·2^-69` of `sin X`, for a reduction
`ρ = rh + L` within `8·2^-69·|sin X|` of the exact one and `|L| ≤ 2^-15·|sin X|`. -/
theorem qk_rel {k : ℤ} {X r ρ L v l : ℝ}
    (hv : |v - (Real.sin (k * Real.pi / 128) * Real.cos ρ + Real.cos (k * Real.pi / 128) * Real.sin ρ)| ≤
      1 / 9007199254740992 * (563 / 100 * (|Real.sin (k * Real.pi / 128)| * (ρ * ρ)) +
        221 / 100 * (|ρ| * (ρ * ρ)) + 41 / 10 * |L|) +
        1 / 2 ^ 97 * (|Real.sin (k * Real.pi / 128)| + |ρ|) + 1 / 2 ^ 170)
    (hl : |l| ≤ 502 / 1000 * (|Real.sin (k * Real.pi / 128)| * (ρ * ρ)) +
      168 / 1000 * (|ρ| * (ρ * ρ)) + 101 / 100 * |L| +
        1 / 2 ^ 47 * (|Real.sin (k * Real.pi / 128)| + |ρ|) + 1 / 2 ^ 170)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) (hρ1 : |ρ| ≤ 1 / 81)
    (hred : |ρ - r| ≤ 8 / 2 ^ 69 * |Real.sin X|) (hL : |L| ≤ 1 / 2 ^ 15 * |Real.sin X|)
    (hlow : 1 / 2 ^ 70 ≤ |Real.sin X|) :
    |v - Real.sin X| ≤ 168 / 2 ^ 69 * |Real.sin X| ∧ |l| ≤ 1 / 4000 * |Real.sin X| := by
  have hge := qk_sin_ge k hr
  rw [← hX] at hge
  set a := k * Real.pi / 128 with ha
  set s := Real.sin X with hs
  have hs0 := abs_nonneg s
  have hS : |Real.sin a| ≤ 2011 / 1000 * |s| := by
    have h1 := Real.abs_sin_sub_sin_le a (a + r)
    rw [show a - (a + r) = -r by ring, abs_neg, ← hX] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin a) s
    linarith only [h1, h2, hge, hs0]
  have hρb : |ρ| ≤ 1011 / 1000 * |s| := by
    have := abs_le_of_sub hred; linarith only [this, hge, hs0]
  have h1 : ρ * ρ ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hX0 := mul_self_nonneg ρ
  have q1 : |Real.sin a| * (ρ * ρ) ≤ 2011 / 1000 * |s| * (1 / 6561) :=
    mul_le_mul hS h1 hX0 (by positivity)
  have q2 : |ρ| * (ρ * ρ) ≤ 1011 / 1000 * |s| * (1 / 6561) :=
    mul_le_mul hρb h1 hX0 (by positivity)
  have hsr : |Real.sin (a + ρ) - s| ≤ 8 / 2 ^ 69 * |s| := by
    have h := Real.abs_sin_sub_sin_le (a + ρ) (a + r)
    rw [← hX, show a + ρ - (a + r) = ρ - r by ring] at h
    exact h.trans hred
  constructor
  · rw [← Real.sin_add] at hv
    have e : v - s = (v - Real.sin (a + ρ)) + (Real.sin (a + ρ) - s) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [hv, hsr, q1, q2, hS, hρb, hL, hlow, hs0]
  · linarith only [hl, q1, q2, hS, hρb, hL, hlow, hs0]

/-! ## The rounding test -/

/-- `RN(h + RN(-e·h + l))` and `RN(h + RN(e·h + l))`. -/
def qkLo (E h l : Binary64) : Binary64 := h + ExecFloat.Binary.fma h (-E) l
def qkHi (E h l : Binary64) : Binary64 := h + ExecFloat.Binary.fma h E l

/-- **The test off the critical path.** If `h + l` is within `B·|y|` of `y`, `B` and the test's own
rounding below its width `e`, and the two ends agree, they are `RN(z)` for every `z` within `B·|y|`
of `h + l`: `y` itself and `h + l`. -/
theorem qk_ends {h l E : Binary64} {y e B : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (hE : val E = e) (he1 : e ≤ 1 / 2 ^ 58) (hB0 : 0 ≤ B)
    (hBe : B + 18 / 2 ^ 69 ≤ 999 / 1000 * e)
    (hy : |val h + val l - y| ≤ B * |y|) (hl : |val l| ≤ 1 / 4000 * |y|)
    (hlow : 1 / 2 ^ 70 ≤ |y|) (hy1 : |y| ≤ 2 ^ 61) (heq : val (qkLo E h l) = val (qkHi E h l)) :
    ∀ z : ℝ, |val h + val l - z| ≤ B * |y| → Model.roundAt fmt z = val (qkLo E h l) := by
  have he0 : 0 ≤ e := by linarith only [hB0, hBe]
  have hB1 : B ≤ 1 / 2 ^ 58 := by linarith only [hB0, hBe, he1, he0]
  have hy0 := abs_nonneg y
  have hBy : B * |y| ≤ 1 / 2 ^ 58 * |y| := mul_le_mul_of_nonneg_right hB1 hy0
  have hHlo : 9997 / 10000 * |y| ≤ |val h| := by
    have a := abs_sub_abs_le_abs_sub y (val h + val l)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val h) (val l)
    linarith only [a, b, hy, hBy, hl, hy0]
  have hHhi : |val h| ≤ 10003 / 10000 * |y| := by
    have a := abs_le_of_sub hy
    have b : |val h| ≤ |val h + val l| + |val l| := by
      have := abs_sub (val h + val l) (val l); rwa [add_sub_cancel_right] at this
    linarith only [a, b, hBy, hl, hy0]
  have bh : |val h| ≤ 2 ^ 63 := by linarith only [hHhi, hy1]
  have bl : |val l| ≤ 2 ^ 60 := by linarith only [hl, hy1]
  have bE : |val E| ≤ 1 := by rw [hE, abs_of_nonneg he0]; linarith only [he1]
  have fnE : Fin64 (-E) := neg_fin fE
  have bnE : |val (-E)| ≤ 1 := by rw [val_neg fE, abs_neg]; exact bE
  obtain ⟨f1, e1, b1⟩ := rn_fma fh fnE fl bh bnE bl (by norm_num)
  obtain ⟨f2, e2, b2⟩ := rn_fma fh fE fl bh bE bl (by norm_num)
  have hbig : (2 : ℝ) ^ 70 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g1 := add_fin fh f1 (((abs_add_le _ _).trans (by linarith only [bh, b1])).trans hbig)
  have g2 := add_fin fh f2 (((abs_add_le _ _).trans (by linarith only [bh, b2])).trans hbig)
  have v1 : val (qkLo E h l) = _ := add_val g1
  have v2 : val (qkHi E h l) = _ := add_val g2
  replace e1 := weaken_η e1
  replace e2 := weaken_η e2
  rw [val_neg fE, hE] at e1
  rw [hE] at e2
  set H := val h
  set L := val l
  set d1 := val (ExecFloat.Binary.fma h (-E) l)
  set d2 := val (ExecFloat.Binary.fma h E l)
  -- the ends' own rounding is at most `17.1·2^-69·|y|`
  have hHe : |H * e| ≤ 1 / 2 ^ 57 * |y| := by
    rw [abs_mul, abs_of_nonneg he0]
    have := mul_le_mul hHhi he1 he0 (by positivity : (0 : ℝ) ≤ 10003 / 10000 * |y|)
    linarith only [this, hy0]
  have m1 : |H * -e + L| ≤ 1 / 3999 * |y| := by
    refine (abs_add_le _ _).trans ?_
    rw [mul_neg, abs_neg]; linarith only [hHe, hl, hy0]
  have m2 : |H * e + L| ≤ 1 / 3999 * |y| := by
    refine (abs_add_le _ _).trans ?_; linarith only [hHe, hl, hy0]
  have r1 : |d1 - (H * -e + L)| ≤ (171 / 10 / 2 ^ 69) * |y| := by
    linarith only [e1, m1, hlow, hy0]
  have r2 : |d2 - (H * e + L)| ≤ (171 / 10 / 2 ^ 69) * |y| := by
    linarith only [e2, m2, hlow, hy0]
  rw [abs_le] at r1 r2
  have hBy2 : (B + 18 / 2 ^ 69) * |y| ≤ 999 / 1000 * e * |y| := mul_le_mul_of_nonneg_right hBe hy0
  have heH : 999 / 1000 * e * |y| ≤ e * |H| := by
    have := mul_le_mul_of_nonneg_left hHlo he0
    have h0 : 0 ≤ e * |y| := mul_nonneg he0 hy0
    linarith only [this, h0]
  have hy00 : 0 < |y| := lt_of_lt_of_le (by norm_num) hlow
  have squeeze : ∀ {a b z : ℝ}, Model.roundAt fmt a = Model.roundAt fmt b → a ≤ z → z ≤ b →
      Model.roundAt fmt z = Model.roundAt fmt a := fun hab h1 h2 =>
    le_antisymm ((Model.roundAt_mono fmt h2).trans hab.ge) (Model.roundAt_mono fmt h1)
  have hr : Model.roundAt fmt (H + d1) = Model.roundAt fmt (H + d2) := by rw [← v1, ← v2, heq]
  intro z hz
  rw [v1]
  have hzB := abs_le.1 hz
  rcases lt_trichotomy H 0 with hn | h0 | hp
  · rw [abs_of_neg hn] at heH
    rw [squeeze hr.symm (z := z) (by linarith only [r2, heH, hBy2, hzB, hy00])
      (by linarith only [r1, heH, hBy2, hzB, hy00]), hr]
  · rw [h0, abs_zero] at hHlo; linarith only [hHlo, hy00]
  · rw [abs_of_pos hp] at heH
    exact squeeze hr (by linarith only [r1, heH, hBy2, hzB, hy00])
      (by linarith only [r2, heH, hBy2, hzB, hy00])

/-- **The rounded sum.** With the test, `RN(h + l)` is `RN(y)`. -/
theorem qk_test {h l E : Binary64} {y e B : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (hE : val E = e) (he1 : e ≤ 1 / 2 ^ 58) (hB0 : 0 ≤ B)
    (hBe : B + 18 / 2 ^ 69 ≤ 999 / 1000 * e)
    (hy : |val h + val l - y| ≤ B * |y|) (hl : |val l| ≤ 1 / 4000 * |y|)
    (hlow : 1 / 2 ^ 70 ≤ |y|) (hy1 : |y| ≤ 2 ^ 50) (heq : val (qkLo E h l) = val (qkHi E h l)) :
    Fin64 (h + l) ∧ val (h + l) = Model.roundAt fmt y := by
  have hy0 := abs_nonneg y
  have key := qk_ends fh fl fE hE he1 hB0 hBe hy hl hlow (hy1.trans (by norm_num)) heq
  have hB1 : B * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right (by linarith only [hBe, he1, hB0]) hy0
  have g0 : Fin64 (h + l) := add_fin fh fl (fin_le (by
    have := abs_le_of_sub hy; linarith only [this, hB1, hy1]))
  refine ⟨g0, ?_⟩
  rw [add_val g0, key _ (by rw [sub_self, abs_zero]; exact mul_nonneg hB0 hy0), key y hy]

end Mathri.Sin
