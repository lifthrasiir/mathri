/-
The fast path of the correctly rounded binary64 `sin` without FMA: the faithful program's kernel
`nfKS` on the Payne–Hanek reduction `nfPHR`, its two parts `s0 + t` kept apart for Ziv's rounding
test, which is wider than the FMA kernel's (`3·2^-60` against `2^-69`) since this kernel is about
`2^-61` accurate and not `2^-70`. Where it fails, the more accurate kernel `nfRetry` runs.

* `nfK_real_cr`: `d1K_real_of` with the bounds this path has (a table within `2^-100`, `rl` within
  `2^-51·|rh| + 2^-76`): `s0 + t` within `2^-61·(|S| + |rh|) + 2^-124`.
-/
module

public import Mathri.Sin.F64.NoFma.Fn
public import Mathri.Sin.F64.CR.NoFma.Retry

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxHeartbeats 1000000 in
/-- **The kernel's error on real numbers**, as `d1K_real_of` with a correctly rounded table. -/
private theorem nfK_real_cr {S C SH SL CH CL h l pc ps p pe s0 se t : ℝ}
    (hS : |S| ≤ 1) (hC : |C| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (htS : |SH + SL - S| ≤ 1 / 2 ^ 100 * |S|) (htC : |CH + CL - C| ≤ 1 / 2 ^ 100)
    (hh : |h| ≤ 1 / 80) (hl : |l| ≤ 1 / 2 ^ 51 * |h| + 1 / 2 ^ 76)
    (hpc : |pc - (Real.cos h - 1)| ≤ 1 / 2 ^ 52 * (h * h) + 1 / 2 ^ 51 * (h * h) + 1 / 2 ^ 190)
    (hpcb : |pc| ≤ 1 / 2 ^ 52 * (h * h) + 51 / 100 * (h * h) + 1 / 2 ^ 190)
    (hps : |ps - (Real.sin h - h)| ≤
      1 / 2 ^ 52 * (|h| * (h * h)) + 1 / 2 ^ 52 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (hpsb : |ps| ≤ 1 / 2 ^ 52 * (|h| * (h * h)) + 21 / 100 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (hpe : pe = CH * h - p) (hse : se = SH + p - s0)
    (hround : |pc| ≤ 1 / 12000 → |ps| ≤ 1 / 30000 * |h| + 1 / 2 ^ 190 →
      |t - (SL + se + (CL * h + pe) + SH * pc + CH * (l + ps))| ≤
        1 / 2 ^ 64 * |SH| + 1 / 2 ^ 64 * |h| + 1 / 2 ^ 160 + 1 / 2 ^ 76 / 2 ^ 49) :
    |s0 + t - (S * Real.cos (h + l) + C * Real.sin (h + l))| ≤
      1 / 2 ^ 61 * |S| + 1 / 2 ^ 61 * |h| + 1 / 2 ^ 124 := by
  obtain ⟨hΔc, hΔs⟩ := d1_add_small h l
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hL0 : 0 ≤ |l| := abs_nonneg l
  have hA0 : 0 ≤ |S| := abs_nonneg S
  have hB0 : 0 ≤ |SH| := abs_nonneg SH
  have hX0 : 0 ≤ h * h := mul_self_nonneg h
  have hX1 : h * h ≤ 1 / 80 * |h| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hh hH0
  have hX2 : h * h ≤ 1 / 6400 := by linarith only [hX1, hh]
  have hPX : |h| * (h * h) ≤ 1 / 6400 * |h| := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hX2 hH0
  have hl1 : |l| ≤ 1 / 2 ^ 57 := by linarith only [hl, hh]
  -- `|SH| ≤ (1 + 2^-51)·|S|`
  have hBA : |SH| ≤ (1 + 1 / 2 ^ 51) * |S| := by
    have h1 := abs_le_of_sub htS
    have h2 : |SH| ≤ |SH + SL| + |SL| := by
      have := abs_sub (SH + SL) SL; rwa [add_sub_cancel_right] at this
    linarith only [h1, h2, hSL, hA0, hB0]
  -- the polynomial terms
  have hpc1 : |pc| ≤ 1 / 12000 := by linarith only [hpcb, hX2, hX0]
  have hps1 : |ps| ≤ 1 / 30000 * |h| + 1 / 2 ^ 190 := by linarith only [hpsb, hPX, hH0]
  have hround := hround hpc1 hps1
  have hT3' : |S * (pc - (Real.cos h - 1))| ≤ 1 / 2 ^ 62 * |S| + 1 / 2 ^ 190 := by
    have h1 : 1 / 2 ^ 52 * (h * h) + 1 / 2 ^ 51 * (h * h) + 1 / 2 ^ 190 ≤ 1 / 2 ^ 62 + 1 / 2 ^ 190 := by
      linarith only [hX2, hX0]
    rw [abs_mul]
    calc |S| * |pc - (Real.cos h - 1)| ≤ |S| * (1 / 2 ^ 62 + 1 / 2 ^ 190) :=
          mul_le_mul_of_nonneg_left (hpc.trans h1) hA0
      _ = 1 / 2 ^ 62 * |S| + |S| * (1 / 2 ^ 190) := by ring
      _ ≤ _ := by
          have : |S| * (1 / 2 ^ 190) ≤ 1 / 2 ^ 190 := mul_le_of_le_one_left (by norm_num) hS
          linarith only [this]
  have hT5 : |C * (ps - (Real.sin h - h))| ≤ 1 / 2 ^ 62 * |h| + 1 / 2 ^ 190 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hC).trans ?_
    linarith only [hps, hPX, hH0]
  have hS1 : |SH - S| ≤ 1 / 2 ^ 100 * |S| + 1 / 2 ^ 52 * |SH| := by
    rw [show SH - S = (SH + SL - S) - SL by ring]
    exact (abs_sub _ _).trans (by linarith only [htS, hSL])
  have hC1 : |CH - C| ≤ 1 / 2 ^ 51 := by
    rw [show CH - C = (CH + CL - C) - CL by ring]
    exact (abs_sub _ _).trans (by linarith only [htC, hCL])
  have hT3 : |(SH - S) * pc| ≤ 1 / 12000 * (1 / 2 ^ 100 * |S| + 1 / 2 ^ 52 * |SH|) := by
    rw [abs_mul, mul_comm]; exact mul_le_mul hpc1 hS1 (abs_nonneg _) (by norm_num)
  have hT4 : |(CH - C) * ps| ≤ 1 / 2 ^ 51 * (1 / 30000 * |h| + 1 / 2 ^ 190) := by
    rw [abs_mul]; exact mul_le_mul hC1 hps1 (abs_nonneg _) (by norm_num)
  have hT6 : |(CH - C) * l| ≤ 1 / 2 ^ 51 * (1 / 2 ^ 51 * |h| + 1 / 2 ^ 76) := by
    rw [abs_mul]; exact mul_le_mul hC1 hl (abs_nonneg _) (by norm_num)
  have hll : l ^ 2 ≤ 1 / 2 ^ 57 * |l| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hl1 hL0
  have hT7 : |S * (Real.cos (h + l) - Real.cos h)| ≤ 1 / 2 ^ 63 * |S| := by
    have h1 : |h| * |l| ≤ 1 / 80 * (1 / 2 ^ 57) := mul_le_mul hh hl1 hL0 (by norm_num)
    have h2 : |Real.cos (h + l) - Real.cos h| ≤ 1 / 2 ^ 63 := by
      linarith only [hΔc, h1, hll, hl1]
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h2 hA0
  have hT8 : |C * (Real.sin (h + l) - Real.sin h - l)| ≤ 1 / 2 ^ 64 * |h| + 1 / 2 ^ 170 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hC).trans (hΔs.trans ?_)
    have e1 : |h| * l ^ 2 / 2 ≤ 1 / 2 ^ 100 * |h| := by
      have : l ^ 2 ≤ 1 / 2 ^ 57 * (1 / 2 ^ 57) := hll.trans (by
        have := mul_le_mul_of_nonneg_left hl1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 57); linarith only [this])
      have := mul_le_mul_of_nonneg_left this hH0
      linarith only [this, hH0]
    have e2 : h ^ 2 / 2 * |l| ≤ 4 / 5 * (1 / 2 ^ 64) * |h| := by
      have := mul_le_mul hX1 hl1 hL0 (by positivity)
      rw [show h ^ 2 / 2 * |l| = 1 / 2 * (h * h * |l|) by ring]; linarith only [this, hH0]
    have e3 : |l| ^ 3 / 6 ≤ 1 / 2 ^ 170 := by
      have := pow_le_pow_left₀ hL0 hl1 3
      norm_num at this ⊢; linarith only [this]
    linarith only [e1, e2, e3, hH0]
  have hT2 : |(CH + CL - C) * h| ≤ 1 / 2 ^ 100 * |h| := by
    rw [abs_mul]; exact mul_le_mul htC le_rfl hH0 (by norm_num)
  have e : s0 + t - (S * Real.cos (h + l) + C * Real.sin (h + l)) =
      (t - (SL + se + (CL * h + pe) + SH * pc + CH * (l + ps))) + (SH + SL - S) +
        (CH + CL - C) * h + ((SH - S) * pc + S * (pc - (Real.cos h - 1))) +
        ((CH - C) * ps + C * (ps - (Real.sin h - h))) + (CH - C) * l -
        S * (Real.cos (h + l) - Real.cos h) - C * (Real.sin (h + l) - Real.sin h - l) := by
    rw [hse, hpe]; ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hround htS))
    hT2)) ((abs_add_le _ _).trans (add_le_add hT3 hT3')))) ((abs_add_le _ _).trans
    (add_le_add hT4 hT5)))) hT6)) hT7)) hT8) |>.trans ?_
  linarith only [hBA, hA0, hB0, hH0]

set_option maxHeartbeats 1000000 in
/-- **The fast path's error, relative**, as `c64_fast_rel`: the kernel against `sin(a + rh + rl)`,
the reduction and `|sin x| ≥ 2^-61` give `h + l` within `41·2^-64·|sin x|` (`≈ 2^-58.6`). -/
private theorem nf_cr_rel {k : ℤ} {X r rh rl h l : ℝ}
    (hk : |h + l - (Real.sin (k * Real.pi / 128) * Real.cos (rh + rl) +
      Real.cos (k * Real.pi / 128) * Real.sin (rh + rl))| ≤
      1 / 2 ^ 61 * |Real.sin (k * Real.pi / 128)| + 1 / 2 ^ 61 * |rh| + 1 / 2 ^ 124)
    (hl : |l| ≤ 1 / 8900 * |Real.sin (k * Real.pi / 128)| + 1 / 8000 * |rh| + 1 / 2 ^ 73)
    (hrl : |rl| ≤ 1 / 2 ^ 51 * |rh| + 1 / 2 ^ 76)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |rh + rl - r| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126)
    (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    |h + l - Real.sin X| ≤ 41 / 2 ^ 64 * |Real.sin X| ∧ |l| ≤ 1 / 2 ^ 10 * |Real.sin X| := by
  set a := k * Real.pi / 128 with ha
  have hge : 3 / 5 * |r| ≤ |Real.sin (a + r)| := d1_sin_ge k hr
  rw [hX] at hlow ⊢
  set s := Real.sin (a + r) with hs
  set ρ := rh + rl with hρ
  have hs0 : 0 ≤ |s| := abs_nonneg s
  -- `|sin a| ≤ 3·|s|`
  have hS : |Real.sin a| ≤ 3 * |s| := by
    have h1 := Real.abs_sin_sub_sin_le a (a + r)
    rw [show a - (a + r) = -r by ring, abs_neg] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin a) s
    linarith
  -- `|ρ|`, `|rh|`
  have hρr : |ρ| ≤ (1 + 1 / 2 ^ 69) * |r| + 1 / 2 ^ 126 := by
    have := abs_sub_abs_le_abs_sub ρ r; linarith
  have hrh : |rh| ≤ (1 + 1 / 2 ^ 50) * |ρ| + 1 / 2 ^ 75 := by
    have h2 := abs_sub_abs_le_abs_sub rh (-rl)
    rw [sub_neg_eq_add, abs_neg] at h2
    have := abs_nonneg ρ
    nlinarith
  have hsr : |Real.sin (a + ρ) - s| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126 := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [show a + ρ - (a + r) = ρ - r by ring]; exact hred
  rw [← Real.sin_add] at hk
  have e : h + l - s = (h + l - Real.sin (a + ρ)) + (Real.sin (a + ρ) - s) := by ring
  constructor
  · rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  · linarith

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- **Ziv's rounding test**, as `c64_ziv` with `e = RN(h·3·2^-60)`: if `h + l` is within
`41·2^-64·|y|` of `y`, `|l| ≤ 2^-10·|y|` and `|y| ≥ 2^-61`, then `RN(h + RN(l - e))` and
`RN(h + RN(l + e))` bracket `RN(y)`: when they agree, they are `RN(y)`. -/
private theorem nf_ziv {h l E : Binary64} {y : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (hE : val E = 3 / 2 ^ 60) (hy : |val h + val l - y| ≤ 41 / 2 ^ 64 * |y|)
    (hl : |val l| ≤ 1 / 2 ^ 10 * |y|) (hlow : 1 / 2 ^ 61 ≤ |y|) (hy1 : |y| ≤ 1)
    (heq : val (h + (l - h * E)) = val (h + (l + h * E))) :
    Fin64 (h + (l - h * E)) ∧ val (h + (l - h * E)) = Model.roundAt fmt y := by
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  -- `|h|` against `|y|`
  have hHy : |y| ≤ (1 + 1 / 2 ^ 9) * |val h| := by
    have := abs_sub_abs_le_abs_sub y (val h + val l)
    rw [abs_sub_comm] at this
    have := abs_add_le (val h) (val l)
    have := abs_nonneg y
    linarith
  have hHl : 1 / 2 ^ 62 ≤ |val h| := by linarith
  have hH : |val h| ≤ 2 := by
    have := abs_le_of_sub hy; have := abs_add_le (val h) (val l)
    have := abs_sub_abs_le_abs_sub (val h) (-val l)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have hL1 : |val l| ≤ 1 := by linarith
  have fe : Fin64 (h * E) := mul_fin fh fE (fin_le (by
    rw [hE, abs_mul]; norm_num; linarith))
  have ee : |val (h * E) - val h * val E| ≤ u * |val h * val E| + η := by
    rw [mul_val fe]; exact roundAt_err _
  rw [hE, hu] at ee
  set H := val h with hHd
  set L := val l with hLd
  set ev := val (h * E) with hev
  have hhE : |H * (3 / 2 ^ 60)| = 3 / 2 ^ 60 * |H| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2 ^ 60), mul_comm]
  rw [hhE] at ee
  have be : |ev| ≤ (3 / 2 ^ 60 + 1 / 2 ^ 110) * |H| + η := by
    have := abs_le_of_sub ee; rw [hhE] at this; linarith
  have f1 : Fin64 (l - h * E) := sub_fin fl fe (fin_le (by
    have := abs_sub L ev; linarith))
  have f2 : Fin64 (l + h * E) := add_fin fl fe (fin_le (by
    have := abs_add_le L ev; linarith))
  have e1 : |val (l - h * E) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have e2 : |val (l + h * E) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at e1 e2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  have b1 : |val (l - h * E)| ≤ 3 := by have := abs_le_of_sub e1; linarith
  have b2 : |val (l + h * E)| ≤ 3 := by have := abs_le_of_sub e2; linarith
  have g1 : Fin64 (h + (l - h * E)) := add_fin fh f1 (fin_le (by
    have := abs_add_le H (val (l - h * E)); linarith))
  have g2 : Fin64 (h + (l + h * E)) := add_fin fh f2 (fin_le (by
    have := abs_add_le H (val (l + h * E)); linarith))
  refine ⟨g1, ?_⟩
  have hη' : η ≤ 1 / 2 ^ 138 * |H| := by
    have := mul_le_mul_of_nonneg_left hHl (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 138)
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 138 * (1 / 2 ^ 62) := by norm_num
    linarith
  set d1 := val (l - h * E)
  set d2 := val (l + h * E)
  obtain ⟨hyb1, hyb2⟩ := abs_le.1 hy
  obtain ⟨hey1, hey2⟩ := abs_le.1 ee
  obtain ⟨h1b1, h1b2⟩ := abs_le.1 e1
  obtain ⟨h2b1, h2b2⟩ := abs_le.1 e2
  obtain ⟨hlb1, hlb2⟩ := abs_le.1 hl
  have v1 := add_val g1
  have v2 := add_val g2
  rcases lt_trichotomy H 0 with hn | h0 | hp
  · rw [abs_of_neg hn] at hHy hη' hey1 hey2 be
    have hyn : y < 0 := by
      by_contra hc; push Not at hc
      rw [abs_of_nonneg hc] at hHy hlow hyb1 hyb2 hlb1 hlb2; linarith
    rw [abs_of_neg hyn] at hyb1 hyb2 hHy hlb1 hlb2 hl
    have c1 : H + d2 ≤ y := by linarith
    have c2 : y ≤ H + d1 := by linarith
    have m1 := Model.roundAt_mono fmt c1
    have m2 := Model.roundAt_mono fmt c2
    rw [← v1] at m2; rw [← v2, ← heq] at m1
    exact le_antisymm m1 m2
  · exfalso; rw [h0, abs_zero] at hHl; norm_num at hHl
  · rw [abs_of_pos hp] at hHy hη' hey1 hey2 be
    have hyp : 0 < y := by
      by_contra hc; push Not at hc
      rw [abs_of_nonpos hc] at hHy hlow hyb1 hyb2 hlb1 hlb2; linarith
    rw [abs_of_pos hyp] at hyb1 hyb2 hHy hlb1 hlb2 hl
    have c1 : H + d1 ≤ y := by linarith
    have c2 : y ≤ H + d2 := by linarith
    have m1 := Model.roundAt_mono fmt c1
    have m2 := Model.roundAt_mono fmt c2
    rw [← v1] at m1; rw [← v2, ← heq] at m2
    exact le_antisymm m1 m2

/-! ## The kernel with its test -/

/-- `3·2^-60`, the width of the test. -/
def wE60 : Nat := 0x3c48000000000000

set_option maxRecDepth 10000 in
private theorem nf_E60 : Fin64 (ExecFloat.Binary.ofNatBits wE60 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wE60 : Binary64) = ((3 / 2 ^ 60 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

/-- The kernel without FMA at the table entry `i mod 256`, its two parts `(s0, t)`. -/
def nfCRKP (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 × Binary64 :=
  nfKS (ExecFloat.Binary.ofNatBits wS1) (ExecFloat.Binary.ofNatBits wS2)
    (ExecFloat.Binary.ofNatBits wS3) (ExecFloat.Binary.ofNatBits wC2) (ExecFloat.Binary.ofNatBits wC3)
    (ExecFloat.Binary.ofNatBits wNH)
    (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat) rh rl

/-- The kernel without FMA at the table entry `i mod 256` with Ziv's test: `RN(s0 + RN(t - e))` if
it agrees with `RN(s0 + RN(t + e))`, `e = RN(s0·3·2^-60)`, else the second kernel's value (`nfRetry`),
NaN if its test fails too. -/
def nfCRKer (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  let r := nfCRKP ws i rh rl
  let E : Binary64 := ExecFloat.Binary.ofNatBits wE60
  let lb := r.1 + (r.2 - r.1 * E)
  let ub := r.1 + (r.2 + r.1 * E)
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then
    nfRetry ws i rh rl
  else lb

/-- **The two parts' promise without FMA**: on the reduction `nfPH_spec` gives, `h + l` within
`41·2^-64` relative of `sin X` and `|l| ≤ 2^-10·|sin X|` (`nf_cr_rel`). -/
def NfKerPOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126 → 1 / 2 ^ 61 ≤ |Real.sin X| →
    Fin64 (ker i rh rl).1 ∧ Fin64 (ker i rh rl).2 ∧
      |val (ker i rh rl).1 + val (ker i rh rl).2 - Real.sin X| ≤ 41 / 2 ^ 64 * |Real.sin X| ∧
      |val (ker i rh rl).2| ≤ 1 / 2 ^ 10 * |Real.sin X|

/-- **A correctly rounded kernel's promise without FMA**: as `C64KerOK`, on the reduction
`nfPH_spec` gives. -/
def NfCRKerOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126 → 1 / 2 ^ 61 ≤ |Real.sin X| →
    ¬ Fin64 (ker i rh rl) ∨
      (Fin64 (ker i rh rl) ∧ val (ker i rh rl) = Model.roundAt fmt (Real.sin X))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The two parts are within `41·2^-64` relative.** -/
theorem nfCRKP_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) : NfKerPOK (nfCRKP T.ws) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  have hlen : T.ws.length = 1024 := by
    simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
    exact hok.1
  have hj : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  obtain ⟨⟨f0, f1, f2, f3⟩, hS, hC⟩ := d1Tab_spec hok hj
  obtain ⟨tS, tC⟩ := D1Tab.entriesCR hok hcr hj
  obtain ⟨-, v0⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 0) (by omega)
  obtain ⟨-, v1⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 1) (by omega)
  obtain ⟨-, v2⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 2) (by omega)
  obtain ⟨-, v3⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 3) (by omega)
  simp only [add_zero] at v0
  rw [← v0, ← v1] at tS
  rw [← v2, ← v3] at tC
  have hK : (K % 256).toNat = i.toNat % 256 := by omega
  obtain ⟨hsK, hcK⟩ := sincos_mod256 K
  rw [hK] at hsK hcK
  rw [← hsK] at hS tS; rw [← hcK] at hC tC
  obtain ⟨hSH, hSL, hsh0, -⟩ := hS
  obtain ⟨hCH, hCL, hch0, -⟩ := hC
  obtain ⟨⟨fS1, vS1⟩, ⟨fS2, vS2⟩, ⟨fS3, vS3⟩, ⟨fC2, vC2⟩, ⟨fC3, vC3⟩⟩ := d1_coeffs
  obtain ⟨-, -, -, -, ⟨fMH, vMH⟩⟩ := d1PHF_consts
  have e0 := d1_idx4 i 0 (by norm_num)
  have e1 := d1_idx4 i 1 (by norm_num)
  have e2 := d1_idx4 i 2 (by norm_num)
  have e3 := d1_idx4 i 3 (by norm_num)
  simp only [add_zero] at e0 e1 e2 e3
  rw [BitVec.add_zero] at e0
  simp only [add_zero] at f0 hSH hSL hsh0 tS
  set sh : Binary64 := ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256)) 0).toNat
  set sl : Binary64 := ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 1) 0).toNat
  set ch : Binary64 := ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 2) 0).toNat
  set cl : Binary64 := ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 3) 0).toNat
  set a := K * Real.pi / 128 with ha
  -- the kernel's parts
  have hS1 : |val (ExecFloat.Binary.ofNatBits wS1 : Binary64)| ≤ 1 / 5 := by
    rw [vS1]; unfold d1S1; push_cast; norm_num [abs_le]
  have hS2 : |val (ExecFloat.Binary.ofNatBits wS2 : Binary64)| ≤ 1 / 64 := by
    rw [vS2]; unfold d1S2; push_cast; norm_num [abs_le]
  have hS3 : |val (ExecFloat.Binary.ofNatBits wS3 : Binary64)| ≤ 1 / 1024 := by
    rw [vS3]; unfold d1S3; push_cast; norm_num [abs_le]
  have hC2 : |val (ExecFloat.Binary.ofNatBits wC2 : Binary64)| ≤ 1 / 16 := by
    rw [vC2]; unfold d1C2; push_cast; norm_num [abs_le]
  have hC3 : |val (ExecFloat.Binary.ofNatBits wC3 : Binary64)| ≤ 1 / 256 := by
    rw [vC3]; unfold d1C3; push_cast; norm_num [abs_le]
  have hMH : val (ExecFloat.Binary.ofNatBits wNH : Binary64) = -1 / 2 := by rw [vMH]; push_cast; ring
  have hpc := d1_polyc hh
  have hps := d1_polys hh
  rw [← vC2, ← vC3] at hpc
  rw [← vS1, ← vS2, ← vS3] at hps
  have hl' : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 76 := by
    have := abs_nonneg (val rh); linarith
  obtain ⟨fh, fl, pc, ps, p, hpc', hpcb, hps', hpsb, hround, htb⟩ := nfK_parts
    (εc := 1 / 2 ^ 52) (εs := 1 / 2 ^ 52) (lam := 1 / 2 ^ 76)
    fS1 fS2 fS3 fC2 fC3 fMH f0 f1 f2 f3 frh frl hS1 hS2 hS3 hC2 hC3 hMH (by norm_num) le_rfl
    (by norm_num) le_rfl hpc hps hSH hCH hSL hCL hch0 hsh0 (by norm_num) (by norm_num) hh hl' hrh0
  have hk := nfK_real_cr (S := Real.sin a) (C := Real.cos a) (pe := val ch * val rh - p)
    (se := val sh + p - val (nfKS (ExecFloat.Binary.ofNatBits wS1) (ExecFloat.Binary.ofNatBits wS2)
      (ExecFloat.Binary.ofNatBits wS3) (ExecFloat.Binary.ofNatBits wC2) (ExecFloat.Binary.ofNatBits wC3)
      (ExecFloat.Binary.ofNatBits wNH) sh sl ch cl rh rl).1)
    (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hSL hCL tS tC hh hl hpc' hpcb hps' hpsb rfl rfl
    hround
  have hsh : |val sh| ≤ (1 + 1 / 2 ^ 51) * |Real.sin a| := by
    have h1 := abs_le_of_sub tS
    have h2 : |val sh| ≤ |val sh + val sl| + |val sl| := by
      have := abs_sub (val sh + val sl) (val sl); rwa [add_sub_cancel_right] at this
    have := abs_nonneg (Real.sin a); have := abs_nonneg (val sh)
    linarith
  have hlt : |val (nfKS (ExecFloat.Binary.ofNatBits wS1) (ExecFloat.Binary.ofNatBits wS2)
      (ExecFloat.Binary.ofNatBits wS3) (ExecFloat.Binary.ofNatBits wC2) (ExecFloat.Binary.ofNatBits wC3)
      (ExecFloat.Binary.ofNatBits wNH) sh sl ch cl rh rl).2| ≤
      1 / 8900 * |Real.sin a| + 1 / 8000 * |val rh| + 1 / 2 ^ 73 := by
    have := abs_nonneg (Real.sin a); linarith
  obtain ⟨hrel, hlr⟩ := nf_cr_rel (k := K) hk hlt hl hX hr hred hlow
  unfold nfCRKP
  simp only [hlen, e0, e1, e2, e3]
  exact ⟨fh, fl, hrel, hlr⟩

set_option maxRecDepth 20000 in
/-- **The kernel is correctly rounded or not finite.** -/
theorem nfCRKer_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) : NfCRKerOK (nfCRKer T.ws) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  obtain ⟨fE, vE⟩ := nf_E60
  obtain ⟨fh, fl, hrel, hlr⟩ := nfCRKP_ok hok hcr hi frh frl hh hl hrh0 hX hr hred hlow
  unfold nfCRKer
  generalize nfCRKP T.ws i rh rl = hl2 at fh fl hrel hlr
  obtain ⟨h, l⟩ := hl2
  dsimp only at fh fl hrel hlr ⊢
  split_ifs with hb
  · exact nfRetry_ok (nfFKP_ok hok hcr) hi frh frl hh hl hrh0 hX hr hred hlow
  · right
    push Not at hb
    have hbits : ExecFloat.Binary.toNatBits (h + (l - h * ExecFloat.Binary.ofNatBits wE60)) =
        ExecFloat.Binary.toNatBits (h + (l + h * ExecFloat.Binary.ofNatBits wE60)) := by
      have hx : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l - h * ExecFloat.Binary.ofNatBits wE60))) ^^^
          BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l + h * ExecFloat.Binary.ofNatBits wE60)))) = 0 :=
        BitVec.eq_of_toNat_eq (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
      have := BitVec.xor_eq_zero_iff.1 hx
      have h1 := congrArg BitVec.toNat this
      simp only [BitVec.toNat_ofNat] at h1
      rwa [Nat.mod_eq_of_lt (toNatBits_lt64 _), Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h1
    have heq : h + (l - h * ExecFloat.Binary.ofNatBits wE60) =
        h + (l + h * ExecFloat.Binary.ofNatBits wE60) := by
      have h1 : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits
          (h + (l - h * ExecFloat.Binary.ofNatBits wE60))) : Binary64) =
          h + (l - h * ExecFloat.Binary.ofNatBits wE60) := ExecFloat.Binary.ofNatBits_toNatBits _
      have h2 : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits
          (h + (l + h * ExecFloat.Binary.ofNatBits wE60))) : Binary64) =
          h + (l + h * ExecFloat.Binary.ofNatBits wE60) := ExecFloat.Binary.ofNatBits_toNatBits _
      rw [← h1, ← h2, hbits]
    exact nf_ziv fh fl fE (by rw [vE]; push_cast; ring) hrel hlr hlow (Real.abs_sin_le_one X)
      (by rw [heq])

/-! ## The fast path -/

/-- The fast path for `2^-26 ≤ |x| < 2^1024`: Payne–Hanek on `|x|`, the kernel and the sign. -/
def nfCRFast (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
    ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2
  else -ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2

set_option maxRecDepth 10000 in
/-- **The fast path is correctly rounded or not finite.** -/
theorem nfCRFast_spec {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : NfCRKerOK ker)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    ¬ Fin64 (nfCRFast ker x) ∨
      (Fin64 (nfCRFast ker x) ∧ val (nfCRFast ker x) = Model.roundAt fmt (Real.sin (val x))) := by
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have hlow := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
  unfold nfCRFast
  rw [hux, c4]
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfPH_spec hx hlo
  have hlow' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact hlow
    · rw [Real.sin_neg, abs_neg]; exact hlow
  have hres := hk hidx frh frl hh hl hrh0 (X := (|val x|))
    (r := |val x| - K * Real.pi / 128) (by congr 1; ring) hr hred hlow'
  obtain ⟨hE1, -, -⟩ := nf_word hx hlo
  obtain ⟨-, hpos, hneg⟩ := le_abs_of_word hx (T := 997) (by norm_num) hE1
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · simp only [hs, ↓reduceIte]
    rw [abs_of_nonneg (hpos hs)] at hres
    exact hres
  · simp only [hs, ↓reduceIte]
    have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
    rw [hn, Real.sin_neg] at hres
    have hfn : ∀ y : Binary64, Fin64 (-y) ↔ Fin64 y := fun y => by
      unfold Fin64; rw [ExecFloat.Binary.isFinite_neg]
    rcases hres with h | ⟨hf, he⟩
    · left; rwa [hfn]
    · right
      refine ⟨neg_fin hf, ?_⟩
      rw [val_neg hf, he, Model.roundAt_neg_nearest, neg_neg]

end Mathri.NoFma
