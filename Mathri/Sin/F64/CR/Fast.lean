/-
The fast path of the correctly rounded binary64 `sin`: the kernel `c64FKS` on the reduction and
the table of the faithful `sin`, then Ziv's rounding test.

* `c64_fast_rel`: the kernel's error (`c64FK_spec`), the table's (`D1Tab.entriesCR`), the
  reduction's and `|sin x| ≥ 2^-61` give `h + l` within `37·2^-69·|sin x|` (`≈ 2^-63.8`) of
  `sin x`.
* `c64_fast_relT`: the same against the size `t` of the reduction's absolute error; both reductions have
  `t ≤ 2^-22·|sin x|` (`c64CWT_ok`, `d1PH_specT`), which leaves `2^-70·|sin x|` (`c64FKPT_ok`).
* `zivG`, `zivG_ok`: Ziv's test of any width `e` (`ziv_rel`); the kernel tests with `e = 2^-69` (`c64FKer_ok`).
* `c64_ziv`: with `e = RN(h·2^-63)`, the two roundings `RN(h + RN(l - e))`, `RN(h + RN(l + e))`
  bracket `RN(sin x)`; when they agree they are `RN(sin x)`.
-/
module

public import Mathri.Sin.F64.CR.FastKernel
public import Mathri.Sin.F64.CR.FastTable
public import Mathri.Sin.F64.Fn
import Mathri.F64.Word
import Mathri.Sin.F64.RelLower

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxHeartbeats 1000000 in
/-- **The fast path's error, relative.** -/
theorem c64_fast_rel {k : ℤ} {X r sh sl ch cl rh rl h l : ℝ}
    (hk : |h + l - ((sh + sl) * Real.cos (rh + rl) + (ch + cl) * Real.sin (rh + rl))| ≤
      1 / 2 ^ 74 * (|sh| + |rh|) + 1 / 2 ^ 125)
    (hl : |l| ≤ 1 / 2 ^ 25 * (|sh| + |rh|) + 1 / 2 ^ 74)
    (htS : |sh + sl - Real.sin (k * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |Real.sin (k * Real.pi / 128)|)
    (htC : |ch + cl - Real.cos (k * Real.pi / 128)| ≤ 1 / 2 ^ 100)
    (hSL : |sl| ≤ 1 / 2 ^ 52 * |sh|) (hrl : |rl| ≤ 1 / 2 ^ 51 * |rh| + 1 / 2 ^ 76)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |rh + rl - r| ≤ 1 / 2 ^ 102 * |r| + 1 / 2 ^ 128)
    (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    |h + l - Real.sin X| ≤ 37 / 2 ^ 69 * |Real.sin X| ∧ |l| ≤ 1 / 2 ^ 12 * |Real.sin X| := by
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
    linarith only [hge, hs0, h1, h2]
  -- `|sh|`, `|ρ|`, `|rh|`
  have hsh : |sh| ≤ (1 + 1 / 2 ^ 51) * |Real.sin a| := by
    have h1 := abs_sub_abs_le_abs_sub (sh + sl) (Real.sin a)
    have h2 := abs_sub_abs_le_abs_sub sh (-sl)
    rw [sub_neg_eq_add, abs_neg] at h2
    have := abs_nonneg (Real.sin a)
    nlinarith
  have hρr : |ρ| ≤ (1 + 1 / 2 ^ 102) * |r| + 1 / 2 ^ 128 := by
    have := abs_sub_abs_le_abs_sub ρ r; linarith only [hred, this]
  have hrh : |rh| ≤ (1 + 1 / 2 ^ 50) * |ρ| + 1 / 2 ^ 75 := by
    have h2 := abs_sub_abs_le_abs_sub rh (-rl)
    rw [sub_neg_eq_add, abs_neg] at h2
    have := abs_nonneg ρ
    nlinarith
  -- the table and the reduction
  have ht : |(sh + sl) * Real.cos ρ + (ch + cl) * Real.sin ρ - Real.sin (a + ρ)| ≤
      1 / 2 ^ 100 * |Real.sin a| + 1 / 2 ^ 100 * |ρ| := by
    rw [Real.sin_add a ρ, show (sh + sl) * Real.cos ρ + (ch + cl) * Real.sin ρ -
      (Real.sin a * Real.cos ρ + Real.cos a * Real.sin ρ) =
        (sh + sl - Real.sin a) * Real.cos ρ + (ch + cl - Real.cos a) * Real.sin ρ by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have c1 := Real.abs_cos_le_one ρ
    have c2 := Real.abs_sin_le_abs (x := ρ)
    have := mul_le_mul htS c1 (abs_nonneg _) (by positivity)
    have := mul_le_mul htC c2 (abs_nonneg _) (by norm_num)
    linarith
  have hsr : |Real.sin (a + ρ) - s| ≤ 1 / 2 ^ 102 * |r| + 1 / 2 ^ 128 := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [show a + ρ - (a + r) = ρ - r by ring]; exact hred
  have e : h + l - s = (h + l - ((sh + sl) * Real.cos ρ + (ch + cl) * Real.sin ρ)) +
      ((sh + sl) * Real.cos ρ + (ch + cl) * Real.sin ρ - Real.sin (a + ρ)) +
        (Real.sin (a + ρ) - s) := by ring
  constructor
  · rw [e]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hlow, hge, hk, hS, hsh, hρr, hrh, ht, hsr]
  · linarith only [hl, hlow, hge, hS, hsh, hρr, hrh]

/-- **The fast path's error against the reduction's** (`c64FKN_specT`): with `|rl| ≤ 2^-51·|rh| + t` and
the reduction within `ε·|r| + 2^-51·t`, the kernel is within `(5·2^-74 + 2ε)·|sin X|` and `1.2·2^-49·t`.
The part in `t` is all that depends on how small `|sin X|` can be. -/
theorem c64_fast_relT {k : ℤ} {X r sh sl ch cl rh rl h l t ε : ℝ} (ht0 : 0 ≤ t)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2 ^ 60)
    (hk : |h + l - ((sh + sl) * Real.cos (rh + rl) + (ch + cl) * Real.sin (rh + rl))| ≤
      1 / 2 ^ 74 * (|sh| + |rh|) + (9 / 10 / 2 ^ 49 * t + 1 / 2 ^ 170))
    (hl : |l| ≤ 1 / 2 ^ 25 * (|sh| + |rh|) + (3 * t + 1 / 2 ^ 170))
    (htS : |sh + sl - Real.sin (k * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |Real.sin (k * Real.pi / 128)|)
    (htC : |ch + cl - Real.cos (k * Real.pi / 128)| ≤ 1 / 2 ^ 100)
    (hSL : |sl| ≤ 1 / 2 ^ 52 * |sh|) (hrl : |rl| ≤ 1 / 2 ^ 51 * |rh| + t)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |rh + rl - r| ≤ ε * |r| + 1 / 2 ^ 51 * t)
    (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    |h + l - Real.sin X| ≤ (5 / 2 ^ 74 + 2 * ε) * |Real.sin X| + 6 / 5 / 2 ^ 49 * t ∧
      |l| ≤ 1 / 2 ^ 22 * |Real.sin X| + 4 * t := by
  set a := k * Real.pi / 128 with ha
  have hge : 3 / 5 * |r| ≤ |Real.sin (a + r)| := d1_sin_ge k hr
  rw [hX] at hlow ⊢
  set s := Real.sin (a + r) with hs
  set ρ := rh + rl with hρ
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hr0 := abs_nonneg r
  have hεr : ε * |r| ≤ 1 / 2 ^ 60 * |r| := mul_le_mul_of_nonneg_right hε1 hr0
  have hεs : ε * |r| ≤ 5 / 3 * (ε * |s|) := by
    have := mul_le_mul_of_nonneg_left hge hε0; linarith only [this]
  have hεs0 := mul_nonneg hε0 hs0
  -- `|sin a| ≤ 3·|s|`
  have hS : |Real.sin a| ≤ 8 / 3 * |s| := by
    have h1 := Real.abs_sin_sub_sin_le a (a + r)
    rw [show a - (a + r) = -r by ring, abs_neg] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin a) s
    linarith only [h1, h2, hge]
  -- `|sh|`, `|ρ|`, `|rh|`
  have hsh : |sh| ≤ (1 + 1 / 2 ^ 51) * |Real.sin a| := by
    have h1 := abs_sub_abs_le_abs_sub (sh + sl) (Real.sin a)
    have h2 := abs_sub_abs_le_abs_sub sh (-sl)
    rw [sub_neg_eq_add, abs_neg] at h2
    linarith only [h1, h2, htS, hSL, abs_nonneg (Real.sin a)]
  have hρr : |ρ| ≤ (1 + 1 / 2 ^ 60) * |r| + 1 / 2 ^ 51 * t := by
    have := abs_sub_abs_le_abs_sub ρ r; linarith only [this, hred, hεr]
  have hrh : |rh| ≤ (1 + 1 / 2 ^ 50) * |ρ| + 2 * t := by
    have h2 := abs_sub_abs_le_abs_sub rh (-rl)
    rw [sub_neg_eq_add, abs_neg] at h2
    linarith only [h2, hrl, abs_nonneg ρ, ht0]
  -- the table and the reduction
  have ht : |(sh + sl) * Real.cos ρ + (ch + cl) * Real.sin ρ - Real.sin (a + ρ)| ≤
      1 / 2 ^ 100 * |Real.sin a| + 1 / 2 ^ 100 * |ρ| := by
    rw [Real.sin_add a ρ, show (sh + sl) * Real.cos ρ + (ch + cl) * Real.sin ρ -
      (Real.sin a * Real.cos ρ + Real.cos a * Real.sin ρ) =
        (sh + sl - Real.sin a) * Real.cos ρ + (ch + cl - Real.cos a) * Real.sin ρ by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul htS (Real.abs_cos_le_one ρ) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul htC (Real.abs_sin_le_abs (x := ρ)) (abs_nonneg _) (by norm_num)
    linarith only [h1, h2]
  have hsr : |Real.sin (a + ρ) - s| ≤ ε * |r| + 1 / 2 ^ 51 * t := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [show a + ρ - (a + r) = ρ - r by ring]; exact hred
  have e : h + l - s = (h + l - ((sh + sl) * Real.cos ρ + (ch + cl) * Real.sin ρ)) +
      ((sh + sl) * Real.cos ρ + (ch + cl) * Real.sin ρ - Real.sin (a + ρ)) +
        (Real.sin (a + ρ) - s) := by ring
  constructor
  · rw [e]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hk, ht, hsr, hS, hsh, hρr, hrh, hge, hεs, hεs0, hlow, ht0, hs0, hr0]
  · linarith only [hl, hS, hsh, hρr, hrh, hge, hlow, ht0, hs0, hr0]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- **Ziv's rounding test.** If `h + l` is within `37·2^-69·|y|` of `y`, `|l| ≤ 2^-12·|y|` and
`2^-61 ≤ |y| ≤ 2048`, then `RN(h + RN(l - e))` and `RN(h + RN(l + e))`, `e = RN(h·2^-63)`, bracket
`RN(y)`: when they agree, they are `RN(y)`. -/
theorem c64_ziv {h l E : Binary64} {y : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (hE : val E = 1 / 2 ^ 63) (hy : |val h + val l - y| ≤ 37 / 2 ^ 69 * |y|)
    (hl : |val l| ≤ 1 / 2 ^ 12 * |y|) (hlow : 1 / 2 ^ 61 ≤ |y|) (hy1 : |y| ≤ 2048)
    (heq : val (h + (l - h * E)) = val (h + (l + h * E))) :
    Fin64 (h + (l - h * E)) ∧ val (h + (l - h * E)) = Model.roundAt fmt y := by
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  -- `|h|` against `|y|`
  have hHy : |y| ≤ (1 + 1 / 2 ^ 11) * |val h| := by
    have := abs_sub_abs_le_abs_sub y (val h + val l)
    rw [abs_sub_comm] at this
    have := abs_add_le (val h) (val l)
    linarith
  have hHl : 1 / 2 ^ 62 ≤ |val h| := by linarith only [hlow, hHy]
  have hH : |val h| ≤ 4100 := by
    have := abs_le_of_sub hy; have := abs_add_le (val h) (val l)
    have := abs_sub_abs_le_abs_sub (val h) (-val l)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have hL1 : |val l| ≤ 1 := by linarith only [hl, hy1]
  have fe : Fin64 (h * E) := mul_fin fh fE (fin_le (by
    rw [hE, abs_mul]; norm_num; linarith only [hH]))
  have ee : |val (h * E) - val h * val E| ≤ u * |val h * val E| + η := by
    rw [mul_val fe]; exact roundAt_err _
  rw [hE, hu] at ee
  set H := val h with hHd
  set L := val l with hLd
  set ev := val (h * E) with hev
  have hhE : |H * (1 / 2 ^ 63)| = 1 / 2 ^ 63 * |H| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 63), mul_comm]
  rw [hhE] at ee
  have be : |ev| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 116) * |H| + η := by
    have := abs_le_of_sub ee; rw [hhE] at this; linarith only [this]
  have f1 : Fin64 (l - h * E) := sub_fin fl fe (fin_le (by
    have := abs_sub L ev; linarith only [hη, hH, hL1, be, this]))
  have f2 : Fin64 (l + h * E) := add_fin fl fe (fin_le (by
    have := abs_add_le L ev; linarith only [hη, hH, hL1, be, this]))
  have e1 : |val (l - h * E) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have e2 : |val (l + h * E) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at e1 e2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  have b1 : |val (l - h * E)| ≤ 3 := by have := abs_le_of_sub e1; linarith only [hη, hH, hL1, be, a1, this]
  have b2 : |val (l + h * E)| ≤ 3 := by have := abs_le_of_sub e2; linarith only [hη, hH, hL1, be, a2, this]
  have g1 : Fin64 (h + (l - h * E)) := add_fin fh f1 (fin_le (by
    have := abs_add_le H (val (l - h * E)); linarith only [hH, b1, this]))
  have g2 : Fin64 (h + (l + h * E)) := add_fin fh f2 (fin_le (by
    have := abs_add_le H (val (l + h * E)); linarith only [hH, b2, this]))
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
      rw [abs_of_nonneg hc] at hHy hlow hyb1 hyb2 hlb1 hlb2; linarith only [hyb1, hlb2, hn, hc]
    rw [abs_of_neg hyn] at hyb1 hyb2 hHy hlb1 hlb2 hl
    have c1 : H + d2 ≤ y := by linarith only [hl, be, a2, hη', hyb2, hey2, h2b2, hlb1, hyn]
    have c2 : y ≤ H + d1 := by linarith only [hl, be, a1, hη', hyb1, hey2, h1b1, hlb1, hyn]
    have m1 := Model.roundAt_mono fmt c1
    have m2 := Model.roundAt_mono fmt c2
    rw [← v1] at m2; rw [← v2, ← heq] at m1
    exact le_antisymm m1 m2
  · exfalso; rw [h0, abs_zero] at hHl; norm_num at hHl
  · rw [abs_of_pos hp] at hHy hη' hey1 hey2 be
    have hyp : 0 < y := by
      by_contra hc; push Not at hc
      rw [abs_of_nonpos hc] at hHy hlow hyb1 hyb2 hlb1 hlb2; linarith only [hyb2, hlb1, hp, hc]
    rw [abs_of_pos hyp] at hyb1 hyb2 hHy hlb1 hlb2 hl
    have c1 : H + d1 ≤ y := by linarith only [hl, be, a1, hη', hyb2, hey1, h1b2, hlb2, hyp]
    have c2 : y ≤ H + d2 := by linarith only [hl, be, a2, hη', hyb1, hey1, h2b1, hlb2, hyp]
    have m1 := Model.roundAt_mono fmt c1
    have m2 := Model.roundAt_mono fmt c2
    rw [← v1] at m1; rw [← v2, ← heq] at m2
    exact le_antisymm m1 m2

set_option maxRecDepth 20000 in
/-- **Ziv's rounding test, relatively.** If `h + l` is within `K·|y|` of `y`, `|l| ≤ lam·|y|`,
`2^-61 ≤ |y| ≤ 2^62`, and `K·(1 + 2^-10) + lam·2^-52 + 2^-100 ≤ e·(1 - 2^-52)`, then
`RN(h + RN(l - e'))` and `RN(h + RN(l + e'))`, `e' = RN(h·e)`, bracket `RN(y)`: when they agree, they
are `RN(y)`. -/
theorem ziv_rel {h l E : Binary64} {y K lam e : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (hE : val E = e) (hK0 : 0 ≤ K) (hK1 : K ≤ 1 / 2 ^ 60) (he0 : 0 < e) (he1 : e ≤ 1 / 2 ^ 58)
    (hm0 : 0 ≤ lam) (hm1 : lam ≤ 1 / 2 ^ 12)
    (hKe : K * (1 + 1 / 2 ^ 10) + lam / 2 ^ 52 + 1 / 2 ^ 100 ≤ e * (1 - 1 / 2 ^ 52))
    (hy : |val h + val l - y| ≤ K * |y|) (hlm : |val l| ≤ lam * |y|)
    (hlow : 1 / 2 ^ 61 ≤ |y|) (hy1 : |y| ≤ 2 ^ 62)
    (heq : val (h + (l - h * E)) = val (h + (l + h * E))) :
    Fin64 (h + (l - h * E)) ∧ val (h + (l - h * E)) = Model.roundAt fmt y := by
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hy0 : 0 < |y| := lt_of_lt_of_le (by norm_num) hlow
  have hl : |val l| ≤ 1 / 2 ^ 12 * |y| := hlm.trans (mul_le_mul_of_nonneg_right hm1 hy0.le)
  have hKy1 : K * |y| ≤ 1 / 2 ^ 60 * |y| := mul_le_mul_of_nonneg_right hK1 hy0.le
  -- `|h|` against `|y|`
  have hHy : |y| ≤ (1 + 1 / 2 ^ 10) * |val h| := by
    have h1 := abs_sub_abs_le_abs_sub y (val h + val l); rw [abs_sub_comm] at h1
    have h2 := abs_add_le (val h) (val l)
    linarith only [h1, h2, hy, hKy1, hl, hy0]
  have hHy2 : |val h| ≤ (1 + 1 / 2 ^ 10) * |y| := by
    have h1 := abs_sub_abs_le_abs_sub (val h + val l) y
    have h2 := abs_sub_abs_le_abs_sub (val h) (-val l); rw [sub_neg_eq_add, abs_neg] at h2
    linarith only [h1, h2, hy, hKy1, hl, hy0]
  have hHl : 1 / 2 ^ 62 ≤ |val h| := by linarith only [hHy, hlow]
  have hH0 : 0 < |val h| := lt_of_lt_of_le (by norm_num) hHl
  have hH : |val h| ≤ 2 ^ 63 := by linarith only [hHy2, hy1]
  have hL1 : |val l| ≤ 2 ^ 51 := by linarith only [hl, hy1]
  have hHe1 : |val h| * e ≤ 2 ^ 5 := by
    have := mul_le_mul hH he1 he0.le (by positivity); linarith only [this]
  have fe : Fin64 (h * E) := mul_fin fh fE (fin_le (by
    rw [hE, abs_mul, abs_of_pos he0]; linarith only [hHe1]))
  have ee : |val (h * E) - val h * val E| ≤ u * |val h * val E| + η := by
    rw [mul_val fe]; exact roundAt_err _
  rw [hE, hu] at ee
  set H := val h with hHd
  set L := val l with hLd
  set ev := val (h * E) with hev
  have hhE : |H * e| = e * |H| := by rw [abs_mul, abs_of_pos he0, mul_comm]
  rw [hhE] at ee
  have heH1 : e * |H| ≤ 1 / 2 ^ 58 * |H| := mul_le_mul_of_nonneg_right he1 hH0.le
  have be : |ev| ≤ (1 / 2 ^ 58 + 1 / 2 ^ 111) * |H| + η := by
    have := abs_le_of_sub ee; rw [hhE] at this; linarith only [this, heH1]
  have be1 : |ev| ≤ 2 ^ 6 := by linarith only [be, hH, hη]
  have f1 : Fin64 (l - h * E) := sub_fin fl fe (fin_le (by
    have := abs_sub L ev; linarith only [this, hL1, be1]))
  have f2 : Fin64 (l + h * E) := add_fin fl fe (fin_le (by
    have := abs_add_le L ev; linarith only [this, hL1, be1]))
  have e1 : |val (l - h * E) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have e2 : |val (l + h * E) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at e1 e2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  have b1 : |val (l - h * E)| ≤ 2 ^ 53 := by
    have := abs_le_of_sub e1; linarith only [this, a1, hL1, be1, hη]
  have b2 : |val (l + h * E)| ≤ 2 ^ 53 := by
    have := abs_le_of_sub e2; linarith only [this, a2, hL1, be1, hη]
  have g1 : Fin64 (h + (l - h * E)) := add_fin fh f1 (fin_le (by
    have := abs_add_le H (val (l - h * E)); linarith only [this, hH, b1]))
  have g2 : Fin64 (h + (l + h * E)) := add_fin fh f2 (fin_le (by
    have := abs_add_le H (val (l + h * E)); linarith only [this, hH, b2]))
  refine ⟨g1, ?_⟩
  have hη' : η ≤ 1 / 2 ^ 138 * |H| := by linarith only [hη, hHl]
  have hL_H : |L| ≤ 3 / 2 * (lam * |H|) := by
    have := mul_le_mul_of_nonneg_left hHy hm0
    linarith only [hlm, this, mul_nonneg hm0 hH0.le]
  have hL12 : |L| ≤ 1 / 2 ^ 11 * |H| := by linarith only [hl, hHy, hH0]
  have hmH0 := mul_nonneg hm0 hH0.le
  have hK_H : K * |y| ≤ K * (1 + 1 / 2 ^ 10) * |H| := by
    have := mul_le_mul_of_nonneg_left hHy hK0; linarith only [this]
  have hKe_H : K * (1 + 1 / 2 ^ 10) * |H| + (1 / 2 ^ 52 * (lam * |H|) + 1 / 2 ^ 100 * |H|) ≤ (1 - 1 / 2 ^ 52) * (e * |H|) := by
    have := mul_le_mul_of_nonneg_right hKe hH0.le
    rw [show e * (1 - 1 / 2 ^ 52) * |H| = (1 - 1 / 2 ^ 52) * (e * |H|) by ring] at this
    linarith only [this]
  set d1 := val (l - h * E)
  set d2 := val (l + h * E)
  obtain ⟨hyb1, hyb2⟩ := abs_le.1 hy
  obtain ⟨hey1, hey2⟩ := abs_le.1 ee
  obtain ⟨h1b1, h1b2⟩ := abs_le.1 e1
  obtain ⟨h2b1, h2b2⟩ := abs_le.1 e2
  have v1 := add_val g1
  have v2 := add_val g2
  have hev_lo : e * |H| - (1 / 9007199254740992 * (e * |H|) + η) ≤ |ev| := by
    have := abs_sub_abs_le_abs_sub (H * e) ev; rw [abs_sub_comm, hhE] at this
    linarith only [this, ee]
  rcases lt_trichotomy H 0 with hn | h0 | hp
  · have hyn : y < 0 := by
      by_contra hc; push Not at hc
      have hHy' := hHy; rw [abs_of_neg hn, abs_of_nonneg hc] at hHy'
      have h1 := hyb1; rw [abs_of_nonneg hc] at h1
      have h2 := abs_le.1 hL12; rw [abs_of_neg hn] at h2
      have h3 := hKy1; rw [abs_of_nonneg hc] at h3
      linarith only [hHy', h1, h2.2, h3, hn, hc]
    have hH_neg : |H| = -H := abs_of_neg hn
    have hy_neg : |y| = -y := abs_of_neg hyn
    have heH_pos : 0 < e * (-H) := mul_pos he0 (by linarith only [hn])
    have hev_neg : ev ≤ -(e * (-H)) + (1 / 9007199254740992 * (e * (-H)) + η) := by
      rw [hH_neg] at hey2; linarith only [hey2]
    have c1 : H + d2 ≤ y := by
      rw [hH_neg] at hη' hL_H hK_H hKe_H be heH1 hmH0
      rw [hy_neg] at hyb2 hK_H
      linarith only [hyb2, hK_H, hKe_H, h2b2, a2, hL_H, be, heH1, hη', hev_neg, heH_pos, hn, hmH0]
    have c2 : y ≤ H + d1 := by
      rw [hH_neg] at hη' hL_H hK_H hKe_H be heH1 hmH0
      rw [hy_neg] at hyb1 hK_H
      linarith only [hyb1, hK_H, hKe_H, h1b1, a1, hL_H, be, heH1, hη', hev_neg, heH_pos, hn, hmH0]
    have m1 := Model.roundAt_mono fmt c1
    have m2 := Model.roundAt_mono fmt c2
    rw [← v1] at m2; rw [← v2, ← heq] at m1
    exact le_antisymm m1 m2
  · exfalso; rw [h0, abs_zero] at hHl; norm_num at hHl
  · have hyp : 0 < y := by
      by_contra hc; push Not at hc
      have hHy' := hHy; rw [abs_of_pos hp, abs_of_nonpos hc] at hHy'
      have h1 := hyb2; rw [abs_of_nonpos hc] at h1
      have h2 := abs_le.1 hL12; rw [abs_of_pos hp] at h2
      have h3 := hKy1; rw [abs_of_nonpos hc] at h3
      linarith only [hHy', h1, h2.1, h3, hp, hc]
    have hH_pos : |H| = H := abs_of_pos hp
    have hy_pos : |y| = y := abs_of_pos hyp
    have heH_pos : 0 < e * H := mul_pos he0 hp
    have hev_pos : e * H - (1 / 9007199254740992 * (e * H) + η) ≤ ev := by
      rw [hH_pos] at hey1; linarith only [hey1]
    have c1 : H + d1 ≤ y := by
      rw [hH_pos] at hη' hL_H hK_H hKe_H be heH1 hmH0
      rw [hy_pos] at hyb2 hK_H
      linarith only [hyb2, hK_H, hKe_H, h1b2, a1, hL_H, be, heH1, hη', hev_pos, heH_pos, hp, hmH0]
    have c2 : y ≤ H + d2 := by
      rw [hH_pos] at hη' hL_H hK_H hKe_H be heH1 hmH0
      rw [hy_pos] at hyb1 hK_H
      linarith only [hyb1, hK_H, hKe_H, h2b1, a2, hL_H, be, heH1, hη', hev_pos, heH_pos, hp, hmH0]
    have m1 := Model.roundAt_mono fmt c1
    have m2 := Model.roundAt_mono fmt c2
    rw [← v1] at m1; rw [← v2, ← heq] at m2
    exact le_antisymm m1 m2

/-! ## The kernel with its test -/

/-- Ziv's test on `h + l` with the width word `wE`: `RN(h + RN(l - e))` if it agrees with
`RN(h + RN(l + e))`, `e = RN(h·E)`, else NaN. -/
def zivG (wE : ℕ) (h l : Binary64) : Binary64 :=
  let E : Binary64 := ExecFloat.Binary.ofNatBits wE
  let lb := h + (l - h * E)
  let ub := h + (l + h * E)
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else lb

set_option maxRecDepth 20000 in
/-- **The test is correctly rounded or not finite** (`ziv_rel`). -/
theorem zivG_ok {wE : ℕ} {h l : Binary64} {y K lam e : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (fE : Fin64 (ExecFloat.Binary.ofNatBits wE : Binary64))
    (vE : val (ExecFloat.Binary.ofNatBits wE : Binary64) = e)
    (hK0 : 0 ≤ K) (hK1 : K ≤ 1 / 2 ^ 60) (he0 : 0 < e) (he1 : e ≤ 1 / 2 ^ 58)
    (hm0 : 0 ≤ lam) (hm1 : lam ≤ 1 / 2 ^ 12)
    (hKe : K * (1 + 1 / 2 ^ 10) + lam / 2 ^ 52 + 1 / 2 ^ 100 ≤ e * (1 - 1 / 2 ^ 52))
    (hrel : |val h + val l - y| ≤ K * |y|) (hlr : |val l| ≤ lam * |y|)
    (hlow : 1 / 2 ^ 61 ≤ |y|) (hy1 : |y| ≤ 2 ^ 62) :
    ¬ Fin64 (zivG wE h l) ∨ (Fin64 (zivG wE h l) ∧ val (zivG wE h l) = Model.roundAt fmt y) := by
  unfold zivG
  dsimp only
  split_ifs with hb
  · left; unfold Fin64; decide
  · right
    push Not at hb
    have hbits : ExecFloat.Binary.toNatBits (h + (l - h * ExecFloat.Binary.ofNatBits wE)) =
        ExecFloat.Binary.toNatBits (h + (l + h * ExecFloat.Binary.ofNatBits wE)) := by
      have hx : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l - h * ExecFloat.Binary.ofNatBits wE))) ^^^
          BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l + h * ExecFloat.Binary.ofNatBits wE)))) = 0 :=
        BitVec.eq_of_toNat_eq (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
      have := BitVec.xor_eq_zero_iff.1 hx
      have h1 := congrArg BitVec.toNat this
      simp only [BitVec.toNat_ofNat] at h1
      rwa [Nat.mod_eq_of_lt (toNatBits_lt64 _), Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h1
    have heq : h + (l - h * ExecFloat.Binary.ofNatBits wE) =
        h + (l + h * ExecFloat.Binary.ofNatBits wE) := by
      have h1 : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits
          (h + (l - h * ExecFloat.Binary.ofNatBits wE))) : Binary64) =
          h + (l - h * ExecFloat.Binary.ofNatBits wE) := ExecFloat.Binary.ofNatBits_toNatBits _
      have h2 : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits
          (h + (l + h * ExecFloat.Binary.ofNatBits wE))) : Binary64) =
          h + (l + h * ExecFloat.Binary.ofNatBits wE) := ExecFloat.Binary.ofNatBits_toNatBits _
      rw [← h1, ← h2, hbits]
    exact ziv_rel fh fl fE vE hK0 hK1 he0 he1 hm0 hm1 hKe hrel hlr hlow hy1 (by rw [heq])

/-- The coefficients the faithful kernel does not have, and `2^-63`. -/
def wS1l : Nat := 0xbc65555555555555
def wS4 : Nat := 0x3ec71de3a556c734
def wC4 : Nat := 0x3efa01a01a01a01a
def wE63 : Nat := 0x3c00000000000000

/-- `2^-69`, the width of the kernel's test. -/
def wE69 : Nat := 0x3ba0000000000000

set_option maxRecDepth 10000 in
private theorem c64F_coeffs :
    (Fin64 (ExecFloat.Binary.ofNatBits wS1l : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wS1l : Binary64) = ((-6004799503160661 / 2 ^ 109 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wS4 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wS4 : Binary64) = ((1626697008263629 / 2 ^ 69 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wC4 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wC4 : Binary64) = ((3660068268593165 / 2 ^ 67 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wE69 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wE69 : Binary64) = ((1 / 2 ^ 69 : ℚ) : ℝ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel)⟩

/-- The kernel at the table entry `i mod 256`, before any test: `(h, l)`. -/
def c64FKP (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 × Binary64 :=
  c64FKS (ExecFloat.Binary.ofNatBits wNH) (ExecFloat.Binary.ofNatBits wS1)
    (ExecFloat.Binary.ofNatBits wS1l) (ExecFloat.Binary.ofNatBits wS2) (ExecFloat.Binary.ofNatBits wS3)
    (ExecFloat.Binary.ofNatBits wS4) (ExecFloat.Binary.ofNatBits wC2) (ExecFloat.Binary.ofNatBits wC3)
    (ExecFloat.Binary.ofNatBits wC4)
    (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat) rh rl

/-- The kernel at the table entry `i mod 256`, with FMA or without (`nf`); `c64FKP` with FMA. -/
def c64FKPN (nf : Bool) (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) :
    Binary64 × Binary64 :=
  c64FKSN nf (ExecFloat.Binary.ofNatBits wNH) (ExecFloat.Binary.ofNatBits wS1)
    (ExecFloat.Binary.ofNatBits wS1l) (ExecFloat.Binary.ofNatBits wS2) (ExecFloat.Binary.ofNatBits wS3)
    (ExecFloat.Binary.ofNatBits wS4) (ExecFloat.Binary.ofNatBits wC2) (ExecFloat.Binary.ofNatBits wC3)
    (ExecFloat.Binary.ofNatBits wC4)
    (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat) rh rl

theorem c64FKPN_false (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) :
    c64FKPN false ws i rh rl = c64FKP ws i rh rl := rfl

/-- The kernel at the table entry `i mod 256` with Ziv's test: `RN(h + RN(l - e))` if it agrees
with `RN(h + RN(l + e))`, else NaN. -/
def c64FKer (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  zivG wE69 (c64FKP ws i rh rl).1 (c64FKP ws i rh rl).2

/-- **The kernel's promise before its test**: on a reduction as precise as the correctly rounded
fast path asks, `h + l` within `37·2^-69·|sin X|` of `sin X`, and `|l| ≤ 2^-12·|sin X|`. -/
def C64KerPOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ 1 / 2 ^ 102 * |r| + 1 / 2 ^ 128 → 1 / 2 ^ 61 ≤ |Real.sin X| →
    Fin64 (ker i rh rl).1 ∧ Fin64 (ker i rh rl).2 ∧
      |val (ker i rh rl).1 + val (ker i rh rl).2 - Real.sin X| ≤ 37 / 2 ^ 69 * |Real.sin X| ∧
      |val (ker i rh rl).2| ≤ 1 / 2 ^ 12 * |Real.sin X|

/-- **A pair kernel's promise on a tight reduction**: with `|rl| ≤ 2^-51·|rh| + t` and the reduction
within `2^-102·|r| + 2^-51·t`, for a `t` up to `2^-22·|sin X|`, `h + l` is within `2^-70·|sin X|` of
`sin X`, and `|l| ≤ 2^-19·|sin X|`. -/
def C64KerPTOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r t : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → 0 ≤ t → t ≤ 1 / 2 ^ 76 → t ≤ 1 / 2 ^ 22 * |Real.sin X| →
    |val rl| ≤ 1 / 2 ^ 51 * |val rh| + t → (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ 1 / 2 ^ 102 * |r| + 1 / 2 ^ 51 * t → 1 / 2 ^ 61 ≤ |Real.sin X| →
    Fin64 (ker i rh rl).1 ∧ Fin64 (ker i rh rl).2 ∧
      |val (ker i rh rl).1 + val (ker i rh rl).2 - Real.sin X| ≤ 1 / 2 ^ 70 * |Real.sin X| ∧
      |val (ker i rh rl).2| ≤ 1 / 2 ^ 19 * |Real.sin X|

/-- **A correctly rounded kernel's promise**: on a reduction as tight as `C64KerPTOK` asks, a
non-finite value (the test failed) or `RN(sin X)`. -/
def C64KerOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r t : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → 0 ≤ t → t ≤ 1 / 2 ^ 76 → t ≤ 1 / 2 ^ 22 * |Real.sin X| →
    |val rl| ≤ 1 / 2 ^ 51 * |val rh| + t → (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ 1 / 2 ^ 102 * |r| + 1 / 2 ^ 51 * t → 1 / 2 ^ 61 ≤ |Real.sin X| →
    ¬ Fin64 (ker i rh rl) ∨
      (Fin64 (ker i rh rl) ∧ val (ker i rh rl) = Model.roundAt fmt (Real.sin X))

/-- The promise at `t = 2^-84`, which a reduction with no larger absolute error meets on every input. -/
theorem C64KerOK.of_abs {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : C64KerOK ker)
    {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256)
    (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 84) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hX : Real.sin X = Real.sin (K * Real.pi / 128 + r)) (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - r| ≤ 1 / 2 ^ 102 * |r| + 1 / 2 ^ 135) (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    ¬ Fin64 (ker i rh rl) ∨
      (Fin64 (ker i rh rl) ∧ val (ker i rh rl) = Model.roundAt fmt (Real.sin X)) :=
  hk hi frh frl hh (by norm_num) (by norm_num) (by linarith only [hlow]) hl hrh0 hX hr
    (hred.trans (add_le_add le_rfl (by norm_num))) hlow

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The kernel against the table's values**, with FMA or without (`nf`), on a reduction within
`2^-69·|r| + 2^-126` and with `|rl| ≤ 2^-51·|rh| + t` (`c64FKN_specT`, with the table's entries for `sin` and `cos` at `Kπ/128`). -/
theorem c64FKPN_preT (nf : Bool) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2 ^ 76) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {i : BitVec 32} {K : ℤ}
    {rh rl : Binary64} {X r : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh)
    (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80) (hlt : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + t)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) (hX : Real.sin X = Real.sin (K * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - r| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126) (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    ∃ sh sl ch cl : ℝ, Fin64 (c64FKPN nf T.ws i rh rl).1 ∧ Fin64 (c64FKPN nf T.ws i rh rl).2 ∧
      |val (c64FKPN nf T.ws i rh rl).1 + val (c64FKPN nf T.ws i rh rl).2 -
        ((sh + sl) * Real.cos (val rh + val rl) + (ch + cl) * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 74 * (|sh| + |val rh|) + (9 / 10 / 2 ^ 49 * t + 1 / 2 ^ 170) ∧
      |val (c64FKPN nf T.ws i rh rl).2| ≤ 1 / 2 ^ 25 * (|sh| + |val rh|) + (3 * t + 1 / 2 ^ 170) ∧
      |sh + sl - Real.sin (K * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |Real.sin (K * Real.pi / 128)| ∧
      |ch + cl - Real.cos (K * Real.pi / 128)| ≤ 1 / 2 ^ 100 ∧ |sl| ≤ 1 / 2 ^ 52 * |sh| := by
  have hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 := hlt.trans (add_le_add le_rfl ht1)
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
  obtain ⟨-, -, -, -, ⟨fNH, vNH⟩⟩ := d1PHF_consts
  obtain ⟨⟨fS1l, vS1l⟩, ⟨fS4, vS4⟩, ⟨fC4, vC4⟩, ⟨fE, vE⟩⟩ := c64F_coeffs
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
  -- the polynomials
  have hpc := fk_pc (C2 := val (ExecFloat.Binary.ofNatBits wC2 : Binary64))
    (C3 := val (ExecFloat.Binary.ofNatBits wC3 : Binary64))
    (C4 := val (ExecFloat.Binary.ofNatBits wC4 : Binary64)) hh
    (by rw [vC2]; unfold d1C2; push_cast; norm_num [abs_le])
    (by rw [vC3]; unfold d1C3; push_cast; norm_num [abs_le])
    (by rw [vC4]; push_cast; norm_num [abs_le])
  have hps := fk_ps (S1 := val (ExecFloat.Binary.ofNatBits wS1 : Binary64) +
      val (ExecFloat.Binary.ofNatBits wS1l : Binary64))
    (S2 := val (ExecFloat.Binary.ofNatBits wS2 : Binary64))
    (S3 := val (ExecFloat.Binary.ofNatBits wS3 : Binary64))
    (S4 := val (ExecFloat.Binary.ofNatBits wS4 : Binary64)) hh
    (by rw [vS1, vS1l]; unfold d1S1; push_cast; norm_num [abs_le])
    (by rw [vS2]; unfold d1S2; push_cast; norm_num [abs_le])
    (by rw [vS3]; unfold d1S3; push_cast; norm_num [abs_le])
    (by rw [vS4]; push_cast; norm_num [abs_le])
  -- `sh = 0`: `x` is near `mπ`, `|rh| ≈ |sin x|`
  have hrh1 : val sh = 0 → val rh = 0 ∨ 1 / 2 ^ 170 ≤ |val rh| := fun h0 => by
    right
    have hsl0 : val sl = 0 := by
      rw [h0, abs_zero, mul_zero] at hSL; exact abs_nonpos_iff.1 hSL
    rw [h0, hsl0, zero_add, zero_sub, abs_neg] at tS
    have hS0 : Real.sin a = 0 := by
      have := abs_nonneg (Real.sin a)
      exact abs_eq_zero.1 (by linarith only [tS, this])
    have hsr : |Real.sin X| ≤ |r| := by
      rw [hX, Real.sin_add, hS0, zero_mul, zero_add, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        Real.abs_sin_le_abs
    have h1 := abs_sub_abs_le_abs_sub r (val rh + val rl)
    rw [abs_sub_comm] at h1
    have h2 := abs_add_le (val rh) (val rl)
    have h3 : |r| ≤ 1 := hr.trans (by linarith only [Real.pi_le_four])
    linarith only [hlow, hsr, h1, hred, h2, hl, h3]
  -- the kernel
  obtain ⟨fh, fl, hk, hlk⟩ := c64FKN_specT nf ht0 (ht1.trans (by norm_num)) fNH fS1 fS1l fS2 fS3 fS4 fC2 fC3 fC4 f0 f1 f2 f3 frh frl
    (by rw [vNH]; norm_num)
    (by rw [vS1]; unfold d1S1; push_cast; norm_num [abs_le])
    (by rw [vS1l]; push_cast; norm_num [abs_le])
    (by rw [vS2]; unfold d1S2; push_cast; norm_num [abs_le])
    (by rw [vS3]; unfold d1S3; push_cast; norm_num [abs_le])
    (by rw [vS4]; push_cast; norm_num [abs_le])
    (by rw [vC2]; unfold d1C2; push_cast; norm_num [abs_le])
    (by rw [vC3]; unfold d1C3; push_cast; norm_num [abs_le])
    (by rw [vC4]; push_cast; norm_num [abs_le])
    hpc hps hSH hSL hCH hCL hch0 hsh0 hh hlt hrh0 hrh1
  unfold c64FKPN
  simp only [hlen, e0, e1, e2, e3]
  exact ⟨_, _, _, _, fh, fl, hk, hlk, tS, tC, hSL⟩

set_option maxRecDepth 20000 in
/-- **The kernel against the table's values**, with FMA or without (`nf`), on a reduction within
`2^-69·|r| + 2^-126` (`c64FK_spec`, with the table's entries for `sin` and `cos` at `Kπ/128`). -/
theorem c64FKPN_pre (nf : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {i : BitVec 32} {K : ℤ}
    {rh rl : Binary64} {X r : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh)
    (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) (hX : Real.sin X = Real.sin (K * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - r| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126) (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    ∃ sh sl ch cl : ℝ, Fin64 (c64FKPN nf T.ws i rh rl).1 ∧ Fin64 (c64FKPN nf T.ws i rh rl).2 ∧
      |val (c64FKPN nf T.ws i rh rl).1 + val (c64FKPN nf T.ws i rh rl).2 -
        ((sh + sl) * Real.cos (val rh + val rl) + (ch + cl) * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 74 * (|sh| + |val rh|) + 1 / 2 ^ 125 ∧
      |val (c64FKPN nf T.ws i rh rl).2| ≤ 1 / 2 ^ 25 * (|sh| + |val rh|) + 1 / 2 ^ 74 ∧
      |sh + sl - Real.sin (K * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |Real.sin (K * Real.pi / 128)| ∧
      |ch + cl - Real.cos (K * Real.pi / 128)| ≤ 1 / 2 ^ 100 ∧ |sl| ≤ 1 / 2 ^ 52 * |sh| := by
  obtain ⟨sh, sl, ch, cl, h1, h2, h3, h4, h5⟩ :=
    c64FKPN_preT nf (t := 1 / 2 ^ 76) (by norm_num) le_rfl hok hcr hi frh frl hh hl hrh0 hX hr hred hlow
  exact ⟨sh, sl, ch, cl, h1, h2, h3.trans (add_le_add le_rfl (by norm_num)),
    h4.trans (add_le_add le_rfl (by norm_num)), h5⟩

set_option maxRecDepth 20000 in
/-- **The kernel is within `37·2^-69` relative before its test.** -/
theorem c64FKP_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) : C64KerPOK (c64FKP T.ws) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  have hred' : |val rh + val rl - r| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126 := by
    have := abs_nonneg r; linarith only [hred, this]
  obtain ⟨sh, sl, ch, cl, fh, fl, hk, hlk, tS, tC, hSL⟩ :=
    c64FKPN_pre false hok hcr hi frh frl hh hl hrh0 hX hr hred' hlow
  obtain ⟨hrel, hlr⟩ := c64_fast_rel (k := K) hk hlk tS tC hSL hl hX hr hred hlow
  exact ⟨fh, fl, hrel, hlr⟩

set_option maxRecDepth 20000 in
/-- **The kernel is within `2^-70` relative before its test**, on a tight reduction. -/
theorem c64FKPT_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) : C64KerPTOK (c64FKP T.ws) := by
  intro i K rh rl X r t hi frh frl hh ht0 ht1 hts hl hrh0 hX hr hred hlow
  have hred' : |val rh + val rl - r| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126 := by
    have := abs_nonneg r; linarith only [hred, this, ht1]
  obtain ⟨sh, sl, ch, cl, fh, fl, hk, hlk, tS, tC, hSL⟩ :=
    c64FKPN_preT false ht0 ht1 hok hcr hi frh frl hh hl hrh0 hX hr hred' hlow
  obtain ⟨hrel, hlr⟩ := c64_fast_relT (k := K) ht0 (by norm_num) (by norm_num) hk hlk tS tC hSL hl hX
    hr hred hlow
  have := abs_nonneg (Real.sin X)
  exact ⟨fh, fl, hrel.trans (by linarith only [hts, this]), hlr.trans (by linarith only [hts, this])⟩

set_option maxRecDepth 20000 in
/-- **The kernel is correctly rounded or NaN.** -/
theorem c64FKer_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) : C64KerOK (c64FKer T.ws) := by
  intro i K rh rl X r t hi frh frl hh ht0 ht1 hts hl hrh0 hX hr hred hlow
  obtain ⟨-, -, -, ⟨fE, vE⟩⟩ := c64F_coeffs
  obtain ⟨fh, fl, hrel, hlr⟩ := c64FKPT_ok hok hcr hi frh frl hh ht0 ht1 hts hl hrh0 hX hr hred hlow
  exact zivG_ok (e := 1 / 2 ^ 69) fh fl fE (by rw [vE]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrel hlr hlow
    ((Real.abs_sin_le_one X).trans (by norm_num))

/-! ## The dispatch -/

/-- **A Cody–Waite reduction's promise to the correctly rounded fast path**: as `D1CWOK`, with
the accuracy `c64FKer_ok` asks. -/
def C64CWOK (cw : Binary64 → Binary64 × Binary64 × Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 2 ^ 30 →
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (cw x).1 : ℤ) % 256 = K % 256 ∧
      Fin64 (cw x).2.1 ∧ Fin64 (cw x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (cw x).2.1| ≤ 1 / 80 ∧
      |val (cw x).2.2| ≤ 1 / 2 ^ 51 * |val (cw x).2.1| + 1 / 2 ^ 76 ∧
      (val (cw x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (cw x).2.1|) ∧
      |val (cw x).2.1 + val (cw x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 102 * |val x - K * Real.pi / 128| + 1 / 2 ^ 128

theorem c64CW_ok : C64CWOK d1CWF := fun {x} hx hlo hhi => by
  obtain ⟨K, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := d1CW_spec hx hlo hhi
  have := abs_nonneg (val x - K * Real.pi / 128)
  exact ⟨K, h1, h2, h3, h4, h5, h6, h7, by linarith only [h8, this]⟩

/-- **A Cody–Waite reduction's tight promise**: the absolute parts of `|rl|` and of the error are at
most `t` and `2^-51·t` for a `t` up to `2^-22·|sin x·cos x|`, as `C64KerOK` asks at `x` and at
`x + π/2`. -/
def C64CWTOK (cw : Binary64 → Binary64 × Binary64 × Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 2 ^ 30 →
    ∃ K : ℤ, ∃ t : ℝ, (ExecFloat.Binary.toNatBits (cw x).1 : ℤ) % 256 = K % 256 ∧
      Fin64 (cw x).2.1 ∧ Fin64 (cw x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (cw x).2.1| ≤ 1 / 80 ∧ 0 ≤ t ∧ t ≤ 1 / 2 ^ 76 ∧
      t ≤ 1 / 2 ^ 22 * (|Real.sin (val x)| * |Real.cos (val x)|) ∧
      |val (cw x).2.2| ≤ 1 / 2 ^ 51 * |val (cw x).2.1| + t ∧
      (val (cw x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (cw x).2.1|) ∧
      |val (cw x).2.1 + val (cw x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 102 * |val x - K * Real.pi / 128| + 1 / 2 ^ 51 * t

/-- `2^-112·|K| + 2^-140` against `|sin x·cos x|`. -/
private theorem cwT_le {x : ℝ} {K : ℤ} (hx : OnGrid x) (hlo : 1 / 2 ^ 27 ≤ |x|) (hhi : |x| < 2 ^ 30)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) :
    1 / 2 ^ 112 * |(K : ℝ)| + 1 / 2 ^ 140 ≤ 1 / 2 ^ 76 ∧
      1 / 2 ^ 112 * |(K : ℝ)| + 1 / 2 ^ 140 ≤ 1 / 2 ^ 22 * (|Real.sin x| * |Real.cos x|) := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hK0 := abs_nonneg (K : ℝ)
  have hK : |(K : ℝ)| * (3.14 / 128) ≤ |x| + 3.15 / 256 * (1 + 1 / 2 ^ 10) := by
    have h1 := abs_sub_abs_le_abs_sub ((K : ℝ) * Real.pi / 128) x
    rw [abs_sub_comm, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at h1
    have h2 := mul_le_mul_of_nonneg_left hpi.le hK0
    linarith only [h1, h2, hr, hpi']
  refine ⟨by linarith only [hK, hhi], ?_⟩
  rcases le_total 1 |x| with h1 | h1
  · have := sc_lower_rel hx h1 hhi
    linarith only [this, hK, h1]
  · have hs : 1 / 2 * |x| ≤ |Real.sin x| := by
      have := Real.mul_abs_le_abs_sin (x := x) (by linarith only [h1, hpi])
      have h2 : 1 / 2 ≤ 2 / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith only [hpi']
      exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg x)).trans this
    have hc : 1 / 2 ≤ |Real.cos x| := by
      have h2 := Real.one_sub_sq_div_two_le_cos (x := x)
      have h3 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) h1
      exact le_trans (by linarith only [h2, h3]) (le_abs_self _)
    have := mul_le_mul (le_trans (mul_le_mul_of_nonneg_left hlo (by norm_num)) hs) hc (by norm_num)
      (abs_nonneg _)
    linarith only [this, hK, h1]

theorem c64CWT_ok : C64CWTOK d1CWF := fun {x} hx hlo hhi => by
  obtain ⟨K, h1, h2, h3, h4, h5, -, h7, -, -, -, -, h12, h13⟩ := d1CW_spec hx hlo hhi
  obtain ⟨t1, t2⟩ := cwT_le (onGrid_val hx) hlo hhi h4
  exact ⟨K, _, h1, h2, h3, h4, h5, by positivity, t1, t2, h12, h7, h13.trans (by linarith only)⟩

/-- The fast path for `2^-26 ≤ |x| < 2^1024`: Cody–Waite below `2^30`, Payne–Hanek on `|x|`
above, then the kernel. -/
def c64FastG (cw : Binary64 → Binary64 × Binary64 × Binary64)
    (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x41d0000000000000#64).toNat then
    ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cw x).1)).setWidth 32) (cw x).2.1 (cw x).2.2
  else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
    ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2
  else -ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2

set_option maxRecDepth 10000 in
/-- **The fast path is correctly rounded or not finite.** -/
theorem c64FastG_spec {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hcw : C64CWTOK cw) (hk : C64KerOK ker)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    ¬ Fin64 (c64FastG cw ker x) ∨
      (Fin64 (c64FastG cw ker x) ∧ val (c64FastG cw ker x) = Model.roundAt fmt (Real.sin (val x))) := by
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hlow := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
  unfold c64FastG
  rw [hax, c3, hux, c4]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52
  · -- Cody–Waite
    simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [e30] at hhi
    obtain ⟨K, t, hidx, frh, frl, hr, hh, ht0, ht1, hts, hl, hrh0, hred⟩ :=
      hcw hx (le_trans (by norm_num) hlo) hhi
    refine hk (K := K) ?_ frh frl hh ht0 ht1 (hts.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (by norm_num))) hl hrh0 (r := val x - K * Real.pi / 128)
      (by congr 1; ring) hr hred hlow
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := toNatBits_lt64 (cw x).1
    omega
  -- Payne–Hanek
  simp only [hc, ↓reduceIte]
  obtain ⟨hlo30, hpos, hneg⟩ := le_abs_of_word hx (T := 1053) (by norm_num) (by omega)
  rw [e30] at hlo30
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := d1PH_specT hx hlo30
  have hlow' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact hlow
    · rw [Real.sin_neg, abs_neg]; exact hlow
  have hres := hk.of_abs hidx frh frl hh hl hrh0 (X := (|val x|))
    (r := |val x| - K * Real.pi / 128) (by congr 1; ring) hr hred hlow'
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

end Mathri.Sin
