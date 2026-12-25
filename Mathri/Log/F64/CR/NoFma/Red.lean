/-
The front of `Mathri.Log.F64.CR.FastRed` without FMA, on the same tables:

    zh = z with its low 27 bits cleared
    v  = (zh·R[j] - 1) + (z - zh)·R[j]      exact: `R[j]` has 9 bits
    s  = kk·CH + Lh[j]                      exact: `kk·CH` has 53 bits
    lo = kk·CL + Ll[j]

`lfRedN_spec`: `v` and `s` have the values of the front with FMA, and `lo` is as close, within
`3·2^-75·|s|` (`Mathri.Log.LFN.LFPre`).
-/
module

public import Mathri.Log.F64.CR.FastRed
public import Mathri.Log.F64.PnRed
public import Mathri.F64.Split
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log.LFN

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `v` without FMA. -/
def lfVN (P : LFWords) (x : Binary64) : Binary64 :=
  (hi (lfZ x) 27 * l64Tab P.R (lfI x) + d64 wMOne64) + (lfZ x - hi (lfZ x) 27) * l64Tab P.R (lfI x)

/-- `s` without FMA; `CH` is `1` in base `2`. -/
def lfSN (P : LFWords) (x : Binary64) : Binary64 :=
  (if P.wCH = 0x3ff0000000000000 then lnKf0 (lfK x) else lnKf0 (lfK x) * d64 P.wCH) +
    l64Tab P.Lh (lfI x)

/-- `lo` without FMA; `CL` is `0` in base `2`. -/
def lfLoN (P : LFWords) (x : Binary64) : Binary64 :=
  if P.wCL = 0 then l64Tab P.Ll (lfI x)
  else lnKf0 (lfK x) * d64 P.wCL + l64Tab P.Ll (lfI x)

/-! ## The error -/

/-- What the end of a program needs of its front, for `Y = c + log (1 + v)` and `s + lo` within
`η·|s|` of `c/L`. -/
structure LFPre (L : ℝ) (v s lo : Binary64) (Y c η : ℝ) : Prop where
  fv : Fin64 v
  fs : Fin64 s
  flo : Fin64 lo
  hv : |val v| ≤ 23 / 4000
  v0 : val v = 0 ∨ 1 / 2 ^ 60 ≤ |val v|
  hlog : Y = c + Real.log (1 + val v)
  hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)
  hsb : |val s| ≤ 1100
  hs : (val s = 0 ∧ val lo = 0 ∧ c = 0 ∧ (val v = 0 ∨ 1 / 2 ^ 53 ≤ |val v|)) ∨
    (77 / 10000 ≤ |val s| * L ∧ |val lo| ≤ 101 / 100 * |val s| / 2 ^ 30 ∧
      |(val s + val lo) * L - c| ≤ |val s| * η)

/-- An integer multiple `x` of `2^e = 1/D`, of at most `2^40/D`, is a binary64. -/
private theorem small_grid {x D : ℝ} {n e : ℤ} (hD : 0 < D) (hx : x = n * 2 ^ e)
    (he : (2 : ℝ) ^ e = 1 / D) (hn : |x| ≤ 2 ^ 40 / D) (h : -1074 ≤ e) : OnGrid x := by
  rw [hx, he, abs_mul, abs_of_pos (by positivity : 0 < 1 / D), mul_one_div,
    div_le_div_iff_of_pos_right hD] at hn
  rw [hx]
  refine onGrid_of_int n e ?_ h
  have : |(n : ℝ)| < 2 ^ 53 := hn.trans_lt (by norm_num)
  rw [← Int.cast_abs] at this; exact_mod_cast this

/-- The parts of the split product, on real numbers: `z = a·2^-53`, `zh = M·2^-26` and `r = b·2^-8`. -/
private theorem split_grid {z zh r : ℝ} (hz1 : 7 / 10 ≤ z) (hz2 : z ≤ 141 / 100) (hzg : OnGrid z)
    {M e b : ℤ} (hM : zh = M * 2 ^ e) (hMb : |M| < 2 ^ 26) (hl : |z - zh| ≤ 1 / 2 ^ 25 * z)
    (hb : r = b * 2 ^ (-8 : ℤ)) (hr0 : 0 < r) (hr1 : r ≤ 3 / 2) :
    OnGrid (zh * r) ∧ OnGrid (zh * r - 1) ∧ OnGrid ((z - zh) * r) := by
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have hzh1 : 69 / 100 ≤ zh := by linarith only [l2, hz1, hz2]
  have hzh2 : zh ≤ 142 / 100 := by linarith only [l1, hz2, hz1]
  -- the exponent of `zh`
  have he : -26 ≤ e := by
    by_contra hc
    have h1 : (2 : ℝ) ^ e ≤ 1 / 2 ^ 27 := by
      rw [show (1 : ℝ) / 2 ^ 27 = 2 ^ (-27 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (M : ℝ) ≤ 2 ^ 26 := by exact_mod_cast (le_abs_self M).trans hMb.le
    have h3 := mul_le_mul h2 h1 (by positivity) (by norm_num)
    rw [← hM] at h3
    linarith only [h3, hzh1]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, e = -26 + n := ⟨(e + 26).toNat, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, zh = N * 2 ^ (-26 : ℤ) := ⟨M * 2 ^ n, by
    rw [hM, hn, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring⟩
  obtain ⟨a, ha⟩ := exists_int_of_le hzg (-1) (by
    rw [abs_of_pos (by linarith only [hz1])]; norm_num; linarith only [hz1])
  rw [show (-1 : ℤ) - 52 = -53 by norm_num] at ha
  have e1 : zh * r = ((N * b : ℤ) : ℝ) * 2 ^ (-34 : ℤ) := by
    rw [hN, hb]; push_cast; norm_num; ring
  have e2 : zh * r - 1 = ((N * b - 2 ^ 34 : ℤ) : ℝ) * 2 ^ (-34 : ℤ) := by
    rw [hN, hb]; push_cast; norm_num; ring
  have e3 : (z - zh) * r = (((a - N * 2 ^ 27) * b : ℤ) : ℝ) * 2 ^ (-61 : ℤ) := by
    rw [ha, hN, hb]; push_cast; norm_num; ring
  have p34 : (2 : ℝ) ^ (-34 : ℤ) = 1 / 2 ^ 34 := by norm_num
  have p61 : (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 := by norm_num
  have b1 : 0 ≤ zh * r := mul_nonneg (by linarith only [hzh1]) hr0.le
  have b2 : zh * r ≤ 142 / 100 * (3 / 2) :=
    mul_le_mul hzh2 hr1 hr0.le (by norm_num)
  have b3 : |(z - zh) * r| ≤ 1 / 2 ^ 25 * (141 / 100) * (3 / 2) := by
    rw [abs_mul, abs_of_pos hr0]
    exact mul_le_mul (hl.trans (by linarith only [hz2])) hr1 hr0.le (by norm_num)
  have b1' : |zh * r| ≤ 3 := abs_le.2 ⟨by linarith only [b1], by linarith only [b2]⟩
  have b2' : |zh * r - 1| ≤ 3 := abs_le.2 ⟨by linarith only [b1], by linarith only [b2]⟩
  exact ⟨small_grid (by norm_num) e1 p34 (b1'.trans (by norm_num)) (by norm_num),
    small_grid (by norm_num) e2 p34 (b2'.trans (by norm_num)) (by norm_num),
    small_grid (by norm_num) e3 p61 (b3.trans (by norm_num)) (by norm_num)⟩

private theorem hi_near {z : Binary64} (fz : Fin64 z) (hz1 : 7 / 10 ≤ val z) :
    Fin64 (hi z 27) ∧ (∃ M e : ℤ, val (hi z 27) = M * 2 ^ e ∧ |M| < 2 ^ 26) ∧
      OnGrid (val z - val (hi z 27)) ∧ |val z - val (hi z 27)| ≤ 1 / 2 ^ 25 * val z := by
  have hz0 : 0 < val z := by linarith only [hz1]
  obtain ⟨fh, ⟨M, e, hM, hMb, -⟩, hlg, hl, -⟩ := hi_spec fz (Or.inr (by
    rw [abs_of_pos hz0]
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact h1.trans (by norm_num; linarith only [hz1]))) 27 ⟨by norm_num, by norm_num⟩
  rw [abs_of_pos hz0, show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hl
  exact ⟨fh, ⟨M, e, hM, by simpa using hMb⟩, hlg, hl⟩

/-- **`v` without FMA**, exact. -/
private theorem v_exact {z r : Binary64} (fz : Fin64 z) (fr : Fin64 r) (hz1 : 7 / 10 ≤ val z)
    (hz2 : val z ≤ 141 / 100) {b : ℤ} (hb : val r = b * 2 ^ (-8 : ℤ)) (hr0 : 0 < val r)
    (hr1 : val r ≤ 3 / 2) (hg : OnGrid (val z * val r - 1)) :
    Fin64 ((hi z 27 * r + d64 wMOne64) + (z - hi z 27) * r) ∧
      val ((hi z 27 * r + d64 wMOne64) + (z - hi z 27) * r) = val z * val r - 1 := by
  obtain ⟨fh, ⟨M, e, hM, hMb⟩, hlg, hl⟩ := hi_near fz hz1
  obtain ⟨g1, g2, g3⟩ := split_grid hz1 hz2 (onGrid_val fz) hM hMb hl hb hr0 hr1
  obtain ⟨fm1, vm1⟩ := F64.of_decodes (w := wMOne64) (q := -1) (by decide +kernel)
  push_cast at vm1
  set zh := hi z 27
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have big : ∀ {x : ℝ}, |x| ≤ 8 → |x| ≤ 2 ^ 64 := fun h => h.trans (by norm_num)
  have bh : |val zh| ≤ 2 := abs_le.2 ⟨by linarith only [l2, hz1, hz2], by linarith only [l1, hz1, hz2]⟩
  have br : |val r| ≤ 3 / 2 := by rw [abs_of_pos hr0]; exact hr1
  have b1 : |val zh * val r| ≤ 3 := by
    rw [abs_mul]
    have := mul_le_mul bh br (abs_nonneg _) (by norm_num); linarith only [this]
  have bl : |val z - val zh| ≤ 1 := hl.trans (by linarith only [hz2])
  have b2 : |(val z - val zh) * val r| ≤ 3 / 2 := by
    rw [abs_mul]
    have := mul_le_mul bl br (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨f1, v1⟩ := mul_ok fh fr (big (by linarith only [b1]))
  rw [roundAt_of_onGrid g1] at v1
  obtain ⟨f2, v2⟩ := add_ok f1 fm1 (big (by
    rw [v1, vm1]; have := abs_add_le (val zh * val r) (-1)
    rw [abs_neg, abs_one] at this; linarith only [this, b1]))
  rw [v1, vm1, ← sub_eq_add_neg, roundAt_of_onGrid g2] at v2
  obtain ⟨f3, v3⟩ := sub_ok fz fh (big (by linarith only [bl]))
  rw [roundAt_of_onGrid hlg] at v3
  obtain ⟨f4, v4⟩ := mul_ok f3 fr (big (by rw [v3]; linarith only [b2]))
  rw [v3, roundAt_of_onGrid g3] at v4
  have e : val zh * val r - 1 + (val z - val zh) * val r = val z * val r - 1 := by ring
  obtain ⟨f5, v5⟩ := add_ok f2 f4 (big (by
    rw [v2, v4]
    have h1 := abs_add_le (val zh * val r - 1) ((val z - val zh) * val r)
    have h2 := abs_sub (val zh * val r) 1
    rw [abs_one] at h2
    linarith only [h1, h2, b1, b2]))
  rw [v2, v4, e, roundAt_of_onGrid hg] at v5
  exact ⟨f5, v5⟩

/-- `lo` without the FMA against `lo`, on real numbers: `x = q·cl`. -/
private theorem lo_real {S lo lo' L c x ll m : ℝ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10)
    (hx : |x| ≤ 1 / 2 ^ 31) (hm : Rnd m x) (h1 : Rnd lo (x + ll))
    (h2 : Rnd lo' (m + ll)) (s1 : 77 / 10000 ≤ |S| * L) (s2 : |lo| ≤ |S| / 2 ^ 30)
    (s3 : |(S + lo) * L - c| ≤ |S| / 2 ^ 76) :
    |lo'| ≤ 101 / 100 * |S| / 2 ^ 30 ∧ |(S + lo') * L - c| ≤ |S| * (3 / 2 ^ 75) := by
  have hS : 32 / 10000 ≤ |S| := by
    have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg S); linarith only [this, s1]
  have hL0 : 0 < L := by linarith only [hL1]
  have d1 := (hm.abs_le hx).1
  have d2 : |x + ll| ≤ 2 * |lo| + 1 / 2 ^ 199 := by
    have h3 := abs_sub_abs_le_abs_sub (x + ll) lo
    rw [abs_sub_comm] at h3
    have h4 : |lo - (x + ll)| ≤ |x + ll| / 2 ^ 53 + 1 / 2 ^ 200 := h1
    linarith only [h3, h4, abs_nonneg (x + ll)]
  have d3 : |m + ll| ≤ 2 * |lo| + 1 / 2 ^ 83 := by
    have := abs_add_le (m - x) (x + ll)
    rw [show m - x + (x + ll) = m + ll by ring] at this
    linarith only [this, d1, d2]
  have d4 := (h1.abs_le d2).1
  have d6 := (h2.abs_le d3).1
  have d5 : |lo' - lo| ≤ 1 / 2 ^ 84 + |S| / 2 ^ 80 := by
    have e : lo' - lo = (lo' - (m + ll)) + (m - x) - (lo - (x + ll)) := by ring
    rw [e]
    have a1 := abs_sub ((lo' - (m + ll)) + (m - x)) (lo - (x + ll))
    have a2 := abs_add_le (lo' - (m + ll)) (m - x)
    linarith only [a1, a2, d1, d4, d6, s2, hS]
  constructor
  · have := abs_sub_abs_le_abs_sub lo' lo
    linarith only [this, d5, s2, hS]
  · have e : (S + lo') * L - c = (lo' - lo) * L + ((S + lo) * L - c) := by ring
    rw [e]
    have a1 := abs_add_le ((lo' - lo) * L) ((S + lo) * L - c)
    rw [abs_mul, abs_of_pos hL0] at a1
    have a2 := mul_le_mul d5 hL2 hL0.le (by positivity)
    linarith only [a1, a2, s3, hS]

/-- **The front without FMA.** -/
theorem lfRedN_spec {P : LFWords} {L : ℝ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10) {X : Binary64}
    {k : ℤ} {r : ℝ} (h : LFRed P L X k r) :
    val (lfVN P X) = val (lfV P X) ∧ LFPre L (lfVN P X) (lfSN P X) (lfLoN P X) (Real.log (val X))
      (k * Real.log 2 - Real.log r) (3 / 2 ^ 75) := by
  have big : ∀ {x : ℝ}, |x| ≤ 2 ^ 12 → |x| ≤ 2 ^ 64 := fun h => h.trans (by norm_num)
  -- `v`
  have hvx : val (lfZ X) * val (l64Tab P.R (lfI X)) - 1 = val (lfV P X) := by
    rw [h.vz, h.vR, h.hX]; ring
  obtain ⟨b, hb⟩ := h.hr8
  obtain ⟨fv, vv⟩ := v_exact h.fz h.fR (by rw [h.vz]; exact h.hz.1) (by rw [h.vz]; exact h.hz.2)
    (h.vR.trans hb) (by rw [h.vR]; exact h.hr0) (by rw [h.vR]; exact h.hr1)
    (by rw [hvx]; exact onGrid_val h.fv)
  rw [hvx] at vv
  change Fin64 (lfVN P X) at fv
  change val (lfVN P X) = val (lfV P X) at vv
  -- `kk`
  obtain ⟨ch, cl, lh, ll, fCH, vCH, fCL, vCL, fLh, vLh, fLl, vLl, ⟨n, hn⟩, hch0, hch1, hcl, hll, vs, vlo⟩ :=
    h.parts
  have hk1 := h.hk1
  have hk2 := h.hk2
  obtain ⟨fk, vk⟩ := lnKf0_spec (kk := lfK X) (by have := h.hk; omega)
  have vk' : val (lnKf0 (lfK X)) = k + 1024 := by
    rw [vk]; have := h.hk; exact_mod_cast this
  rw [vk'] at vk
  have hq0 : (0 : ℝ) ≤ k + 1024 := by
    have : (0 : ℤ) ≤ k + 1024 := by omega
    exact_mod_cast this
  have hq1 : (k : ℝ) + 1024 ≤ 2048 := by
    have : (k : ℤ) + 1024 ≤ 2048 := by omega
    exact_mod_cast this
  -- `s`, exact
  have hs : Fin64 (lfSN P X) ∧ val (lfSN P X) = val (lfS P X) := by
    have key : ∀ m : Binary64, Fin64 m → val m = (k + 1024) * ch →
        Fin64 (m + l64Tab P.Lh (lfI X)) ∧ val (m + l64Tab P.Lh (lfI X)) = val (lfS P X) := by
      intro m fm vm
      have e : val m + val (l64Tab P.Lh (lfI X)) = val (lfS P X) := by rw [vm, vLh, vs]
      obtain ⟨f, v⟩ := add_ok fm fLh (big (by rw [e]; exact h.hsb.trans (by norm_num)))
      exact ⟨f, by rw [v, e]; exact roundAt_of_onGrid (onGrid_val h.fs)⟩
    unfold lfSN
    split_ifs with hc
    · refine key _ fk ?_
      obtain ⟨-, v1⟩ := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      rw [← vCH, hc, v1, vk']; norm_num
    · have hg : OnGrid ((k + 1024) * ch) := by
        rw [hn, show ((k : ℝ) + 1024) * (n * 2 ^ (-42 : ℤ)) =
          (((k + 1024) * n : ℤ) : ℝ) * 2 ^ (-42 : ℤ) by push_cast; ring]
        refine onGrid_of_int_le _ _ ?_ (by norm_num)
        rw [abs_of_nonneg]
        · have h1 : (n : ℝ) ≤ 2 ^ 42 := by
            rw [hn, show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num] at hch1; linarith only [hch1]
          have h2 : n ≤ 2 ^ 42 := by exact_mod_cast h1
          calc (k + 1024) * n ≤ 2048 * 2 ^ 42 :=
                mul_le_mul (by omega) h2 (by
                  have h3 : (0 : ℝ) ≤ n := by
                    rw [hn, show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num] at hch0; linarith only [hch0]
                  exact_mod_cast h3) (by norm_num)
            _ = 2 ^ 53 := by norm_num
        · refine mul_nonneg (by omega) ?_
          have h3 : (0 : ℝ) ≤ n := by
            rw [hn, show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num] at hch0; linarith only [hch0]
          exact_mod_cast h3
      obtain ⟨f, v⟩ := mul_ok fk fCH (big (by
        rw [vk', vCH, abs_of_nonneg (mul_nonneg hq0 hch0)]
        have := mul_le_mul hq1 hch1 hch0 (by norm_num); linarith only [this]))
      rw [vk', vCH, roundAt_of_onGrid hg] at v
      exact key _ f v
  obtain ⟨fs, vs'⟩ := hs
  -- `lo`
  have hx : |((k : ℝ) + 1024) * cl| ≤ 1 / 2 ^ 31 := by
    rw [abs_mul, abs_of_nonneg hq0]
    have := mul_le_mul hq1 hcl (abs_nonneg _) (by norm_num); linarith only [this]
  have hll1 : |ll| ≤ 1 := by
    have h1 := abs_sub (ll + 1024 * cl) (1024 * cl)
    rw [show ll + 1024 * cl - 1024 * cl = ll by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024)] at h1
    linarith only [h1, hll, hcl]
  have hlo : Fin64 (lfLoN P X) ∧ ∃ m : ℝ, Rnd m ((k + 1024) * cl) ∧
      (k = 0 → m = (k + 1024) * cl) ∧ val (lfLoN P X) = Model.roundAt fmt (m + ll) := by
    unfold lfLoN
    split_ifs with hc
    · obtain ⟨-, v0⟩ := F64.of_decodes (w := 0) (q := 0) (by decide +kernel)
      have c0 : cl = 0 := by rw [← vCL, hc, v0]; norm_num
      refine ⟨fLl, 0, by rw [c0, mul_zero, Rnd, sub_zero, abs_zero]; positivity, fun _ => by rw [c0, mul_zero], ?_⟩
      rw [zero_add, ← vLl]; exact (roundAt_of_onGrid (onGrid_val fLl)).symm
    · obtain ⟨f, v⟩ := mul_ok fk fCL (big (by rw [vk', vCL]; exact hx.trans (by norm_num)))
      rw [vk', vCL] at v
      have hr : Rnd (val (lnKf0 (lfK X) * d64 P.wCL)) ((k + 1024) * cl) := by
        rw [Rnd, v]; exact rn_err _
      obtain ⟨f2, v2⟩ := add_ok f fLl (big (by
        have h1 := (hr.abs_le hx).2
        have := abs_add_le (val (lnKf0 (lfK X) * d64 P.wCL)) (val (l64Tab P.Ll (lfI X)))
        rw [vLl] at this ⊢
        linarith only [this, h1, hll1]))
      refine ⟨f2, _, hr, fun h0 => ?_, by rw [v2, vLl]⟩
      rw [v, h0]
      refine roundAt_of_onGrid ?_
      obtain ⟨m, e, hm, hm1, he⟩ := onGrid_val fCL
      rw [vCL] at hm
      refine ⟨m, e + 10, ?_, hm1, by omega⟩
      rw [hm, zpow_add₀ (by norm_num)]; push_cast; norm_num; ring
  obtain ⟨flo, m, hm, hm0, vlo'⟩ := hlo
  refine ⟨vv, fv, fs, flo, by rw [vv]; exact h.hv, by rw [vv]; exact h.v0, by rw [vv]; exact h.hlog,
    by rw [vs']; exact h.hsg, by rw [vs']; exact h.hsb, ?_⟩
  rw [vs', vv]
  refine h.hs.imp (fun ⟨s0, l0, h1, h2⟩ => ⟨s0, ?_, h1, h2⟩) fun ⟨s1, s2, s3⟩ => ?_
  · rw [vlo', hm0 (h.hs0 s0), ← vlo, l0]
  · exact ⟨s1, lo_real hL1 hL2 hx hm (by rw [Rnd, vlo]; exact rn_err _)
      (by rw [Rnd, vlo']; exact rn_err _) s1 s2 s3⟩

end Mathri.Log.LFN
