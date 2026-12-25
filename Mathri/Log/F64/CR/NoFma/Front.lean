/-
The front of `Mathri.Log.F64.CR.NoFma.Red` over `log b`: in base `e`, `t = v` and `a = lo`; in another
base, with `vh` the upper 26 bits of `v` and `C0h + C0l` close to `1/log b`, `C0h` of 26 bits,

    t = vh·C0h                                  exact
    a = (v - vh)·C0h + (v·C0l + lo)

`lfFrontN`: `s + t + a + (log (1 + v) - v)/L` is within `0.8·2^-70·|s + t|` of the result.
-/
module

public import Mathri.Log.F64.CR.NoFma.Red
public import Mathri.Log.F64.CR.FastPoly
import Mathri.Log.F64.CR.FastLn
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log.LFN

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The constants of a kernel without FMA, besides those of the one with FMA: the pair for `1/log b`,
its head of 26 bits, and the constant of the test. -/
structure LFWordsN where
  c0h : Nat
  c0l : Nat
  cE : Nat

/-- `t` without FMA. -/
def lfTN (e : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) : Binary64 :=
  if e then lfVN P x else hi (lfVN P x) 27 * d64 N.c0h

/-- `a` without FMA. -/
def lfRestN (e : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) : Binary64 :=
  if e then lfLoN P x
  else (lfVN P x - hi (lfVN P x) 27) * d64 N.c0h + (lfVN P x * d64 N.c0l + lfLoN P x)

/-- The checks of the pair for `1/L`. -/
def lfC0OK (N : LFWordsN) (Llo Lhi c0h c0l : ℚ) (g : ℕ) : Bool :=
  decodes N.c0h c0h && decodes N.c0l c0l && (c0h * 2 ^ g).den == 1 && decide (g ≤ 27) &&
    decide (c0h * 2 ^ g ≤ 2 ^ 26) && lfNear Llo Lhi (c0h + c0l) (-1) (-1) (1 / 2 ^ 78) &&
    decide (|c0l| ≤ 1 / 2 ^ 26) && decide (4 / 10 ≤ c0h) && decide (c0h ≤ 3 / 2)

/-- What the end of a kernel without FMA needs of its front. -/
structure LFFrontN (L : ℝ) (v s t a : Binary64) (Y : ℝ) : Prop where
  fv : Fin64 v
  fs : Fin64 s
  ft : Fin64 t
  fa : Fin64 a
  hv : |val v| ≤ 23 / 4000
  hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)
  hsb : |val s| ≤ 1100
  htb : |val t| ≤ 1
  ht : val t = 0 ∨ 1 / 2 ^ 100 ≤ |val t|
  hM0 : 1 / 2 ^ 60 ≤ |val s + val t|
  ha : |val a| ≤ |val s + val t| / 2 ^ 22
  hY : |val s + val t + val a + lfG L (val v) - Y| ≤ 4 / 5 / 2 ^ 70 * |val s + val t|
  hvM : val v * val v ≤ |val s + val t| * L / 45

/-- The front in base `e`. -/
theorem lfPre_ln {v s lo : Binary64} {Y c : ℝ} (h : LFPre 1 v s lo Y c (3 / 2 ^ 75)) (hY0 : Y ≠ 0) :
    LFFrontN 1 v s v lo Y := by
  have hlog := h.hlog
  have hv := h.hv
  have hG : lfG 1 (val v) = Real.log (1 + val v) - val v := by rw [lfG, div_one]
  have hvv : val v = 0 ∨ 1 / 2 ^ 100 ≤ |val v| := h.v0.imp_right fun h => le_trans (by norm_num) h
  rcases h.hs with ⟨s0, l0, hk, hv0⟩ | ⟨s1, l1, e1⟩
  · have hv1 : 1 / 2 ^ 53 ≤ |val v| := by
      refine hv0.resolve_left fun h0 => hY0 ?_
      rw [hlog, hk, h0]; simp
    refine ⟨h.fv, h.fs, h.fv, h.flo, hv, h.hsg, h.hsb, by linarith only [hv], hvv, ?_, ?_, ?_,
      lfFront_hvM hv (.inl ?_)⟩
    · rw [s0, zero_add]; exact le_trans (by norm_num) hv1
    · rw [l0, abs_zero]; positivity
    · rw [s0, l0, hG, hlog, hk]
      refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
      rw [abs_eq_zero]; ring
    · rw [s0, zero_add, mul_one]; linarith only [abs_nonneg (val v)]
  · rw [mul_one] at s1 e1
    have hM : |val s| / 4 ≤ |val s + val v| := by
      have := abs_sub_abs_le_abs_sub (val s) (-val v)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith only [this, s1, hv]
    refine ⟨h.fv, h.fs, h.fv, h.flo, hv, h.hsg, h.hsb, by linarith only [hv], hvv,
      by linarith only [hM, s1], by linarith only [hM, l1, s1], ?_,
      lfFront_hvM hv (.inr (by linarith only [hM, s1]))⟩
    rw [hG, hlog, show ∀ s v l g K : ℝ, s + v + l + (g - v) - (K + g) = s + l - K from
      fun _ _ _ _ _ => by ring]
    linarith only [e1, hM, s1]

/-- The rest `a` in base `b` without FMA, on real numbers. -/
private theorem lg_restN {L v vh c0h c0l t p1 p2 lo m a : ℝ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10)
    (hc : |(c0h + c0l) * L - 1| ≤ 1 / 2 ^ 78) (hl : |c0l| ≤ 1 / 2 ^ 26)
    (h0 : 4 / 10 ≤ c0h) (h1 : c0h ≤ 3 / 2) (hvh : |v - vh| ≤ |v| / 2 ^ 25) (ht : t = vh * c0h)
    (h2 : Rnd p1 ((v - vh) * c0h)) (h3 : Rnd p2 (v * c0l))
    (hm : Rnd m (p2 + lo)) (ha : Rnd a (p1 + m)) :
    |a| * L ≤ 23 / 10 * |v| / 2 ^ 25 + 101 / 100 * (|lo| * L) + 1 / 2 ^ 190 ∧
      |t + a - (v / L + lo)| ≤ 7 * |v| / 2 ^ 78 + |lo| / 2 ^ 50 + 1 / 2 ^ 197 ∧
      |t| * L ≤ 1001 / 1000 * |v| ∧ 39 / 100 * |v| ≤ |t| ∧
      99 / 100 * |v| ≤ |t| * L := by
  have hL0 : 0 < L := by linarith only [hL1]
  have v0 := abs_nonneg v
  have l0 := abs_nonneg lo
  have hc0 : 0 ≤ c0h := by linarith only [h0]
  -- `C0h·L` is at most `1 + 2^-24`
  have hcL : c0h * L ≤ 1 + 1 / 2 ^ 24 := by
    have h2 := (abs_le.1 hc).2
    have h3 := mul_le_mul_of_nonneg_right ((neg_le_abs c0l).trans hl) hL0.le
    linarith only [h2, h3, hL2]
  have m1 := mul_le_mul_of_nonneg_left h1 v0
  have m0 := mul_le_mul_of_nonneg_left h0 v0
  have mL := mul_le_mul_of_nonneg_left hcL v0
  -- the products
  have x1 : |(v - vh) * c0h| ≤ |v| * c0h / 2 ^ 25 := by
    rw [abs_mul, abs_of_nonneg hc0]
    have := mul_le_mul_of_nonneg_right hvh hc0; linarith only [this]
  have x2 : |v * c0l| ≤ |v| / 2 ^ 26 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hl v0; linarith only [this]
  have hA0 : 0 ≤ |v| * c0h := mul_nonneg v0 hc0
  obtain ⟨d1, b1⟩ := h2.abs_le x1
  obtain ⟨d2, b2⟩ := h3.abs_le x2
  have x3 : |p2 + lo| ≤ 1001 / 1000 * |v| / 2 ^ 26 + |lo| + 1 / 2 ^ 200 := by
    have := abs_add_le p2 lo; linarith only [this, b2, v0]
  obtain ⟨d3, b3⟩ := hm.abs_le x3
  have x4 : |p1 + m| ≤ 1001 / 1000 * (|v| * c0h) / 2 ^ 25 + 1002 / 1000 * |v| / 2 ^ 26 +
      1001 / 1000 * |lo| + 1 / 2 ^ 198 := by
    have := abs_add_le p1 m; linarith only [this, b1, b3, v0, l0, hA0]
  obtain ⟨d4, b4⟩ := ha.abs_le x4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h5 := mul_le_mul_of_nonneg_right b4 hL0.le
    have h6 := mul_le_mul_of_nonneg_left hL2 v0
    have h7 : 0 ≤ |lo| * L := mul_nonneg l0 hL0.le
    linarith only [h5, h6, h7, mL, v0, hL2]
  · have hvL : |v * (c0h + c0l) - v / L| ≤ 145 / 100 * |v| / 2 ^ 78 := by
      have e : v * (c0h + c0l) - v / L = v * ((c0h + c0l) * L - 1) / L := by field_simp
      rw [e, abs_div, abs_of_pos hL0, abs_mul, div_le_iff₀ hL0]
      have h2 := mul_le_mul_of_nonneg_left hc v0
      have h3 := mul_le_mul_of_nonneg_left hL1 v0
      linarith only [h2, h3, v0]
    have e : t + a - (v / L + lo) = (a - (p1 + m)) + (m - (p2 + lo)) + (p1 - (v - vh) * c0h) +
        (p2 - v * c0l) + (v * (c0h + c0l) - v / L) := by rw [ht]; ring
    rw [e]
    have a1 := abs_add_le ((a - (p1 + m)) + (m - (p2 + lo)) + (p1 - (v - vh) * c0h) + (p2 - v * c0l))
      (v * (c0h + c0l) - v / L)
    have a2 := abs_add_le ((a - (p1 + m)) + (m - (p2 + lo)) + (p1 - (v - vh) * c0h)) (p2 - v * c0l)
    have a3 := abs_add_le ((a - (p1 + m)) + (m - (p2 + lo))) (p1 - (v - vh) * c0h)
    have a4 := abs_add_le (a - (p1 + m)) (m - (p2 + lo))
    linarith only [a1, a2, a3, a4, d1, d2, d3, d4, hvL, m1, v0, l0]
  · have h5 := abs_sub_abs_le_abs_sub vh v
    rw [abs_sub_comm vh v] at h5
    have h6 : |vh| ≤ 10001 / 10000 * |v| := by linarith only [h5, hvh, v0]
    rw [ht, abs_mul, abs_of_nonneg hc0, mul_assoc]
    have h7 := mul_le_mul h6 hcL (mul_nonneg hc0 hL0.le) (by positivity)
    linarith only [h7, v0]
  · have h5 := abs_sub_abs_le_abs_sub v vh
    have h6 : 999 / 1000 * |v| ≤ |vh| := by linarith only [h5, hvh, v0]
    rw [ht, abs_mul, abs_of_nonneg hc0]
    have h7 := mul_le_mul h6 h0 (by norm_num) (abs_nonneg _)
    linarith only [h7, v0]
  · have h5 := abs_sub_abs_le_abs_sub v vh
    have h6 : 999 / 1000 * |v| ≤ |vh| := by linarith only [h5, hvh, v0]
    have h8 : 999 / 1000 ≤ c0h * L := by
      have h2 := (abs_le.1 hc).1
      have h3 := mul_le_mul_of_nonneg_right ((le_abs_self c0l).trans hl) hL0.le
      linarith only [h2, h3, hL2]
    rw [ht, abs_mul, abs_of_nonneg hc0, mul_assoc]
    have h7 := mul_le_mul h6 h8 (by norm_num) (abs_nonneg _)
    linarith only [h7, v0]

/-- The front in another base, on real numbers: from `lg_restN` where `|s|` is not small. -/
private theorem lg_farN {L v s t a lo c : ℝ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10)
    (hv : |v| ≤ 23 / 4000) (s1 : 77 / 10000 ≤ |s| * L) (l1 : |lo| ≤ 101 / 100 * |s| / 2 ^ 30)
    (e1 : |(s + lo) * L - c| ≤ |s| * (3 / 2 ^ 75))
    (c1 : |a| * L ≤ 23 / 10 * |v| / 2 ^ 25 + 101 / 100 * (|lo| * L) + 1 / 2 ^ 190)
    (c2 : |t + a - (v / L + lo)| ≤ 7 * |v| / 2 ^ 78 + |lo| / 2 ^ 50 + 1 / 2 ^ 197)
    (c3 : |t| * L ≤ 1001 / 1000 * |v|) :
    |s| / 4 ≤ |s + t| ∧ |a| ≤ |s + t| / 2 ^ 22 ∧
      |t + a - (v / L + lo) + ((s + lo) * L - c) / L| ≤ 4 / 5 / 2 ^ 70 * |s + t| := by
  have hL0 : 0 < L := by linarith only [hL1]
  have hs2 : 32 / 10000 ≤ |s| := by
    have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg s); linarith only [this, s1]
  have b := abs_sub_abs_le_abs_sub s (-t)
  rw [abs_neg, sub_neg_eq_add] at b
  have bL := mul_le_mul_of_nonneg_right b hL0.le
  have hts : |t| ≤ 3 / 4 * |s| := by
    have : |t| * L ≤ 3 / 4 * |s| * L := by linarith only [c3, hv, s1]
    exact le_of_mul_le_mul_right this hL0
  have hM : |s| / 4 ≤ |s + t| := by linarith only [b, hts]
  have l2 := mul_le_mul_of_nonneg_right l1 hL0.le
  refine ⟨hM, ?_, ?_⟩
  · have : |a| * L ≤ |s + t| / 2 ^ 22 * L := by linarith only [bL, c1, c3, l2, hv, s1]
    exact le_of_mul_le_mul_right this hL0
  · have h2 : |((s + lo) * L - c) / L| ≤ |s| * (6 / 69 * 50 / 2 ^ 75) := by
      rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left hL1 (abs_nonneg s)
      linarith only [this, e1]
    have h3 := abs_add_le (t + a - (v / L + lo)) (((s + lo) * L - c) / L)
    linarith only [h2, h3, c2, hv, hM, hs2, l1]

/-- The front in another base. -/
theorem lfPre_lg {N : LFWordsN} {L : ℝ} {Llo Lhi c0h c0l : ℚ} {g : ℕ}
    (hN : lfC0OK N Llo Lhi c0h c0l g = true) (hL : (Llo : ℝ) ≤ L ∧ L ≤ Lhi)
    (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10) {v s lo : Binary64} {Y c : ℝ}
    (h : LFPre L v s lo Y c (3 / 2 ^ 75)) (hY0 : Y ≠ 0) :
    LFFrontN L v s (hi v 27 * d64 N.c0h)
      ((v - hi v 27) * d64 N.c0h + (v * d64 N.c0l + lo)) (Y / L) := by
  have hL0 : 0 < L := by linarith only [hL1]
  unfold lfC0OK at hN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hN
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨d3, d4⟩, hg1⟩, hg2⟩, hg3⟩, hn⟩, hcl⟩, hc0⟩, hc1⟩ := hN
  obtain ⟨fc, vc⟩ := of_decodes d3
  obtain ⟨fl, vl⟩ := of_decodes d4
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hcl := cast hcl; replace hc0 := cast hc0; replace hc1 := cast hc1; replace hg3 := cast hg3
  have hc := lfNear_spec hn hL (a := -1) ⟨by push_cast; exact le_rfl, by push_cast; exact le_rfl⟩
  push_cast at hcl hc0 hc1 hc hg3
  rw [← sub_eq_add_neg] at hc
  obtain ⟨n, hn⟩ := int_of_den hg1
  have hlog := h.hlog
  have hv := h.hv
  have fv := h.fv
  have flo := h.flo
  have big : ∀ {x : ℝ}, |x| ≤ 4 → |x| ≤ 2 ^ 64 := fun h => h.trans (by norm_num)
  have hlo1 : |val lo| ≤ 1 := by
    rcases h.hs with ⟨-, l0, -⟩ | ⟨-, l1, -⟩
    · rw [l0]; norm_num
    · linarith only [l1, h.hsb]
  -- the split
  obtain ⟨fh, ⟨M, e, hM, hMb, he⟩, hlg, hl, hh⟩ := hi_spec fv (h.v0.imp_right fun h => by
    refine le_trans ?_ h
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) 27 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num, one_div_mul_eq_div] at hl
  set vh := hi v 27
  have hc0' : |val (d64 N.c0h)| ≤ 3 / 2 := by
    rw [vc, abs_of_nonneg (by linarith only [hc0])]; exact hc1
  -- `t`, exact
  have b1 : |val vh * val (d64 N.c0h)| ≤ 1 := by
    rw [abs_mul]
    have := mul_le_mul (hh.trans hv) hc0' (abs_nonneg _) (by norm_num); linarith only [this]
  have g1 : OnGrid (val vh * val (d64 N.c0h)) := by
    rw [vc, hM, hn, show (M : ℝ) * 2 ^ e * (n * 2 ^ (-(g : ℤ))) =
      ((M * n : ℤ) : ℝ) * (2 ^ e * 2 ^ (-(g : ℤ))) by push_cast; ring, ← zpow_add₀ (by norm_num)]
    refine onGrid_of_int _ _ ?_ (by push_cast at he; omega)
    have hn0 : (c0h : ℝ) * 2 ^ g = n := by
      rw [hn, zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    have hn1 : (n : ℝ) ≤ 2 ^ 26 := by rw [← hn0]; exact hg3
    have hn2 : (0 : ℝ) ≤ n := by rw [← hn0]; exact mul_nonneg (by linarith only [hc0]) (by positivity)
    have hn3 : |n| ≤ 2 ^ 26 := by
      rw [abs_of_nonneg (by exact_mod_cast hn2)]; exact_mod_cast hn1
    rw [abs_mul]
    calc |M| * |n| ≤ (2 ^ 26 - 1) * 2 ^ 26 :=
          mul_le_mul (by have : |M| < 2 ^ 26 := by simpa using hMb
                         omega) hn3 (abs_nonneg _) (by norm_num)
      _ < 2 ^ 53 := by norm_num
  obtain ⟨ft, vt⟩ := mul_ok fh fc (big (by linarith only [b1]))
  rw [roundAt_of_onGrid g1] at vt
  -- the rest
  obtain ⟨fd, vd⟩ := sub_ok fv fh (big (hl.trans (by linarith only [hv])))
  rw [roundAt_of_onGrid hlg] at vd
  have bd : |val v - val vh| ≤ 1 := hl.trans (by linarith only [hv])
  have b2 : |(val v - val vh) * val (d64 N.c0h)| ≤ 3 / 2 := by
    rw [abs_mul]
    have := mul_le_mul bd hc0' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨f1, v1⟩ := mul_ok fd fc (big (by rw [vd]; linarith only [b2]))
  rw [vd] at v1
  have r1 : Rnd (val ((v - vh) * d64 N.c0h)) ((val v - val vh) * val (d64 N.c0h)) := by
    rw [Rnd, v1]; exact rn_err _
  have b3 : |val v * val (d64 N.c0l)| ≤ 1 := by
    rw [abs_mul, vl]
    have := mul_le_mul hv hcl (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨f2, v2⟩ := mul_ok fv fl (big (by linarith only [b3]))
  have r2 : Rnd (val (v * d64 N.c0l)) (val v * val (d64 N.c0l)) := by rw [Rnd, v2]; exact rn_err _
  have b4 : |val (v * d64 N.c0l) + val lo| ≤ 9 / 4 := by
    have := abs_add_le (val (v * d64 N.c0l)) (val lo)
    linarith only [this, (r2.abs_le b3).2, hlo1]
  obtain ⟨f3, v3⟩ := add_ok f2 flo (big (by linarith only [b4]))
  have r3 : Rnd (val (v * d64 N.c0l + lo)) (val (v * d64 N.c0l) + val lo) := by
    rw [Rnd, v3]; exact rn_err _
  obtain ⟨fa, va⟩ := add_ok f1 f3 (big (by
    have := abs_add_le (val ((v - vh) * d64 N.c0h)) (val (v * d64 N.c0l + lo))
    linarith only [this, (r1.abs_le b2).2, (r3.abs_le b4).2]))
  have ra : Rnd (val ((v - vh) * d64 N.c0h + (v * d64 N.c0l + lo)))
      (val ((v - vh) * d64 N.c0h) + val (v * d64 N.c0l + lo)) := by rw [Rnd, va]; exact rn_err _
  rw [vc] at r1 vt
  rw [vl] at r2
  obtain ⟨c1, c2, c3, c4, c5⟩ := lg_restN hL1 hL2 hc hcl hc0 hc1 hl vt r1 r2 r3 ra
  set t := vh * d64 N.c0h
  set a := (v - vh) * d64 N.c0h + (v * d64 N.c0l + lo)
  have htb : |val t| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hL1 (abs_nonneg (val t)); linarith only [this, c3, hv]
  have ht0 : val t = 0 ∨ 1 / 2 ^ 100 ≤ |val t| := by
    rcases h.v0 with h0 | h0
    · left
      rw [h0, abs_zero] at hh
      rw [vt, abs_nonpos_iff.1 hh, zero_mul]
    · right; linarith only [c4, h0]
  have hYe : ∀ s t a l : ℝ, s + t + a + lfG L (val v) - Y / L =
      (t + a - (val v / L + l)) + ((s + l) * L - c) / L := by
    intro s t a l; rw [hlog, lfG]; field_simp; ring
  rcases h.hs with ⟨s0, l0, hk, hv0⟩ | ⟨s1, l1, e1⟩
  · have hv1 : 1 / 2 ^ 53 ≤ |val v| := by
      refine hv0.resolve_left fun h0 => hY0 ?_
      rw [hlog, hk, h0]; simp
    rw [l0, abs_zero] at c1 c2
    refine ⟨fv, h.fs, ft, fa, hv, h.hsg, h.hsb, htb, ht0, ?_, ?_, ?_, lfFront_hvM hv (.inl ?_)⟩
    · rw [s0, zero_add]; linarith only [c4, hv1]
    · rw [s0, zero_add]
      have : |val a| * L ≤ |val t| / 2 ^ 22 * L := by
        linarith only [c1, c5, hv1]
      exact le_of_mul_le_mul_right this hL0
    · rw [hYe _ _ _ 0, s0, hk, zero_add]
      simp only [zero_add, add_zero, zero_mul, sub_zero, zero_div] at c2 ⊢
      linarith only [c2, c4, hv1]
    · rw [s0, zero_add]
      have := mul_le_mul c4 hL1 (by norm_num) (abs_nonneg _)
      linarith only [this, abs_nonneg (val v)]
  · obtain ⟨hM, ha, hE⟩ := lg_farN hL1 hL2 hv s1 l1 e1 c1 c2 c3
    have hs2 : 32 / 10000 ≤ |val s| := by
      have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg (val s)); linarith only [this, s1]
    refine ⟨fv, h.fs, ft, fa, hv, h.hsg, h.hsb, htb, ht0, by linarith only [hM, hs2], ha,
      by rw [hYe _ _ _ (val lo)]; exact hE, lfFront_hvM hv (.inr ?_)⟩
    have := mul_le_mul_of_nonneg_right hM hL0.le
    linarith only [this, s1]

end Mathri.Log.LFN
