/-
What the directed modes of the binary64 `k0`, `k1`, `k0e` and `k1e` use next to 0: `log x + c` for small `x` (`lnG_spec`), `1/x`
never above it (`rcpM_spec`), and `1/x` with its residual (`rcpF_spec`).
-/
module

public import Mathri.Special.BesselK.F64.AnyMode.Fn
import Mathri.Special.BesselI.F64.PairM
import Mathri.Log.F64.AnyMode.Err
import Mathri.Log.F64.Spec
import Mathri.Log2.F64.Spec
import Mathri.Real.Log2
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.EFT
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.BesselK.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.Asinh Mathri.Special.BesselI.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.Special.Expint.F64 (wOne)

set_option exponentiation.threshold 2000

/-! ## The logarithm -/

/-- `rh + d`, `d = RM(A + RM(t + c))`, against `T`, from `ln_sumGM`'s bounds on `rh + A + t` against `ℓ`. -/
private theorem ln_real {ℓ c T rh A t m d : ℝ}
    (s1 : |rh + A + t - ℓ| ≤ (11 / 10 * (9 / 2 ^ 58) + 1 / 2 ^ 80 +
      145 / 100 * (3 / 2 * (1 / 256) + 1 / 2 ^ 30) / 2 ^ 55 + 1 / 2 ^ 100) * |ℓ|)
    (s2 : |A| ≤ 101 / 100 * (3 / 2 * (1 / 256) + 1 / 2 ^ 30) * |ℓ|) (s3 : |t| ≤ 1 / 2 ^ 50 * |ℓ|)
    (hc : |c| ≤ 1 / 8) (hℓ : 21 ≤ |ℓ|)
    (hm : |m - (t + c)| ≤ 1 / 2 ^ 52 * |t + c| + 1 / 2 ^ 1000)
    (hd : |d - (A + m)| ≤ 1 / 2 ^ 52 * |A + m| + 1 / 2 ^ 1000)
    (hT : |ℓ + c - T| ≤ 1 / 2 ^ 56) :
    |rh + d - T| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |T| ∧ |d| ≤ |rh| / 4 ∧ |ℓ| / 2 ≤ |rh| ∧ |rh| ≤ 2 * |ℓ| ∧ |ℓ| / 2 ≤ |T| := by
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  generalize (1 : ℝ) / 2 ^ 1000 = η at *
  have htc := abs_add_le t c
  have bm : |m - (t + c)| ≤ 1 / 2 ^ 52 * (|t| + |c|) + η := by
    have := mul_le_mul_of_nonneg_left htc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hm, this]
  have bAm : |A + m| ≤ |A| + (|t| + |c|) + (1 / 2 ^ 52 * (|t| + |c|) + η) := by
    have k1 := abs_add_le A m
    have k2 : |m| ≤ |t + c| + |m - (t + c)| := by
      have := abs_add_le (t + c) (m - (t + c)); rwa [add_sub_cancel] at this
    linarith only [k1, k2, htc, bm]
  have bd : |d - (A + m)| ≤ 1 / 2 ^ 52 * (|A| + (|t| + |c|) + (1 / 2 ^ 52 * (|t| + |c|) + η)) + η := by
    have := mul_le_mul_of_nonneg_left bAm (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hd, this]
  have e : rh + d - (ℓ + c) = (rh + A + t - ℓ) + (m - (t + c)) + (d - (A + m)) := by ring
  have h3 := abs_add_three (rh + A + t - ℓ) (m - (t + c)) (d - (A + m))
  rw [← e] at h3
  have hA0 := abs_nonneg A
  have ht0 := abs_nonneg t
  have hc0 := abs_nonneg c
  have E1 : |rh + d - (ℓ + c)| ≤ 12 / 2 ^ 58 * |ℓ| := by
    norm_num at h3 s1 s2 s3 bm bd hℓ hc tiny ⊢
    linarith only [h3, s1, s2, s3, hc, hℓ, bm, bd, hA0, ht0, hc0, tiny]
  have k1 : |ℓ| ≤ |ℓ + c - T| + |T| + |c| := by
    have := abs_add_three (ℓ + c - T) T (-c)
    rw [abs_neg, show ℓ + c - T + T + -c = ℓ by ring] at this; exact this
  have hT0 := abs_nonneg T
  have hX : |ℓ| ≤ 101 / 100 * |T| := by norm_num at hT; linarith only [k1, hT, hc, hT0, hℓ]
  have E2 : |rh + d - T| ≤ |rh + d - (ℓ + c)| + |ℓ + c - T| := by
    have := abs_add_le (rh + d - (ℓ + c)) (ℓ + c - T)
    rwa [show rh + d - (ℓ + c) + (ℓ + c - T) = rh + d - T by ring] at this
  have hd1 : |d| ≤ 2 / 100 * |ℓ| := by
    have := abs_sub_abs_le_abs_sub d (A + m)
    norm_num at this bd bAm s2 s3 hc hℓ tiny ⊢
    linarith only [this, bd, bAm, s2, s3, hc, hℓ, hA0, ht0, hc0, tiny]
  have E3 : |rh + d - ℓ| ≤ |rh + d - (ℓ + c)| + |c| := by
    have := abs_add_le (rh + d - (ℓ + c)) c
    rwa [show rh + d - (ℓ + c) + c = rh + d - ℓ by ring] at this
  have hrh : |ℓ| - |rh| ≤ |rh + d - ℓ| + |d| := by
    have k1 := abs_sub_abs_le_abs_sub ℓ rh
    rw [show ℓ - rh = -(rh + d - ℓ) + d by ring] at k1
    have k2 := abs_add_le (-(rh + d - ℓ)) d
    rw [abs_neg] at k2
    linarith only [k1, k2]
  have hrh2 : |rh| - |ℓ| ≤ |rh + d - ℓ| + |d| := by
    have a := abs_sub_abs_le_abs_sub rh ℓ
    rw [show rh - ℓ = (rh + d - ℓ) - d by ring] at a
    have b := abs_sub (rh + d - ℓ) d
    linarith only [a, b]
  norm_num at E1 hT ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [E2, E1, hT, hX, hT0, hℓ]
  · linarith only [hd1, hrh, E3, E1, hc, hℓ]
  · linarith only [hrh, E3, E1, hc, hd1, hℓ]
  · linarith only [hrh2, E3, E1, hc, hd1, hℓ]
  · linarith only [hX, hℓ]

private theorem two_eta' : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num

set_option maxRecDepth 8000 in
/-- **`log x + c`** for `2^-1022 ≤ x ≤ 2^-31` and `|c| ≤ 1/8`, faithful in a directed mode. -/
theorem lnG_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x c : Binary64} (fx : Fin64 x) (h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x)
    (h1 : val x ≤ 1 / 2 ^ 31) (fc : Fin64 c) (hc : |val c| ≤ 1 / 8) {T : ℝ} (hT : |Real.log (val x) + val c - T| ≤ 1 / 2 ^ 56) :
    Fin64 (lnAddM m W x c) ∧ |val (lnAddM m W x c) - T| ≤ ulp T := by
  obtain ⟨fH, -, hLn, hLL, hLH1, hLH2⟩ := lnw64_spec
  obtain ⟨fa, va⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  have hpos : 0 < val x := (two_zpow_pos _).trans_le h0
  obtain ⟨g1, g2, e1, e2, -⟩ := l2mKerB_spec m (by norm_num) (by norm_num) (l2mBody_ok m hI hP)
    hI.tab htab2 fx h0 fa (A := 1024) (by rw [va]; norm_num) (Or.inl rfl)
  push_cast at e1 e2
  rw [show Real.logb 2 (val x) + 1024 - 1024 = Real.logb 2 (val x) by ring] at e1 e2
  have hℓ : Real.log (val x) = Real.logb 2 (val x) * Real.log 2 := Mathri.Real.log_eq_logb2 _
  have hy1 := abs_logb2_le64 fx hpos
  have hl2 := Mathri.Real.log2_lt
  have hl1 := Mathri.Real.log2_gt
  have hn : Real.log (val x) ≤ -21 := by
    have := Real.log_le_log hpos h1
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow] at this
    push_cast at this; linarith only [this, hl1]
  set y := Real.logb 2 (val x) with hyd
  set h := (l2mKerB m (l2mBody m W) W x (d64 w1024)).1
  set l := (l2mKerB m (l2mBody m W) W x (d64 w1024)).2
  have hyn : y ≤ -21 := by
    by_contra hc'
    have := mul_lt_mul_of_pos_right (not_le.1 hc') Mathri.Real.log2_pos
    rw [hℓ] at hn
    linarith only [this, hn, hl2]
  have hy : 21 ≤ |y| := by rw [abs_of_nonpos (by linarith only [hyn])]; linarith only [hyn]
  have hKy : (11 / 10 * (9 / 2 ^ 58) + 1 / 2 ^ 80) * |y| ≤ 1 / 2 ^ 50 * |y| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg y)
  have hLy : (3 / 2 * (1 / 256) + 1 / 2 ^ 30) * |y| ≤ 1 / 128 * |y| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg y)
  have hH1 : |val h| ≤ 1100 := by
    have k1 := abs_sub (val h + val l - y) (val l - y)
    rw [show val h + val l - y - (val l - y) = val h by ring] at k1
    have k2 := abs_sub (val l) y
    linarith only [k1, k2, e1, e2, hy1, hKy, hLy, abs_nonneg y]
  have hH0 : 1 / 2 ^ 56 ≤ |val h| := by
    have k1 := abs_sub_abs_le_abs_sub y (val h)
    have k2 : |y - val h| ≤ |val h + val l - y| + |val l| := by
      have := abs_add_le (-(val h + val l - y)) (val l)
      rw [abs_neg, show -(val h + val l - y) + val l = y - val h by ring] at this; exact this
    have p : (1 : ℝ) / 2 ^ 56 ≤ 1 := by norm_num
    linarith only [k1, k2, e1, e2, hy, hKy, hLy, p]
  obtain ⟨f1, f2, er, e1', he, et⟩ := lnHeadM_spec m g1 hH1 hH0
  have hLH : |val (d64 wLnH)| ≤ 7 / 10 := by rw [abs_le]; constructor <;> linarith only [hLH1, hLH2]
  obtain ⟨s1, s2, s3⟩ := ln_sumGM Mathri.Real.log2_gt (by norm_num) (by norm_num) (by norm_num) e1
    e2 hLn hLL hLH he er et (le_trans (by norm_num) hy) (by positivity) two_eta'
  rw [← hℓ] at s1 s2 s3
  set ℓ := Real.log (val x)
  have hℓ0 : 21 ≤ |ℓ| := by rw [abs_of_nonpos (by linarith only [hn])]; linarith only [hn]
  have hℓ1 : |ℓ| ≤ 750 := by
    rw [hℓ, abs_mul, abs_of_pos Mathri.Real.log2_pos]
    have := mul_le_mul hy1 hl2.le Mathri.Real.log2_pos.le (by norm_num)
    linarith only [this]
  set t := val (lnHeadM m h).2
  have htc : |t + val c| ≤ 1 := by
    have := abs_add_le t (val c)
    norm_num at s3; linarith only [this, s3, hc, hℓ1]
  obtain ⟨fM, eM⟩ := addM_err m f2 fc (htc.trans (by norm_num))
  have u2 : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  rw [u2] at eM
  set M := val (ExecFloat.Binary.add (lnHeadM m h).2 c m)
  have hAM : |val l * val (d64 wLnH) + M| ≤ 8 := by
    have k1 := abs_add_le (val l * val (d64 wLnH)) M
    have k2 : |M| ≤ |t + val c| + |M - (t + val c)| := by
      have := abs_add_le (t + val c) (M - (t + val c)); rwa [add_sub_cancel] at this
    have k3 : (1 : ℝ) / 2 ^ 52 * |t + val c| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left htc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
      refine this.trans (by norm_num)
    have k4 : (2 : ℝ) * η ≤ 1 := by norm_num
    have k5 : 101 / 100 * (3 / 2 * (1 / 256) + 1 / 2 ^ 30) * |ℓ| ≤ 5 := by
      have := mul_le_mul_of_nonneg_left hℓ1 (by norm_num : (0 : ℝ) ≤ 101 / 100 * (3 / 2 * (1 / 256) + 1 / 2 ^ 30))
      refine this.trans (by norm_num)
    linarith only [k1, k2, k3, k4, k5, s2, htc, eM]
  obtain ⟨fd, vd⟩ := fmaM_val m g2 fH fM (hAM.trans (by norm_num))
  have ed := roundAtM_err m (val l * val (d64 wLnH) + M)
  rw [← vd, u2] at ed
  obtain ⟨r1, r2, r3, r4, r5⟩ := ln_real s1 s2 s3 hc hℓ0 (eM.trans (by linarith only [two_eta']))
    (ed.trans (by linarith only [two_eta'])) hT
  have hdef : lnAddM m W x c = fixDD m (lnHeadM m h).1 (ExecFloat.Binary.fma l (d64 wLnH) (ExecFloat.Binary.add (lnHeadM m h).2 c m) m) := rfl
  rw [hdef]
  have q1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 := by norm_num
  have q2 : (1500 : ℝ) ≤ 2 ^ (1000 : ℤ) := by norm_num
  exact fixDD_faithful hm f1 fd (le_trans q1 (by linarith only [hℓ0, r3])) (le_trans r4 (by linarith only [hℓ1, q2])) r2
    (le_trans q1 (by linarith only [hℓ0, r5])) r1

/-! ## The reciprocal -/

private theorem kHf : Fin64 (d64 wHf) ∧ val (d64 wHf) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHf) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wHf) = _ from v]; push_cast; norm_num⟩
private theorem k3h : Fin64 (d64 w3h) ∧ val (d64 w3h) = 3 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := w3h) (q := 3 / 2) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 w3h) = _ from v]; push_cast; norm_num⟩
private theorem kM1 : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wM1) (q := -1) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wM1) = _ from v]; push_cast; norm_num⟩
private theorem k1' : Fin64 (d64 wOne) ∧ val (d64 wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wOne) = _ from v]; push_cast; norm_num⟩

/-- On which side a directed rounding of a positive number is. -/
private theorem side {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {z : ℝ} (hz : 0 ≤ z) :
    (m = .up ∧ z ≤ Model.roundAt fmt z m) ∨ (m ≠ .up ∧ Model.roundAt fmt z m ≤ z) := by
  rcases hm with rfl | rfl | rfl
  · exact .inr ⟨by decide, (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1⟩
  · exact .inl ⟨rfl, (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1⟩
  · exact .inr ⟨by decide, ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1 hz).2.1⟩

private theorem roundAtM_ulp (m : Mode) (v : ℝ) : |Model.roundAt fmt v m - v| ≤ ulp v := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ v

/-- `3/2 - (1/2 + X)`. -/
private theorem one_sub {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {X : Binary64} (fX : Fin64 X) (X0 : 0 < val X)
    (X1 : val X ≤ 1 / 2 ^ 60) :
    Fin64 (ExecFloat.Binary.sub (d64 w3h) (ExecFloat.Binary.add (d64 wHf) X m) m) ∧
      val (ExecFloat.Binary.sub (d64 w3h) (ExecFloat.Binary.add (d64 wHf) X m) m) = if m = .up then 1 - 1 / 2 ^ 53 else 1 := by
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have gh : OnGrid ((1 : ℝ) / 2) := by have := onGrid_val kHf.1; rwa [kHf.2] at this
  have gh1 : OnGrid ((1 : ℝ) / 2 + 1 / 2 ^ 53) := by
    have := onGrid_of_int 4503599627370497 (-53) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have g1 : OnGrid ((1 : ℝ) - 1 / 2 ^ 53) := by
    have := onGrid_of_int 9007199254740991 (-53) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have x53 : val X < 1 / 2 ^ 53 := lt_of_le_of_lt X1 (by norm_num)
  have l53 : (1 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
  obtain ⟨fa, va⟩ := addM_spec m kHf.1 fX (by rw [kHf.2, abs_of_pos (by linarith only [X0])]; linarith only [x53, l53, big])
  rw [kHf.2] at va
  have b := roundAtM_between m gh gh1 (by linarith only [X0] : (1 : ℝ) / 2 ≤ 1 / 2 + val X) (by linarith only [x53])
  have s := side hm (by linarith only [X0] : (0 : ℝ) ≤ 1 / 2 + val X)
  rw [← va] at b s
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val fa) (-1) (by rw [abs_of_nonneg (by linarith only [b.1])]; refine le_trans (le_of_eq (by norm_num)) b.1)
  have eN : ∀ k : ℤ, ((k : ℤ) : ℝ) * 2 ^ ((-1 : ℤ) - 52) = k / 2 ^ 53 := fun k => by norm_num; ring
  rw [eN] at hN
  have N0 : 4503599627370496 ≤ N := by
    have : (4503599627370496 : ℝ) ≤ N := by have := b.1; rw [hN, le_div_iff₀ (by positivity)] at this; norm_num at this ⊢; linarith only [this]
    exact_mod_cast this
  have N1 : N ≤ 4503599627370497 := by
    have : (N : ℝ) ≤ 4503599627370497 := by have := b.2; rw [hN, div_le_iff₀ (by positivity)] at this; norm_num at this ⊢; linarith only [this]
    exact_mod_cast this
  have va' : val (ExecFloat.Binary.add (d64 wHf) X m) = if m = .up then 1 / 2 + 1 / 2 ^ 53 else 1 / 2 := by
    rcases s with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [ite_eq_left h]
      have : N ≠ 4503599627370496 := fun e => by rw [hN, e] at h'; norm_num at h'; linarith only [h', X0]
      rw [hN, show N = 4503599627370497 by omega]; norm_num
    · rw [ite_eq_right h]
      have : N ≠ 4503599627370497 := fun e => by rw [hN, e] at h'; norm_num at h' x53; linarith only [h', x53]
      rw [hN, show N = 4503599627370496 by omega]; norm_num
  have d : val (d64 w3h) - val (ExecFloat.Binary.add (d64 wHf) X m) = if m = .up then 1 - 1 / 2 ^ 53 else 1 := by
    rw [k3h.2, va']; split_ifs <;> ring
  obtain ⟨f, v⟩ := subM_exact m k3h.1 fa (by
      rw [d]; refine le_trans ?_ big
      split_ifs
      · rw [abs_of_nonneg (by norm_num)]; norm_num
      · norm_num) (by rw [d]; split_ifs; exacts [g1, by simpa using onGrid_int 1 (by norm_num)])
  exact ⟨f, v.trans d⟩

/-- **`1/x`, never above it**, for a value within 1 below it. -/
theorem rcpM_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {X : Binary64} (fX : Fin64 X) (h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X)
    (h1 : val X ≤ 1 / 2 ^ 60) {v : ℝ} (v0 : 1 / val X - 1 ≤ v) (v1 : v ≤ 1 / val X) : Fin64 (rcpM m X) ∧ |val (rcpM m X) - v| ≤ ulp v := by
  have X0 : 0 < val X := (two_zpow_pos _).trans_le h0
  obtain ⟨fc, vc⟩ := one_sub hm fX X0 h1
  have z0 : 2 ^ 60 ≤ 1 / val X := by
    rw [le_div_iff₀ X0]; have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ 60)
    refine this.trans (by norm_num)
  have z1 : 1 / val X ≤ 2 ^ (1022 : ℤ) := by
    rw [zpow_neg] at h0
    rw [div_le_iff₀ X0]
    have := mul_le_mul_of_nonneg_left h0 (two_zpow_pos 1022).le
    rwa [mul_inv_cancel₀ (two_zpow_pos 1022).ne'] at this
  have big : (2 : ℝ) ^ (1022 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have c0 : 0 ≤ val (ExecFloat.Binary.sub (d64 w3h) (ExecFloat.Binary.add (d64 wHf) X m) m) ∧
      val (ExecFloat.Binary.sub (d64 w3h) (ExecFloat.Binary.add (d64 wHf) X m) m) ≤ 1 := by rw [vc]; split_ifs <;> norm_num
  have eq : ∀ c : ℝ, c / val X = c * (1 / val X) := fun c => by ring
  obtain ⟨f, e⟩ := divM_spec m fc fX X0.ne' (by
    rw [eq, abs_of_nonneg (mul_nonneg c0.1 (by linarith only [z0]))]
    have := mul_le_mul_of_nonneg_right c0.2 (by linarith only [z0] : (0 : ℝ) ≤ 1 / val X)
    rw [one_mul] at this
    exact this.trans (z1.trans big))
  refine ⟨f, ?_⟩
  rw [show val (rcpM m X) = _ from e, vc, eq]
  clear e f c0 vc fc eq
  have ug := ulp_ge v
  have V0 : 0 < v := by linarith only [v0, z0, (by norm_num : (1 : ℝ) < 2 ^ 60)]
  rw [abs_of_pos V0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at ug
  have rv := abs_le.1 (roundAtM_ulp m v)
  generalize 1 / val X = z at *
  have gr := onGrid_roundAtM m
  by_cases hu : m = .up
  · rw [ite_eq_left hu]
    have le : (1 - 1 / 2 ^ 53) * z ≤ v := by norm_num at z0 ⊢; linarith only [v0, z0]
    have a := Model.roundAt_mono fmt le m
    have b := (side hm (by linarith only [v0, z0, V0, mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 53) (le_trans (by positivity) z0)] : 0 ≤ (1 - 1 / 2 ^ 53) * z)).resolve_right fun h => h.1 hu
    rw [abs_le]; constructor
    · norm_num at ug b ⊢; linarith only [ug, b.2, v1]
    · linarith only [a, rv.2]
  · rw [ite_eq_right hu, one_mul]
    have a := Model.roundAt_mono fmt v1 m
    have b := ((side hm (by linarith only [V0, v1] : 0 ≤ z)).resolve_left fun h => hu h.1).2
    have U1 : 1 ≤ ulp v := by norm_num at ug z0; linarith only [ug, z0, v0]
    rw [abs_le]; constructor <;> linarith only [a, b, rv.1, U1, v0]

/-- `1/x` and its residual. -/
private theorem rcp_real {X z q r l η : ℝ} (hz : z * X = 1) (z0 : 2 ^ 60 ≤ z) (z1 : z ≤ 2 ^ 980) (hη : η ≤ 1 / 2 ^ 1000) (η0 : 0 ≤ η)
    (hq : |q - z| ≤ |z| / 2 ^ 52 + η) (hr : |r - (q * X - 1)| ≤ |q * X - 1| / 2 ^ 52 + η) (hl : |l + r * q| ≤ |r * q| / 2 ^ 52 + η) :
    |q + l - z| ≤ 1 / 2 ^ 70 * z ∧ |l| ≤ 1 / 2 ^ 49 * z ∧ |q - z| ≤ 1 / 2 ^ 50 * z := by
  have Z0 : 0 < z := lt_of_lt_of_le (by positivity) z0
  have eηz : η * z ≤ 1 / 2 ^ 20 := by
    refine (mul_le_mul hη z1 Z0.le (by positivity)).trans (le_of_eq ?_)
    rw [show (1000 : ℕ) = 20 + 980 by norm_num, pow_add]; field_simp
  have η1 : η ≤ 1 / 2 ^ 100 := hη.trans (one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num))
  rw [abs_of_pos Z0] at hq
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = q * X - 1 := ⟨_, rfl⟩
  have eq : q = z * (1 + δ) := by rw [hδ]; linear_combination (-q) * hz
  rw [← hδ] at hr
  have d1 : |δ| ≤ 1 / 2 ^ 51 := by
    have e : q - z = z * δ := by rw [eq]; ring
    rw [e, abs_mul, abs_of_pos Z0] at hq
    have : z * |δ| ≤ z * (1 / 2 ^ 51) := by norm_num at hq η1 z0 ⊢; linarith only [hq, η1, z0]
    exact le_of_mul_le_mul_left this Z0
  have q1 : |q| ≤ 2 * z := by
    have := abs_le.1 d1
    rw [eq, abs_mul, abs_of_pos Z0, mul_comm 2 z]
    refine mul_le_mul_of_nonneg_left ?_ Z0.le
    norm_num at this; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have r1 : |r - δ| ≤ 1 / 2 ^ 103 + η := by
    have := div_le_div_of_nonneg_right d1 (by positivity : (0 : ℝ) ≤ 2 ^ 52); norm_num at this hr ⊢; linarith only [this, hr]
  have r2 : |r| ≤ 1 / 2 ^ 51 + (1 / 2 ^ 103 + η) := by
    have := abs_add_le δ (r - δ); rw [add_sub_cancel] at this; linarith only [this, d1, r1]
  have rq : |r * q| ≤ (1 / 2 ^ 51 + (1 / 2 ^ 103 + η)) * (2 * z) := by rw [abs_mul]; exact mul_le_mul r2 q1 (abs_nonneg _) (by positivity)
  have l1 : |l + r * q| ≤ (1 / 2 ^ 51 + (1 / 2 ^ 103 + η)) * (2 * z) / 2 ^ 52 + η := hl.trans (by
    have := div_le_div_of_nonneg_right rq (by positivity : (0 : ℝ) ≤ 2 ^ 52); linarith only [this])
  have p1 : |δ * δ * z| ≤ 1 / 2 ^ 51 * (1 / 2 ^ 51) * z := by
    rw [abs_mul, abs_mul, abs_of_pos Z0]; exact mul_le_mul_of_nonneg_right (mul_le_mul d1 d1 (abs_nonneg _) (by positivity)) Z0.le
  have p2 : |(r - δ) * q| ≤ (1 / 2 ^ 103 + η) * (2 * z) := by rw [abs_mul]; exact mul_le_mul r1 q1 (abs_nonneg _) (by positivity)
  have e : q + l - z = -(δ * δ * z) + -((r - δ) * q) + (l + r * q) := by rw [eq]; ring
  have t := abs_add_three (-(δ * δ * z)) (-((r - δ) * q)) (l + r * q)
  rw [← e, abs_neg, abs_neg] at t
  have l2 : |l| ≤ |l + r * q| + |r * q| := by have := abs_sub (l + r * q) (r * q); rwa [add_sub_cancel_right] at this
  refine ⟨?_, ?_, ?_⟩
  · norm_num at t p1 p2 l1 eηz z0 η1 ⊢; linarith only [t, p1, p2, l1, eηz, z0, η1]
  · generalize |r * q| = Y at *
    norm_num at l2 rq l1 eηz z0 η1 ⊢; linarith only [l2, rq, l1, eηz, z0, η1]
  · norm_num at hq η1 z0 ⊢; linarith only [hq, η1, z0]

/-- **`1/x` with its residual**, faithful for a value within 1 of `1/x`. -/
theorem rcpF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {X : Binary64} (fX : Fin64 X) (h0 : (2 : ℝ) ^ (-980 : ℤ) ≤ val X)
    (h1 : val X ≤ 1 / 2 ^ 60) {v : ℝ} (hv : |1 / val X - v| ≤ 1) : Fin64 (rcpF m X) ∧ |val (rcpF m X) - v| ≤ ulp v := by
  have X0 : 0 < val X := (two_zpow_pos _).trans_le h0
  have z0 : 2 ^ 60 ≤ 1 / val X := by
    rw [le_div_iff₀ X0]; have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ 60)
    refine this.trans (by norm_num)
  have z1 : 1 / val X ≤ 2 ^ 980 := by
    rw [zpow_neg] at h0
    rw [div_le_iff₀ X0]
    have := mul_le_mul_of_nonneg_left h0 (two_zpow_pos 980).le
    rw [mul_inv_cancel₀ (two_zpow_pos 980).ne'] at this
    exact_mod_cast this
  have Z0 : 0 < 1 / val X := by positivity
  have hz : 1 / val X * val X = 1 := by field_simp
  have u2 : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have two : (2 : ℝ) ^ 980 ≤ 2 ^ (1023 : ℤ) := by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have P981 : (2 : ℝ) * 2 ^ 980 ≤ 2 ^ 1000 := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have one : (4 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fq, eq⟩ := divM_err (m := m) k1'.1 fX X0.ne' (by rw [k1'.2, abs_of_pos Z0]; exact z1.trans two)
  rw [k1'.2, u2] at eq
  have eq' := eq.trans (show 1 / 2 ^ 52 * |1 / val X| + 2 * η ≤ |1 / val X| / 2 ^ 52 + 1 / 2 ^ 1000 by linarith only [two_eta'])
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
  have e1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  unfold rcpF
  dsimp only
  set q := ExecFloat.Binary.div (d64 wOne) X m
  have q2 : |val q| ≤ 2 * (1 / val X) := by
    have := abs_le_of_sub eq'
    rw [abs_of_pos Z0] at this
    have n : (1 : ℝ) ≤ 1 / 4 * 2 ^ 60 := by norm_num
    norm_num at this z0 e1 n ⊢; linarith only [this, z0, e1, n]
  have qX : |val q * val X| ≤ 2 := by
    rw [abs_mul, abs_of_pos X0]
    have := mul_le_mul_of_nonneg_right q2 X0.le
    rwa [mul_assoc, hz, mul_one] at this
  have b1 : |val q * val X + val (d64 wM1)| ≤ 2 ^ 1000 := by
    rw [kM1.2]; have := abs_add_le (val q * val X) (-1); rw [abs_neg, abs_one] at this; linarith only [this, qX, one]
  obtain ⟨fr, er⟩ := opM_fma m fq fX kM1.1 b1
  rw [kM1.2, ← sub_eq_add_neg] at er
  set r := ExecFloat.Binary.fma q X (d64 wM1) m
  have r4 : |val r| ≤ 1 := by
    -- `q·X - 1` is small
    have e : val q * val X - 1 = (val q - 1 / val X) * val X := by rw [sub_mul, hz]
    have a : |val q * val X - 1| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 1000 * val X := by
      rw [e, abs_mul, abs_of_pos X0]
      have := mul_le_mul_of_nonneg_right eq' X0.le
      rw [abs_of_pos Z0, add_mul, div_mul_eq_mul_div, hz] at this; exact this
    have b := mul_le_mul e1 h1 X0.le zero_le_one
    have c := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 10 from one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)) X0.le
    have d := abs_le_of_sub er
    have t3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 10 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
    norm_num at a c d t3 h1 ⊢; linarith only [a, c, d, t3, h1]
  obtain ⟨fl, el⟩ := opM_mul m (neg_fin fr) fq (by
    rw [val_neg fr, abs_mul, abs_neg]
    have := mul_le_mul r4 q2 (abs_nonneg _) zero_le_one
    linarith only [this, z1, P981])
  rw [val_neg fr, neg_mul, sub_neg_eq_add, abs_neg] at el
  obtain ⟨k1, k2, k3⟩ := rcp_real hz z0 z1 le_rfl e0 eq' er el
  set l := ExecFloat.Binary.mul (-r) q m
  generalize 1 / val X = z at *
  have a3 := abs_le.1 k3
  have av := abs_le.1 hv
  have p0 : 99 / 100 * z ≤ val q := by norm_num at a3; linarith only [a3.1, Z0]
  have Q0 : 0 < val q := by linarith only [p0, Z0]
  have v0 : 99 / 100 * z ≤ v := by norm_num at z0; linarith only [av.2, z0]
  have V0 : 0 < v := by linarith only [v0, Z0]
  have t : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 * 2 ^ 60 := by norm_num
  have bd : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 := by norm_cast
  rw [abs_of_pos Q0] at q2
  have h60 : (1 : ℝ) / 2 * 2 ^ 60 ≤ 1 / 2 * z := mul_le_mul_of_nonneg_left z0 (by norm_num)
  have t' := t.trans h60
  refine fixDD_faithful hm fq fl ?_ ?_ ?_ ?_ ?_
  · rw [abs_of_pos Q0]; exact t'.trans (by linarith only [p0, Z0])
  · rw [abs_of_pos Q0, bd]; exact (q2.trans (mul_le_mul_of_nonneg_left z1 (by norm_num))).trans P981
  · rw [abs_of_pos Q0]; norm_num at k2; linarith only [k2, p0, Z0]
  · rw [abs_of_pos V0]; exact t'.trans (by linarith only [v0, Z0])
  · rw [abs_of_pos V0]
    have := abs_add_le (val q + val l - z) (z - v)
    rw [sub_add_sub_cancel] at this
    norm_num at k1 z0 ⊢; linarith only [this, k1, hv, z0, v0]

end Mathri.Special.BesselK.F64.AnyMode
