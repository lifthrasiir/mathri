/-
The logarithm of the fast paths of the binary64 powers (`Mathri.Pow.F64.Fs`): `sh + lo` is within
`3.5·2^-53·r² + 2^-80·|sh|` of `L`, and `r²` is at most `10/7·|lo|` but for a part of `|sh|`
(`fsLog_spec`). So the error is relative to `lo`, but for `2^-80·|sh|`.

`L` is any real that `s0 + ll + log2(1 + r)` stands for (`InL`): `log2 x` for `pow` (`inL_of_in`), and
for `rootn` and `compoundn` a logarithm with a correction of its own in `ll`, which may be off by
`0.75·2^-53·r²`.
-/
module

public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.CR.FastPoly
import Mathri.F64.Err
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Pow.F64.Dd (In)

set_option exponentiation.threshold 2000

/-- The operations before the last FMA. -/
def fsOps : List SL.Op := sl% [r, s0, ll] {
  (ph, pe) := r * 0x3ff71547652b82fe;
  f := fma(r, 0x3c7777d0ffda0d24, ll);
  (sh, b) := s0 + ph;
  a := pe + f;
  w := a + b;
  r2 := r * r;
  q1 := fma(r, 0x3fca61877a79616a, 0xbfcec71d56381d83);
  q2 := fma(r, 0x3fd2776c50edc88e, 0xbfd7154765297520);
  q3 := fma(r, 0x3fdec709dc3a03fe, 0xbfe71547652b82fe);
  q4 := fma(r2, q1, q2);
  q := fma(r2, q4, q3);
}

private theorem m0 (r s0 ll : Binary64) : (SL.run fsOps [ll, s0, r]).getD 0 (SL.word 0) = fsQ r (r * r) := rfl
private theorem m5 (r s0 ll : Binary64) : (SL.run fsOps [ll, s0, r]).getD 5 (SL.word 0) = r * r := rfl
private theorem m6 (r s0 ll : Binary64) : (SL.run fsOps [ll, s0, r]).getD 6 (SL.word 0) = fsW r s0 ll := rfl
private theorem m9 (r s0 ll : Binary64) : (SL.run fsOps [ll, s0, r]).getD 9 (SL.word 0) = fsSh r s0 := rfl

attribute [local irreducible] SL.run

private theorem cw (w : ℕ) (q : ℚ) (h : decodes w q = true) : val (SL.word w) = q := (of_decodes h).2

/-- The ideals: `sh + w` is the sum without the quadratic part. -/
private theorem ideal (xs : List Binary64) (ll s0 r : ℝ) :
    (SL.irun fsOps xs [ll, s0, r]).getD 0 0 = fQ r ∧ (SL.irun fsOps xs [ll, s0, r]).getD 5 0 = r * r ∧
      (SL.irun fsOps xs [ll, s0, r]).getD 9 0 + (SL.irun fsOps xs [ll, s0, r]).getD 6 0 =
        s0 + ll + r * (3248660424278399 / 2251799813685248 +
          1651415998432073 / 81129638414606681695789005144064) := by
  obtain ⟨ps, h⟩ := SL.irun_eq fsOps xs [ll, s0, r]
  rw [h]
  simp only [fsOps, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3ff71547652b82fe (3248660424278399 / 2251799813685248) (by decide +kernel),
    cw 0x3c7777d0ffda0d24 (1651415998432073 / 81129638414606681695789005144064) (by decide +kernel),
    cw 0xbfe71547652b82fe (-3248660424278399 / 4503599627370496) (by decide +kernel),
    cw 0x3fdec709dc3a03fe (4331547232371199 / 9007199254740992) (by decide +kernel),
    cw 0xbfd7154765297520 (-203041276513193 / 562949953421312) (by decide +kernel),
    cw 0x3fd2776c50edc88e (2598928339362887 / 9007199254740992) (by decide +kernel),
    cw 0xbfcec71d56381d83 (-8663178115816835 / 36028797018963968) (by decide +kernel),
    cw 0x3fca61877a79616a (3712791948865717 / 18014398509481984) (by decide +kernel)]
  unfold fQ
  push_cast
  exact ⟨by ring, trivial, by ring⟩

/-! ## The certificates -/

private def aR : SL.AV := ⟨2 ^ 256, 2 ^ 256, 0, 1, 120⟩
private def aZ : SL.AV := ⟨0, 0, 0, 0, 0⟩
private def aW : SL.AV := ⟨2 ^ 204, 0, 0, 1, 1074⟩
private def aS : SL.AV := ⟨1100 * 2 ^ 256, 1439 * 2 ^ 256 / 256000, 0, 0, 42⟩
private def aT : SL.AV := ⟨2 ^ 215, 0, 0, 0, 1074⟩
private def cfg : SL.Cfg := ⟨3 * 2 ^ 246, 61⟩

private theorem c0 : SL.chk cfg fsOps [aW, aZ, aR] 0 0 (3 * 2 ^ 254) 0 (2 ^ 203 + 2 ^ 197) = true := by
  decide +kernel
private theorem c5 : SL.chk cfg fsOps [aW, aZ, aR] 5 2 (2 ^ 256) 0 (2 ^ 203 + 2 ^ 190) = true := by
  decide +kernel
private theorem c6 : SL.chk cfg fsOps [aW, aZ, aR] 6 1 (2 ^ 206) 0 (2 ^ 157) = true := by decide +kernel
private theorem c9 : SL.chk cfg fsOps [aW, aZ, aR] 9 1 (145 * 2 ^ 256 / 100) (144 * 2 ^ 256 / 100) 0 =
    true := by decide +kernel
private theorem n0 : SL.chk cfg fsOps [aT, aS, aR] 0 0 (3 * 2 ^ 254) 0 (2 ^ 203 + 2 ^ 197) = true := by
  decide +kernel
private theorem n5 : SL.chk cfg fsOps [aT, aS, aR] 5 2 (2 ^ 256) 0 (2 ^ 203 + 2 ^ 190) = true := by
  decide +kernel
private theorem n6 : SL.chk cfg fsOps [aT, aS, aR] 6 0 (2 ^ 216) 0 (2 ^ 164) = true := by decide +kernel
private theorem n9 : SL.chk cfg fsOps [aT, aS, aR] 9 0 (1101 * 2 ^ 256) (2 ^ 246) 0 = true := by
  decide +kernel

/-! ## The error -/

/-- `s0 + ll + log2(1 + r)` stands for `L ≠ 0`: around `L = 0`, where `s0 = 0`, relatively to `r`. -/
structure InL (L : ℝ) (r s0 ll : Binary64) : Prop where
  fr : Fin64 r
  fs : Fin64 s0
  ft : Fin64 ll
  hr : |val r| ≤ 3 / 1024
  gr : ∃ n : ℤ, val r = n / 2 ^ 120
  r0 : val r = 0 ∨ 1 / 2 ^ 61 ≤ |val r|
  cs : (val s0 = 0 ∧ val r ≠ 0 ∧ |val ll| ≤ |val r| / 2 ^ 52 ∧
      |val ll + Real.logb 2 (1 + val r) - L| ≤ |val r| / 2 ^ 85 + 75 / 100 / 2 ^ 53 * val r ^ 2) ∨
    ((∃ n : ℤ, val s0 = n / 2 ^ 42) ∧ 1439 / 256000 ≤ |val s0| ∧ |val s0| ≤ 1100 ∧
      |val ll| ≤ 1 / 2 ^ 41 ∧
      |val s0 + val ll + Real.logb 2 (1 + val r) - L| ≤ 1 / 2 ^ 92 + 75 / 100 / 2 ^ 53 * val r ^ 2)

/-- The reduction of a normal `X ≠ 1`. -/
theorem inL_of_in {X : ℝ} (hX : Real.logb 2 X ≠ 0) {r s0 ll : Binary64} (H : In X r s0 ll) :
    InL (Real.logb 2 X) r s0 ll := by
  obtain ⟨fr, fs, ft, hr, ⟨n, hn⟩, cs⟩ := H
  have hq : 0 ≤ 75 / 100 / 2 ^ 53 * val r ^ 2 := by positivity
  refine ⟨fr, fs, ft, hr, ⟨n * 2 ^ 59, by rw [hn]; push_cast; field_simp; norm_num⟩, ?_, ?_⟩
  · rcases eq_or_ne n 0 with h | h
    · left; rw [hn, h]; simp
    · right
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      rw [hn, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 61)]
      exact div_le_div_of_nonneg_right h1 (by positivity)
  · rcases cs with ⟨z1, z2, e⟩ | ⟨g, b1, b2, b3, b4, -⟩
    · refine .inl ⟨z1, fun h => hX (by rw [e, h, add_zero, Real.logb_one]), ?_, ?_⟩
      · rw [z2, abs_zero]; positivity
      · rw [z2, e, zero_add, sub_self, abs_zero]; positivity
    · exact .inr ⟨g, b1, b2, b3.trans (by norm_num), b4.trans (by
        have : (1 : ℝ) / 2 ^ 94 ≤ 1 / 2 ^ 92 := by norm_num
        linarith only [this, hq])⟩

/-- `lo` against `r²·fQ r + W`, and `r²` against `lo`. -/
private theorem base {r sh W r2 q w lo : ℝ} (hr : |r| ≤ 3 / 1024) (h0 : 1 / 2 ^ 62 ≤ |sh|)
    (hrr : r ^ 2 ≤ |sh| / 100) (hW : |W| ≤ |sh| / 2 ^ 30) (hw : |w - W| ≤ |sh| / 2 ^ 82)
    (h2 : |r2 - r ^ 2| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 66) * r ^ 2) (hq : |q - fQ r| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 59)
    (hlo : |lo - (r2 * q + w)| ≤ 1 / 9007199254740992 * |r2 * q + w| + 1 / 2 ^ 200) :
    |lo - (r ^ 2 * fQ r + W)| ≤ 248 / 100 / 2 ^ 53 * r ^ 2 + |sh| / 2 ^ 81 ∧ |lo| ≤ |sh| / 2 ^ 7 ∧
      r ^ 2 ≤ 10 / 7 * |lo| + |sh| / 2 ^ 28 := by
  have hs := abs_nonneg sh
  have sq0 := sq_nonneg r
  have hF := fQ_near hr
  set c : ℝ := -3248660424278399 / 4503599627370496 with hc
  have c1 : |c| ≤ 7214 / 10000 := by rw [hc, abs_le]; constructor <;> norm_num
  have c2 : c ≤ -7213 / 10000 := by rw [hc]; norm_num
  clear_value c
  have F1 : |fQ r| ≤ 723 / 1000 := by have := abs_le_of_sub hF; linarith only [this, c1]
  have F2 : fQ r ≤ -719 / 1000 := by have := (abs_le.1 hF).2; linarith only [this, c2]
  have q1 : |q| ≤ 724 / 1000 := by have := abs_le_of_sub hq; linarith only [this, F1]
  -- `r2·q` against `r²·fQ r`
  have M := err_mul h2 hq (le_of_eq (abs_of_nonneg sq0)) q1
  have N := pm (le_of_eq (abs_of_nonneg sq0) : |r ^ 2| ≤ r ^ 2) F1
  have T := abs_add_le (r2 * q) w
  have T1 := abs_le_of_sub M
  have T2 := abs_le_of_sub hw
  have E : |lo - (r ^ 2 * fQ r + W)| ≤ 248 / 100 / 2 ^ 53 * r ^ 2 + |sh| / 2 ^ 81 := by
    have a := abs_add_le (lo - (r2 * q + w)) ((r2 * q - r ^ 2 * fQ r) + (w - W))
    rw [show lo - (r2 * q + w) + ((r2 * q - r ^ 2 * fQ r) + (w - W)) = lo - (r ^ 2 * fQ r + W) by ring] at a
    have b := abs_add_le (r2 * q - r ^ 2 * fQ r) (w - W)
    linarith only [a, b, hlo, hw, hW, M, N, T, T1, T2, h0, sq0, hs]
  -- `lo` is about `-0.72·r²`
  have G := abs_le_of_sub E
  have G1 := abs_add_le (r ^ 2 * fQ r) W
  have G2 : 719 / 1000 * r ^ 2 ≤ |r ^ 2 * fQ r| := by
    rw [abs_mul, abs_of_nonneg sq0, mul_comm]
    exact mul_le_mul_of_nonneg_left (by rw [abs_of_neg (by linarith only [F2])]; linarith only [F2]) sq0
  have G3 := abs_sub (lo - W) (lo - (r ^ 2 * fQ r + W))
  rw [show lo - W - (lo - (r ^ 2 * fQ r + W)) = r ^ 2 * fQ r by ring] at G3
  have G4 := abs_sub lo W
  have R : r ^ 2 ≤ 10 / 7 * |lo| + |sh| / 2 ^ 28 := by linarith only [G2, G3, G4, E, hW, sq0, hs]
  exact ⟨E, by linarith only [G, G1, N, hW, hrr, hs, sq0], R⟩

/-- The real-number part, for both kinds of cells. -/
private theorem real {L r s sh W r2 q w lo m : ℝ} (hr : |r| ≤ 3 / 1024) (h0 : 1 / 2 ^ 62 ≤ |sh|)
    (hrs : |r| ≤ 4 * |sh|) (hrr : r ^ 2 ≤ |sh| / 100)
    (I : sh + W = s + r * (3248660424278399 / 2251799813685248 +
      1651415998432073 / 81129638414606681695789005144064))
    (hL : |s + Real.logb 2 (1 + r) - L| ≤ |sh| / 2 ^ 82 + 75 / 100 / 2 ^ 53 * r ^ 2) (hW : |W| ≤ |sh| / 2 ^ 30)
    (hw : |w - W| ≤ |sh| / 2 ^ 82) (h2 : |r2 - r ^ 2| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 66) * r ^ 2)
    (hq : |q - fQ r| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 59)
    (hlo : |lo - (r2 * q + w)| ≤ 1 / 9007199254740992 * |r2 * q + w| + 1 / 2 ^ 200)
    (hm : |m - (r2 * (-3248660424278399 / 4503599627370496) + sh)| ≤
      1 / 9007199254740992 * |r2 * (-3248660424278399 / 4503599627370496) + sh| + 1 / 2 ^ 200) :
    |lo| ≤ |sh| / 2 ^ 7 ∧ |sh + lo - L| ≤ 350 / 100 / 2 ^ 53 * r ^ 2 + |sh| / 2 ^ 80 ∧
      r ^ 2 ≤ 10 / 7 * |lo| + |sh| / 2 ^ 28 ∧ |m - (sh + lo)| ≤ 22 / 10000 * |lo| + |sh| / 2 ^ 28 := by
  have hs := abs_nonneg sh
  have sq0 := sq_nonneg r
  have hF := fQ_near hr
  have hP := fQ_spec hr
  obtain ⟨E, lo1, R⟩ := base hr h0 hrr hW hw h2 hq hlo
  set c : ℝ := -3248660424278399 / 4503599627370496 with hc
  have c1 : |c| ≤ 7214 / 10000 := by rw [hc, abs_le]; constructor <;> norm_num
  clear_value c
  refine ⟨lo1, ?_, R, ?_⟩
  · have hC := pm (le_refl |r|) C1_spec
    have a := abs_add_le (lo - (r ^ 2 * fQ r + W)) ((r / Real.log 2 + r ^ 2 * fQ r - Real.logb 2 (1 + r)) +
      ((s + Real.logb 2 (1 + r) - L) + r * (3248660424278399 / 2251799813685248 +
        1651415998432073 / 81129638414606681695789005144064 - 1 / Real.log 2)))
    rw [show lo - (r ^ 2 * fQ r + W) + ((r / Real.log 2 + r ^ 2 * fQ r - Real.logb 2 (1 + r)) +
      ((s + Real.logb 2 (1 + r) - L) + r * (3248660424278399 / 2251799813685248 +
        1651415998432073 / 81129638414606681695789005144064 - 1 / Real.log 2))) = sh + lo - L by
      linear_combination (-1 : ℝ) * I] at a
    have b := abs_add_le (r / Real.log 2 + r ^ 2 * fQ r - Real.logb 2 (1 + r))
      ((s + Real.logb 2 (1 + r) - L) + r * (3248660424278399 / 2251799813685248 +
        1651415998432073 / 81129638414606681695789005144064 - 1 / Real.log 2))
    have d := abs_add_le (s + Real.logb 2 (1 + r) - L) (r * (3248660424278399 / 2251799813685248 +
        1651415998432073 / 81129638414606681695789005144064 - 1 / Real.log 2))
    linarith only [a, b, d, E, hP, hL, hC, hrs, hs, sq0]
  · have p1 := pm h2 c1
    have p2 := pm (le_of_eq (abs_of_nonneg sq0) : |r ^ 2| ≤ r ^ 2) (by rw [abs_sub_comm]; exact hF : |c - fQ r| ≤ 142 / 100000)
    have p3 := pm (le_of_eq (abs_of_nonneg sq0) : |r ^ 2| ≤ r ^ 2) c1
    have a := abs_add_le (m - (r2 * c + sh)) (((r2 - r ^ 2) * c + r ^ 2 * (c - fQ r)) -
      ((lo - (r ^ 2 * fQ r + W)) + W))
    rw [show m - (r2 * c + sh) + (((r2 - r ^ 2) * c + r ^ 2 * (c - fQ r)) -
      ((lo - (r ^ 2 * fQ r + W)) + W)) = m - (sh + lo) by ring] at a
    have b := abs_sub ((r2 - r ^ 2) * c + r ^ 2 * (c - fQ r)) ((lo - (r ^ 2 * fQ r + W)) + W)
    have d := abs_add_le ((r2 - r ^ 2) * c) (r ^ 2 * (c - fQ r))
    have e := abs_add_le (lo - (r ^ 2 * fQ r + W)) W
    have f := abs_add_le ((r2 - r ^ 2) * c + r ^ 2 * c) sh
    rw [show (r2 - r ^ 2) * c + r ^ 2 * c + sh = r2 * c + sh by ring] at f
    have g := abs_add_le ((r2 - r ^ 2) * c) (r ^ 2 * c)
    have t1 : |r2 * c + sh| ≤ 2 * |sh| := by linarith only [f, g, p1, p3, hrr, hs, sq0]
    have t2 : |m - (r2 * c + sh)| ≤ |sh| / 2 ^ 51 := by linarith only [hm, t1, h0]
    have t3 : |(r2 - r ^ 2) * c + r ^ 2 * (c - fQ r)| ≤ 1421 / 1000000 * r ^ 2 := by
      linarith only [d, p1, p2, sq0]
    have t4 : |lo - (r ^ 2 * fQ r + W) + W| ≤ 1 / 1000000 * r ^ 2 + |sh| / 2 ^ 29 := by
      linarith only [e, E, hW, sq0, hs]
    linarith only [a, b, t2, t3, t4, R, hs, abs_nonneg lo]

/-- **The logarithm.** -/
theorem fsLog_spec {L : ℝ} {r s0 ll : Binary64} (H : InL L r s0 ll) :
    Fin64 (fsSh r s0) ∧ Fin64 (fsLo r s0 ll) ∧ Fin64 (fsM r s0) ∧
      1 / 2 ^ 62 ≤ |val (fsSh r s0)| ∧ |val (fsSh r s0)| ≤ 1101 ∧
      |val (fsLo r s0 ll)| ≤ |val (fsSh r s0)| / 2 ^ 7 ∧
      |val (fsSh r s0) + val (fsLo r s0 ll) - L| ≤
        350 / 100 / 2 ^ 53 * val r ^ 2 + |val (fsSh r s0)| / 2 ^ 80 ∧
      val r ^ 2 ≤ 10 / 7 * |val (fsLo r s0 ll)| + |val (fsSh r s0)| / 2 ^ 28 ∧
      |val (fsM r s0) - (val (fsSh r s0) + val (fsLo r s0 ll))| ≤
        22 / 10000 * |val (fsLo r s0 ll)| + |val (fsSh r s0)| / 2 ^ 28 := by
  obtain ⟨fr, fs, ftl, hr, ⟨n, hn⟩, rge, cs⟩ := H
  have hr0 := abs_nonneg (val r)
  have ok : cfg.Ok |val r| := by
    refine ⟨hr0, hr.trans (by norm_num), ?_, ?_⟩
    · rw [SL.S_eq]; unfold cfg; push_cast
      calc |val r| * 2 ^ 256 ≤ 3 / 1024 * 2 ^ 256 := mul_le_mul_of_nonneg_right hr (by positivity)
        _ ≤ _ := le_of_eq (by norm_num)
    · rcases rge with h | h
      · left; rw [h, abs_zero]
      · right; unfold cfg
        rw [div_le_iff₀ (by positivity)] at h; exact h
  have gr : SL.AV.Good |val r| aR r (val r) := SL.good_exact fr (by push_cast; norm_num)
    (by push_cast; norm_num) hr0 (fun _ => ⟨n, by rw [hn]; field_simp⟩)
  obtain ⟨i0, i5, i9⟩ := ideal [ll, s0, r] (val ll) (val s0) (val r)
  have hsq : |val r| ^ 2 = val r ^ 2 := sq_abs _
  have sq1 : val r ^ 2 ≤ 3 / 1024 * |val r| := by
    rw [← hsq, sq]; exact mul_le_mul_of_nonneg_right hr hr0
  have fc : Fin64 (d64 wC2) ∧ val (d64 wC2) = -3248660424278399 / 4503599627370496 := by
    have := of_decodes (w := wC2) (q := -3248660424278399 / 4503599627370496) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  -- what both cases share, from the bounds of `sh` and `w`
  have fin : ∀ {q r2 w sh : Binary64} {W : ℝ}, fsQ r (r * r) = q → r * r = r2 → fsW r s0 ll = w →
      fsSh r s0 = sh → Fin64 q → Fin64 r2 → Fin64 w → Fin64 sh →
      |val q - fQ (val r)| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 59 → |fQ (val r)| ≤ 3 / 4 →
      |val r2 - val r ^ 2| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 66) * val r ^ 2 →
      |val w - W| ≤ |val sh| / 2 ^ 82 → |W| ≤ |val sh| / 2 ^ 30 → 1 / 2 ^ 62 ≤ |val sh| →
      |val sh| ≤ 1101 → |val r| ≤ 4 * |val sh| → val r ^ 2 ≤ |val sh| / 100 →
      val sh + W = val s0 + val ll + val r * (3248660424278399 / 2251799813685248 +
        1651415998432073 / 81129638414606681695789005144064) →
      |val s0 + val ll + Real.logb 2 (1 + val r) - L| ≤
        |val sh| / 2 ^ 82 + 75 / 100 / 2 ^ 53 * val r ^ 2 →
      Fin64 sh ∧ Fin64 (fsLo r s0 ll) ∧ Fin64 (fsM r s0) ∧ 1 / 2 ^ 62 ≤ |val sh| ∧ |val sh| ≤ 1101 ∧
      |val (fsLo r s0 ll)| ≤ |val sh| / 2 ^ 7 ∧
      |val sh + val (fsLo r s0 ll) - L| ≤ 350 / 100 / 2 ^ 53 * val r ^ 2 + |val sh| / 2 ^ 80 ∧
      val r ^ 2 ≤ 10 / 7 * |val (fsLo r s0 ll)| + |val sh| / 2 ^ 28 ∧
      |val (fsM r s0) - (val sh + val (fsLo r s0 ll))| ≤
        22 / 10000 * |val (fsLo r s0 ll)| + |val sh| / 2 ^ 28 := by
    intro q r2 w sh W dq d2 dw ds fq f2 fw fsh eq bq e2 ew bW s1 s2 hrs hrr I hL
    unfold fsLo fsM
    rw [dq, d2, dw, ds]
    have b2 : |val r2| ≤ 1 := by
      have := abs_le_of_sub e2
      rw [abs_of_nonneg (sq_nonneg (val r))] at this
      linarith only [this, sq1, hr]
    have bq' : |val q| ≤ 1 := by have := abs_le_of_sub eq; linarith only [this, bq]
    have bw : |val w| ≤ 1 := by have := abs_le_of_sub ew; linarith only [this, bW, s2]
    obtain ⟨fl, el, -⟩ := rn_fma f2 fq fw b2 bq' bw (by norm_num)
    obtain ⟨fm, em, -⟩ := rn_fma f2 fc.1 fsh b2 (B := 1) (by
      rw [fc.2, abs_of_neg (by norm_num)]; norm_num) s2 (by norm_num)
    have em := weaken_η em
    rw [fc.2] at em
    obtain ⟨a, b, c, d⟩ := real hr s1 hrs hrr I hL bW ew e2 eq (weaken_η el) em
    exact ⟨fsh, fl, fm, s1, s2, a, b, c, d⟩
  rcases cs with ⟨z1, rne, z2, e⟩ | ⟨⟨k, hk⟩, b1, b2, b3, b4⟩
  · have gz : ∀ {v : Binary64}, Fin64 v → val v = 0 → SL.AV.Good |val r| aZ v (val v) :=
      fun f h => SL.good_exact f (by rw [h]; simp) (by rw [h]; simp) hr0
        (fun _ => ⟨0, by rw [h]; simp⟩)
    have G : SL.Goods |val r| [aW, aZ, aR] [ll, s0, r] [val ll, val s0, val r] :=
      ⟨SL.good_exact ftl (by push_cast; rw [pow_one]; exact z2.trans (le_of_eq (by ring))) (by simp) hr0
        (by norm_num), gz fs z1, gr, trivial⟩
    obtain ⟨f0, a1, -, a2⟩ := SL.chk_spec ok G c0
    obtain ⟨f5, -, -, a5⟩ := SL.chk_spec ok G c5
    obtain ⟨f6, a6, -, a7⟩ := SL.chk_spec ok G c6
    obtain ⟨f9, a8, a9, a10⟩ := SL.chk_spec ok G c9
    rw [i0] at a1 a2
    rw [i5] at a5
    rw [m0] at f0 a2; rw [m5] at f5 a5; rw [m6] at f6 a7; rw [m9] at f9 a10
    generalize (SL.irun fsOps [ll, s0, r] [val ll, val s0, val r]).getD 6 0 = W at *
    generalize (SL.irun fsOps [ll, s0, r] [val ll, val s0, val r]).getD 9 0 = Sh at *
    simp only [pow_one, pow_zero, mul_one, Nat.cast_zero, zero_div, zero_mul] at a1 a2 a6 a7 a8 a9 a10
    have eS : val (fsSh r s0) = Sh := by have := abs_nonpos_iff.1 a10; linarith only [this]
    have rg := rge.resolve_left rne
    rw [← eS] at a8 a9 i9
    have a8' : |val (fsSh r s0)| ≤ 145 / 100 * |val r| :=
      a8.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)
    have a9' : 143 / 100 * |val r| ≤ |val (fsSh r s0)| :=
      le_trans (mul_le_mul_of_nonneg_right (by norm_num) hr0) a9
    have a6' : |W| ≤ 1 / 2 ^ 50 * |val r| := a6.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)
    have a7' : |val (fsW r s0 ll) - W| ≤ 1 / 2 ^ 98 * |val r| :=
      a7.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)
    refine fin rfl rfl rfl rfl f0 f5 f6 f9 (a2.trans (by norm_num)) (a1.trans (by norm_num)) ?_ (W := W)
      (by linarith only [a7', a9', hr0]) (by linarith only [a6', a9', hr0])
      (by linarith only [a9', rg]) (by linarith only [a8', hr]) (by linarith only [a9', hr0])
      (by linarith only [sq1, a9', hr0]) i9 ?_
    · rw [show val r ^ 2 = val r * val r by ring] at hsq ⊢
      rw [hsq] at a5
      exact a5.trans (mul_le_mul_of_nonneg_right (by norm_num) (mul_self_nonneg _))
    · rw [z1, zero_add]; linarith only [e, a9', hr0]
  · have G : SL.Goods |val r| [aT, aS, aR] [ll, s0, r] [val ll, val s0, val r] := by
      refine ⟨SL.good_exact ftl (by push_cast; rw [pow_zero]; exact b3.trans (by norm_num)) (by simp)
        hr0 (by norm_num), SL.good_exact fs (by push_cast; rw [pow_zero]; exact b2.trans (by norm_num))
        ?_ hr0 (fun _ => ⟨k, by rw [hk]; field_simp⟩), gr, trivial⟩
      rw [pow_zero, mul_one]
      refine le_trans ?_ b1
      norm_num
    obtain ⟨f0, a1, -, a2⟩ := SL.chk_spec ok G n0
    obtain ⟨f5, -, -, a5⟩ := SL.chk_spec ok G n5
    obtain ⟨f6, a6, -, a7⟩ := SL.chk_spec ok G n6
    obtain ⟨f9, a8, a9, a10⟩ := SL.chk_spec ok G n9
    rw [i0] at a1 a2
    rw [i5] at a5
    rw [m0] at f0 a2; rw [m5] at f5 a5; rw [m6] at f6 a7; rw [m9] at f9 a10
    generalize (SL.irun fsOps [ll, s0, r] [val ll, val s0, val r]).getD 6 0 = W at *
    generalize (SL.irun fsOps [ll, s0, r] [val ll, val s0, val r]).getD 9 0 = Sh at *
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_div] at a1 a2 a6 a7 a8 a9 a10
    have eS : val (fsSh r s0) = Sh := by have := abs_nonpos_iff.1 a10; linarith only [this]
    rw [← eS] at a8 a9 i9
    have a9' : 1 / 2 ^ 10 ≤ |val (fsSh r s0)| := le_trans (by norm_num) a9
    have a6' : |W| ≤ 1 / 2 ^ 40 := a6.trans (by norm_num)
    have a7' : |val (fsW r s0 ll) - W| ≤ 1 / 2 ^ 92 := a7.trans (by norm_num)
    refine fin rfl rfl rfl rfl f0 f5 f6 f9 (a2.trans (by norm_num)) (a1.trans (by norm_num)) ?_ (W := W)
      (by linarith only [a7', a9']) (by linarith only [a6', a9'])
      (by linarith only [a9']) (a8.trans (by norm_num)) (by linarith only [a9', hr])
      (by linarith only [sq1, a9', hr]) i9
      (by linarith only [b4, a9'])
    rw [show val r ^ 2 = val r * val r by ring] at hsq ⊢
    rw [hsq] at a5
    exact a5.trans (mul_le_mul_of_nonneg_right (by norm_num) (mul_self_nonneg _))

end Mathri.Pow.F64.Fs
