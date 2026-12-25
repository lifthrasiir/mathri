/-
The logarithm of the fast paths of the binary64 powers (`Mathri.Pow.F64.Fs`): `sh + lo` is within
`3.5·2^-53·r² + 2^-80·|sh|` of `L`, `4.25·2^-53·r²` without FMA (`cL`), and `r²` is at most `10/7·|lo|` but for a part of `|sh|`
(`fsLog_spec`). So the error is relative to `lo`, but for `2^-80·|sh|`.

`L` is any real that `s0 + ll + log2(1 + r)` stands for (`InL`): `log2 x` for `pow` (`inL_of_in`), and
for `rootn` and `compoundn` a logarithm with a correction of its own in `ll`, which may be off by
`0.75·2^-53·r²`.
-/
module

public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.CR.FastOps
import Mathri.Pow.F64.CR.FastPoly
import Mathri.F64.Err
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Pow.F64.Dd (In)
open LogOps

set_option exponentiation.threshold 2000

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

/-- `lo` against `r²·fQ r + W`, and `r²` against `lo`; `Z` is what `lo` rounds more without FMA. -/
private theorem base {r sh W r2 q w lo Z : ℝ} (hr : |r| ≤ 3 / 1024) (h0 : 1 / 2 ^ 62 ≤ |sh|)
    (hrr : r ^ 2 ≤ |sh| / 100) (hW : |W| ≤ |sh| / 2 ^ 30) (hw : |w - W| ≤ |sh| / 2 ^ 82)
    (h2 : |r2 - r ^ 2| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 66) * r ^ 2) (hq : |q - fQ r| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 59)
    (hlo : |lo - (r2 * q + w)| ≤ 1 / 9007199254740992 * |r2 * q + w| + 1 / 2 ^ 200 + Z)
    (hZ : Z ≤ 75 / 100 / 2 ^ 53 * r ^ 2) :
    |lo - (r ^ 2 * fQ r + W)| ≤ 248 / 100 / 2 ^ 53 * r ^ 2 + |sh| / 2 ^ 81 + Z ∧ |lo| ≤ |sh| / 2 ^ 7 ∧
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
  have E : |lo - (r ^ 2 * fQ r + W)| ≤ 248 / 100 / 2 ^ 53 * r ^ 2 + |sh| / 2 ^ 81 + Z := by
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
  have R : r ^ 2 ≤ 10 / 7 * |lo| + |sh| / 2 ^ 28 := by linarith only [G2, G3, G4, E, hW, sq0, hs, hZ]
  exact ⟨E, by linarith only [G, G1, N, hW, hrr, hs, sq0, hZ], R⟩

/-- The real-number part, for both kinds of cells. -/
private theorem real {L r s sh W r2 q w lo m Z : ℝ} (hr : |r| ≤ 3 / 1024) (h0 : 1 / 2 ^ 62 ≤ |sh|)
    (hrs : |r| ≤ 4 * |sh|) (hrr : r ^ 2 ≤ |sh| / 100)
    (I : sh + W = s + r * (3248660424278399 / 2251799813685248 +
      1651415998432073 / 81129638414606681695789005144064))
    (hL : |s + Real.logb 2 (1 + r) - L| ≤ |sh| / 2 ^ 82 + 75 / 100 / 2 ^ 53 * r ^ 2) (hW : |W| ≤ |sh| / 2 ^ 30)
    (hw : |w - W| ≤ |sh| / 2 ^ 82) (h2 : |r2 - r ^ 2| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 66) * r ^ 2)
    (hq : |q - fQ r| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 59)
    (hlo : |lo - (r2 * q + w)| ≤ 1 / 9007199254740992 * |r2 * q + w| + 1 / 2 ^ 200 + Z)
    (hZ : Z ≤ 75 / 100 / 2 ^ 53 * r ^ 2)
    (hm : |m - (r2 * (-3248660424278399 / 4503599627370496) + sh)| ≤
      1 / 9007199254740992 * |r2 * (-3248660424278399 / 4503599627370496) + sh| + 1 / 2 ^ 200 + r ^ 2 / 2 ^ 53) :
    |lo| ≤ |sh| / 2 ^ 7 ∧ |sh + lo - L| ≤ 350 / 100 / 2 ^ 53 * r ^ 2 + |sh| / 2 ^ 80 + Z ∧
      r ^ 2 ≤ 10 / 7 * |lo| + |sh| / 2 ^ 28 ∧ |m - (sh + lo)| ≤ 22 / 10000 * |lo| + |sh| / 2 ^ 28 := by
  have hs := abs_nonneg sh
  have sq0 := sq_nonneg r
  have hF := fQ_near hr
  have hP := fQ_spec hr
  obtain ⟨E, lo1, R⟩ := base hr h0 hrr hW hw h2 hq hlo hZ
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
    have t2 : |m - (r2 * c + sh)| ≤ |sh| / 2 ^ 51 := by linarith only [hm, t1, h0, hrr]
    have t3 : |(r2 - r ^ 2) * c + r ^ 2 * (c - fQ r)| ≤ 1421 / 1000000 * r ^ 2 := by
      linarith only [d, p1, p2, sq0]
    have t4 : |lo - (r ^ 2 * fQ r + W) + W| ≤ 1 / 1000000 * r ^ 2 + |sh| / 2 ^ 29 := by
      linarith only [e, E, hW, sq0, hs, hZ]
    linarith only [a, b, t2, t3, t4, R, hs, abs_nonneg lo]

/-- The error of `sh + lo` relatively to `r²`, in units of `2^-53`. -/
noncomputable def cL (nf : Bool) : ℝ := if nf then 425 / 100 else 350 / 100

/-- What both cases share, from the bounds of `sh` and `w`. -/
private theorem log_fin (nf : Bool) {L : ℝ} {r s0 ll : Binary64} (hr : |val r| ≤ 3 / 1024) :
    ∀ {q r2 w sh : Binary64} {W : ℝ}, fsQ nf r (r * r) = q → r * r = r2 → fsW nf r s0 ll = w →
      fsSh r s0 = sh → Fin64 q → Fin64 r2 → Fin64 w → Fin64 sh →
      |val q - fQ (val r)| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 59 → |fQ (val r)| ≤ 3 / 4 →
      |val r2 - val r ^ 2| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 66) * val r ^ 2 →
      |val w - W| ≤ |val sh| / 2 ^ 82 → |W| ≤ |val sh| / 2 ^ 30 → 1 / 2 ^ 62 ≤ |val sh| →
      |val sh| ≤ 1101 → |val r| ≤ 4 * |val sh| → val r ^ 2 ≤ |val sh| / 100 →
      val sh + W = val s0 + val ll + val r * (3248660424278399 / 2251799813685248 +
        1651415998432073 / 81129638414606681695789005144064) →
      |val s0 + val ll + Real.logb 2 (1 + val r) - L| ≤
        |val sh| / 2 ^ 82 + 75 / 100 / 2 ^ 53 * val r ^ 2 →
      Fin64 sh ∧ Fin64 (fsLo nf r s0 ll) ∧ Fin64 (fsM nf r s0) ∧ 1 / 2 ^ 62 ≤ |val sh| ∧ |val sh| ≤ 1101 ∧
      |val (fsLo nf r s0 ll)| ≤ |val sh| / 2 ^ 7 ∧
      |val sh + val (fsLo nf r s0 ll) - L| ≤ cL nf / 2 ^ 53 * val r ^ 2 + |val sh| / 2 ^ 80 ∧
      val r ^ 2 ≤ 10 / 7 * |val (fsLo nf r s0 ll)| + |val sh| / 2 ^ 28 ∧
      |val (fsM nf r s0) - (val sh + val (fsLo nf r s0 ll))| ≤
        22 / 10000 * |val (fsLo nf r s0 ll)| + |val sh| / 2 ^ 28 := by
  have hr0 := abs_nonneg (val r)
  have hsq : |val r| ^ 2 = val r ^ 2 := sq_abs _
  have sq1 : val r ^ 2 ≤ 3 / 1024 * |val r| := by
    rw [← hsq, sq]; exact mul_le_mul_of_nonneg_right hr hr0
  have fc : Fin64 (d64 wC2) ∧ val (d64 wC2) = -3248660424278399 / 4503599627370496 := by
    have := of_decodes (w := wC2) (q := -3248660424278399 / 4503599627370496) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  intro q r2 w sh W dq d2 dw ds fq f2 fw fsh eq bq e2 ew bW s1 s2 hrs hrr I hL
  unfold fsLo fsM
  rw [dq, d2, dw, ds]
  have b2 : |val r2| ≤ 1 := by
    have := abs_le_of_sub e2
    rw [abs_of_nonneg (sq_nonneg (val r))] at this
    linarith only [this, sq1, hr]
  have bq' : |val q| ≤ 1 := by have := abs_le_of_sub eq; linarith only [this, bq]
  have bw : |val w| ≤ 1 := by have := abs_le_of_sub ew; linarith only [this, bW, s2]
  obtain ⟨fl, el⟩ := ma_err nf f2 fq fw b2 bq' bw (by norm_num)
  obtain ⟨fm, em⟩ := ma_err nf f2 fc.1 fsh b2 (B := 1) (by
    rw [fc.2, abs_of_neg (by norm_num)]; norm_num) s2 (by norm_num)
  have sq0 := sq_nonneg (val r)
  have c1 : |val (d64 wC2)| ≤ 73 / 100 := by rw [fc.2, abs_of_neg (by norm_num)]; norm_num
  have r2b := abs_le_of_sub e2
  rw [abs_of_nonneg sq0] at r2b
  have q1 : |val q| ≤ 727 / 1000 := by
    have a := abs_le_of_sub (fQ_near hr)
    rw [abs_of_neg (by norm_num : (-3248660424278399 / 4503599627370496 : ℝ) < 0)] at a
    have := abs_le_of_sub eq; linarith only [this, a]
  have x1 := pm r2b q1
  have x2 := pm r2b c1
  rw [fc.2] at em x2
  have em' : |val (ma nf r2 (d64 wC2) sh) - (val r2 * (-3248660424278399 / 4503599627370496) + val sh)| ≤
      1 / 9007199254740992 * |val r2 * (-3248660424278399 / 4503599627370496) + val sh| + 1 / 2 ^ 200 +
        val r ^ 2 / 2 ^ 53 := by
    cases nf
    · rw [xtr, ite_eq_right (by decide)] at em; linarith only [em, sq0]
    · rw [xtr, ite_eq_left rfl] at em; linarith only [em, sq0, x2]
  have el' : ∃ Z : ℝ, |val (ma nf r2 q w) - (val r2 * val q + val w)| ≤
      1 / 9007199254740992 * |val r2 * val q + val w| + 1 / 2 ^ 200 + Z ∧ Z ≤ 75 / 100 / 2 ^ 53 * val r ^ 2 ∧
        350 / 100 / 2 ^ 53 * val r ^ 2 + Z ≤ cL nf / 2 ^ 53 * val r ^ 2 := by
    cases nf
    · refine ⟨0, ?_, by positivity, by rw [cL, ite_eq_right (by decide)]; linarith only []⟩
      rw [xtr, ite_eq_right (by decide)] at el; linarith only [el]
    · refine ⟨75 / 100 / 2 ^ 53 * val r ^ 2, ?_, le_rfl, by rw [cL, ite_eq_left rfl]; linarith only []⟩
      rw [xtr, ite_eq_left rfl] at el; linarith only [el, sq0, x1]
  obtain ⟨Z, el', hZ, hZ'⟩ := el'
  obtain ⟨a, b, c, d⟩ := real hr s1 hrs hrr I hL bW ew e2 eq el' hZ em'
  exact ⟨fsh, fl, fm, s1, s2, a, by linarith only [b, hZ'], c, d⟩

private theorem log_of {nf : Bool} {os : List SL.Op} {i0' i5' i6' i9' : ℕ} (M : Mod nf os i0' i5' i6' i9') {L : ℝ}
    {r s0 ll : Binary64} (H : InL L r s0 ll) :
    Fin64 (fsSh r s0) ∧ Fin64 (fsLo nf r s0 ll) ∧ Fin64 (fsM nf r s0) ∧
      1 / 2 ^ 62 ≤ |val (fsSh r s0)| ∧ |val (fsSh r s0)| ≤ 1101 ∧
      |val (fsLo nf r s0 ll)| ≤ |val (fsSh r s0)| / 2 ^ 7 ∧
      |val (fsSh r s0) + val (fsLo nf r s0 ll) - L| ≤
        cL nf / 2 ^ 53 * val r ^ 2 + |val (fsSh r s0)| / 2 ^ 80 ∧
      val r ^ 2 ≤ 10 / 7 * |val (fsLo nf r s0 ll)| + |val (fsSh r s0)| / 2 ^ 28 ∧
      |val (fsM nf r s0) - (val (fsSh r s0) + val (fsLo nf r s0 ll))| ≤
        22 / 10000 * |val (fsLo nf r s0 ll)| + |val (fsSh r s0)| / 2 ^ 28 := by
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
  obtain ⟨i0, i5, i9⟩ := M.id [ll, s0, r] (val ll) (val s0) (val r)
  have hsq : |val r| ^ 2 = val r ^ 2 := sq_abs _
  have sq1 : val r ^ 2 ≤ 3 / 1024 * |val r| := by
    rw [← hsq, sq]; exact mul_le_mul_of_nonneg_right hr hr0
  rcases cs with ⟨z1, rne, z2, e⟩ | ⟨⟨k, hk⟩, b1, b2, b3, b4⟩
  · have gz : ∀ {v : Binary64}, Fin64 v → val v = 0 → SL.AV.Good |val r| aZ v (val v) :=
      fun f h => SL.good_exact f (by rw [h]; simp) (by rw [h]; simp) hr0
        (fun _ => ⟨0, by rw [h]; simp⟩)
    have G : SL.Goods |val r| [aW, aZ, aR] [ll, s0, r] [val ll, val s0, val r] :=
      ⟨SL.good_exact ftl (by push_cast; rw [pow_one]; exact z2.trans (le_of_eq (by ring))) (by simp) hr0
        (by norm_num), gz fs z1, gr, trivial⟩
    obtain ⟨f0, a1, -, a2⟩ := SL.chk_spec ok G M.ce.c0
    obtain ⟨f5, -, -, a5⟩ := SL.chk_spec ok G M.ce.c5
    obtain ⟨f6, a6, -, a7⟩ := SL.chk_spec ok G M.ce.c6
    obtain ⟨f9, a8, a9, a10⟩ := SL.chk_spec ok G M.ce.c9
    rw [i0] at a1 a2
    rw [i5] at a5
    change Fin64 (nth os r s0 ll _) at f0 f5 f6 f9
    change |val (nth os r s0 ll _) - _| ≤ _ at a2 a5 a7 a10
    rw [M.q] at f0 a2; rw [M.r2] at f5 a5; rw [M.sh] at f9 a10
    obtain ⟨f6, vw⟩ := M.w fr fs ftl hr rge (by rw [z1, abs_zero]; norm_num) (by linarith only [z2, hr]) f6
    rw [← vw] at a7
    generalize (SL.irun os [ll, s0, r] [val ll, val s0, val r]).getD i6' 0 = W at *
    generalize (SL.irun os [ll, s0, r] [val ll, val s0, val r]).getD i9' 0 = Sh at *
    simp only [pow_one, pow_zero, mul_one, Nat.cast_zero, zero_div, zero_mul] at a1 a2 a6 a7 a8 a9 a10
    have eS : val (fsSh r s0) = Sh := by have := abs_nonpos_iff.1 a10; linarith only [this]
    have rg := rge.resolve_left rne
    rw [← eS] at a8 a9 i9
    have a8' : |val (fsSh r s0)| ≤ 145 / 100 * |val r| :=
      a8.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)
    have a9' : 143 / 100 * |val r| ≤ |val (fsSh r s0)| :=
      le_trans (mul_le_mul_of_nonneg_right (by norm_num) hr0) a9
    have a6' : |W| ≤ 1 / 2 ^ 50 * |val r| := a6.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)
    have a7' : |val (fsW nf r s0 ll) - W| ≤ 1 / 2 ^ 98 * |val r| :=
      a7.trans (mul_le_mul_of_nonneg_right (by norm_num) hr0)
    refine log_fin nf hr rfl rfl rfl rfl f0 f5 f6 f9 (a2.trans (by norm_num)) (a1.trans (by norm_num)) ?_ (W := W)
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
    obtain ⟨f0, a1, -, a2⟩ := SL.chk_spec ok G M.ce.n0
    obtain ⟨f5, -, -, a5⟩ := SL.chk_spec ok G M.ce.n5
    obtain ⟨f6, a6, -, a7⟩ := SL.chk_spec ok G M.ce.n6
    obtain ⟨f9, a8, a9, a10⟩ := SL.chk_spec ok G M.ce.n9
    rw [i0] at a1 a2
    rw [i5] at a5
    change Fin64 (nth os r s0 ll _) at f0 f5 f6 f9
    change |val (nth os r s0 ll _) - _| ≤ _ at a2 a5 a7 a10
    rw [M.q] at f0 a2; rw [M.r2] at f5 a5; rw [M.sh] at f9 a10
    obtain ⟨f6, vw⟩ := M.w fr fs ftl hr rge b2 (b3.trans (by norm_num)) f6
    rw [← vw] at a7
    generalize (SL.irun os [ll, s0, r] [val ll, val s0, val r]).getD i6' 0 = W at *
    generalize (SL.irun os [ll, s0, r] [val ll, val s0, val r]).getD i9' 0 = Sh at *
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_div] at a1 a2 a6 a7 a8 a9 a10
    have eS : val (fsSh r s0) = Sh := by have := abs_nonpos_iff.1 a10; linarith only [this]
    rw [← eS] at a8 a9 i9
    have a9' : 1 / 2 ^ 10 ≤ |val (fsSh r s0)| := le_trans (by norm_num) a9
    have a6' : |W| ≤ 1 / 2 ^ 40 := a6.trans (by norm_num)
    have a7' : |val (fsW nf r s0 ll) - W| ≤ 1 / 2 ^ 92 := a7.trans (by norm_num)
    refine log_fin nf hr rfl rfl rfl rfl f0 f5 f6 f9 (a2.trans (by norm_num)) (a1.trans (by norm_num)) ?_ (W := W)
      (by linarith only [a7', a9']) (by linarith only [a6', a9'])
      (by linarith only [a9']) (a8.trans (by norm_num)) (by linarith only [a9', hr])
      (by linarith only [sq1, a9', hr]) i9
      (by linarith only [b4, a9'])
    rw [show val r ^ 2 = val r * val r by ring] at hsq ⊢
    rw [hsq] at a5
    exact a5.trans (mul_le_mul_of_nonneg_right (by norm_num) (mul_self_nonneg _))

/-- **The logarithm.** -/
theorem fsLog_spec (nf : Bool) {L : ℝ} {r s0 ll : Binary64} (H : InL L r s0 ll) :
    Fin64 (fsSh r s0) ∧ Fin64 (fsLo nf r s0 ll) ∧ Fin64 (fsM nf r s0) ∧
      1 / 2 ^ 62 ≤ |val (fsSh r s0)| ∧ |val (fsSh r s0)| ≤ 1101 ∧
      |val (fsLo nf r s0 ll)| ≤ |val (fsSh r s0)| / 2 ^ 7 ∧
      |val (fsSh r s0) + val (fsLo nf r s0 ll) - L| ≤
        cL nf / 2 ^ 53 * val r ^ 2 + |val (fsSh r s0)| / 2 ^ 80 ∧
      val r ^ 2 ≤ 10 / 7 * |val (fsLo nf r s0 ll)| + |val (fsSh r s0)| / 2 ^ 28 ∧
      |val (fsM nf r s0) - (val (fsSh r s0) + val (fsLo nf r s0 ll))| ≤
        22 / 10000 * |val (fsLo nf r s0 ll)| + |val (fsSh r s0)| / 2 ^ 28 := by
  cases nf
  · exact log_of mod H
  · exact log_of modN H

end Mathri.Pow.F64.Fs
