/-
Stirling's series in binary64 (`stirM`, docs/lgamma.md), every operation rounding in the mode `m`,
for `35 ≤ y ≤ 2^123`:

    iy = 1/y,  i2 = iy·iy,  s = iy·(S1 + i2·(S3 + i2·(S5 + i2·S7)))     ≈ 1/(12y) - 1/(360y³) + …
    S  = (y - 1/2)·(log y - 1) + (C0 + s)                                C0 ≈ (log 2π - 1)/2

with `log y` from `logM` (`Mathri.Lgamma.logM_err2`) and the tail by Horner's scheme
(`Mathri.Exp10m1.hornerM_err`). `stir_err`: within `16·2^-52·log Γ(y)` of `log Γ(y)`, with the
series' remainder from `Mathri.Real.abs_stirE_le`.
-/
module

public import Mathri.Lgamma.F32.Log
public import Mathri.Lgamma.F32.StirTail
import Mathri.Real.Log2Pi

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `1/2`. -/
def wHalf64 : Nat := 0x3fe0000000000000
/-- `(log 2π - 1)/2`, rounded to nearest. -/
def wC0 : Nat := 0x3fdacfe390c97d69
/-- **Stirling's series**, every operation rounding in the mode `m`. -/
noncomputable def stirM (m : Mode) (W : CPWords) (y : Binary64) : Binary64 :=
  add64M m (mul64M m (sub64M m y (f64w wHalf64)) (sub64M m (logM m W y) (f64w wLOne)))
    (add64M m (f64w wC0) (stirTailM m y))

/-! ## Constants -/

private theorem half_spec : Fin64 (f64w wHalf64) ∧ val (f64w wHalf64) = 1 / 2 := by
  obtain ⟨f, e⟩ := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [e]; norm_num⟩
private theorem c0_spec : Fin64 (f64w wC0) ∧
    val (f64w wC0) = (7546925688126825 / 18014398509481984 : ℚ) := of_decodes (by decide +kernel)

/-- The word `C0` is within `2^-55` of `(log 2π - 1)/2`. -/
private theorem c0_err : |val (f64w wC0) - (Real.log (2 * Real.pi) - 1) / 2| ≤ 1 / 2 ^ 55 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.log_two_pi_mem
  rw [c0_spec.2]
  push_cast
  rw [abs_le]; constructor <;> linarith only [h2, h1]

/-! ## The series -/

/-- `|E(y)| ≤ 2^-45` from `y = 35` on. -/
private theorem stirE_small {y : ℝ} (hy : 35 ≤ y) : |Mathri.Real.stirE y| ≤ 1 / 2 ^ 45 := by
  refine (Mathri.Real.abs_stirE_le (by linarith only [hy])).trans ?_
  unfold Mathri.Real.stirD
  have hpi : (6 : ℝ) ^ 8 ≤ (2 * Real.pi) ^ 8 := by
    have := Real.pi_gt_three
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [this]) 8
  have hy7 : (35 : ℝ) ^ 7 ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) hy 7
  rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : 4 * 5040 * 2 ^ 45 ≤ (6 : ℝ) ^ 8 * (7 * 35 ^ 7) := by norm_num
  have h1 : (6 : ℝ) ^ 8 * (7 * 35 ^ 7) ≤ (2 * Real.pi) ^ 8 * (7 * y ^ 7) :=
    mul_le_mul hpi (by linarith only [hy7]) (by positivity) (by positivity)
  linarith only [h1]

/-- The real analysis of `stirM`: rounding errors `2^-52·|z| + 2^-1000` per operation. -/
private theorem stir_real {a b L L' l1 h p t tl c0 S C corr E : ℝ}
    (ha : 69 / 2 ≤ a) (hb : b = L - 1) (hL : 7 / 2 ≤ L)
    (hL' : |L' - L| ≤ e1 + 13 / 2 / 2 ^ 52 * (L + e1))
    (hl1 : |l1 - (L' - 1)| ≤ 1 / 2 ^ 52 * |L' - 1| + 1 / 2 ^ 1000)
    (hh : |h - a| ≤ 1 / 2 ^ 52 * |a| + 1 / 2 ^ 1000)
    (hp : |p - h * l1| ≤ 1 / 2 ^ 52 * |h * l1| + 1 / 2 ^ 1000)
    (htl : |tl - corr| ≤ 1 / 2 ^ 58) (htl1 : |tl| ≤ 1 / 250)
    (hc0 : |c0 - C| ≤ 1 / 2 ^ 55) (hC : 41 / 100 ≤ C ∧ C ≤ 42 / 100) (hcorr : 0 ≤ corr ∧ corr ≤ 1 / 200)
    (ht : |t - (c0 + tl)| ≤ 1 / 2 ^ 52 * |c0 + tl| + 1 / 2 ^ 1000)
    (hS : |S - (p + t)| ≤ 1 / 2 ^ 52 * |p + t| + 1 / 2 ^ 1000)
    (hE : |E| ≤ 1 / 2 ^ 45) :
    |S - (a * b + C + corr + E)| ≤ 16 / 2 ^ 52 * (a * b + C + corr + E) := by
  have he := e1_le
  have he0 := e1_nonneg
  have hb0 : 5 / 2 ≤ b := by linarith only [hb, hL]
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 (by linarith only [hb0])
  have hbab : 69 / 2 * b ≤ a * b := mul_le_mul_of_nonneg_right ha (by linarith only [hb0])
  have hab : 86 ≤ a * b := by linarith only [hbab, hb0]
  -- A, B: `l1` within `11·b·2^-52` of `b`
  have hc1 : 13 / 2 / 2 ^ 52 * (L + e1) ≤ 13 / 2 / 2 ^ 52 * (b + 1 + 101 / 100 / 2 ^ 52) :=
    mul_le_mul_of_nonneg_left (by linarith only [hb, he]) (by norm_num)
  obtain ⟨d1, d2⟩ := abs_le.1 hL'
  have hdL : |L' - 1 - b| ≤ (13 / 2 * b + 8) / 2 ^ 52 := by
    rw [abs_le]; constructor <;> linarith only [d1, d2, hc1, he, he0, hb]
  obtain ⟨q1, q2⟩ := abs_le.1 hdL
  have hl1' : |l1 - b| ≤ 11 * b / 2 ^ 52 := by
    obtain ⟨r1, r2⟩ := abs_le.1 hl1
    have : 1 / 2 ^ 52 * |L' - 1| ≤ 1 / 2 ^ 52 * (b + (13 / 2 * b + 8) / 2 ^ 52) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [abs_le]; constructor <;> linarith only [q1, q2, hb0]
    rw [abs_le]; constructor <;> linarith only [this, r1, r2, q1, q2, hb0]
  -- C, D: `h·l1` within `12.01·ab·2^-52` of `ab`
  rw [abs_of_nonneg ha0] at hh
  have hl1b : |l1| ≤ b * (1 + 11 / 2 ^ 52) := by
    obtain ⟨r1, r2⟩ := abs_le.1 hl1'
    rw [abs_le]; constructor <;> linarith only [r1, r2, hb0]
  have hD : |h * l1 - a * b| ≤ 1201 / 100 * (a * b) / 2 ^ 52 := by
    have e : h * l1 - a * b = (h - a) * l1 + a * (l1 - b) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha0]
    have m1 := mul_le_mul hh hl1b (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_left hl1' ha0
    have e1' : (1 / 2 ^ 52 * a + 1 / 2 ^ 1000) * (b * (1 + 11 / 2 ^ 52)) =
        (1 + 11 / 2 ^ 52) / 2 ^ 52 * (a * b) + (1 + 11 / 2 ^ 52) / 2 ^ 1000 * b := by ring
    have e2' : a * (11 * b / 2 ^ 52) = 11 / 2 ^ 52 * (a * b) := by ring
    rw [e1'] at m1
    rw [e2'] at m2
    linarith only [m1, m2, hbab, hab0, hb0]
  -- E: `p` within `13.03·ab·2^-52`
  have hpE : |p - a * b| ≤ 1303 / 100 * (a * b) / 2 ^ 52 := by
    obtain ⟨r1, r2⟩ := abs_le.1 hD
    have hhl : |h * l1| ≤ a * b * (1 + 13 / 2 ^ 52) := by
      rw [abs_le]; constructor <;> linarith only [r1, r2, hab0]
    have : 1 / 2 ^ 52 * |h * l1| ≤ 1 / 2 ^ 52 * (a * b * (1 + 13 / 2 ^ 52)) :=
      mul_le_mul_of_nonneg_left hhl (by norm_num)
    obtain ⟨p1, p2⟩ := abs_le.1 hp
    rw [abs_le]; constructor <;> linarith only [this, p1, p2, r1, r2, hab]
  -- F: `t` within `0.6·2^-52` of `C + corr`
  have htE : |t - (C + corr)| ≤ 6 / 10 / 2 ^ 52 := by
    have hct : |c0 + tl| ≤ 43 / 100 := by
      obtain ⟨c1, c2⟩ := abs_le.1 hc0
      obtain ⟨t1, t2⟩ := abs_le.1 htl1
      rw [abs_le]; constructor <;> linarith only [c1, c2, t1, t2, hC.1, hC.2]
    have : 1 / 2 ^ 52 * |c0 + tl| ≤ 1 / 2 ^ 52 * (43 / 100) :=
      mul_le_mul_of_nonneg_left hct (by norm_num)
    obtain ⟨c1, c2⟩ := abs_le.1 hc0
    obtain ⟨t1, t2⟩ := abs_le.1 htl
    obtain ⟨s1, s2⟩ := abs_le.1 ht
    rw [abs_le]; constructor <;> linarith only [this, c1, c2, t1, t2, s1, s2]
  -- H
  obtain ⟨e1', e2'⟩ := abs_le.1 hE
  set l := a * b + C + corr + E with hld
  have hl0 : a * b ≤ l := by linarith only [hld, hC.1, hcorr.1, e1']
  obtain ⟨p1, p2⟩ := abs_le.1 hpE
  obtain ⟨t1, t2⟩ := abs_le.1 htE
  have hpt : |p + t| ≤ l * (1 + 14 / 2 ^ 52) + 1 := by
    rw [abs_le]; constructor <;> linarith only [p1, p2, t1, t2, hl0, hld, hC.1, hC.2, hcorr.1,
      hcorr.2, e1', e2', hab]
  have hS' : 1 / 2 ^ 52 * |p + t| ≤ 1 / 2 ^ 52 * (l * (1 + 14 / 2 ^ 52) + 1) :=
    mul_le_mul_of_nonneg_left hpt (by norm_num)
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  have h45 : (1 : ℝ) / 2 ^ 45 = 128 / 2 ^ 52 := by norm_num
  have hl88 : 86 ≤ l := by linarith only [hl0, hab]
  rw [abs_le]; constructor <;> linarith only [hS', s1, s2, p1, p2, t1, t2, e1', e2', hld, h45, hl0,
    hl88]

private theorem log35 : 7 / 2 ≤ Real.log 35 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 := Real.exp_one_lt_d9
  have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  have hsq : Real.exp (7 / 2) ^ 2 = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have : Real.exp 1 ^ 7 < 1225 := by
    have := pow_lt_pow_left₀ h1 h0.le (by norm_num : (7 : ℕ) ≠ 0)
    linarith only [this]
  nlinarith [Real.exp_pos (7 / 2)]

private theorem C_mem : 41 / 100 ≤ (Real.log (2 * Real.pi) - 1) / 2 ∧
    (Real.log (2 * Real.pi) - 1) / 2 ≤ 42 / 100 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.log_two_pi_mem
  constructor <;> linarith only [h1, h2]

private theorem corr_nonneg {y : ℝ} (hy : 35 ≤ y) : 0 ≤ Mathri.Real.stirCorr y := by
  have hy0 : 0 < y := by linarith only [hy]
  rw [corr_eq hy0.ne']
  have hT0 : 0 < 1 / y := by positivity
  have hT1 : 1 / y ≤ 1 := by rw [div_le_one hy0]; linarith only [hy]
  have h2 : (1 / y) ^ 2 ≤ 1 := pow_le_one₀ hT0.le hT1
  have h6 : (1 / y) ^ 6 ≤ 1 := pow_le_one₀ hT0.le hT1
  have h4 : 0 ≤ (1 / y) ^ 4 := by positivity
  refine mul_nonneg hT0.le ?_
  linarith only [h2, h6, h4]

/-- **Stirling's series in binary64**: for `35 ≤ y ≤ 2^123`, `stirM` is finite and within
`16·2^-52·log Γ(y)` of `log Γ(y)`, in every mode. -/
theorem stir_err (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7)
    {y : Binary64} (fy : Fin64 y) (h0 : 35 ≤ val y) (h1 : val y ≤ 2 ^ 123) :
    Fin64 (stirM m W y) ∧ |val (stirM m W y) - Real.log (Real.Gamma (val y))| ≤
      16 / 2 ^ 52 * Real.log (Real.Gamma (val y)) := by
  have h2u : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
  have h2η : (2 : ℝ) * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have hy0 : 0 < val y := by linarith only [h0]
  have hbig : (2 : ℝ) ^ 123 * 2 ^ 123 ≤ 2 ^ (1023 : ℤ) := by norm_num
  set L := Real.log (val y) with hLd
  have hL35 : 7 / 2 ≤ L := log35.trans (Real.log_le_log (by norm_num) h0)
  have hLy : L ≤ val y := (Real.log_le_sub_one_of_pos hy0).trans (by linarith only)
  have he := e1_le
  have he0 := e1_nonneg
  obtain ⟨fL, eL⟩ := logM_err2 m hF hP fy (by linarith only [h0]) (h1.trans (by norm_num))
  set L' := logM m W y with hL'd
  obtain ⟨d1, d2⟩ := abs_le.1 eL
  have hc1 : 13 / 2 / 2 ^ 52 * (L + e1) ≤ L := by linarith only [hL35, he]
  have hc2 : 0 ≤ 13 / 2 / 2 ^ 52 * (L + e1) := by positivity
  -- l1 = L' - 1
  have hl1r : |val L' - val (f64w wLOne)| ≤ 2 * val y := by
    rw [wLOne_spec.2, abs_le]; constructor <;> linarith only [d1, d2, hc1, hc2, he, hLy, hL35]
  obtain ⟨fl1, el1⟩ := subM_err m fL wLOne_spec.1 (hl1r.trans (by
    have : (2 : ℝ) * 2 ^ 123 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [this, h1]))
  rw [h2u, wLOne_spec.2] at el1
  set l1 := sub64M m L' (f64w wLOne) with hl1d
  -- h = y - 1/2
  have hhr : |val y - val (f64w wHalf64)| ≤ val y := by
    rw [half_spec.2, abs_le]; constructor <;> linarith only [h0]
  obtain ⟨fh, eh⟩ := subM_err m fy half_spec.1 (hhr.trans (by
    have : (2 : ℝ) ^ 123 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [this, h1]))
  rw [h2u, half_spec.2] at eh
  set h := sub64M m y (f64w wHalf64) with hhd
  -- p = h·l1
  have hhy : |val h| ≤ 2 * val y := by
    have : |val y - 1 / 2| ≤ val y := by rw [abs_le]; constructor <;> linarith only [h0]
    have := abs_sub_abs_le_abs_sub (val h) (val y - 1 / 2)
    have hs : 1 / 2 ^ 52 * |val y - 1 / 2| ≤ 1 / 2 ^ 52 * val y :=
      mul_le_mul_of_nonneg_left (by assumption) (by norm_num)
    linarith only [this, eh, hs, h2η, h0, ‹|val y - 1 / 2| ≤ val y›]
  have hl1y : |val l1| ≤ 4 * val y := by
    have := abs_sub_abs_le_abs_sub (val l1) (val L' - 1)
    have hr : |val L' - 1| ≤ 2 * val y := by rw [← wLOne_spec.2]; exact hl1r
    have hs : 1 / 2 ^ 52 * |val L' - 1| ≤ 1 / 2 ^ 52 * (2 * val y) :=
      mul_le_mul_of_nonneg_left hr (by norm_num)
    linarith only [this, el1, hs, h2η, h0, hr]
  have hpr : |val h * val l1| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    have := mul_le_mul hhy hl1y (abs_nonneg _) (by positivity)
    have : (2 * val y) * (4 * val y) ≤ 8 * (2 ^ 123 * 2 ^ 123) := by
      have := mul_le_mul h1 h1 hy0.le (by positivity); linarith only [this]
    have : (8 : ℝ) * (2 ^ 123 * 2 ^ 123) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith
  obtain ⟨fp, ep⟩ := mulM_err m fh fl1 hpr
  rw [h2u] at ep
  set p := mul64M m h l1 with hpd
  -- t = C0 + s
  obtain ⟨ftl, etl, etl1⟩ := stirTail_err m fy h0 h1
  set tl := stirTailM m y with htld
  have hc0v : |val (f64w wC0)| ≤ 1 / 2 := by rw [c0_spec.2]; norm_num [abs_le]
  have htr : |val (f64w wC0) + val tl| ≤ 2 ^ (1023 : ℤ) := by
    refine (abs_add_le _ _).trans ?_
    have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hc0v, etl1, this]
  obtain ⟨ft, et⟩ := addM_err m c0_spec.1 ftl htr
  rw [h2u] at et
  set t := add64M m (f64w wC0) tl with htd
  -- S = p + t
  have hpb : |val p| ≤ 2 ^ 1000 := by
    have hpp := abs_sub_abs_le_abs_sub (val p) (val h * val l1)
    have hhl : |val h * val l1| ≤ 2 ^ 999 := by
      rw [abs_mul]
      have := mul_le_mul hhy hl1y (abs_nonneg _) (by positivity)
      have : (2 * val y) * (4 * val y) ≤ 8 * (2 ^ 123 * 2 ^ 123) := by
        have := mul_le_mul h1 h1 hy0.le (by positivity); linarith only [this]
      have : (8 : ℝ) * (2 ^ 123 * 2 ^ 123) ≤ 2 ^ 999 := by norm_num
      linarith
    have hs : 1 / 2 ^ 52 * |val h * val l1| ≤ 1 / 2 ^ 52 * 2 ^ 999 :=
      mul_le_mul_of_nonneg_left hhl (by norm_num)
    have : (1 : ℝ) / 2 ^ 52 * 2 ^ 999 + 1 / 2 ^ 1000 + 2 ^ 999 ≤ 2 ^ 1000 := by norm_num
    linarith only [this, ep, hs, h2η, hhl, hpp]
  have htb : |val t| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val t) (val (f64w wC0) + val tl)
    have hct : |val (f64w wC0) + val tl| ≤ 1 / 2 + 1 / 250 :=
      (abs_add_le _ _).trans (by linarith only [hc0v, etl1])
    have hs : 1 / 2 ^ 52 * |val (f64w wC0) + val tl| ≤ 1 / 2 ^ 52 * (1 / 2 + 1 / 250) :=
      mul_le_mul_of_nonneg_left hct (by norm_num)
    linarith only [this, et, hs, h2η, hct]
  obtain ⟨fS, eS⟩ := addM_err m fp ft ((abs_add_le _ _).trans (by
    have : (2 : ℝ) ^ 1000 + 1 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [this, hpb, htb]))
  rw [h2u] at eS
  rw [show stirM m W y = add64M m p t from rfl]
  refine ⟨fS, ?_⟩
  have hG : Real.log (Real.Gamma (val y)) = (val y - 1 / 2) * (L - 1) +
      (Real.log (2 * Real.pi) - 1) / 2 + Mathri.Real.stirCorr (val y) +
      Mathri.Real.stirE (val y) := by
    unfold Mathri.Real.stirE Mathri.Real.stirMain
    rw [← hLd]; ring
  have key := stir_real (a := val y - 1 / 2) (b := L - 1) (L := L) (L' := val L') (l1 := val l1)
    (h := val h) (p := val p) (t := val t) (tl := val tl) (c0 := val (f64w wC0))
    (S := val (add64M m p t)) (C := (Real.log (2 * Real.pi) - 1) / 2)
    (corr := Mathri.Real.stirCorr (val y)) (E := Mathri.Real.stirE (val y))
    (by linarith only [h0]) rfl hL35 eL (by linarith only [el1, h2η])
    (by linarith only [eh, h2η]) (by linarith only [ep, h2η]) etl etl1 c0_err C_mem
    ⟨corr_nonneg h0, by
      obtain ⟨a1, a2⟩ := abs_le.1 etl
      obtain ⟨b1, b2⟩ := abs_le.1 etl1
      linarith only [a2, b2, a1]⟩
    (by linarith only [et, h2η]) (by linarith only [eS, h2η]) (stirE_small h0)
  rw [hG]; exact key

/-- `log Γ(y) ≥ 5/2·(y - 1/2)` from `y = 35` on. -/
theorem logGamma_ge {y : ℝ} (hy : 35 ≤ y) : 5 / 2 * (y - 1 / 2) ≤ Real.log (Real.Gamma y) := by
  have hG : Real.log (Real.Gamma y) = (y - 1 / 2) * (Real.log y - 1) +
      (Real.log (2 * Real.pi) - 1) / 2 + Mathri.Real.stirCorr y + Mathri.Real.stirE y := by
    unfold Mathri.Real.stirE Mathri.Real.stirMain; ring
  have hL := log35.trans (Real.log_le_log (by norm_num) hy)
  have hm := mul_le_mul_of_nonneg_left (show 5 / 2 ≤ Real.log y - 1 by linarith only [hL])
    (show 0 ≤ y - 1 / 2 by linarith only [hy])
  have h1 := corr_nonneg hy
  have h2 := C_mem
  have h3 := abs_le.1 (stirE_small hy)
  have h4 : (1 : ℝ) / 2 ^ 45 ≤ 1 / 10 := by norm_num
  linarith only [hG, hm, h1, h2.1, h3.1, h4]

/-- `log Γ(y) ≤ y²` from `y = 35` on. -/
theorem logGamma_le {y : ℝ} (hy : 35 ≤ y) : Real.log (Real.Gamma y) ≤ y ^ 2 := by
  have hy0 : 0 < y := by linarith only [hy]
  have hG : Real.log (Real.Gamma y) = (y - 1 / 2) * (Real.log y - 1) +
      (Real.log (2 * Real.pi) - 1) / 2 + Mathri.Real.stirCorr y + Mathri.Real.stirE y := by
    unfold Mathri.Real.stirE Mathri.Real.stirMain; ring
  have hl := Real.log_le_sub_one_of_pos hy0
  have hm := mul_le_mul_of_nonneg_left (show Real.log y - 1 ≤ y - 2 by linarith only [hl])
    (show 0 ≤ y - 1 / 2 by linarith only [hy])
  have hc : Mathri.Real.stirCorr y ≤ 1 := by
    rw [corr_eq hy0.ne']
    have hT0 : 0 < 1 / y := by positivity
    have hT1 : 1 / y ≤ 1 := by rw [div_le_one hy0]; linarith only [hy]
    have h2 : 0 ≤ (1 / y) ^ 2 := by positivity
    have h4 : (1 / y) ^ 4 ≤ 1 := pow_le_one₀ hT0.le hT1
    have h6 : 0 ≤ (1 / y) ^ 6 := by positivity
    have h2' : (1 / y) ^ 2 ≤ 1 := pow_le_one₀ hT0.le hT1
    have h6' : (1 / y) ^ 6 ≤ 1 := pow_le_one₀ hT0.le hT1
    have h4' : 0 ≤ (1 / y) ^ 4 := by positivity
    exact (mul_le_mul hT1 (by linarith only [h2, h4, h6] : _ ≤ (1 : ℝ))
      (by linarith only [h2', h6', h4', h2, h6]) zero_le_one).trans_eq (one_mul 1)
  have h2 := C_mem
  have h3 := abs_le.1 (stirE_small hy)
  have h4 : (1 : ℝ) / 2 ^ 45 ≤ 1 / 10 := by norm_num
  have e : (y - 1 / 2) * (y - 2) = y ^ 2 - 5 / 2 * y + 1 := by ring
  linarith only [hG, hm, hc, h2.2, h3.2, h4, e, hy]

/-- `log Γ(y)` within `[0, 2]` above `(y - 1/2)·(log y - 1)` from `y = 35` on. -/
theorem logGamma_near {y : ℝ} (hy : 35 ≤ y) :
    (y - 1 / 2) * (Real.log y - 1) ≤ Real.log (Real.Gamma y) ∧
      Real.log (Real.Gamma y) ≤ (y - 1 / 2) * (Real.log y - 1) + 2 := by
  have hy0 : 0 < y := by linarith only [hy]
  have hG : Real.log (Real.Gamma y) = (y - 1 / 2) * (Real.log y - 1) +
      (Real.log (2 * Real.pi) - 1) / 2 + Mathri.Real.stirCorr y + Mathri.Real.stirE y := by
    unfold Mathri.Real.stirE Mathri.Real.stirMain; ring
  have hc : Mathri.Real.stirCorr y ≤ 1 := by
    rw [corr_eq hy0.ne']
    have hT0 : 0 < 1 / y := by positivity
    have hT1 : 1 / y ≤ 1 := by rw [div_le_one hy0]; linarith only [hy]
    have h2 : 0 ≤ (1 / y) ^ 2 := by positivity
    have h4 : (1 / y) ^ 4 ≤ 1 := pow_le_one₀ hT0.le hT1
    have h4' : 0 ≤ (1 / y) ^ 4 := by positivity
    have h6 : 0 ≤ (1 / y) ^ 6 := by positivity
    have h2' : (1 / y) ^ 2 ≤ 1 := pow_le_one₀ hT0.le hT1
    have h6' : (1 / y) ^ 6 ≤ 1 := pow_le_one₀ hT0.le hT1
    exact (mul_le_mul hT1 (by linarith only [h2, h4, h6] : _ ≤ (1 : ℝ))
      (by linarith only [h2', h6', h4', h2, h6]) zero_le_one).trans_eq (one_mul 1)
  have h1 := corr_nonneg hy
  have h2 := C_mem
  have h3 := abs_le.1 (stirE_small hy)
  have h4 : (1 : ℝ) / 2 ^ 45 ≤ 1 / 10 := by norm_num
  constructor <;> linarith only [hG, hc, h1, h2.1, h2.2, h3.1, h3.2, h4]

end Mathri.Lgamma
