/-
Error bounds for the complex functions: relative errors through products, quotients, sums of one
sign and square roots in binary64 (`Rel`), correctly rounded real results as such (`Rel.of_rn`), and
the last step to a promise on one part: `rnd` to binary32 (`close32_rnd`) and binary64 itself
(`close64_of_rel`).
-/
module

public import Mathri.Complex.Basic
import Mathri.F32.EFT
import Mathri.F64.Exact
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.RoundedDifference

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val rndF extF)

/-! ## Rounding to binary32, either sign -/

private theorem rnd_dyadic (x : Model FloatFormat.binary64) (hx : x.isFinite = true) :
    ∃ d : FloatLib.Numerics.Dyadic, d.toReal = x.toReal ∧
      Model.cast FloatFormat.binary64 FloatFormat.binary32 x =
        Model.roundDyadic FloatFormat.binary32 d := by
  have hnan := Model.isNaN_eq_false_of_isFinite_eq_true x hx
  have hinf := Model.isInfinite_eq_false_of_isFinite_eq_true x hx
  obtain ⟨d, hd⟩ := Model.exists_toDyadic?_of_isFinite hx
  refine ⟨d, by rw [Model.toReal_eq, hd], ?_⟩
  simp only [Model.cast, Model.Internal.Nearest.cast, hnan, hinf, Bool.false_eq_true, dite_false]
  rw [dite_eq_right_of_eq_false (by decide), dite_eq_right_of_eq_false (by decide)]
  simp [hd]

private theorem dyadic_neg_true (d : FloatLib.Numerics.Dyadic) (h : d.toReal < 0) :
    d.negative = true := by
  rcases d with ⟨s, m, e⟩
  cases s
  · exfalso
    simp only [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.cast_signedSignificand,
      Bool.false_eq_true, ite_false] at h
    have : (0 : ℝ) ≤ (m : ℝ) * 2 ^ e := mul_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num) _).le
    linarith only [h, this]
  · rfl

private theorem roundAt32_neg (v : ℝ) : Model.roundAt F32.fmt (-v) = -Model.roundAt F32.fmt v :=
  Model.roundAt_neg_nearest (fmt := F32.fmt) v

/-- `rnd` is the nearest-even binary32 rounding of a value below the overflow threshold
`2^128 - 2^103` in magnitude. -/
theorem rnd_fin {a : Binary64} (ha : Fin64 a)
    (h : |val a| < 340282356779733661637539395458142568448) :
    F32.Fin32 (rndF a) ∧ F32.val (rndF a) = Model.roundAt F32.fmt (val a) := by
  rcases le_total 0 (val a) with h0 | h0
  · exact F64.rnd_spec_ovf ha h0 (by rwa [abs_of_nonneg h0] at h)
  obtain ⟨d, hd, hc⟩ := rnd_dyadic (ExecFloat.Binary.toModel a) ha
  have hv : val a = d.toReal := hd.symm
  have hr : |Model.roundAt F32.fmt (val a)| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    have := F64.round32_le_max (abs_nonneg _) h
    rwa [abs_of_nonpos h0, roundAt32_neg, abs_neg] at this
  rw [hv] at hr
  obtain ⟨h1, h2⟩ := (Model.roundDyadic_spec F32.fmt d).1 hr
  have hfin : (Model.cast FloatFormat.binary64 FloatFormat.binary32
      (ExecFloat.Binary.toModel a)).isFinite = true := by rw [hc]; exact h1
  have hval : (Model.cast FloatFormat.binary64 FloatFormat.binary32
      (ExecFloat.Binary.toModel a)).toReal = Model.roundAt F32.fmt (val a) := by
    rw [hc, hv]; exact h2
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans hfin, ?_⟩
  unfold rndF F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans hval

/-- `rnd` gives `-∞` from the overflow threshold down. -/
theorem rnd_ninf {a : Binary64} (ha : Fin64 a)
    (h : val a ≤ -340282356779733661637539395458142568448) :
    rndF a = ExecFloat.Binary.ofNatBits 0xff800000 := by
  obtain ⟨d, hd, hc⟩ := rnd_dyadic (ExecFloat.Binary.toModel a) ha
  have hv : val a = d.toReal := hd.symm
  have hg := F64.round32_gt_max (v := -val a) (by linarith only [h])
  have hbig : ¬ |Model.roundAt F32.fmt d.toReal| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [← hv]
    refine fun hle => hg (le_trans ?_ hle)
    rw [roundAt32_neg]; exact neg_le_abs _
  have hneg : d.negative = true := dyadic_neg_true d (by
    rw [← hv]
    exact lt_of_le_of_lt h (by norm_num))
  have ho : Model.roundDyadic F32.fmt d = Model.nativeOverflow F32.fmt d.negative :=
    (Model.roundDyadic_spec F32.fmt d).2 (by
      rw [F32.posMax_eq] at hbig ⊢; norm_num at hbig ⊢; exact hbig)
  unfold rndF
  rw [hc]
  rw [ho, hneg]
  decide

/-- An ulp is at least the least subnormal. -/
theorem ulp32_ge_sub (v : ℝ) : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp v := by
  obtain ⟨c, h, hc, -⟩ := F32.ulp_spec v
  rw [hc]; exact zpow_le_zpow_right₀ (by norm_num) h

theorem ulp32_ge_rel (v : ℝ) : (2 : ℝ) ^ (-24 : ℤ) * |v| ≤ F32.ulp v := by
  obtain ⟨c, -, hc, hv, -⟩ := F32.ulp_spec v
  rw [hc, show c = -24 + (c + 24) by ring, zpow_add₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left (by simpa using hv.le) (by positivity)

theorem ulp64_ge_sub (v : ℝ) : (2 : ℝ) ^ (-1074 : ℤ) ≤ F64.ulp v := by
  obtain ⟨c, h, hc, -⟩ := F64.ulp_spec v
  rw [hc]; exact zpow_le_zpow_right₀ (by norm_num) h

private theorem half_ulp {e a b c d g : ℝ} (h : e ≤ a + d) (h1 : b ≤ g) (h2 : c ≤ g)
    (hd : d ≤ c / 4) (ha : a = b / 4) : e ≤ g / 2 := by linarith only [h, h1, h2, hd, ha]

/-- **The last step to binary32.** A finite binary64 within `2^-26` of `v`, relatively (and up to a
tiny absolute error), rounds to within one binary32 ulp of `v`, `±∞` included. -/
theorem close32_rnd {w : Binary64} {v : ℝ} (hw : Fin64 w)
    (h : |val w - v| ≤ 2 ^ (-26 : ℤ) * |v| + 2 ^ (-200 : ℤ)) : Close32 (rndF w) v 0 := by
  have hu1 := ulp32_ge_rel v
  have hu2 := ulp32_ge_sub v
  have e200 : (2 : ℝ) ^ (-200 : ℤ) ≤ 2 ^ (-149 : ℤ) / 4 := by norm_num
  have e26 : (2 : ℝ) ^ (-26 : ℤ) * |v| = 2 ^ (-24 : ℤ) * |v| / 4 := by
    rw [show (2 : ℝ) ^ (-26 : ℤ) = 2 ^ (-24 : ℤ) / 4 by norm_num]; ring
  by_cases hb : |val w| < 340282356779733661637539395458142568448
  · obtain ⟨h1, h2⟩ := rnd_fin hw hb
    refine .inl ⟨h1, ?_⟩
    rw [h2, zpow_zero, one_mul]
    exact F32.faithful (half_ulp h hu1 hu2 e200 e26)
  · have hb' := not_lt.1 hb
    have e200' : (2 : ℝ) ^ (-200 : ℤ) ≤ 1 := by norm_num
    have ev : (2 : ℝ) ^ (-26 : ℤ) = 1 / 67108864 := by norm_num
    rw [ev] at h
    have hv : 340282351000000000000000000000000000000 ≤ |v| := by
      have h3 := abs_sub_abs_le_abs_sub (val w) v
      linarith only [h, h3, hb', e200']
    have hul : (2 : ℝ) ^ (104 : ℤ) ≤ F32.ulp v :=
      F32.ulp_ge_pow (E := 127) (le_trans (by norm_num) hv)
    have e104 : (2 : ℝ) ^ (104 : ℤ) = 20282409603651670423947251286016 := by norm_num
    rw [e104] at hul
    refine .inr ⟨?_, ?_⟩
    · unfold infOf32
      rcases le_or_gt 0 v with h0 | h0
      · rw [ite_eq_right (not_lt.2 h0)]
        rw [abs_of_nonneg h0] at h hv
        have := (abs_le.1 h).1
        have hw0 : 0 ≤ val w := by linarith only [this, hv, e200']
        rw [abs_of_nonneg hw0] at hb'
        exact F64.rnd_inf hw hb'
      · rw [ite_eq_left h0]
        rw [abs_of_neg h0] at h hv
        have := (abs_le.1 h).2
        have hw0 : val w ≤ 0 := by linarith only [this, hv, e200']
        rw [abs_of_nonpos hw0] at hb'
        exact rnd_ninf hw (by linarith only [hb'])
    · have h3 := abs_sub_abs_le_abs_sub (val w) v
      rw [zpow_zero, one_mul]
      unfold max32
      -- `|v| ≥ (2^128 - 2^103)(1 - 2^-26)`, up to the tiny error
      linarith only [h, h3, hb', e200', hul]

/-! ## Relative errors in binary64 -/

/-- `w` is finite and within the relative error `k` of `v`. -/
def Rel (w : Binary64) (v k : ℝ) : Prop := Fin64 w ∧ |val w - v| ≤ k * |v|

/-- The normal range, with a margin at both ends: here an operation adds a relative error `2^-53`. -/
def Nml (v : ℝ) : Prop := (2 : ℝ) ^ (-1021 : ℤ) ≤ |v| ∧ |v| ≤ 2 ^ (1022 : ℤ)

theorem Rel.mono {w : Binary64} {v k l : ℝ} (h : Rel w v k) (hkl : k ≤ l) : Rel w v l :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hkl (abs_nonneg _))⟩

theorem Rel.exact {w : Binary64} (h : Fin64 w) : Rel w (val w) 0 := ⟨h, by simp⟩

theorem Rel.neg {w : Binary64} {v k : ℝ} (h : Rel w v k) : Rel (-w) (-v) k :=
  ⟨F64.neg_fin h.1, by rw [F64.val_neg h.1, abs_neg, ← abs_neg]; convert h.2 using 2; ring⟩

/-- Rounding a nonzero real of the normal range errs by at most `2^-53`, relatively. -/
theorem rn_rel {v : ℝ} (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) :
    |Model.roundAt F64.fmt v - v| ≤ 2 ^ (-53 : ℤ) * |v| := by
  have hv : v ≠ 0 := by
    rintro rfl; rw [abs_zero] at h; exact absurd h (not_le.2 (by positivity))
  obtain ⟨E, h1, h2⟩ := F64.exists_binade hv
  by_cases hE : -1021 ≤ E
  · refine (F64.round_near v E hE h1 h2).1.trans ?_
    rw [show E - 53 = -53 + E by ring, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · have hE' : -1022 ≤ E := by
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt h2)
      omega
    have := F64.round_err v
    -- in the lowest normal binade the grid is that of the subnormals
    obtain ⟨c, hc, hu, -, -⟩ := F64.ulp_spec v
    have hle : F64.ulp v ≤ 2 ^ (-1074 : ℤ) :=
      (F64.ulp_le_of_lt hv (E := -1021) (by norm_num) (h2.trans_le
        (zpow_le_zpow_right₀ (by norm_num) (by omega)))).trans (by norm_num)
    have hh : |Model.roundAt F64.fmt v - v| ≤ F64.ulp v / 2 := by
      have := Model.abs_roundAt_sub_le F64.fmt v
      refine this.trans (le_of_eq ?_)
      unfold Model.halfUlpAt F64.ulp; ring
    refine hh.trans ((div_le_div_of_nonneg_right hle (by norm_num)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← zpow_add₀ (by norm_num), show (-53 + -1022 : ℤ) = -1074 - 1 by norm_num,
      zpow_sub_one₀ (by norm_num), div_eq_mul_inv]

/-- A correctly rounded result (as the `…SpecCR` promises give it) of a real in the normal range,
or 0. -/
theorem Rel.of_rn {w : Binary64} {v : ℝ}
    (h : Fin64 w ∧ val w = Model.roundAt F64.fmt v)
    (hv : v = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) : Rel w v (2 ^ (-53 : ℤ)) := by
  refine ⟨h.1, ?_⟩
  rw [h.2]
  rcases hv with rfl | hv
  · rw [F64.roundAt_of_onGrid F64.onGrid_zero]; simp
  · exact rn_rel hv

/-- Any correctly rounded result, with the absolute error of the subnormals. -/
theorem rn_abs_err {w : Binary64} {v : ℝ} (h : Fin64 w ∧ val w = Model.roundAt F64.fmt v) :
    |val w - v| ≤ 2 ^ (-53 : ℤ) * |v| + 2 ^ (-1074 : ℤ) := by
  rw [h.2]
  by_cases hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|
  · exact (rn_rel hv).trans (le_add_of_nonneg_right (by positivity))
  · have := F64.round_err v
    refine this.trans ?_
    unfold F64.u F64.η
    gcongr <;> norm_num

/-- The rounding of `z`, `z` near `v`: relative errors compose. -/
theorem rel_round {z v k : ℝ} (hz : |z - v| ≤ k * |v|)
    (hn : v = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |z|) :
    |Model.roundAt F64.fmt z - v| ≤ (k + 2 ^ (-53 : ℤ) * (1 + k)) * |v| := by
  rcases hn with rfl | hn
  · have : z = 0 := by simpa using hz
    rw [this, F64.roundAt_of_onGrid F64.onGrid_zero]; simp
  · have h1 := rn_rel hn
    have h2 : |z| ≤ (1 + k) * |v| := by
      have := abs_sub_abs_le_abs_sub z v
      linarith only [this, hz]
    have h3 := abs_sub_le (Model.roundAt F64.fmt z) z v
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
    linarith only [h1, h3, h4, hz]

/-- With `k ≤ 1/4`, a value near a normal one is in range itself. -/
theorem near_range {z v k : ℝ} (hk : k ≤ 1 / 4) (hz : |z - v| ≤ k * |v|) (hv : Nml v) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ |z| ∧ |z| ≤ 2 ^ (1023 : ℤ) := by
  have h1 := abs_sub_abs_le_abs_sub z v
  have h2 := abs_sub_abs_le_abs_sub v z
  rw [abs_sub_comm] at h2
  have h3 := mul_le_mul_of_nonneg_right hk (abs_nonneg v)
  have h4 := abs_nonneg v
  constructor
  · have := hv.1
    rw [show (-1021 : ℤ) = 1 + -1022 by norm_num, zpow_add₀ (by norm_num), zpow_one] at this
    linarith only [this, h2, h3, h4, hz]
  · have := hv.2
    rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    have hp : (0 : ℝ) < 2 ^ (1022 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (1022 : ℤ) = M at this hp ⊢
    linarith only [this, h1, h3, h4, hz, hp]

/-- A real operation's result `z`, relatively `k` from `v`, rounded. -/
theorem Rel.of_op {w : Binary64} {z v k l : ℝ} (hk : k ≤ 1 / 4)
    (hz : |z - v| ≤ k * |v|) (hv : v = 0 ∨ Nml v)
    (hw : |z| ≤ 2 ^ (1023 : ℤ) → Fin64 w ∧ val w = Model.roundAt F64.fmt z)
    (hl : k + 2 ^ (-53 : ℤ) * (1 + k) ≤ l) : Rel w v l := by
  have hz' : |z| ≤ 2 ^ (1023 : ℤ) := by
    rcases hv with rfl | hv
    · have : z = 0 := by simpa using hz
      rw [this, abs_zero]; positivity
    · exact (near_range hk hz hv).2
  obtain ⟨h1, h2⟩ := hw hz'
  refine Rel.mono ⟨h1, ?_⟩ hl
  rw [h2]
  exact rel_round hz (hv.imp id fun hv => (near_range hk hz hv).1)

theorem mul_rel {a b x y j k : ℝ} (hj : 0 ≤ j) (ha : |a - x| ≤ j * |x|)
    (hb : |b - y| ≤ k * |y|) : |a * b - x * y| ≤ (j + k + j * k) * |x * y| := by
  have e : a * b - x * y = (a - x) * (b - y) + (a - x) * y + x * (b - y) := by ring
  have h1 : |(a - x) * (b - y)| ≤ j * |x| * (k * |y|) := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
  have h2 : |(a - x) * y| ≤ j * |x| * |y| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have h3 : |x * (b - y)| ≤ |x| * (k * |y|) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  rw [e, abs_mul x y]
  refine (abs_add_le _ _).trans ?_
  have h4 := abs_add_le ((a - x) * (b - y)) ((a - x) * y)
  linarith only [h1, h2, h3, h4]

theorem Rel.mul {a b : Binary64} {x y j k l : ℝ} (ha : Rel a x j) (hb : Rel b y k)
    (hj : 0 ≤ j) (hjk : j + k + j * k ≤ 1 / 4) (hv : x * y = 0 ∨ Nml (x * y))
    (hl : j + k + j * k + 2 ^ (-53 : ℤ) * (1 + (j + k + j * k)) ≤ l) : Rel (a * b) (x * y) l :=
  .of_op hjk (mul_rel hj ha.2 hb.2) hv
    (fun h => ⟨F64.mul_fin ha.1 hb.1 h, F64.mul_val (F64.mul_fin ha.1 hb.1 h)⟩) hl

theorem div_rel {a b x y j k : ℝ} (hy : y ≠ 0) (hk : k < 1)
    (ha : |a - x| ≤ j * |x|) (hb : |b - y| ≤ k * |y|) :
    b ≠ 0 ∧ |a / b - x / y| ≤ (j + k) / (1 - k) * |x / y| := by
  have hy' := abs_pos.2 hy
  have hb' : (1 - k) * |y| ≤ |b| := by
    have := abs_sub_abs_le_abs_sub y b
    rw [abs_sub_comm] at this
    linarith only [this, hb]
  have hb0 : 0 < |b| := lt_of_lt_of_le (mul_pos (by linarith only [hk]) hy') hb'
  refine ⟨abs_pos.1 hb0, ?_⟩
  have hbne := abs_pos.1 hb0
  have e : a / b - x / y = ((a - x) * y - x * (b - y)) / (b * y) := by field_simp; ring
  have hn : |(a - x) * y - x * (b - y)| ≤ (j + k) * (|x| * |y|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right ha (abs_nonneg y)
    have h2 := mul_le_mul_of_nonneg_left hb (abs_nonneg x)
    linarith only [h1, h2]
  rw [e, abs_div, abs_mul b y, abs_div, div_le_iff₀ (by positivity)]
  have h1k : 0 < 1 - k := by linarith only [hk]
  have hR : 0 ≤ (j + k) * (|x| * |y|) := (abs_nonneg _).trans hn
  have : (j + k) / (1 - k) * (|x| / |y|) * (|b| * |y|) =
      (j + k) * (|x| * |y|) * (|b| / ((1 - k) * |y|)) := by field_simp
  rw [this]
  refine hn.trans (le_mul_of_one_le_right hR ?_)
  rw [le_div_iff₀ (by positivity), one_mul]; exact hb'

theorem Rel.div {a b : Binary64} {x y j k l : ℝ} (ha : Rel a x j) (hb : Rel b y k)
    (hy : y ≠ 0) (hk1 : k < 1) (hjk : (j + k) / (1 - k) ≤ 1 / 4)
    (hv : x / y = 0 ∨ Nml (x / y))
    (hl : (j + k) / (1 - k) + 2 ^ (-53 : ℤ) * (1 + (j + k) / (1 - k)) ≤ l) :
    Rel (a / b) (x / y) l := by
  obtain ⟨hb0, he⟩ := div_rel hy hk1 ha.2 hb.2
  exact .of_op hjk he hv
    (fun h => ⟨F64.div_fin ha.1 hb.1 hb0 h, F64.div_val hb.1 (F64.div_fin ha.1 hb.1 hb0 h)⟩) hl

/-- A sum of two reals of one sign: the errors do not grow. -/
theorem add_rel {a b x y k : ℝ} (hxy : 0 ≤ x * y) (ha : |a - x| ≤ k * |x|)
    (hb : |b - y| ≤ k * |y|) : |a + b - (x + y)| ≤ k * |x + y| := by
  have : |x + y| = |x| + |y| := by
    rcases mul_nonneg_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (add_nonneg h1 h2)]
    · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (add_nonpos h1 h2)]; ring
  rw [this, show a + b - (x + y) = (a - x) + (b - y) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [ha, hb]

theorem Rel.add {a b : Binary64} {x y k l : ℝ} (ha : Rel a x k) (hb : Rel b y k)
    (hxy : 0 ≤ x * y) (hk : k ≤ 1 / 4) (hv : x + y = 0 ∨ Nml (x + y))
    (hl : k + 2 ^ (-53 : ℤ) * (1 + k) ≤ l) : Rel (a + b) (x + y) l :=
  .of_op hk (add_rel hxy ha.2 hb.2) hv
    (fun h => ⟨F64.add_fin ha.1 hb.1 h, F64.add_val (F64.add_fin ha.1 hb.1 h)⟩) hl

/-- The square root does not increase a relative error. -/
theorem sqrt_rel {a x k : ℝ} (hx : 0 ≤ x) (hk : k ≤ 1) (ha : |a - x| ≤ k * |x|) :
    0 ≤ a ∧ |√a - √x| ≤ k * |√x| := by
  rw [abs_of_nonneg hx] at ha
  have ha0 : 0 ≤ a := by
    have := (abs_le.1 ha).1
    have := mul_le_mul_of_nonneg_right hk hx
    linarith
  refine ⟨ha0, ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  rcases eq_or_lt_of_le hx with rfl | hx
  · have : a = 0 := by simpa using ha
    simp [this]
  have hs := Real.sqrt_pos.2 hx
  have e : (√a - √x) * (√a + √x) = a - x := by
    have h1 := Real.mul_self_sqrt ha0
    have h2 := Real.mul_self_sqrt hx.le
    linear_combination h1 - h2
  have h3 : |√a - √x| * √x ≤ |a - x| := by
    rw [← e, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg a)).trans (le_abs_self _)
  have h4 : k * √x * √x = k * x := by rw [mul_assoc, Real.mul_self_sqrt hx.le]
  exact le_of_mul_le_mul_right (by rw [h4]; exact h3.trans ha) hs

theorem Rel.sqrt {a : Binary64} {x k l : ℝ} (ha : Rel a x k) (hx : 0 ≤ x)
    (hk : k ≤ 1 / 4) (hv : √x = 0 ∨ Nml (√x)) (hl : k + 2 ^ (-53 : ℤ) * (1 + k) ≤ l) :
    Rel (ExecFloat.Binary.sqrt a) (√x) l := by
  obtain ⟨h0, he⟩ := sqrt_rel hx (hk.trans (by norm_num)) ha.2
  exact .of_op hk he hv (fun _ => ⟨F64.sqrt_fin ha.1 h0, F64.sqrt_val ha.1 h0⟩) hl

/-! ## The last step -/

/-- From a relative error of a binary64 value to binary32. -/
theorem Rel.close32 {w : Binary64} {v k : ℝ} (h : Rel w v k) (hk : k ≤ 2 ^ (-26 : ℤ)) :
    Close32 (rndF w) v 0 :=
  close32_rnd h.1 ((h.mono hk).2.trans (le_add_of_nonneg_right (by positivity)))

/-- From a relative error, and an absolute one in units of the least subnormal, to binary64 ulps. -/
theorem close64_of_rel {w : Binary64} {v k j : ℝ} {p : ℤ} (hw : Fin64 w) (hk : 0 ≤ k) (hj : 0 ≤ j)
    (h : |val w - v| ≤ k * |v| + j * 2 ^ (-1074 : ℤ)) (hp : k * 2 ^ (53 : ℤ) + j ≤ 2 ^ p) :
    F64.Close64 w v p := by
  refine .inl ⟨hw, h.trans ?_⟩
  have h1 := F64.ulp_ge v
  have h2 := ulp64_ge_sub v
  have h3 : k * |v| = k * 2 ^ (53 : ℤ) * (2 ^ (-53 : ℤ) * |v|) := by
    have : (2 : ℝ) ^ (53 : ℤ) * 2 ^ (-53 : ℤ) = 1 := by norm_num
    linear_combination (-(k * |v|)) * this
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ k * 2 ^ (53 : ℤ) by positivity)
  have h5 := mul_le_mul_of_nonneg_left h2 hj
  have h6 := mul_le_mul_of_nonneg_right hp (ulp64_nonneg v)
  rw [h3]
  linarith only [h4, h5, h6]

theorem Rel.close64 {w : Binary64} {v k : ℝ} {p : ℤ} (h : Rel w v k) (hk : 0 ≤ k)
    (hp : k * 2 ^ (53 : ℤ) ≤ 2 ^ p) : F64.Close64 w v p :=
  close64_of_rel h.1 hk le_rfl (by simpa using h.2) (by simpa using hp)

end Mathri.Complex
