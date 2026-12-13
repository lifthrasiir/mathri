/-
Rounding facts for the binary64 `atan` fast-path core (`Mathri.Atan.a64K2`):

* `rn_below`: a real below `2^(E+1)` rounds to within `2^(E-53)` (half the spacing of the binade
  under `2^(E+1)`), whatever its binade;
* `a64_prod_big`: `Mathri.NoFma.nf_prod2` for factors `a` down to `2^-400` (with `|p| ≤ |a·b|`);
* `a64Prod_any`: the split product `a64Prod a b` for any finite `|a| ≤ 2` and `1/2 ≤ |b| ≤ 4`,
  the absolute `2^-190` covering the tiny (even subnormal) `a`.
-/
module

public import Mathri.Atan.F64.RedEFT
import Mathri.F64.Word
import Mathri.Sin.F64.PHR
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Rounding below `2^(E+1)` moves a real by at most `2^(E-53)`. -/
theorem rn_below (v : ℝ) (E : ℤ) (hE : -1021 ≤ E) (h2 : |v| < 2 ^ (E + 1)) :
    |Model.roundAt fmt v - v| ≤ 2 ^ (E - 53) := by
  have hg := two_zpow_pos (E - 52)
  set g : ℝ := 2 ^ (E - 52) with hgdef
  have h24 : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * g := by
    rw [hgdef, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hvg : |v / g| < 2 ^ 53 := by
    rw [abs_div, abs_of_pos hg, div_lt_iff₀ hg, ← h24]; exact h2
  have hvg' := abs_lt.1 hvg
  set n0 := ⌊v / g⌋ with hn0
  have hf0 : (n0 : ℝ) ≤ v / g := Int.floor_le _
  have hf1 : v / g < n0 + 1 := Int.lt_floor_add_one _
  have hb0 : |n0| ≤ 2 ^ 53 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 53 : ℝ) < n0 + 1 := by linarith
      have : (-2 ^ 53 : ℤ) < n0 + 1 := by exact_mod_cast this
      omega
    · have : (n0 : ℝ) < 2 ^ 53 := by linarith
      have : n0 < (2 ^ 53 : ℤ) := by exact_mod_cast this
      omega
  have hb1 : |n0 + 1| ≤ 2 ^ 53 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 53 : ℝ) < n0 + 1 := by linarith
      have : (-2 ^ 53 : ℤ) < n0 + 1 := by exact_mod_cast this
      omega
    · have : (n0 : ℝ) < 2 ^ 53 := by linarith
      have : n0 < (2 ^ 53 : ℤ) := by exact_mod_cast this
      omega
  have g0 := onGrid_of_int_le n0 (E - 52) hb0 (by omega)
  have g1 := onGrid_of_int_le (n0 + 1) (E - 52) hb1 (by omega)
  have d0 := round_nearest g0 v
  have d1 := round_nearest g1 v
  have e0 : v - n0 * g ≤ g := by
    have := (mul_le_mul_of_nonneg_right hf1.le hg.le); rw [div_mul_cancel₀ _ hg.ne'] at this
    linarith
  have e0' : 0 ≤ v - n0 * g := by
    have := (mul_le_mul_of_nonneg_right hf0 hg.le); rw [div_mul_cancel₀ _ hg.ne'] at this
    linarith
  rw [abs_of_nonpos (show (n0 : ℝ) * g - v ≤ 0 by linarith)] at d0
  push_cast at d1
  rw [add_mul, one_mul, abs_of_nonneg (show 0 ≤ (n0 : ℝ) * g + g - v by linarith)] at d1
  have : (2 : ℝ) ^ (E - 53) = g / 2 := by
    rw [hgdef, show E - 53 = (E - 52) + (-1) by ring, zpow_add₀ (by norm_num)]; norm_num; ring
  rw [this]
  linarith

set_option maxRecDepth 10000 in
/-- The high part of a tiny `a` is finite and tiny. -/
private theorem hi_tiny {a : Binary64} (fa : Fin64 a) (ha : |val a| < 1 / 2 ^ 400) :
    Fin64 (hi a 27) ∧ |val (hi a 27)| ≤ 1 / 2 ^ 400 := by
  by_cases hn : val a = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |val a|
  · obtain ⟨f, -, -, -, h⟩ := hi_spec fa hn 27 ⟨by norm_num, by norm_num⟩
    exact ⟨f, h.trans ha.le⟩
  have hw := toNatBits_lt64 a
  have hfw := (fin_iff_word64 a).1 fa
  have hE0 : ExecFloat.Binary.toNatBits a / 2 ^ 52 % 2048 = 0 := by
    by_contra hc
    exact hn (Or.inr (by
      have := (le_abs_of_word fa (T := 1) le_rfl (by omega)).1
      simpa using this))
  have hW := hiWord_eq a 27 (by norm_num)
  have hw' : hiWord a 27 < 2 ^ 64 := by omega
  have hE' : hiWord a 27 / 2 ^ 52 % 2048 = 0 := by rw [hW]; omega
  have f := fin_ofNatBits (hiWord a 27) hw' (by omega)
  refine ⟨f, ?_⟩
  have hb := toNatBits_ofNatBits64 (hiWord a 27) hw'
  have := abs_lt_of_word f (T := 1) le_rfl (by
    show ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (hiWord a 27) : Binary64) /
      2 ^ 52 % 2048 < 1
    rw [hb]; omega)
  refine this.le.trans ?_
  norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **The split product** (`Mathri.NoFma.nf_prod2` with `2^-400` for `2^-64`), for `2^-400 ≤ |a| ≤ 2` and `|b| ≤ 2^64`,
`b` zero or at least `2^-200`: `p = hi(a, 27)·hi(b, 26)` is exact, within `2^-23·|a|·|b|` of `a·b`, and
`pe = hi(a, 27)·(b - hi(b, 26)) + (a - hi(a, 27))·b` is within `2^-73·|a|·|b| + 2^-190` of
`a·b - p`. -/
theorem a64_prod_big {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha0 : 1 / 2 ^ 400 ≤ |val a|)
    (ha1 : |val a| ≤ 2) (hb0 : val b = 0 ∨ 1 / 2 ^ 200 ≤ |val b|) (hb1 : |val b| ≤ 2 ^ 64) :
    Fin64 (hi a 27 * hi b 26) ∧ Fin64 (hi a 27 * (b - hi b 26) + (a - hi a 27) * b) ∧
      |val a * val b - val (hi a 27 * hi b 26)| ≤ 1 / 2 ^ 23 * (|val a| * |val b|) ∧
      |val (hi a 27 * (b - hi b 26) + (a - hi a 27) * b) -
        (val a * val b - val (hi a 27 * hi b 26))| ≤
        1 / 2 ^ 73 * (|val a| * |val b|) + 1 / 2 ^ 190 ∧
      |val (hi a 27 * hi b 26)| ≤ |val a| * |val b| := by
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 200 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  have nrm : ∀ {v : ℝ}, 1 / 2 ^ 200 ≤ |v| → v = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := fun h => by
    right
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -200)).trans ?_
    rw [show (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 by norm_num]; exact h
  obtain ⟨fah, ⟨M1, e1, hM1e, hM1, -⟩, ga, hal, hab⟩ :=
    hi_spec fa (Or.inr (le_trans (by
      rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by norm_num]; norm_num) ha0)) 27
      ⟨by norm_num, by norm_num⟩
  obtain ⟨fbh, ⟨M2, e2, hM2e, hM2, -⟩, gb, hbl, hbb⟩ :=
    hi_spec fb (hb0.elim Or.inl nrm) 26 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hal
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num] at hbl
  generalize hi a 27 = ah at fah hM1e ga hal hab ⊢
  generalize hi b 26 = bh at fbh hM2e gb hbl hbb ⊢
  set P := |val a| * |val b| with hP
  have hA0 := abs_nonneg (val a)
  have hB0 := abs_nonneg (val b)
  have hP0 : 0 ≤ P := mul_nonneg hA0 hB0
  have hP1 : P ≤ 2 ^ 65 := by
    calc P ≤ 2 * 2 ^ 64 := mul_le_mul ha1 hb1 hB0 (by norm_num)
      _ = 2 ^ 65 := by norm_num
  -- `p = ah·bh`, exact
  have hpb : |val ah * val bh| ≤ P := by
    rw [abs_mul]; exact mul_le_mul hab hbb (abs_nonneg _) hA0
  have fp : Fin64 (ah * bh) := mul_fin fah fbh (big (by linarith only [hpb, hP1]))
  have hpv : val (ah * bh) = val ah * val bh := by
    refine mul_exact fp ?_
    rcases hb0 with hb0 | hb0
    · have : val bh = 0 := abs_nonpos_iff.1 (by rw [hb0, abs_zero] at hbb; exact hbb)
      rw [this, mul_zero]; exact onGrid_zero
    rw [mul_comm]
    refine onGrid_mul_split hM2e hM1e (by simpa using hM2) (by simpa using hM1) ?_ ?_
    · refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -202)).trans ?_
      rw [show (2 : ℝ) ^ (-202 : ℤ) = 1 / 2 ^ 202 by norm_num]
      have : |val b| ≤ |val bh| + |val b - val bh| := by
        have := abs_add_le (val bh) (val b - val bh); rwa [add_sub_cancel] at this
      linarith only [this, hbl, hb0]
    · refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -402)).trans ?_
      rw [show (2 : ℝ) ^ (-402 : ℤ) = 1 / 2 ^ 402 by norm_num]
      have : |val a| ≤ |val ah| + |val a - val ah| := by
        have := abs_add_le (val ah) (val a - val ah); rwa [add_sub_cancel] at this
      linarith only [this, hal, ha0]
  -- the remainders
  have fbl : Fin64 (b - bh) := sub_fin fb fbh (big (by
    have := abs_sub (val b) (val bh); linarith only [this, hbb, hb1]))
  have hblv : val (b - bh) = val b - val bh := sub_exact fbl gb
  have fal : Fin64 (a - ah) := sub_fin fa fah (big (by
    have := abs_sub (val a) (val ah); linarith only [this, hab, ha1]))
  have halv : val (a - ah) = val a - val ah := sub_exact fal ga
  -- `q1 = RN(ah·(b - bh))`, `q2 = RN((a - ah)·b)`
  have t1 : |val ah * val (b - bh)| ≤ 1 / 2 ^ 26 * P := by
    rw [hblv, abs_mul]
    calc |val ah| * |val b - val bh| ≤ |val a| * (1 / 2 ^ 26 * |val b|) :=
          mul_le_mul hab hbl (abs_nonneg _) hA0
      _ = _ := by rw [hP]; ring
  have t2 : |val (a - ah) * val b| ≤ 1 / 2 ^ 25 * P := by
    rw [halv, abs_mul]
    calc |val a - val ah| * |val b| ≤ (1 / 2 ^ 25 * |val a|) * |val b| :=
          mul_le_mul_of_nonneg_right hal hB0
      _ = _ := by rw [hP]; ring
  have fq1 : Fin64 (ah * (b - bh)) := mul_fin fah fbl (big (by linarith only [t1, hP1]))
  have eq1 := rnd200 (val ah * val (b - bh))
  rw [← mul_val fq1] at eq1
  have fq2 : Fin64 ((a - ah) * b) := mul_fin fal fb (big (by linarith only [t2, hP1]))
  have eq2 := rnd200 (val (a - ah) * val b)
  rw [← mul_val fq2] at eq2
  have bq1 : |val (ah * (b - bh))| ≤ 1 / 2 ^ 25 * P + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val (ah * (b - bh))) (val ah * val (b - bh))
    linarith only [this, eq1, t1, hP0]
  have bq2 : |val ((a - ah) * b)| ≤ 1 / 2 ^ 24 * P + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val ((a - ah) * b)) (val (a - ah) * val b)
    linarith only [this, eq2, t2, hP0]
  have tq : |val (ah * (b - bh)) + val ((a - ah) * b)| ≤ 1 / 2 ^ 23 * P + 2 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [bq1, bq2, hP0])
  have fpe : Fin64 (ah * (b - bh) + (a - ah) * b) := add_fin fq1 fq2 (big (by
    linarith only [tq, hP1]))
  have epe := rnd200 (val (ah * (b - bh)) + val ((a - ah) * b))
  rw [← add_val fpe] at epe
  have ept : val a * val b - val (ah * bh) = val ah * val (b - bh) + val (a - ah) * val b := by
    rw [hpv, hblv, halv]; ring
  refine ⟨fp, fpe, ?_, ?_, by rw [hpv]; exact hpb⟩
  · rw [ept]; exact (abs_add_le _ _).trans (by linarith only [t1, t2, hP0])
  · rw [ept]
    have e : val (ah * (b - bh) + (a - ah) * b) - (val ah * val (b - bh) + val (a - ah) * val b) =
        (val (ah * (b - bh) + (a - ah) * b) - (val (ah * (b - bh)) + val ((a - ah) * b))) +
          (val (ah * (b - bh)) - val ah * val (b - bh)) +
          (val ((a - ah) * b) - val (a - ah) * val b) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add epe eq1)) eq2)
      |>.trans ?_
    linarith only [tq, t1, t2, hP0]


set_option maxRecDepth 10000 in
/-- **The split product** `a64Prod a b` for `|a| ≤ 2`, `1/2 ≤ |b| ≤ 4`. -/
theorem a64Prod_any {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha1 : |val a| ≤ 2)
    (hb0 : 1 / 2 ≤ |val b|) (hb1 : |val b| ≤ 4) :
    Fin64 (a64Prod a b).1 ∧ Fin64 (a64Prod a b).2 ∧
      |val a * val b - val (a64Prod a b).1| ≤ 1 / 2 ^ 23 * (|val a| * |val b|) + 1 / 2 ^ 190 ∧
      |val (a64Prod a b).2 - (val a * val b - val (a64Prod a b).1)| ≤
        1 / 2 ^ 73 * (|val a| * |val b|) + 1 / 2 ^ 190 := by
  unfold a64Prod
  dsimp only
  have hP0 : 0 ≤ |val a| * |val b| := by positivity
  by_cases hbig : 1 / 2 ^ 400 ≤ |val a|
  · obtain ⟨f1, f2, e1, e2, -⟩ := a64_prod_big fa fb hbig ha1
      (Or.inr (le_trans (by norm_num) hb0)) (hb1.trans (by norm_num))
    exact ⟨f1, f2, by linarith only [e1], e2⟩
  push Not at hbig
  obtain ⟨fah, hah⟩ := hi_tiny fa hbig
  have hbn : val b = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |val b| :=
    Or.inr (le_trans (by norm_num) hb0)
  obtain ⟨fbh, -, -, -, hbh⟩ := hi_spec fb hbn 26 ⟨by norm_num, by norm_num⟩
  generalize hi a 27 = ah at fah hah ⊢
  generalize hi b 26 = bh at fbh hbh ⊢
  have hab : |val ah * val bh| ≤ 1 / 2 ^ 398 := by
    rw [abs_mul]
    have := mul_le_mul hah (hbh.trans hb1) (abs_nonneg _) (by norm_num)
    linarith only [this]
  obtain ⟨fp, vp⟩ := mul_ok fah fbh (by linarith only [hab])
  have hp := rn_abs (val ah * val bh)
  rw [← vp] at hp
  have hbb : |val b - val bh| ≤ 8 := (abs_sub _ _).trans (by linarith only [hbh, hb1])
  obtain ⟨fd, vd⟩ := sub_ok fb fbh (by linarith only [hbb])
  have hd := rn_abs (val b - val bh)
  rw [← vd] at hd
  have hd' : |val (b - bh)| ≤ 9 := by linarith only [hd, hbb]
  have hq1 : |val ah * val (b - bh)| ≤ 9 / 2 ^ 400 := by
    rw [abs_mul]
    have := mul_le_mul hah hd' (abs_nonneg _) (by norm_num)
    linarith only [this]
  obtain ⟨fq1, vq1⟩ := mul_ok fah fd (by linarith only [hq1])
  have hq1' := rn_abs (val ah * val (b - bh))
  rw [← vq1] at hq1'
  have haa : |val a - val ah| ≤ 2 / 2 ^ 400 :=
    (abs_sub _ _).trans (by linarith only [hah, hbig])
  obtain ⟨fa2, va2⟩ := sub_ok fa fah (by linarith only [haa])
  have ha2 := rn_abs (val a - val ah)
  rw [← va2] at ha2
  have ha2' : |val (a - ah)| ≤ 1 / 2 ^ 198 := by linarith only [ha2, haa]
  have hq2 : |val (a - ah) * val b| ≤ 4 / 2 ^ 198 := by
    rw [abs_mul]
    have := mul_le_mul ha2' hb1 (abs_nonneg _) (by norm_num)
    linarith only [this]
  obtain ⟨fq2, vq2⟩ := mul_ok fa2 fb (by linarith only [hq2])
  have hq2' := rn_abs (val (a - ah) * val b)
  rw [← vq2] at hq2'
  have hs : |val (ah * (b - bh)) + val ((a - ah) * b)| ≤ 1 / 2 ^ 194 :=
    (abs_add_le _ _).trans (by linarith only [hq1', hq1, hq2', hq2])
  obtain ⟨fs, vs⟩ := add_ok fq1 fq2 (by linarith only [hs])
  have hs' := rn_abs (val (ah * (b - bh)) + val ((a - ah) * b))
  rw [← vs] at hs'
  have hAB : |val a * val b| ≤ 4 / 2 ^ 400 := by
    rw [abs_mul]
    have := mul_le_mul hbig.le hb1 (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hp' : |val (ah * bh)| ≤ 1 / 2 ^ 199 := by linarith only [hp, hab]
  refine ⟨fp, fs, ?_, ?_⟩
  · have := abs_sub (val a * val b) (val (ah * bh))
    linarith only [this, hAB, hp', hP0]
  · have h1 := abs_sub (val (ah * (b - bh) + (a - ah) * b)) (val a * val b - val (ah * bh))
    have h2 := abs_sub (val a * val b) (val (ah * bh))
    linarith only [h1, h2, hs', hs, hAB, hp', hP0]

end Mathri.Atan
