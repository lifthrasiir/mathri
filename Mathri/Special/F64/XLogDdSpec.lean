/-
**The faithful product** (`scaled_spec`): `scaled x h l` is within one ulp of `x·g`, or the infinity
of
its sign where the largest finite value is within one ulp or passed.

The pair `(h, l)` is `g` within `2^-61` relative (`Pair61`), so `mulDd` rounds a value within
`2^-59` relative of `x'·g` (`mulDd_spec`), and a scaling by `2^±600` keeps one ulp, in the subnormal
range too (`round_scaled`).
-/
module

public import Mathri.Special.F64.XLogDd
import Mathri.Special.F64.XLogSpec
import Mathri.F64.Ovf
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.Special.F64.UlpRel
import Mathri.F64.Word
import Mathri.F64.Directed
public import Mathri.F64.Result
import Mathri.Special.Softmax2.F64.P0.Scale

@[expose] public section

namespace Mathri.F64.XLog

open Mathri.Special

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem ulp_nonneg (v : ℝ) : 0 ≤ ulp v := by
  obtain ⟨c, -, hc, -⟩ := ulp_spec v
  exact hc ▸ (zpow_pos (by norm_num) c).le

private theorem round_neg (v : ℝ) : Model.roundAt fmt (-v) = -Model.roundAt fmt v :=
  Model.roundAt_neg_nearest fmt v

private theorem zl {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num)
    h

/-- `round_scaled` for a positive value. -/
private theorem round_scaled_pos {σ z : ℝ} {k : ℤ} (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ σ)
    (h2 : |z - σ| ≤ σ / 2 ^ 59) :
    |Model.roundAt fmt z - σ| ≤ ulp σ ∧
      |Model.roundAt fmt (Model.roundAt fmt z * 2 ^ k) - σ * 2 ^ k| ≤ ulp (σ * 2 ^ k) := by
  have σ0 : 0 < σ := lt_of_lt_of_le (two_zpow_pos _) h1
  have pk := two_zpow_pos k
  have hu := ulp_ge σ
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos σ0] at hu
  have hR : |Model.roundAt fmt z - σ| ≤ ulp σ := faithful (h2.trans (by linarith only [hu, σ0]))
  refine ⟨hR, ?_⟩
  have hz : σ / 2 ≤ z := by have := (abs_le.1 h2).1; linarith only [this, σ0]
  obtain ⟨j, j1, j2⟩ := exists_mem_Ico_zpow (x := σ) (y := (2 : ℝ)) σ0 (by norm_num)
  have hj : -901 ≤ j := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_lt j2)
    omega
  by_cases hjk : j + k ≤ 5
  · -- normalized to `[1, 2)`
    have pj := two_zpow_pos (-j)
    have ej : (2 : ℝ) ^ (-j) * 2 ^ j = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
    have ejk : (2 : ℝ) ^ j * 2 ^ k = 2 ^ (j + k) := (zpow_add₀ (by norm_num) _ _).symm
    have s1 : 1 ≤ σ * 2 ^ (-j) := by
      have := mul_le_mul_of_nonneg_right j1 pj.le
      rwa [mul_comm ((2 : ℝ) ^ j), ej] at this
    have s2 : σ * 2 ^ (-j) ≤ 2 := by
      have := mul_le_mul_of_nonneg_right j2.le pj.le
      rwa [zpow_add₀ (by norm_num), zpow_one, mul_comm ((2 : ℝ) ^ j) 2, mul_assoc,
        mul_comm ((2 : ℝ) ^ j), ej, mul_one] at this
    have s3 : |z * 2 ^ (-j) - σ * 2 ^ (-j)| ≤ 1 / 2 ^ 58 := by
      rw [← sub_mul, abs_mul, abs_of_pos pj]
      have := mul_le_mul_of_nonneg_right h2 pj.le
      linarith only [this, s2]
    have k1 := Softmax2.F64.scale_round (σ := σ * 2 ^ (-j)) (z := z * 2 ^ (-j)) hjk
      (by linarith only [s1]) s3
    have e1 : σ * 2 ^ (-j) * 2 ^ (j + k) = σ * 2 ^ k := by
      rw [← ejk, ← mul_assoc, mul_assoc σ, ej, mul_one]
    have hz1 : 1 / 2 ≤ z * 2 ^ (-j) := by
      have := (abs_le.1 s3).1
      have t : (1 : ℝ) / 2 ^ 58 ≤ 1 / 2 := by norm_num
      linarith only [this, s1, t]
    have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]; exact zl (by norm_num)
    have e2 : Model.roundAt fmt z = Model.roundAt fmt (z * 2 ^ (-j)) * 2 ^ j := by
      rw [← roundAt_mul_two_zpow j, mul_assoc, ej, mul_one]
      · rw [abs_of_pos (by linarith only [hz1])]; exact n1.trans hz1
      · rw [mul_assoc, ej, mul_one, abs_of_pos (by linarith only [hz, σ0])]
        have : (2 : ℝ) ^ (-900 : ℤ) = 2 * 2 ^ (-901 : ℤ) := by
          rw [show (-900 : ℤ) = 1 + -901 by norm_num, zpow_add₀ (by norm_num), zpow_one]
        rw [this] at h1
        exact (zl (by norm_num : (-1022 : ℤ) ≤ -901)).trans (by linarith only [h1, hz])
    rw [e2, mul_assoc, ejk]
    rwa [e1] at k1
  · -- far above the subnormal range: exact
    have hσk : (2 : ℝ) ^ (6 : ℤ) ≤ σ * 2 ^ k := by
      refine (zl (by omega : (6 : ℤ) ≤ j + k)).trans ?_
      rw [zpow_add₀ (by norm_num)]; exact mul_le_mul_of_nonneg_right j1 pk.le
    have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-900 : ℤ) := zl (by norm_num)
    have hRl : σ / 4 ≤ Model.roundAt fmt z := by
      have g : OnGrid ((2 : ℝ) ^ (j - 1)) := by
        have := onGrid_of_int 1 (j - 1) (by norm_num) (by omega)
        rwa [Int.cast_one, one_mul] at this
      have e : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
        rw [show j = 1 + (j - 1) by ring, zpow_add₀ (by norm_num), zpow_one]; ring_nf
      have e' : (2 : ℝ) ^ (j + 1) = 4 * 2 ^ (j - 1) := by
        rw [zpow_add₀ (by norm_num), zpow_one, e]; ring
      rw [e] at j1; rw [e'] at j2
      have := rn_ge g (z := z) (by linarith only [j1, hz])
      linarith only [this, j2]
    have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-902 : ℤ) := zl (by norm_num)
    have e4 : (2 : ℝ) ^ (-900 : ℤ) = 4 * 2 ^ (-902 : ℤ) := by
      rw [show (-900 : ℤ) = 2 + -902 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    have Rp : 0 < Model.roundAt fmt z := by linarith only [hRl, σ0]
    have n6 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := by
      rw [show (1 : ℝ) = 2 ^ (0 : ℤ) by norm_num]; exact zl (by norm_num)
    have n64 : (2 : ℝ) ^ (6 : ℤ) = 64 := by norm_num
    rw [n64] at hσk
    rw [roundAt_mul_two_zpow k, roundAt_of_onGrid (onGrid_roundAt z), ulp_mul_two_zpow k, ← sub_mul,
      abs_mul, abs_of_pos pk]
    · exact mul_le_mul_of_nonneg_right hR pk.le
    · rw [abs_of_pos σ0]; exact n1.trans h1
    · rw [abs_of_pos (mul_pos σ0 pk)]; exact n6.trans (by linarith only [hσk])
    · rw [abs_of_pos Rp]
      rw [e4] at h1
      exact n2.trans (by linarith only [h1, hRl])
    · rw [abs_of_pos (mul_pos Rp pk)]
      have := mul_le_mul_of_nonneg_right hRl pk.le
      exact n6.trans (by linarith only [this, hσk])

/-- **A rounded value times `2^k`**, rounded again. -/
theorem round_scaled {σ z : ℝ} {k : ℤ} (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |σ|) (h2 : |z - σ| ≤
    |σ| / 2 ^ 59) :
    |Model.roundAt fmt z - σ| ≤ ulp σ ∧
      |Model.roundAt fmt (Model.roundAt fmt z * 2 ^ k) - σ * 2 ^ k| ≤ ulp (σ * 2 ^ k) := by
  rcases le_total 0 σ with h | h
  · rw [abs_of_nonneg h] at h1 h2; exact round_scaled_pos h1 h2
  · rw [abs_of_nonpos h] at h1 h2
    obtain ⟨a, b⟩ := round_scaled_pos (σ := -σ) (z := -z) (k := k) h1
      (by rw [show -z - -σ = -(z - σ) by ring, abs_neg]; exact h2)
    rw [round_neg] at a b
    rw [neg_mul, neg_mul, round_neg, ulp_neg] at b
    rw [ulp_neg] at a
    constructor
    · rwa [show -Model.roundAt fmt z - -σ = -(Model.roundAt fmt z - σ) by ring, abs_neg] at a
    · rwa [show ∀ u v : ℝ, -u - -v = -(u - v) from fun u v => by ring, abs_neg] at b

private theorem max_eq : max64 = (Model.posMaxFinite fmt).toReal := by
  rw [max64_def, posMax_eq, show ((2 : ℝ) ^ (971 : ℤ)) = 2 ^ 971 from zpow_natCast 2 971]; norm_num

private theorem inf_neg : -(ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64) =
    ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by decide

/-- A positive value times `2^±600`. -/
private theorem scale_pos {R C : Binary64} {σ z : ℝ} {k : ℤ} (fR : Fin64 R) (fC : Fin64 C)
    (vC : val C = 2 ^ k) (vR : val R = Model.roundAt fmt z) (hσ : 0 < σ)
    (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ σ) (h2 : |z - σ| ≤ σ / 2 ^ 59) (hR0 : 0 < val R) :
    (Fin64 (R * C) ∧ |val (R * C) - σ * 2 ^ k| ≤ 2 ^ (0 : ℤ) * ulp (σ * 2 ^ k)) ∨
      (R * C = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
        max64 < σ * 2 ^ k + 2 ^ (0 : ℤ) * ulp (σ * 2 ^ k)) := by
  have pk := two_zpow_pos k
  rw [zpow_zero, one_mul]
  obtain ⟨a, b⟩ := round_scaled_pos (k := k) h1 h2
  rcases mul_ovf fR fC (by rw [vC]; exact mul_pos hR0 pk) with ⟨f, v⟩ | ⟨f, hm⟩
  · refine .inl ⟨f, ?_⟩
    rw [v, vC, vR]; exact b
  · refine .inr ⟨f, ?_⟩
    rw [vC, ← max_eq] at hm
    -- the value is large, so the scaling is exact
    have m1 : (2 : ℝ) ^ (1000 : ℤ) ≤ max64 := by
      rw [max_eq]; exact (zl (by norm_num)).trans big_le_posMax
    have hs : (2 : ℝ) ^ (-1022 : ℤ) ≤ σ * 2 ^ k := by
      have h3 : val R ≤ 4 * σ := by
        have h4 := (abs_le.1 a).2
        have h5 := ulp_le_rel_mul (v := σ) (by
          rw [abs_of_pos hσ]; exact (zl (by norm_num)).trans h1)
        rw [abs_of_pos hσ] at h5
        rw [vR]; linarith only [h4, h5, hσ]
      have h4 := mul_le_mul_of_nonneg_right h3 pk.le
      have h5 : (2 : ℝ) ^ (1000 : ℤ) = 4 * 2 ^ (998 : ℤ) := by
        rw [show (1000 : ℤ) = 2 + 998 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      rw [h5] at m1
      exact (zl (by norm_num : (-1022 : ℤ) ≤ 998)).trans (by linarith only [h4, m1, hm])
    rw [ulp_mul_two_zpow k (by rw [abs_of_pos hσ]; exact (zl (by norm_num)).trans h1)
      (by rw [abs_of_pos (mul_pos hσ pk)]; exact hs)]
    have h3 := mul_le_mul_of_nonneg_right (abs_le.1 a).2 pk.le
    rw [vR] at hm
    linarith only [h3, hm]

private theorem z0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this

/-- **`sscale`**: a rounding of `σ` times `2^k`. -/
theorem sscale_spec {R C : Binary64} {σ z : ℝ} {k : ℤ} (fR : Fin64 R) (fC : Fin64 C)
    (vC : val C = 2 ^ k) (vR : val R = Model.roundAt fmt z) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |σ|)
    (h2 : |z - σ| ≤ |σ| / 2 ^ 59) : Close64 (sscale R C) (σ * 2 ^ k) 0 := by
  have pk := two_zpow_pos k
  have sgn : ∀ {σ z : ℝ}, (2 : ℝ) ^ (-900 : ℤ) ≤ σ → |z - σ| ≤ σ / 2 ^ 59 →
      0 < Model.roundAt fmt z := by
    intro σ z h1 h2
    have g : OnGrid ((2 : ℝ) ^ (-902 : ℤ)) := by
      have := onGrid_of_int 1 (-902) (by norm_num) (by norm_num)
      rwa [Int.cast_one, one_mul] at this
    have e4 : (2 : ℝ) ^ (-900 : ℤ) = 4 * 2 ^ (-902 : ℤ) := by
      rw [show (-900 : ℤ) = 2 + -902 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    have p9 := two_zpow_pos (-902)
    rw [e4] at h1
    have h3 := (abs_le.1 h2).1
    exact lt_of_lt_of_le p9 (rn_ge g (by linarith only [h1, h3, p9]))
  unfold sscale
  rcases le_total 0 σ with hs | hs
  · rw [abs_of_nonneg hs] at h1 h2
    have R0 : 0 < val R := by rw [vR]; exact sgn h1 h2
    have hn : ¬ R < d64 0 := fun j => by
      have := (lt_iff fR z0.1).1 j; rw [z0.2] at this; linarith only [this, R0]
    have σ0 : 0 < σ := lt_of_lt_of_le (two_zpow_pos _) h1
    rw [ite_eq_right (fun j => hn (of_decide_eq_true j))]
    have hp := mul_pos σ0 pk
    rcases scale_pos fR fC vC vR σ0 h1 h2 R0 with j | ⟨j1, j2⟩
    · exact .inl j
    · refine .inr ⟨?_, by rw [abs_of_pos hp]; exact j2⟩
      rw [j1, infOf64, ite_eq_right (not_lt.2 hp.le)]
  · rw [abs_of_nonpos hs] at h1 h2
    have h2' : |-z - -σ| ≤ -σ / 2 ^ 59 := by
      rw [show -z - -σ = -(z - σ) by ring, abs_neg]; exact h2
    have vn : val (-R) = Model.roundAt fmt (-z) := by rw [val_neg fR, vR, round_neg]
    have R0 : 0 < val (-R) := by rw [vn]; exact sgn h1 h2'
    have hn : R < d64 0 := (lt_iff fR z0.1).2 (by
      rw [z0.2]; rw [val_neg fR] at R0; linarith only [R0])
    have σ0 : 0 < -σ := lt_of_lt_of_le (two_zpow_pos _) h1
    rw [ite_eq_left (decide_eq_true hn)]
    have hp : σ * 2 ^ k < 0 := mul_neg_of_neg_of_pos (by linarith only [σ0]) pk
    rcases scale_pos (neg_fin fR) fC vC vn σ0 h1 h2' R0 with ⟨f, j⟩ | ⟨j1, j2⟩
    · rw [neg_mul, ulp_neg] at j
      refine .inl ⟨neg_fin f, ?_⟩
      rw [val_neg f, show -val (-R * C) - σ * 2 ^ k = -(val (-R * C) - -(σ * 2 ^ k)) by ring,
          abs_neg]
      exact j
    · rw [neg_mul, ulp_neg] at j2
      refine .inr ⟨?_, by rw [abs_of_neg hp]; exact j2⟩
      rw [j1, infOf64, ite_eq_left hp, inf_neg]

/-- `(h, l)` is `g` within `2^-61` relative, off 0 and not large. -/
structure Pair61 (h l : Binary64) (g : ℝ) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  lo : 1 / 2 ^ 58 ≤ |val h|
  hi : |val h| ≤ 2 ^ 11
  low : |val l| ≤ |val h| / 2 ^ 20
  err : |val h + val l - g| ≤ |g| / 2 ^ 61

/-- **The product**: one rounding of a value within `2^-60` relative of `x·g`. -/
theorem mulDd_spec {x h l : Binary64} {g : ℝ} (hp : Pair61 h l g) (fx : Fin64 x)
    (h1 : (2 : ℝ) ^ (-480 : ℤ) ≤ |val x|) (h2 : |val x| ≤ 2 ^ (440 : ℤ)) :
    Fin64 (mulDd x h l) ∧ (2 : ℝ) ^ (-900 : ℤ) ≤ |val x * g| ∧
      ∃ z, val (mulDd x h l) = Model.roundAt fmt z ∧ |z - val x * g| ≤ |val x * g| / 2 ^ 59 := by
  obtain ⟨fh, fl, lo, hi, low, err⟩ := hp
  have X0 : 0 < |val x| := lt_of_lt_of_le (two_zpow_pos _) h1
  have H0 : 0 < |val h| := lt_of_lt_of_le (by positivity) lo
  have g1 : |val h| / 2 ≤ |g| := by
    have t := abs_add_le (val h + val l - g) (g - val l)
    rw [show val h + val l - g + (g - val l) = val h by ring] at t
    have t2 := abs_sub_le g 0 (val l)
    rw [sub_zero, zero_sub, abs_neg] at t2
    linarith only [t, t2, low, err, H0, abs_nonneg g]
  -- `Z = x·h`
  have eZ : |val x * val h| = |val x| * |val h| := abs_mul _ _
  have Zhi : |val x * val h| ≤ 2 ^ (451 : ℤ) := by
    rw [eZ, show (2 : ℝ) ^ (451 : ℤ) = 2 ^ (440 : ℤ) * 2 ^ 11 by
      rw [show (451 : ℤ) = 440 + 11 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
    exact mul_le_mul h2 hi H0.le (two_zpow_pos _).le
  have Zlo : (2 : ℝ) ^ (-538 : ℤ) ≤ |val x * val h| := by
    rw [eZ, show (2 : ℝ) ^ (-538 : ℤ) = 2 ^ (-480 : ℤ) * (1 / 2 ^ 58) by
      rw [show (-538 : ℤ) = -480 + -58 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
    exact mul_le_mul h1 lo (by positivity) X0.le
  have sg : |val x * val h| / 2 ≤ |val x * g| := by
    rw [eZ, abs_mul]
    have := mul_le_mul_of_nonneg_left g1 X0.le
    linarith only [this]
  have big : (2 : ℝ) ^ (451 : ℤ) * 4 ≤ 2 ^ 1000 := by
    rw [show (2 : ℝ) ^ (451 : ℤ) * 4 = 2 ^ (453 : ℤ) by
      rw [show (453 : ℤ) = 451 + 2 by norm_num, zpow_add₀ (by norm_num)]; norm_num,
      show (2 : ℝ) ^ 1000 = 2 ^ (1000 : ℤ) from (zpow_natCast 2 1000).symm]
    exact zl (by norm_num)
  have lo484 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 58 := by
    rw [show (1 : ℝ) / 2 ^ 58 = 2 ^ (-58 : ℤ) by norm_num]; exact zl (by norm_num)
  have hi500 : (2 : ℝ) ^ 11 ≤ 2 ^ (500 : ℤ) := by
    rw [show (2 : ℝ) ^ 11 = 2 ^ (11 : ℤ) by norm_num]; exact zl (by norm_num)
  obtain ⟨fP, fE, vE⟩ := dkP_spec fx fh ((zl (by norm_num)).trans h1) (h2.trans (zl (by norm_num)))
    (lo484.trans lo) (hi.trans hi500) (Zhi.trans (zl (by norm_num)))
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ |val x * val h| / 2 ^ 200 := by
    have e : (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) := by rw [zpow_neg, one_div]; rfl
    have e2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-538 : ℤ) / 2 ^ 200 := by
      rw [show (2 : ℝ) ^ (-538 : ℤ) / 2 ^ 200 = 2 ^ (-738 : ℤ) by
        rw [show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) from (zpow_natCast 2 200).symm,
          ← zpow_sub₀ (by norm_num)]; norm_num]
      exact zl (by norm_num)
    rw [e]
    exact e2.trans (div_le_div_of_nonneg_right Zlo (by positivity))
  have eP := rerr (val x * val h)
  rw [← mul_val fP] at eP
  have hw : |val x * val l| ≤ |val x * val h| / 2 ^ 20 := by
    rw [eZ, abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left low X0.le
  have p0 := abs_nonneg (val x * val h)
  obtain ⟨fw, -, ew⟩ := op_mul fx fl (hw.trans (by linarith only [Zhi, big, p0]))
  unfold mulDd
  dsimp only
  set P := x * h
  set w := x * l
  have hE : |val (dkP x h P)| ≤ |val x * val h| / 2 ^ 52 := by
    rw [vE, abs_sub_comm]; linarith only [eP, tiny, p0]
  obtain ⟨a1, a2⟩ := abs_le.1 hE
  obtain ⟨a3, a4⟩ := abs_le.1 ew
  obtain ⟨a5, a6⟩ := abs_le.1 hw
  have ht : |val (dkP x h P) + val w| ≤ |val x * val h| / 2 ^ 19 := by
    rw [abs_le]; constructor <;> linarith only [a1, a2, a3, a4, a5, a6, hw, tiny, p0]
  obtain ⟨fT, -, eT⟩ := op_add fE fw (ht.trans (by linarith only [Zhi, big, p0]))
  obtain ⟨a7, a8⟩ := abs_le.1 eT
  obtain ⟨a9, a10⟩ := abs_le.1 ht
  obtain ⟨b1, b2⟩ := abs_le.1 eP
  obtain ⟨b3, b4⟩ := abs_le.1 (le_refl |val x * val h|)
  have hz : |val P + val (dkP x h P + w)| ≤ 2 * |val x * val h| := by
    rw [abs_le]
    constructor <;> linarith only [a7, a8, a9, a10, ht, b1, b2, b3, b4, tiny, p0]
  obtain ⟨fR, vR, -⟩ := op_add fP fT (hz.trans (by linarith only [Zhi, big, p0]))
  refine ⟨fR, ?_, _, vR, ?_⟩
  · have : (2 : ℝ) ^ (-538 : ℤ) = 2 * 2 ^ (-539 : ℤ) := by
      rw [show (-538 : ℤ) = 1 + -539 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    rw [this] at Zlo
    exact (zl (by norm_num : (-900 : ℤ) ≤ -539)).trans (by linarith only [Zlo, sg])
  · have e1 : |val x * val h + val x * val l - val x * g| ≤ |val x * g| / 2 ^ 61 := by
      rw [← mul_add, ← mul_sub, abs_mul, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left err X0.le
    obtain ⟨b5, b6⟩ := abs_le.1 e1
    rw [abs_le]
    constructor <;> linarith only [a3, a4, hw, a7, a8, ht, vE, b5, b6, sg, tiny, p0]

/-- `near` by values. -/
theorem near_iff {p m : Nat} {q : ℝ} (hp : Fin64 (d64 p) ∧ val (d64 p) = q)
    (hm : Fin64 (d64 m) ∧ val (d64 m) = -q) {t : Binary64} (ft : Fin64 t) :
    near p m t = true ↔ |val t| < q := by
  unfold near
  rw [abs_lt]
  by_cases h : t < d64 p
  · rw [ite_eq_left (decide_eq_true h), decide_eq_true_eq, lt_iff hm.1 ft, hm.2]
    have := (lt_iff ft hp.1).1 h
    rw [hp.2] at this
    exact ⟨fun j => ⟨j, this⟩, fun j => j.1⟩
  · rw [ite_eq_right (fun j => h (of_decide_eq_true j))]
    refine ⟨fun j => absurd j (by decide), fun j => absurd ((lt_iff ft hp.1).2 ?_) h⟩
    rw [hp.2]; exact j.2

private theorem dec {w : Nat} {e : ℤ} {q : ℚ} (h : decodes w q = true) (hq : (q : ℝ) = 2 ^ e) :
    Fin64 (d64 w) ∧ val (d64 w) = 2 ^ e := by
  have := of_decodes h; exact ⟨this.1, this.2.trans hq⟩

private theorem decn {w : Nat} {e : ℤ} {q : ℚ} (h : decodes w (-q) = true) (hq : (q : ℝ) = 2 ^ e) :
    Fin64 (d64 w) ∧ val (d64 w) = -2 ^ e := by
  have := of_decodes h; exact ⟨this.1, this.2.trans (by rw [Rat.cast_neg, hq])⟩

/-- **`x·(h + l)` for every `x ≠ 0`.** -/
theorem scaled_spec {x h l : Binary64} {g : ℝ} (hp : Pair61 h l g) (fx : Fin64 x) (hx : val x ≠ 0) :
    Close64 (scaled x h l) (val x * g) 0 := by
  have pn : ∀ n : ℕ, (((2 : ℚ) ^ n : ℚ) : ℝ) = 2 ^ (n : ℤ) := fun n => by
    push_cast; exact (zpow_natCast 2 n).symm
  have pi : ∀ n : ℕ, ((((2 : ℚ) ^ n)⁻¹ : ℚ) : ℝ) = 2 ^ (-(n : ℤ)) := fun n => by
    push_cast; rw [zpow_neg]; rfl
  have P4 := dec (w := wP400) (e := 400) (q := 2 ^ 400) (by decide +kernel) (pn 400)
  have N4 := decn (w := wN400) (e := 400) (q := 2 ^ 400) (by decide +kernel) (pn 400)
  have Q4 := dec (w := wQ400) (e := -400) (q := (2 ^ 400)⁻¹) (by decide +kernel) (pi 400)
  have R4 := decn (w := wR400) (e := -400) (q := (2 ^ 400)⁻¹) (by decide +kernel) (pi 400)
  have P6 := dec (w := wP600) (e := 600) (q := 2 ^ 600) (by decide +kernel) (pn 600)
  have Q6 := dec (w := wQ600) (e := -600) (q := (2 ^ 600)⁻¹) (by decide +kernel) (pi 600)
  have xmin : (2 : ℝ) ^ (-1074 : ℤ) ≤ |val x| := by
    obtain ⟨n, e, hn, -, he⟩ := onGrid_val fx
    have n0 : n ≠ 0 := by rintro rfl; exact hx (by rw [hn]; simp)
    rw [hn, abs_mul, abs_of_pos (two_zpow_pos e)]
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
    have := mul_le_mul_of_nonneg_right h1 (two_zpow_pos e).le
    rw [one_mul] at this
    exact (zl he).trans this
  have xmax : |val x| ≤ 2 ^ (1024 : ℤ) := by
    refine (abs_val_le_max fx).trans ?_
    rw [posMax_eq, show (1024 : ℤ) = 53 + 971 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le
  have add : ∀ a b : ℤ, (2 : ℝ) ^ a * 2 ^ b = 2 ^ (a + b) := fun a b =>
    (zpow_add₀ (by norm_num) a b).symm
  -- a product by `2^±600` is exact
  have sc : ∀ {c : Binary64} {e : ℤ}, Fin64 c → val c = 2 ^ e → -1074 ≤ e + -1074 ∨
      (2 : ℝ) ^ (400 : ℤ) ≤ |val x| ∧ e = -600 → |val x| * 2 ^ e ≤ 2 ^ (440 : ℤ) →
      Fin64 (x * c) ∧ val (x * c) = val x * 2 ^ e := by
    intro c e fc vc hh hb
    have f := mul_fin fx fc (by
      rw [vc, abs_mul, abs_of_pos (two_zpow_pos e)]; exact hb.trans (zl (by norm_num)))
    refine ⟨f, ?_⟩
    rw [mul_exact f, vc]
    rw [vc]
    rcases hh with hh | ⟨hh, rfl⟩
    · obtain ⟨n, e', hn, hn', he⟩ := onGrid_val fx
      exact ⟨n, e' + e, by rw [hn, mul_assoc, add], hn', by omega⟩
    · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) 400 hh
      have h53 := onGrid_val fx
      have hr : Model.roundAt fmt (val x * 2 ^ (-600 : ℤ)) = val x * 2 ^ (-600 : ℤ) := by
        rw [roundAt_mul_two_zpow, roundAt_of_onGrid h53]
        · exact (zl (by norm_num)).trans hh
        · rw [abs_mul, abs_of_pos (two_zpow_pos _)]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (two_zpow_pos _).le)
          rw [add]; exact zl (by norm_num)
      rw [← hr]; exact onGrid_roundAt _
  unfold scaled
  by_cases n1 : near wP400 wN400 x = true
  · have h4 := (near_iff P4 N4 fx).1 n1
    rw [ite_eq_left n1]
    by_cases n2 : near wQ400 wR400 x = true
    · -- tiny `x`
      have h5 := (near_iff Q4 R4 fx).1 n2
      rw [ite_eq_left n2]
      have hb : |val x| * 2 ^ (600 : ℤ) ≤ 2 ^ (200 : ℤ) := by
        have := mul_le_mul_of_nonneg_right h5.le (two_zpow_pos 600).le
        rwa [add] at this
      obtain ⟨f, v⟩ := sc P6.1 P6.2 (.inl (by norm_num)) (hb.trans (zl (by norm_num)))
      have av : |val (x * d64 wP600)| = |val x| * 2 ^ (600 : ℤ) := by
        rw [v, abs_mul, abs_of_pos (two_zpow_pos _)]
      obtain ⟨fR, l1, z, vR, hz⟩ := mulDd_spec hp f (by
          rw [av]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right xmin (two_zpow_pos _).le)
          rw [add]; exact zl (by norm_num))
        (by rw [av]; exact hb.trans (zl (by norm_num)))
      have k := sscale_spec fR Q6.1 Q6.2 vR l1 hz
      rwa [v, show val x * 2 ^ (600 : ℤ) * g * 2 ^ (-600 : ℤ) =
        val x * g * (2 ^ (600 : ℤ) * 2 ^ (-600 : ℤ)) by ring, add, add_neg_cancel, zpow_zero,
        mul_one] at k
    · have h5 := not_lt.1 (fun j => n2 ((near_iff Q4 R4 fx).2 j))
      rw [ite_eq_right n2]
      obtain ⟨fR, l1, z, vR, hz⟩ := mulDd_spec hp fx ((zl (by norm_num)).trans h5)
        (h4.le.trans (zl (by norm_num)))
      refine .inl ⟨fR, ?_⟩
      rw [vR, zpow_zero, one_mul]
      exact (round_scaled (k := 0) l1 hz).1
  · -- large `x`
    have h4 := not_lt.1 (fun j => n1 ((near_iff P4 N4 fx).2 j))
    rw [ite_eq_right n1]
    have hb : |val x| * 2 ^ (-600 : ℤ) ≤ 2 ^ (424 : ℤ) := by
      have := mul_le_mul_of_nonneg_right xmax (two_zpow_pos (-600)).le
      rwa [add] at this
    obtain ⟨f, v⟩ := sc Q6.1 Q6.2 (.inr ⟨h4, rfl⟩) (hb.trans (zl (by norm_num)))
    have av : |val (x * d64 wQ600)| = |val x| * 2 ^ (-600 : ℤ) := by
      rw [v, abs_mul, abs_of_pos (two_zpow_pos _)]
    obtain ⟨fR, l1, z, vR, hz⟩ := mulDd_spec hp f (by
        rw [av]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (two_zpow_pos _).le)
        rw [add]; exact zl (by norm_num))
      (by rw [av]; exact hb.trans (zl (by norm_num)))
    have k := sscale_spec fR P6.1 P6.2 vR l1 hz
    rwa [v, show val x * 2 ^ (-600 : ℤ) * g * 2 ^ (600 : ℤ) =
      val x * g * (2 ^ (-600 : ℤ) * 2 ^ (600 : ℤ)) by ring, add, neg_add_cancel, zpow_zero,
      mul_one] at k

end Mathri.F64.XLog
