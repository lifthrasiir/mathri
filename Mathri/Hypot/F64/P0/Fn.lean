/-
Fast faithful (`p0`, within 1 ulp, no axiom) binary64 `hypot` (`Mathri.Hypot.F64.p0Fn`), with FMA
or without (`nf`):

    ax = |x|, ay = |y|;  X = max(ax, ay), Y = min(ax, ay)
    if X < 2^400 ∧ 2^-400 < Y:
      P = X², Q = Y², r = P + Q, e = (Q - (r - P)) + (dx² + dy²)
      return √(r + e)
    else hypot_cr_slow(x, y)

On `2^-400 < Y ≤ X < 2^400`, `r + e` lies within `S/2^104` of `S = X² + Y²`, so `s = RN(r + e)`
puts `√s` strictly within `ulp(h)/2` of `h = √S`, and `RN(√s)` is faithful (`p0Ker_spec`).
-/
module

public import Mathri.Hypot.F64.CR.Fast
import Mathri.F64.Class
import Mathri.F64.EFT
import Mathri.Hypot.F64.EvalStep

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- `RN(√(r + e))` on the normal fast path. -/
def p0Ker (nf : Bool) (X Y : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt (sqR X Y + sqE nf X Y)

/-- Half-ulp rounding error bound from `ulp_spec` / `round_nearest`. -/
private theorem roundAt_sub_le_half_ulp {z : ℝ} (hz : z ≠ 0) {E : ℤ} (hE : -1021 ≤ E)
    (h : |z| < 2 ^ E) : |Model.roundAt fmt z - z| ≤ 2 ^ (E - 54) := by
  have hu := ulp_le_of_lt hz hE h
  have hle : |Model.roundAt fmt z - z| ≤ ulp z / 2 := by
    obtain ⟨c, hc, huc, hlt, -⟩ := ulp_spec z
    -- nearest integer multiple of `2^c`
    set k : ℤ := round (z / 2 ^ c)
    have hk : |z / 2 ^ c - k| ≤ 1 / 2 := abs_sub_round _
    have hmul : |((k : ℝ) * 2 ^ c) - z| ≤ 2 ^ c / 2 := by
      have hp : (0 : ℝ) < 2 ^ c := two_zpow_pos c
      have : ((k : ℝ) * 2 ^ c) - z = -(z / 2 ^ c - k) * 2 ^ c := by field_simp; ring
      rw [this, abs_mul, abs_neg, abs_of_pos hp]
      have := mul_le_mul_of_nonneg_right hk hp.le
      linarith only [this]
    have hkb : |k| ≤ 2 ^ 53 := by
      have hp : (0 : ℝ) < 2 ^ c := two_zpow_pos c
      have hdiv : |z / 2 ^ c| < 2 ^ 53 := by
        rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
        have : (2 : ℝ) ^ (c + 53) = 2 ^ 53 * 2 ^ c := by
          rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
        linarith only [hlt, this]
      have h1 : |(k : ℝ)| < 2 ^ 53 + 1 := by
        have := abs_sub_abs_le_abs_sub (k : ℝ) (z / 2 ^ c)
        rw [abs_sub_comm] at this
        linarith only [this, hk, hdiv]
      have h1' : |k| < 2 ^ 53 + 1 := by exact_mod_cast h1
      omega
    have hg : OnGrid ((k : ℝ) * 2 ^ c) := onGrid_of_int_le k c hkb hc
    have := (round_nearest hg z).trans hmul
    rwa [huc]
  have : (2 : ℝ) ^ (E - 54) = 2 ^ (E - 53) / 2 := by
    rw [show (E - 53 : ℤ) = (E - 54) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  linarith only [hle, hu, this]

/-- The ranges of `S = A² + B²` and its root. -/
private theorem p0_ranges {A B S h : ℝ} (hY : 2 ^ (-400 : ℤ) < B) (hYX : B ≤ A) (hX : A < 2 ^ (400 : ℤ))
    (hS : S = A ^ 2 + B ^ 2) (hh : h = Real.sqrt S) :
    S < 2 ^ (801 : ℤ) ∧ (2 : ℝ) ^ (-800 : ℤ) < S ∧ 0 < h ∧ h ^ 2 = S ∧ (2 : ℝ) ^ (-400 : ℤ) < h ∧
      η ≤ S / 2 ^ 200 := by
  have hY0 : 0 ≤ B := (two_zpow_pos _).le.trans hY.le
  have hS1 : S < 2 ^ (801 : ℤ) := by
    have hX2 : A ^ 2 < 2 ^ (800 : ℤ) := by
      have : (2 : ℝ) ^ (800 : ℤ) = 2 ^ (400 : ℤ) * 2 ^ (400 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; norm_num
      rw [this, sq]
      exact mul_lt_mul'' hX hX (hY0.trans hYX) (hY0.trans hYX)
    have hY2 : B ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hY0 hYX 2
    have h801 : (2 : ℝ) ^ (801 : ℤ) = 2 ^ (800 : ℤ) + 2 ^ (800 : ℤ) := by
      rw [show (801 : ℤ) = 800 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    rw [h801]
    generalize (2 : ℝ) ^ (800 : ℤ) = T at hX2 ⊢
    linarith only [hX2, hY2, hS]
  have hS0 : (2 : ℝ) ^ (-800 : ℤ) < S := by
    have : (2 : ℝ) ^ (-800 : ℤ) = 2 ^ (-400 : ℤ) * 2 ^ (-400 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have hY2 : (2 : ℝ) ^ (-800 : ℤ) < B ^ 2 := by
      rw [this, sq]; exact mul_lt_mul'' hY hY (two_zpow_pos _).le (two_zpow_pos _).le
    linarith only [hY2, sq_nonneg (A), hS]
  have hSp : 0 < S := lt_trans (two_zpow_pos _) hS0
  have hh0 : 0 < h := hh ▸ Real.sqrt_pos.2 hSp
  have hhS : h ^ 2 = S := hh ▸ Real.sq_sqrt hSp.le
  have hhlo : (2 : ℝ) ^ (-400 : ℤ) < h := by
    have : B ≤ h := hh ▸ Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg A, hS])
    linarith only [hY, this]
  have hηS : η ≤ S / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hS0.le (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact ⟨hS1, hS0, hh0, hhS, hhlo, hηS⟩

/-- `s = RN(r + e)`, from `r + e` near `S`. -/
private theorem p0_sum (nf : Bool) {X Y : Binary64} {S : ℝ} (fr : Fin64 (sqR X Y)) (fe : Fin64 (sqE nf X Y))
    (hSp : 0 < S) (hS1 : S < 2 ^ (801 : ℤ))
    (bre : |val (sqR X Y) + val (sqE nf X Y) - S| ≤ S / 2 ^ 104) :
    Fin64 (sqR X Y + sqE nf X Y) := by
  have bre' := abs_le.1 bre
  have hC : (2 : ℝ) ^ (801 : ℤ) * 2 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 801 + 222 by norm_num, zpow_add₀ (by norm_num)]
    have h222 : (2 : ℝ) ≤ (2 : ℝ) ^ (222 : ℤ) :=
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := (zpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (222 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_left h222 (two_zpow_pos _).le
  refine add_fin fr fe ?_
  rw [abs_of_pos (by linarith only [bre'.1, hSp])]
  generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC ⊢
  generalize (2 : ℝ) ^ (801 : ℤ) = T at hS1 hC
  linarith only [bre'.2, hS1, hC, hSp]

/-- `√s` is not far below `h`. -/
private theorem p0_low {S h sv : ℝ} (hh0 : 0 < h) (hhS : h ^ 2 = S) (hs0 : 0 ≤ sv)
    (hsv_lo : S * (1 - 2 / 2 ^ 53) ≤ sv) : 199 / 100 * h ≤ Real.sqrt sv + h := by
  have hsv_s_lo : h * (1 - 2 / 2 ^ 53) ≤ Real.sqrt sv := by
    by_contra hlt3; push Not at hlt3
    have h1 := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt3
    rw [Real.mul_self_sqrt hs0] at h1
    have h2 : (h * (1 - 2 / 2 ^ 53)) * (h * (1 - 2 / 2 ^ 53)) ≤ S * (1 - 2 / 2 ^ 53) := by
      rw [← hhS, sq]; nlinarith only [mul_pos hh0 hh0]
    linarith only [h1, h2, hsv_lo]
  linarith only [hsv_s_lo, hh0]

/-- A distance of squares as one of the roots. -/
private theorem p0_diff {S h sv D : ℝ} (hh0 : 0 < h) (hhS : h ^ 2 = S) (hs0 : 0 ≤ sv)
    (hsum_lo : 199 / 100 * h ≤ Real.sqrt sv + h) (hdiff : |sv - S| ≤ D) :
    |Real.sqrt sv - h| * (199 / 100 * h) ≤ D := by
  have hid : (Real.sqrt sv - h) * (Real.sqrt sv + h) = sv - S := by
    have hsq := Real.sq_sqrt hs0; linear_combination hsq - hhS
  calc |Real.sqrt sv - h| * (199 / 100 * h)
      ≤ |Real.sqrt sv - h| * (Real.sqrt sv + h) := mul_le_mul_of_nonneg_left hsum_lo (abs_nonneg _)
    _ = |sv - S| := by rw [← hid, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hh0.le)]
    _ ≤ D := hdiff

/-- The binade of `h`: `2^52·P ≤ h < 2^53·P` for the unit `P = 2^c`. -/
private theorem p0_unit {h : ℝ} (hh0 : 0 < h) (hhlo : (2 : ℝ) ^ (-400 : ℤ) < h) :
    ∃ c : ℤ, -452 ≤ c ∧ ulp h = 2 ^ c ∧ h < 2 ^ 53 * 2 ^ c := by
  obtain ⟨c, hc, huc, hlt, hE⟩ := ulp_spec h
  rw [abs_of_pos hh0] at hlt
  refine ⟨c, ?_, huc, ?_⟩
  · have := hE (-400) (by rw [abs_of_pos hh0]; exact hhlo.le); omega
  · rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), add_comm]; exact hlt

/-- Case 1: `h` is not near the top of its binade. -/
private theorem p0_case1 {S h sv P : ℝ} (hh0 : 0 < h) (hhS : h ^ 2 = S) (hP : 0 < P)
    (hmid : h ≤ 19 / 10 * (2 ^ 52 * P))
    (hmul : |Real.sqrt sv - h| * (199 / 100 * h) ≤ 101 / 100 / 2 ^ 53 * S) :
    |Real.sqrt sv - h| ≤ P / 2 := by
  by_contra hgt; push Not at hgt
  have h1 := mul_lt_mul_of_pos_right hgt (show 0 < 199 / 100 * h by positivity)
  have h2 : 101 / 100 / 2 ^ 53 * h ≤ 199 / 100 * (P / 2) := by linarith only [hmid, hP]
  have h3 := mul_le_mul_of_nonneg_right h2 hh0.le
  rw [← hhS, sq] at hmul
  linarith only [h1, h3, hmul]

/-- Case 2: near the top, but `s` in the binade below `2^106·P²`. -/
private theorem p0_case2 {h sv P : ℝ} (hh0 : 0 < h) (hP : 0 < P) (hmid : 19 / 10 * (2 ^ 52 * P) < h)
    (hmul : |Real.sqrt sv - h| * (199 / 100 * h) ≤ 101 / 100 * (2 ^ 52 * (P * P))) :
    |Real.sqrt sv - h| ≤ P / 2 := by
  by_contra hgt; push Not at hgt
  have h1 := mul_lt_mul_of_pos_right hgt (show 0 < 199 / 100 * h by positivity)
  have h2 : P / 2 * (199 / 100 * (19 / 10 * (2 ^ 52 * P))) < P / 2 * (199 / 100 * h) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hmid (by norm_num)) (by positivity)
  linarith only [h1, h2, hmul, mul_pos hP hP]

/-- Case 3: `r + e` just above a power of four rounds to it. -/
private theorem p0_pow {z sv : ℝ} {c : ℤ} (hc_lo : -452 ≤ c) (vs : sv = Model.roundAt fmt z)
    (hzlt : (2 : ℝ) ^ (2 * c + 106) ≤ z) (hz_ub : z ≤ (2 : ℝ) ^ (2 * c + 106) * (1 + 1 / 2 ^ 104)) :
    sv = 2 ^ (2 * c + 106) := by
  have hz_pos : 0 < z := (two_zpow_pos _).trans_le hzlt
  have hclose : |z - 2 ^ (2 * c + 106)| ≤ 2 ^ (2 * c + 106) / 2 ^ 104 := by
    rw [abs_of_nonneg (by linarith only [hzlt])]; linarith only [hz_ub]
  have hge_s : (2 : ℝ) ^ (2 * c + 106) ≤ sv := by
    have hg : OnGrid ((2 : ℝ) ^ (2 * c + 106)) := by
      simpa using onGrid_of_int 1 (2 * c + 106) (by norm_num) (by omega)
    rw [vs, ← roundAt_of_onGrid hg]
    exact Model.roundAt_mono fmt hzlt
  have hrs := roundAt_sub_le_half_ulp hz_pos.ne' (E := 2 * c + 107) (by omega) (by
    rw [abs_of_pos hz_pos]
    have : (2 : ℝ) ^ (2 * c + 107) = 2 * 2 ^ (2 * c + 106) := by
      rw [show (2 * c + 107 : ℤ) = (2 * c + 106) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
    linarith only [hz_ub, this, two_zpow_pos (2 * c + 106)])
  rw [← vs, show (2 * c + 107 - 54 : ℤ) = 2 * c + 53 by ring] at hrs
  have hge := hge_s
  have hgrid := onGrid_roundAt z
  rw [← vs] at hgrid
  obtain ⟨k, hk⟩ := exists_int_of_le hgrid (2 * c + 106) (by
    rw [abs_of_pos (lt_of_lt_of_le (two_zpow_pos _) hge)]; exact hge)
  have hk_ge : (2 ^ 52 : ℤ) ≤ k := by
    have h1 : (2 : ℝ) ^ (2 * c + 106) = (2 ^ 52 : ℝ) * 2 ^ (2 * c + 106 - 52) := by
      rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [hk, h1] at hge
    have : (2 ^ 52 : ℝ) ≤ (k : ℝ) := le_of_mul_le_mul_right hge (two_zpow_pos _)
    exact_mod_cast this
  have hk_le : k ≤ 2 ^ 52 := by
    have h1 : sv < 2 ^ (2 * c + 106) + 2 ^ (2 * c + 54) := by
      have hrs' := abs_le.1 hrs
      have ha : (2 : ℝ) ^ (2 * c + 53) = 2 ^ (2 * c + 54) / 2 := by
        rw [show (2 * c + 54 : ℤ) = (2 * c + 53) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
      have hb : (2 : ℝ) ^ (2 * c + 106) / 2 ^ 104 = 2 ^ (2 * c + 2) := by
        rw [show (2 : ℝ) ^ 104 = 2 ^ (104 : ℤ) by norm_num, ← zpow_sub₀ (by norm_num)]; congr 1; ring
      have hc' : (2 : ℝ) ^ (2 * c + 2) < 2 ^ (2 * c + 53) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
      linarith only [hrs'.2, hclose, abs_le.1 hclose, ha, hb, hc']
    have h2 : (2 : ℝ) ^ (2 * c + 106) + 2 ^ (2 * c + 54) = ((2 ^ 52 + 1 : ℤ) : ℝ) * 2 ^ (2 * c + 106 - 52) := by
      have h52 : ((2 ^ 52 + 1 : ℤ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) + 1 := by norm_num
      rw [h52, show (2 * c + 106 - 52 : ℤ) = 2 * c + 54 by ring,
        add_mul, ← zpow_add₀ (by norm_num), one_mul]
      congr 2; ring
    rw [hk, h2] at h1
    have : (k : ℝ) < (2 ^ 52 + 1 : ℤ) := lt_of_mul_lt_mul_right h1 (two_zpow_pos _).le
    have : k < 2 ^ 52 + 1 := by exact_mod_cast this
    omega
  have hkeq : k = 2 ^ 52 := by omega
  rw [hk, hkeq, show ((2 ^ 52 : ℤ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

/-- Case 3: `h` is within half a unit of the power of two. -/
private theorem p0_case3 {S h P : ℝ} (hh0 : 0 < h) (hhS : h ^ 2 = S) (hP : 0 < P)
    (hS_ge : 2 ^ 106 * (P * P) ≤ S * (1 + 1 / 2 ^ 104)) : 2 ^ 53 * P - P / 2 ≤ h := by
  by_contra hlt4; push Not at hlt4
  have h1 := mul_self_lt_mul_self hh0.le hlt4
  rw [← sq h, hhS] at h1
  have := mul_pos hP hP
  linarith only [h1, hS_ge, this]

/-- **Fast faithful kernel**: on `2^-400 < Y ≤ X < 2^400`, `√(r + e)` is finite and within
`ulp(√(X² + Y²))` of `√(X² + Y²)`. -/
theorem p0Ker_spec (nf : Bool) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y)
    (hY : 2 ^ (-400 : ℤ) < val Y) (hYX : val Y ≤ val X) (hX : val X < 2 ^ (400 : ℤ)) :
    Fin64 (p0Ker nf X Y) ∧
      |val (p0Ker nf X Y) - Real.sqrt (val X ^ 2 + val Y ^ 2)| ≤
        ulp (Real.sqrt (val X ^ 2 + val Y ^ 2)) := by
  have hY480 : (2 : ℝ) ^ (-480 : ℤ) ≤ val Y :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hY.le
  have hX424 : val X ≤ 2 ^ (424 : ℤ) :=
    hX.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fr, fe, -, bre, -⟩ := sq_spec nf fX fY hY480 hYX hX424
  obtain ⟨S, hS⟩ : ∃ S, S = val X ^ 2 + val Y ^ 2 := ⟨_, rfl⟩
  rw [← hS] at bre ⊢
  obtain ⟨h, hh⟩ : ∃ h, h = Real.sqrt S := ⟨_, rfl⟩
  rw [← hh]
  obtain ⟨hS1, hS0, hh0, hhS, hhlo, hηS⟩ := p0_ranges hY hYX hX hS hh
  clear hS hh hY hYX hX fX fY hY480 hX424
  have hSp : 0 < S := (two_zpow_pos _).trans hS0
  have fs := p0_sum nf fr fe hSp hS1 bre
  have vs := add_val fs
  obtain ⟨sv, hsv⟩ : ∃ sv, sv = val (sqR X Y + sqE nf X Y) := ⟨_, rfl⟩
  generalize val (sqR X Y) + val (sqE nf X Y) = z at bre vs
  rw [← hsv] at vs
  have bre' := abs_le.1 bre
  have hz_pos : 0 < z := by linarith only [bre'.1, hSp]
  have rs := round_err z
  rw [← vs, abs_of_pos hz_pos, show u = 1 / 2 ^ 53 by norm_num [u]] at rs
  have hdiff : |sv - S| ≤ 101 / 100 / 2 ^ 53 * S := by
    have := abs_sub_le sv z S
    linarith only [this, rs, bre, bre'.2, hηS, hSp]
  have hsv_lo : S * (1 - 2 / 2 ^ 53) ≤ sv := by linarith only [(abs_le.1 hdiff).1, hSp]
  have hs0 : 0 ≤ sv := by linarith only [hsv_lo, hSp]
  have fsq : Fin64 (p0Ker nf X Y) := sqrt_fin fs (hsv ▸ hs0)
  have vsq : val (p0Ker nf X Y) = Model.roundAt fmt (Real.sqrt sv) := by
    rw [hsv]; exact sqrt_val fs (hsv ▸ hs0)
  refine ⟨fsq, ?_⟩
  rw [vsq]
  have hsum_lo := p0_low hh0 hhS hs0 hsv_lo
  obtain ⟨c, hc_lo, huc, hlt⟩ := p0_unit hh0 hhlo
  have hP := two_zpow_pos c
  have e106 : (2 : ℝ) ^ (2 * c + 106) = 2 ^ 106 * (2 ^ c * 2 ^ c) := by
    rw [show (2 : ℝ) ^ 106 = 2 ^ (106 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
      ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hS_ub : S < 2 ^ 106 * (2 ^ c * 2 ^ c) := by
    have := mul_lt_mul'' hlt hlt hh0.le hh0.le
    rw [← hhS, sq]; linarith only [this]
  by_cases hmid : h ≤ 19 / 10 * (2 ^ 52 * 2 ^ c)
  · refine faithful ?_
    rw [huc]
    exact p0_case1 hh0 hhS hP hmid (p0_diff hh0 hhS hs0 hsum_lo hdiff)
  push Not at hmid
  by_cases hzlt : z < 2 ^ (2 * c + 106)
  · refine faithful ?_
    rw [huc]
    have hrs := roundAt_sub_le_half_ulp hz_pos.ne' (E := 2 * c + 106) (by omega)
      (by rw [abs_of_pos hz_pos]; exact hzlt)
    rw [← vs, show (2 : ℝ) ^ (2 * c + 106 - 54) = 2 ^ 52 * (2 ^ c * 2 ^ c) by
      rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
        ← zpow_add₀ (by norm_num)]; congr 1; ring] at hrs
    refine p0_case2 hh0 hP hmid (p0_diff hh0 hhS hs0 hsum_lo ?_)
    have := abs_sub_le sv z S
    linarith only [this, hrs, bre, hS_ub, mul_pos hP hP]
  push Not at hzlt
  rw [p0_pow hc_lo vs hzlt (by rw [e106]; linarith only [bre'.2, hS_ub]),
    show (2 : ℝ) ^ (2 * c + 106) = (2 ^ (c + 53)) ^ 2 by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring,
    Real.sqrt_sq (two_zpow_pos _).le,
    roundAt_of_onGrid (by simpa using onGrid_of_int 1 (c + 53) (by norm_num) (by omega)), huc,
    show (2 : ℝ) ^ (c + 53) = 2 ^ 53 * 2 ^ c by
      rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), add_comm],
    abs_of_pos (by linarith only [hlt])]
  have := p0_case3 hh0 hhS hP (by rw [← e106]; linarith only [hzlt, bre'.2])
  linarith only [this, hP]

/-! ## The `hypot_p0` model and MathriIR program -/

/-- `hypot_p0` model: fast `√(r + e)` on `2^-400 < Y ≤ X < 2^400`, else `hypotCR nf`. -/
def hypotP0 (nf : Bool) (x y : Binary64) : Binary64 :=
  let ax := absW x
  let ay := absW y
  let X := if ax < ay then ay else ax
  let Y := if ax < ay then ax else ay
  if X < ExecFloat.Binary.ofNatBits w2p400 then
    if ExecFloat.Binary.ofNatBits w2m400 < Y then p0Ker nf X Y
    else hypotCR nf x y
  else hypotCR nf x y

/-- `HypotSpec64CR` implies `HypotSpec64 _ 0`. -/
private theorem spec_p0_of_cr {f : Binary64 → Binary64 → Binary64} (h : HypotSpec64CR f) :
    HypotSpec64 f 0 := by
  refine ⟨fun x y fx fy => ?_, h.2.2⟩
  by_cases hlt : norm (val x) (val y) < ovf64
  · left
    obtain ⟨ff, vf⟩ := h.1 x y fx fy hlt
    refine ⟨ff, ?_⟩
    rw [vf, zpow_zero, one_mul]
    have hu : 0 < ulp (norm (val x) (val y)) := by
      obtain ⟨c, -, huc, -⟩ := ulp_spec (norm (val x) (val y))
      rw [huc]; exact two_zpow_pos c
    have h0 : |norm (val x) (val y) - norm (val x) (val y)| ≤ ulp (norm (val x) (val y)) / 2 := by
      rw [sub_self, abs_zero]; linarith only [hu]
    exact faithful h0
  · right
    push Not at hlt
    refine ⟨h.2.1 x y fx fy hlt, ?_⟩
    rw [zpow_zero, one_mul, max64_def]
    rw [ovf64_def] at hlt
    have hu : (0 : ℝ) < ulp (norm (val x) (val y)) := by
      obtain ⟨c, -, huc, -⟩ := ulp_spec (norm (val x) (val y))
      rw [huc]; exact two_zpow_pos c
    have h971 : (0 : ℝ) < (2 : ℝ) ^ (971 : ℕ) := by positivity
    have h970' : (2 : ℝ) ^ (971 : ℕ) = 2 * (2 : ℝ) ^ (970 : ℕ) := by
      rw [show (971 : ℕ) = 970 + 1 from rfl, pow_succ, mul_comm]
    generalize (2 : ℝ) ^ (1024 : ℕ) = A at hlt ⊢
    generalize (2 : ℝ) ^ (970 : ℕ) = B at hlt h970' ⊢
    generalize (2 : ℝ) ^ (971 : ℕ) = C at h970' h971 ⊢
    linarith only [hlt, hu, h970', h971]

theorem hypotP0_spec (nf : Bool) : HypotSpec64 (hypotP0 nf) 0 := by
  have hcr : HypotSpec64 (hypotCR nf) 0 := spec_p0_of_cr (hypotCR_spec nf)
  have hslow : ∀ x y : Binary64,
      (¬((if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400) ∨
        ¬(ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y))) →
      hypotP0 nf x y = hypotCR nf x y := by
    intro x y h
    unfold hypotP0; dsimp only
    rcases h with hX | hY
    · rw [ite_eq_right hX]
    · by_cases hX : (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400
      · rw [ite_eq_left hX, ite_eq_right hY]
      · rw [ite_eq_right hX]
  refine ⟨fun x y fx fy => ?_, ?_, ?_, ?_⟩
  · unfold hypotP0; dsimp only
    by_cases hX : (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400
    · rw [ite_eq_left hX]
      by_cases hY : ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y)
      · rw [ite_eq_left hY]
        obtain ⟨-, -, fX, fY, hYlo, hYX, hXhi, hsq⟩ := fp_range_spec hX hY
        obtain ⟨fk, hk⟩ := p0Ker_spec nf fX fY hYlo hYX hXhi
        left; refine ⟨fk, ?_⟩
        unfold norm; rw [← hsq, zpow_zero, one_mul]; exact hk
      · rw [ite_eq_right hY]; exact hcr.1 x y fx fy
    · rw [ite_eq_right hX]; exact hcr.1 x y fx fy
  · intro x y hinf
    rw [hslow x y (by
      by_contra h; push Not at h
      obtain ⟨fx, fy, -⟩ := fp_range_spec h.1 h.2
      rcases hinf with (rfl | rfl) | (rfl | rfl) <;>
        first | exact absurd fx (by decide)
              | exact absurd fy (by decide))]
    exact hcr.2.1 x y hinf
  · intro x y hnan hni
    rw [hslow x y (by
      by_contra h; push Not at h
      obtain ⟨fx, fy, -⟩ := fp_range_spec h.1 h.2
      rcases hnan with h | h
      · exact absurd fx (nan_not_fin h)
      · exact absurd fy (nan_not_fin h))]
    exact hcr.2.2.1 x y hnan hni
  · intro x y fx fy hx0 hy0
    rw [hslow x y (by
      by_contra h; push Not at h
      obtain ⟨-, -, -, -, hYlo, -, -, hsq⟩ := fp_range_spec h.1 h.2
      rw [hx0, hy0] at hsq
      have : (0 : ℝ) < val (if absW x < absW y then absW x else absW y) ^ 2 :=
        sq_pos_of_pos (lt_trans (two_zpow_pos _) hYlo)
      linarith only [hsq, this, sq_nonneg (val (if absW x < absW y then absW y else absW x))])]
    exact hcr.2.2.2 x y fx fy hx0 hy0

/-- Inner kernel of `p0IR` in context `[Y, X, c, ay, ax, y, x]`. -/
def p0Body (nf : Bool) : Exp [.f64, .f64, .bool, .f64, .f64, .f64, .f64] .f64 :=
  -- P: [P, Y, X, c, ay, ax, y, x]
  .note (.rem
    "Sum of squares X^2 + Y^2 = r + e: r = P + Q rounded, e its error.") <|
  .note (.rem
    "sqrt(r + e) is then within 1 ulp of the exact root.") <|
  .let_ "P" (.mul64 (v# 1) (v# 1))
  -- Q: [Q, P, Y, X, c, ay, ax, y, x]
  (.let_ "Q" (.mul64 (v# 1) (v# 1))
  -- r: [r, Q, P, Y, X, c, ay, ax, y, x]
  (.let_ "r" (.add64 (v# 1) (v# 0))
  -- e: [e, r, Q, P, Y, X, c, ay, ax, y, x]
  (.let_ "e" (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
      (.add64 (sqErrIR nf (v# 4) (v# 2)) (sqErrIR nf (v# 3) (v# 1))))
    (.sqrt64 (.add64 (v# 1) (v# 0))))))

/-- The `hypot_p0` IR. -/
def p0IR (nf : Bool) : Exp [.f64, .f64] .f64 :=
  -- [y, x]
  .note (.rem "X = max(|x|, |y|), Y = min(|x|, |y|).") <|
  .let_ "ax" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
  (.let_ "ay" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
  (.let_ "swap" (.lt64 (v# 1) (v# 0))
  (.let_ "X" (.ite (v# 0) (v# 1) (v# 2))
  (.let_ "Y" (.ite (v# 1) (v# 3) (v# 2))
    (.note (.rem "\nFast path for 2^-400 < Y <= X < 2^400; else the correctly rounded hypot.") <|
     .ite (.lt64 (v# 1) (.f64 w2p400))
      (.ite (.lt64 (.f64 w2m400) (v# 0))
        (p0Body nf)
        (crSlowCall nf (v# 6) (v# 5)))
      (crSlowCall nf (v# 6) (v# 5)))))))

/-- The `mathri_hypot_p0` program. -/
def p0Fn (nf : Bool) (name : String) : Fn2D := ⟨name, p0IR nf⟩

private theorem p0Body_eval (nf : Bool) (X Y : Binary64) (c : Bool) (ay ax y x : Binary64) :
    (p0Body nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons Y (.cons X (.cons c (.cons ay (.cons ax (.cons y (.cons x .nil))))))) =
    p0Ker nf X Y := by
  unfold p0Body
  refine note_step (note_step (let_step (v := X * X) rfl ?_))
  refine let_step (v := Y * Y) rfl ?_
  refine let_step (v := sqR X Y) rfl ?_
  refine let_step (v := sqE nf X Y) (sqE_eval nf rfl rfl rfl rfl rfl) ?_
  simp only [Exp.evalP, Env.get, p0Ker]

private theorem p0Fn_run (nf : Bool) (name : String) : (p0Fn nf name).run = hypotP0 nf := by
  funext x y
  show (p0IR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
    if (if absW x < absW y then absW y else absW x) < ExecFloat.Binary.ofNatBits w2p400 then
      if ExecFloat.Binary.ofNatBits w2m400 < (if absW x < absW y then absW x else absW y) then
        p0Ker nf (if absW x < absW y then absW y else absW x) (if absW x < absW y then absW x else absW y)
      else hypotCR nf x y
    else hypotCR nf x y
  unfold p0IR
  refine note_step (let_step (v := absW x) rfl (let_step (v := absW y) rfl ?_))
  refine let_step (v := decide (absW x < absW y)) rfl ?_
  refine let_step (v := if absW x < absW y then absW y else absW x) (ite_step rfl rfl rfl) ?_
  refine let_step (v := if absW x < absW y then absW x else absW y) (ite_step rfl rfl rfl) ?_
  exact note_step (ite_step rfl (ite_step rfl (p0Body_eval nf _ _ _ _ _ _ _) (crSlowCall_eval nf _ _ _))
    (crSlowCall_eval nf _ _ _))

theorem p0Fn_spec (nf : Bool) (name : String) : HypotSpec64 (p0Fn nf name).run 0 := by
  rw [p0Fn_run]; exact hypotP0_spec nf

end Mathri.Hypot.F64
