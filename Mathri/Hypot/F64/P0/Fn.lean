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

set_option maxRecDepth 10000 in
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
  obtain ⟨fr, fe, br, bre, be⟩ := sq_spec nf fX fY hY480 hYX hX424
  have hY0 : 0 ≤ val Y := (two_zpow_pos _).le.trans hY480
  set S := val X ^ 2 + val Y ^ 2 with hSdef
  set h := Real.sqrt S with hhdef
  have hS1 : S < 2 ^ (801 : ℤ) := by
    have hX2 : val X ^ 2 < 2 ^ (800 : ℤ) := by
      have : (2 : ℝ) ^ (800 : ℤ) = 2 ^ (400 : ℤ) * 2 ^ (400 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; norm_num
      rw [this, sq]
      exact mul_lt_mul'' hX hX (hY0.trans hYX) (hY0.trans hYX)
    have hY2 : val Y ^ 2 ≤ val X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
    have h801 : (2 : ℝ) ^ (801 : ℤ) = 2 ^ (800 : ℤ) + 2 ^ (800 : ℤ) := by
      rw [show (801 : ℤ) = 800 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    rw [h801]
    generalize (2 : ℝ) ^ (800 : ℤ) = T at hX2 ⊢
    linarith only [hX2, hY2, hSdef]
  have hS0 : (2 : ℝ) ^ (-800 : ℤ) < S := by
    have : (2 : ℝ) ^ (-800 : ℤ) = 2 ^ (-400 : ℤ) * 2 ^ (-400 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have hY2 : (2 : ℝ) ^ (-800 : ℤ) < val Y ^ 2 := by
      rw [this, sq]; exact mul_lt_mul'' hY hY (two_zpow_pos _).le (two_zpow_pos _).le
    linarith only [hY2, sq_nonneg (val X), hSdef]
  have hSp : 0 < S := lt_trans (two_zpow_pos _) hS0
  have hh0 : 0 < h := Real.sqrt_pos.2 hSp
  have hhS : h ^ 2 = S := Real.sq_sqrt hSp.le
  have hhlo : (2 : ℝ) ^ (-400 : ℤ) < h := by
    have : val Y ≤ h := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (val X)])
    linarith only [hY, this]
  -- `s = RN(r + e)`
  set z := val (sqR X Y) + val (sqE nf X Y) with hzdef
  have bre' := abs_le.1 bre
  have hz_pos : 0 < z := by linarith only [bre'.1, hSp]
  have hC : (2 : ℝ) ^ (801 : ℤ) * 2 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 801 + 222 by norm_num, zpow_add₀ (by norm_num)]
    have h222 : (2 : ℝ) ≤ (2 : ℝ) ^ (222 : ℤ) :=
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := (zpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (222 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_left h222 (two_zpow_pos _).le
  have fs : Fin64 (sqR X Y + sqE nf X Y) := add_fin fr fe (by
    rw [abs_of_pos hz_pos]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC ⊢
    generalize (2 : ℝ) ^ (801 : ℤ) = T at hS1 hC
    linarith only [bre'.2, hS1, hC, hSp])
  have vs : val (sqR X Y + sqE nf X Y) = Model.roundAt fmt z := add_val fs
  have hηS : η ≤ S / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hS0.le (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have rs := round_err z
  rw [← vs, abs_of_pos hz_pos, hu] at rs
  have rs' := abs_le.1 rs
  have hs0 : 0 ≤ val (sqR X Y + sqE nf X Y) := by linarith only [rs'.1, bre'.1, hηS, hSp]
  have fsq : Fin64 (p0Ker nf X Y) := sqrt_fin fs hs0
  have vsq : val (p0Ker nf X Y) = Model.roundAt fmt (Real.sqrt (val (sqR X Y + sqE nf X Y))) :=
    sqrt_val fs hs0
  refine ⟨fsq, ?_⟩
  rw [vsq]
  -- Show `|√s - h| ≤ ulp h / 2`, or directly handle `z ≥ 2^(2c+106)`
  obtain ⟨c, hc, huc, hlt, hE⟩ := ulp_spec h
  rw [abs_of_pos hh0] at hlt
  have hc_lo : -452 ≤ c := by
    have := hE (-400) (by rw [abs_of_pos hh0]; exact hhlo.le); omega
  have h2c : (2 : ℝ) ^ (c + 52) ≤ h := by
    by_contra hlt2
    push Not at hlt2
    have := ulp_le_of_lt hh0.ne' (E := c + 52) (by omega) (by rw [abs_of_pos hh0]; exact hlt2)
    rw [huc, show c + 52 - 53 = c - 1 by ring] at this
    have hlt' : (2 : ℝ) ^ (c - 1) < 2 ^ c := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    exact absurd (lt_of_le_of_lt this hlt') (lt_irrefl _)
  have h2cp : (0 : ℝ) < 2 ^ c := two_zpow_pos c
  have h2c52 : (2 : ℝ) ^ (c + 52) = 2 ^ 52 * 2 ^ c := by
    rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have h2c53 : (2 : ℝ) ^ (c + 53) = 2 ^ 53 * 2 ^ c := by
    rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
  set sv := val (sqR X Y + sqE nf X Y) with hsvdef
  have hsv_lo : S * (1 - 2 / 2 ^ 53) ≤ sv := by linarith only [rs'.1, bre'.1, bre'.2, hηS, hSp]
  have hsv_s_lo : h * (1 - 2 / 2 ^ 53) ≤ Real.sqrt sv := by
    by_contra hlt3; push Not at hlt3
    have h1 := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt3
    rw [Real.mul_self_sqrt hs0] at h1
    have h2 : (h * (1 - 2 / 2 ^ 53)) * (h * (1 - 2 / 2 ^ 53)) ≤ S * (1 - 2 / 2 ^ 53) := by
      rw [← hhS, sq]; nlinarith only [mul_pos hh0 hh0]
    linarith only [h1, h2, hsv_lo]
  have hsum_lo : 199 / 100 * h ≤ Real.sqrt sv + h := by linarith only [hsv_s_lo, hh0]
  -- Case 1: `h ≤ 19 / 10 * 2^(c+52)` (use `round_err`)
  by_cases hmid : h ≤ 19 / 10 * 2 ^ (c + 52)
  · refine faithful ?_
    rw [huc]
    have hdiff : |sv - S| ≤ 101 / 100 / 2 ^ 53 * S := by
      rw [abs_le]; constructor <;> linarith only [rs'.1, rs'.2, bre'.1, bre'.2, hηS, hSp]
    have hid : (Real.sqrt sv - h) * (Real.sqrt sv + h) = sv - S := by
      have hsq := Real.sq_sqrt hs0; linear_combination hsq - hhS
    have hmul : |Real.sqrt sv - h| * (199 / 100 * h) ≤ 101 / 100 / 2 ^ 53 * (h * h) := by
      calc |Real.sqrt sv - h| * (199 / 100 * h)
          ≤ |Real.sqrt sv - h| * (Real.sqrt sv + h) := mul_le_mul_of_nonneg_left hsum_lo (abs_nonneg _)
        _ = |sv - S| := by rw [← hid, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hh0.le)]
        _ ≤ 101 / 100 / 2 ^ 53 * (h * h) := by rw [← sq, hhS]; exact hdiff
    have hbound : |Real.sqrt sv - h| ≤ 2 ^ c / 2 := by
      by_contra hgt; push Not at hgt
      have h1 := mul_lt_mul_of_pos_right hgt (show 0 < 199 / 100 * h by positivity)
      have h2 : 101 / 100 / 2 ^ 53 * h ≤ 199 / 100 * (2 ^ c / 2) := by
        rw [h2c52] at hmid; linarith only [hmid, h2cp]
      have h3 := mul_le_mul_of_nonneg_right h2 hh0.le
      linarith only [h1, h3, hmul]
    exact hbound
  -- Case 2: `19 / 10 * 2^(c+52) < h < 2^(c+53)`
  push Not at hmid
  by_cases hzlt : z < 2 ^ (2 * c + 106)
  · refine faithful ?_
    rw [huc]
    have hrs := roundAt_sub_le_half_ulp hz_pos.ne' (E := 2 * c + 106) (by omega)
      (by rw [abs_of_pos hz_pos]; exact hzlt)
    rw [← vs, show (2 * c + 106 - 54 : ℤ) = 2 * c + 52 by ring] at hrs
    have h2c52_sq : (2 : ℝ) ^ (2 * c + 52) = 2 ^ 52 * (2 ^ c * 2 ^ c) := by
      rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
        ← zpow_add₀ (by norm_num)]; congr 1; ring
    have hS_ub : S < 2 ^ 106 * (2 ^ c * 2 ^ c) := by
      have hlt' : h < 2 ^ 53 * 2 ^ c := h2c53 ▸ hlt
      rw [← hhS, sq]
      have := mul_lt_mul'' hlt' hlt' hh0.le hh0.le
      linarith only [this]
    have hdiff : |sv - S| ≤ 101 / 100 * 2 ^ (2 * c + 52) := by
      have hrs' := abs_le.1 hrs
      rw [abs_le]
      have hS104 : S / 2 ^ 104 ≤ 1 / 100 * 2 ^ (2 * c + 52) := by
        rw [h2c52_sq]; nlinarith only [hS_ub, mul_pos h2cp h2cp]
      constructor <;> linarith only [hrs'.1, hrs'.2, bre'.1, bre'.2, hS104]
    have hid : (Real.sqrt sv - h) * (Real.sqrt sv + h) = sv - S := by
      have hsq := Real.sq_sqrt hs0; linear_combination hsq - hhS
    have hmul : |Real.sqrt sv - h| * (199 / 100 * h) ≤ 101 / 100 * 2 ^ (2 * c + 52) := by
      calc |Real.sqrt sv - h| * (199 / 100 * h)
          ≤ |Real.sqrt sv - h| * (Real.sqrt sv + h) := mul_le_mul_of_nonneg_left hsum_lo (abs_nonneg _)
        _ = |sv - S| := by rw [← hid, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hh0.le)]
        _ ≤ 101 / 100 * 2 ^ (2 * c + 52) := hdiff
    by_contra hgt; push Not at hgt
    have h1 := mul_lt_mul_of_pos_right hgt (show 0 < 199 / 100 * h by positivity)
    have h2 : 2 ^ c / 2 * (199 / 100 * (19 / 10 * (2 ^ 52 * 2 ^ c))) < 2 ^ c / 2 * (199 / 100 * h) := by
      rw [h2c52] at hmid
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hmid (by norm_num)) (by positivity)
    rw [h2c52_sq] at hmul
    nlinarith only [h1, h2, hmul, mul_pos h2cp h2cp]
  -- Subcase 2b: `z ≥ 2^(2c+106)`, so `h` is within `2^-104 * h` of `2^(c+53)` and `√sv` rounds to `2^(c+53)`!
  push Not at hzlt
  have h2c106 : (2 : ℝ) ^ (2 * c + 106) = (2 ^ (c + 53)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  have hge_s : (2 : ℝ) ^ (2 * c + 106) ≤ sv := by
    rw [vs]
    have hg : OnGrid ((2 : ℝ) ^ (2 * c + 106)) := by
      simpa using onGrid_of_int 1 (2 * c + 106) (by norm_num) (by omega)
    rw [← roundAt_of_onGrid hg]
    exact Model.roundAt_mono fmt hzlt
  have hsq_ge : (2 : ℝ) ^ (c + 53) ≤ Real.sqrt sv := by
    rw [show (2 : ℝ) ^ (c + 53) = Real.sqrt ((2 ^ (c + 53)) ^ 2) from
      (Real.sqrt_sq (two_zpow_pos _).le).symm]
    exact Real.sqrt_le_sqrt (h2c106 ▸ hge_s)
  have hS_ge : (2 : ℝ) ^ (2 * c + 106) * (1 - 2 / 2 ^ 104) ≤ S := by
    have : S * (1 + 1 / 2 ^ 104) ≥ 2 ^ (2 * c + 106) := by linarith only [hzlt, bre'.2]
    linarith only [this, hSp]
  have hS_lt : S < 2 ^ (2 * c + 106) := by
    rw [← hhS, h2c106]; exact pow_lt_pow_left₀ hlt hh0.le (by norm_num)
  have hsv_ub : sv ≤ (2 : ℝ) ^ (2 * c + 106) * (1 + 2 / 2 ^ 53) := by
    linarith only [rs'.2, bre'.2, hS_lt, hηS, hSp]
  have hsq_ub : Real.sqrt sv ≤ (2 : ℝ) ^ (c + 53) * (1 + 2 / 2 ^ 53) := by
    rw [show (2 : ℝ) ^ (c + 53) * (1 + 2 / 2 ^ 53) =
      Real.sqrt (((2 : ℝ) ^ (c + 53) * (1 + 2 / 2 ^ 53)) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, ← h2c106]
    nlinarith only [hsv_ub, two_zpow_pos (2 * c + 106)]
  have hrt_ub : Model.roundAt fmt (Real.sqrt sv) ≤ (2 : ℝ) ^ (c + 53) + 2 ^ c / 2 := by
    -- Wait: `sv` is actually `2^(2c+106)` because `z ≤ 2^(2c+106) * (1 + 2^-104)`!
    have hz_ub : z ≤ (2 : ℝ) ^ (2 * c + 106) * (1 + 1 / 2 ^ 104) := by linarith only [bre'.2, hS_lt]
    have hclose : |z - 2 ^ (2 * c + 106)| ≤ 2 ^ (2 * c + 106) / 2 ^ 104 := by
      rw [abs_of_nonneg (by linarith only [hzlt])]; linarith only [hz_ub]
    have hgt_sv : sv = 2 ^ (2 * c + 106) := by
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
    have hg53 : OnGrid ((2 : ℝ) ^ (c + 53)) := by
      simpa using onGrid_of_int 1 (c + 53) (by norm_num) (by omega)
    rw [hgt_sv, h2c106, Real.sqrt_sq (two_zpow_pos _).le, roundAt_of_onGrid hg53]
    linarith only [h2cp]
  have hrt_ge : (2 : ℝ) ^ (c + 53) ≤ Model.roundAt fmt (Real.sqrt sv) := by
    have hg53 : OnGrid ((2 : ℝ) ^ (c + 53)) := by
      simpa using onGrid_of_int 1 (c + 53) (by norm_num) (by omega)
    rw [← roundAt_of_onGrid hg53]
    exact Model.roundAt_mono fmt hsq_ge
  have hh_close : (2 : ℝ) ^ (c + 53) - 2 ^ c / 2 ≤ h := by
    by_contra hlt4; push Not at hlt4
    have h1 := pow_lt_pow_left₀ hlt4 hh0.le (show 2 ≠ 0 by norm_num)
    rw [hhS] at h1
    have h2 : ((2 : ℝ) ^ (c + 53) - 2 ^ c / 2) ^ 2 ≤ (2 : ℝ) ^ (2 * c + 106) * (1 - 2 / 2 ^ 104) := by
      rw [h2c106, h2c53]
      nlinarith only [mul_pos h2cp h2cp]
    linarith only [h1, h2, hS_ge]
  rw [huc, abs_le]; constructor <;> linarith only [hrt_ge, hrt_ub, hh_close, hlt, h2cp]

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
  cases nf
  · simp only [p0Body, Exp.evalP, Env.get, sqErrIR, p0Ker, sqR, sqE, sqEW, sqErr]
  · simp only [p0Body, Exp.evalP, Env.get, sqErrIR]
    rw [dkCall_eval (ρ := _) _ _ rfl, dkCall_eval (ρ := _) _ _ rfl]
    simp only [Exp.evalP, Env.get, p0Ker, sqR, sqE, sqEW, sqErr]

private theorem p0Fn_run (nf : Bool) (name : String) : (p0Fn nf name).run = hypotP0 nf := by
  funext x y
  unfold Fn2D.run p0Fn p0IR hypotP0 Exp.eval
  simp only [Exp.evalP, Env.get]
  let ρ : Env [.f64, .f64, .bool, .f64, .f64, .f64, .f64] :=
    .cons (if decide (absW x < absW y) = true then absW x else absW y)
      (.cons (if decide (absW x < absW y) = true then absW y else absW x)
        (.cons (decide (absW x < absW y))
          (.cons (absW y) (.cons (absW x) (.cons y (.cons x .nil))))))
  change (if decide ((if decide (absW x < absW y) = true then absW y else absW x) <
      ExecFloat.Binary.ofNatBits w2p400) = true then
    if decide (ExecFloat.Binary.ofNatBits w2m400 <
        (if decide (absW x < absW y) = true then absW x else absW y)) = true then
      (p0Body nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ
    else (crSlowCall nf (v# 6) (v# 5)).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ
  else (crSlowCall nf (v# 6) (v# 5)).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) = _
  rw [p0Body_eval, crSlowCall_eval]
  simp only [ρ, Exp.evalP, Env.get, decide_eq_true_eq]

theorem p0Fn_spec (nf : Bool) (name : String) : HypotSpec64 (p0Fn nf name).run 0 := by
  rw [p0Fn_run]; exact hypotP0_spec nf

end Mathri.Hypot.F64
