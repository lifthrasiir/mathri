/-
The reduced argument of the FMA-free binary64 `p1` (`Mathri.Log2.F64.P1.NoFma.Fn`):
`w = (p - 1) + pe` with `p = hi(z, 27)·hi(R, 26)` (`lq64n_w`), within `u·|w*| + 2^-71` of
`w* = z·R - 1`, `z - 1` exactly where `R = 1`, and zero or at least `2^-106`: every part of it is a
multiple of `2^-106`.
-/
module

public import Mathri.Log2.F64.P1.Kernel
public import Mathri.F64.Split

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Multiples of a power of two -/

theorem isMul_mul {a b : Binary64} (f : Fin64 (a * b)) {K L M : ℤ} (ha : IsMul K (val a))
    (hb : IsMul L (val b)) (hM : K + L = M) (hM1 : -1074 ≤ M) : IsMul M (val (a * b)) := by
  rw [mul_val f]; subst hM; exact round_isMul hM1 (ha.mul hb)

theorem isMul_add {a b : Binary64} (f : Fin64 (a + b)) {K : ℤ} (ha : IsMul K (val a))
    (hb : IsMul K (val b)) (hK : -1074 ≤ K) : IsMul K (val (a + b)) := by
  rw [add_val f]; exact round_isMul hK (ha.add hb)

private theorem isMul_sub {a b : Binary64} (f : Fin64 (a - b)) {K : ℤ} (ha : IsMul K (val a))
    (hb : IsMul K (val b)) (hK : -1074 ≤ K) : IsMul K (val (a - b)) := by
  rw [sub_val f]; exact round_isMul hK (ha.sub hb)

/-! ## The reduced argument -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **The reduced argument** `w = (p - 1) + pe`, `p = hi(z, 27)·hi(r, 26)`,
`pe = hi(z, 27)·(r - hi(r, 26)) + (z - hi(z, 27))·r`. -/
theorem lq64n_w {z r : Binary64} (fz : Fin64 z) (fr : Fin64 r) (hz0 : 7 / 10 ≤ val z)
    (hz1 : val z ≤ 3 / 2) (hr0 : 6 / 10 ≤ val r) (hr1 : val r ≤ 3 / 2)
    (hws : |val z * val r - 1| ≤ 1 / 54) :
    Fin64 ((hi z 27 * hi r 26 - d64 wOne64) + (hi z 27 * (r - hi r 26) + (z - hi z 27) * r)) ∧
      |val ((hi z 27 * hi r 26 - d64 wOne64) + (hi z 27 * (r - hi r 26) + (z - hi z 27) * r)) -
        (val z * val r - 1)| ≤ 1 / 2 ^ 53 * |val z * val r - 1| + 1 / 2 ^ 71 ∧
      (val ((hi z 27 * hi r 26 - d64 wOne64) + (hi z 27 * (r - hi r 26) + (z - hi z 27) * r)) = 0 ∨
        1 / 2 ^ 200 ≤
          |val ((hi z 27 * hi r 26 - d64 wOne64) + (hi z 27 * (r - hi r 26) + (z - hi z 27) * r))|) ∧
      (val r = 1 →
        val ((hi z 27 * hi r 26 - d64 wOne64) + (hi z 27 * (r - hi r 26) + (z - hi z 27) * r)) =
          val z - 1) := by
  have hza : |val z| = val z := abs_of_pos (by linarith only [hz0])
  have hra : |val r| = val r := abs_of_pos (by linarith only [hr0])
  have hzr : val z * val r ≤ 55 / 54 := by have := (abs_le.1 hws).2; linarith only [this]
  obtain ⟨fp, fpe, hp, hpe⟩ := nf_prod2 fz fr (by rw [hza]; linarith only [hz0])
    (by rw [hza]; linarith only [hz1]) (Or.inr (by rw [hra]; linarith only [hr0]))
    (by rw [hra]; linarith only [hr1])
  rw [hza, hra] at hp hpe
  obtain ⟨f1, v1⟩ := F64.of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at v1
  -- the parts
  have nrm : ∀ {v : ℝ}, 6 / 10 ≤ v → (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := fun h =>
    le_trans (by norm_num) (h.trans (le_abs_self _))
  obtain ⟨fzh, -, gz, hzl, hzh⟩ := hi_spec fz (Or.inr (nrm (by linarith only [hz0]))) 27 ⟨by norm_num, by norm_num⟩
  obtain ⟨frh, -, gr, hrl, hrh⟩ := hi_spec fr (Or.inr (nrm hr0)) 26 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num, hza] at hzl
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num, hra] at hrl
  rw [hza] at hzh; rw [hra] at hrh
  set zh := hi z 27
  set rh := hi r 26
  have hzh0 : 1 / 2 ≤ val zh := by
    have := (abs_le.1 hzl).2; linarith only [this, hz0, hz1]
  have hrh0 : 1 / 2 ≤ val rh := by
    have := (abs_le.1 hrl).2; linarith only [this, hr0, hr1]
  -- `p - 1`, exact
  set p := zh * rh
  have hp1 : |val p - 1| ≤ 1 / 2 := by
    have := abs_sub_le (val p) (val z * val r) 1
    rw [abs_sub_comm (val p) (val z * val r)] at this
    have h2 := mul_le_mul_of_nonneg_left hzr (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 23)
    linarith only [this, hp, hws, h2]
  have fd : Fin64 (p - d64 wOne64) := sub_fin fp f1 (by rw [v1]; exact big4096 (by linarith only [hp1]))
  have vd : val (p - d64 wOne64) = val p - 1 := by
    rw [sub_exact fd (by rw [v1]; exact near1_sub_grid (onGrid_val fp) hp1), v1]
  -- `w`
  set pe := zh * (r - rh) + (z - zh) * r
  have hW : |(val p - 1) + val pe - (val z * val r - 1)| ≤ 1 / 2 ^ 72 := by
    rw [show (val p - 1) + val pe - (val z * val r - 1) = val pe - (val z * val r - val p) by ring]
    have := mul_le_mul_of_nonneg_left hzr (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 73)
    linarith only [hpe, this]
  have hWb : |(val p - 1) + val pe| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub ((val p - 1) + val pe) (val z * val r - 1)
    linarith only [this, hW, hws]
  have fw : Fin64 ((p - d64 wOne64) + pe) := add_fin fd fpe (by rw [vd]; exact big4096 (by linarith only [hWb]))
  have vw : val ((p - d64 wOne64) + pe) = Model.roundAt fmt ((val p - 1) + val pe) := by
    rw [add_val fw, vd]
  refine ⟨fw, ?_, ?_, ?_⟩
  · have e := rn64 ((val p - 1) + val pe)
    rw [← vw] at e
    have h1 : |(val p - 1) + val pe| ≤ |val z * val r - 1| + 1 / 2 ^ 72 := by
      have := abs_sub_abs_le_abs_sub ((val p - 1) + val pe) (val z * val r - 1); linarith only [this, hW]
    have := abs_sub_le (val ((p - d64 wOne64) + pe)) ((val p - 1) + val pe) (val z * val r - 1)
    linarith only [this, e, hW, h1]
  · -- every part is a multiple of `2^-106`
    have mz : IsMul (-53) (val z) := isMul_half (onGrid_val fz) (by rw [hza]; linarith only [hz0])
    have mr : IsMul (-53) (val r) := isMul_half (onGrid_val fr) (by rw [hra]; linarith only [hr0])
    have mzh : IsMul (-53) (val zh) :=
      isMul_half (onGrid_val fzh) (by have := le_abs_self (val zh); linarith only [this, hzh0])
    have mrh : IsMul (-53) (val rh) :=
      isMul_half (onGrid_val frh) (by have := le_abs_self (val rh); linarith only [this, hrh0])
    have f1' : Fin64 (r - rh) := sub_fin fr frh (big4096 (v := val r - val rh) (by linarith only [hrl, hr1]))
    have f2' : Fin64 (zh * (r - rh)) := mul_fin fzh f1' (big4096 (by
      rw [abs_mul]
      have h1 : |val zh| ≤ 3 / 2 := by linarith only [hzh, hz1]
      have h2 : |val (r - rh)| ≤ 1 := by
        rw [sub_val f1']
        have a1 := rn64 (val r - val rh)
        have a2 := abs_sub_abs_le_abs_sub (Model.roundAt fmt (val r - val rh)) (val r - val rh)
        linarith only [a1, a2, hrl, hr1]
      have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      linarith only [this]))
    have f3' : Fin64 (z - zh) := sub_fin fz fzh (big4096 (v := val z - val zh) (by linarith only [hzl, hz1]))
    have f4' : Fin64 ((z - zh) * r) := mul_fin f3' fr (big4096 (by
      rw [abs_mul, hra]
      have h2 : |val (z - zh)| ≤ 1 := by
        rw [sub_val f3']
        have a1 := rn64 (val z - val zh)
        have a2 := abs_sub_abs_le_abs_sub (Model.roundAt fmt (val z - val zh)) (val z - val zh)
        linarith only [a1, a2, hzl, hz1]
      have := mul_le_mul h2 hr1 (by linarith only [hr0]) (by norm_num)
      linarith only [this]))
    have m1 := isMul_sub f1' mr mrh (by norm_num)
    have m2 := isMul_mul f2' mzh m1 (M := -106) (by norm_num) (by norm_num)
    have m3 := isMul_sub f3' mz mzh (by norm_num)
    have m4 := isMul_mul f4' m3 mr (M := -106) (by norm_num) (by norm_num)
    have mpe := isMul_add fpe m2 m4 (by norm_num)
    have mp := isMul_mul fp mzh mrh (M := -106) (by norm_num) (by norm_num)
    have md : IsMul (-106) (val p - 1) := mp.sub (IsMul.one (by norm_num))
    have mw : IsMul (-106) (val ((p - d64 wOne64) + pe)) := by
      rw [vw]; exact round_isMul (by norm_num) (md.add mpe)
    rcases mw.ge with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans (by norm_num) h)
  · -- `R = 1`: `rh = 1`, `pe = z - zh`, `p = zh`
    intro hr1'
    have hrr : rh = r := hi_one fr hr1' (by norm_num)
    have vrh : val rh = 1 := by rw [hrr, hr1']
    have f1' : Fin64 (r - rh) := sub_fin fr frh (by rw [hr1', vrh]; norm_num)
    have v1' : val (r - rh) = 0 := by
      rw [sub_exact f1' (by rw [hr1', vrh, sub_self]; exact onGrid_zero), hr1', vrh, sub_self]
    have f2' : Fin64 (zh * (r - rh)) := mul_fin fzh f1' (by rw [v1', mul_zero, abs_zero]; positivity)
    have v2' : val (zh * (r - rh)) = 0 := by
      rw [mul_exact f2' (by rw [v1', mul_zero]; exact onGrid_zero), v1', mul_zero]
    have f3' : Fin64 (z - zh) := sub_fin fz fzh (big4096 (v := val z - val zh) (by linarith only [hzl, hz1]))
    have v3' : val (z - zh) = val z - val zh := sub_exact f3' gz
    have f4' : Fin64 ((z - zh) * r) := mul_fin f3' fr (by
      rw [hr1', mul_one, v3']; exact big4096 (by linarith only [hzl, hz1]))
    have v4' : val ((z - zh) * r) = val z - val zh := by
      rw [mul_exact f4' (by rw [v3', hr1', mul_one]; exact gz), v3', hr1', mul_one]
    have vpe : val pe = val z - val zh := by
      rw [add_exact fpe (by rw [v2', v4', zero_add]; exact gz), v2', v4', zero_add]
    have vp : val p = val zh := by
      rw [mul_exact fp (by rw [vrh, mul_one]; exact onGrid_val fzh), vrh, mul_one]
    rw [vw, vp, vpe, show val zh - 1 + (val z - val zh) = val z - 1 by ring]
    refine roundAt_of_onGrid (near1_sub_grid (onGrid_val fz) ?_)
    have := hws; rw [hr1', mul_one] at this; exact this.trans (by norm_num)

end Mathri.Log2
