/-
**The main arm** of the binary32 `log2p1` programs in any rounding mode (`lpMain_err`), and its
exact results at `x = 2^k - 1` (`lpMain_exact`). See `Mathri.Log2p1.F32.Main` for the front.
-/
module

public import Mathri.Log2p1.F32.Fn
public import Mathri.Log2p1.Spec
import Mathri.Log2p1.F32.Main
import Mathri.Log2p1.F32.Word
import Mathri.Log2p1.F32.Ops
import Mathri.Log2p1.F32.Corr
import Mathri.Log2p1.Real
import Mathri.Log2.F32.Spec
import Mathri.F64.ModeDiv
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `|log2 (1 + x)| ≥ |x|/(1 + |x|)` for `x > -1`, with `1/log 2 > 1`. -/
theorem abs_log2p1_ge {x : ℝ} (hl : -1 < x) : |x| / (1 + |x|) ≤ |log2p1R x| := by
  have h := abs_log_one_add_ge hl
  obtain ⟨h1, -⟩ := lam_bounds
  have e : log2p1R x = Real.log (1 + x) * (1 / Real.log 2) := by
    unfold log2p1R; rw [Real.logb]; ring
  rw [e, abs_mul, abs_of_pos (by linarith only [h1] : (0 : ℝ) < 1 / Real.log 2)]
  nlinarith only [h, h1, abs_nonneg (Real.log (1 + x))]

/-- Off the small arm, `|log2 (1 + x)| ≥ 2^-13`. -/
theorem abs_log2p1_ge_small {x : ℝ} (hl : -1 < x) (hs : 1 / 2 ^ 13 ≤ |x|) :
    1 / 2 ^ 13 ≤ |log2p1R x| := by
  have h := abs_log_one_add_ge hl
  obtain ⟨h1, -⟩ := lam_bounds
  have e : log2p1R x = Real.log (1 + x) * (1 / Real.log 2) := by
    unfold log2p1R; rw [Real.logb]; ring
  rw [e, abs_mul, abs_of_pos (by linarith only [h1] : (0 : ℝ) < 1 / Real.log 2)]
  have ha := abs_nonneg x
  have h2 : 1 / 2 ^ 13 / (1 + 1 / 2 ^ 13) ≤ |x| / (1 + |x|) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith only [ha])]; nlinarith only [hs]
  have h3 : (1 : ℝ) / 2 ^ 13 ≤ 1 / 2 ^ 13 / (1 + 1 / 2 ^ 13) * 1.442695040888963 := by norm_num
  nlinarith only [h, h1, h2, h3, abs_nonneg (Real.log (1 + x))]

/-- The correction and the last addition, around a kernel `K` and a `c` near `γ`. -/
theorem lpTail (m : Mode) {K c : Binary64} (fK : Fin64 K) (fc : Fin64 c)
    {γ Γ δ Lh L eK : ℝ} (hΓ : |γ| ≤ Γ) (hΓ1 : Γ ≤ 1 / 2 ^ 22) (hδ : |val c - γ| ≤ δ)
    (hδ1 : δ ≤ 1 / 2 ^ 51) (hKb : |val K| ≤ 2 ^ 10) (hL : L = Lh + Real.logb 2 (1 + γ))
    (hK : |val K - Lh| ≤ eK * |Lh| + 16 * η) (heK : 0 ≤ eK) (heK1 : eK ≤ 1 / 2 ^ 20)
    (hEq : 7 / 2 * Γ / 2 ^ 52 + 3 / 2 * δ + Γ ^ 3 / 2 + 2 * Γ ^ 4 + 8 * η ≤ |L| / 2 ^ 55)
    (hg : |Real.logb 2 (1 + γ)| ≤ |L| / 2 ^ 9) (hη : η ≤ |L| / 2 ^ 900) :
    Fin64 (add64M m K (mul64M m c (add64M m (f64w lpW.t1) (mul64M m c (f64w lpW.t2))))) ∧
      |val (add64M m K (mul64M m c (add64M m (f64w lpW.t1) (mul64M m c (f64w lpW.t2))))) - L| ≤
        (eK * (1 + 1 / 2 ^ 9) + 5 / 4 / 2 ^ 52) * |L| := by
  obtain ⟨f1, e1⟩ := lpW_t1
  obtain ⟨f2, e2⟩ := lpW_t2
  obtain ⟨hl1, hl2⟩ := lam_bounds
  have hc : |val c| ≤ 1 := by
    have := abs_le_of_sub hδ; linarith only [this, hΓ, hΓ1, hδ1]
  have ht1 : |val (f64w lpW.t1)| ≤ 2 := by
    have := abs_le_of_sub e1
    rw [abs_of_pos (by linarith only [hl1] : (0 : ℝ) < 1 / Real.log 2)] at this
    linarith only [this, hl2]
  have ht2 : |val (f64w lpW.t2)| ≤ 1 := by
    obtain ⟨a, b⟩ := abs_le.1 e2
    rw [abs_le]; constructor <;> linarith only [a, b, hl1, hl2]
  obtain ⟨fr1, er1, br1⟩ := rm_mul m fc f2 hc ht2 (by norm_num)
  obtain ⟨fr2, er2, br2⟩ := rm_add m f1 fr1 ht1 br1 (by norm_num)
  obtain ⟨fq, eq, bq⟩ := rm_mul m fc fr2 hc br2 (by norm_num)
  obtain ⟨fy, ey, -⟩ := rm_add m fK fq hKb bq (by norm_num)
  refine ⟨fy, ?_⟩
  have hq := corr_err hΓ hΓ1 hδ hδ1 e1 e2 er1 er2 eq
  exact assemble hL hK heK heK1 hq hEq hg hη ey

variable (m : Mode)

/-- **The main arm**: around a kernel within `eK·|log2 vh| + 16η` of `log2 vh`, within
`(eK·(1 + 2^-9) + 1.25·2^-52)·|log2 (1 + x)|` of `log2 (1 + x)`. -/
theorem lpMain_err {kerF : Binary32 → Binary64} {eK : ℝ} (heK : 0 ≤ eK) (heK1 : eK ≤ 1 / 2 ^ 20)
    {x : Binary32} (hx : F32.Fin32 x) (hl : -1 < F32.val x) (hs : 1 / 2 ^ 13 ≤ |F32.val x|)
    (hK : F32.Fin32 (lpVh m (F32.wordOf x) x) → 0 < F32.val (lpVh m (F32.wordOf x) x) →
      Fin64 (kerF (lpVh m (F32.wordOf x) x)) ∧
      |val (kerF (lpVh m (F32.wordOf x) x)) - Real.logb 2 (F32.val (lpVh m (F32.wordOf x) x))| ≤
        eK * |Real.logb 2 (F32.val (lpVh m (F32.wordOf x) x))| + 16 * η) :
    Fin64 (lpMainM m kerF lpW (F32.wordOf x) x) ∧
      |val (lpMainM m kerF lpW (F32.wordOf x) x) - log2p1R (F32.val x)| ≤
        (eK * (1 + 1 / 2 ^ 9) + 5 / 4 / 2 ^ 52) * |log2p1R (F32.val x)| := by
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 1000 := by
    show (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 1000
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have hL13 := abs_log2p1_ge_small hl hs
  set vh := lpVh m (F32.wordOf x) x with hvhd
  -- the kernel, at a positive `vh`
  have hKpos : ∀ (fh : F32.Fin32 vh) (h0 : 0 < F32.val vh), |val (kerF vh)| ≤ 2 ^ 10 := by
    intro fh h0
    obtain ⟨-, eK'⟩ := hK fh h0
    have h150 := Mathri.Log2.abs_logb2_le fh h0
    have := abs_le_of_sub eK'
    have h2 : eK * |Real.logb 2 (F32.val vh)| ≤ 150 := by nlinarith only [heK, heK1, h150, abs_nonneg (Real.logb 2 (F32.val vh))]
    generalize η = E at this hη1
    linarith only [this, h2, h150, hη1]
  unfold lpMainM
  rw [← hvhd]
  rcases lt_or_ge (F32.val x) (2 ^ 24) with hb | hb
  · obtain ⟨fh, eh, fc, ec⟩ := lpFront m hx hl hs hb
    rw [← hvhd] at ec
    have hV := one_add_ge hx hl
    have hlo : (1 + F32.val x) * (1 - 1 / 2 ^ 23) ≤ F32.val vh := by
      have := (abs_le.1 eh).1; linarith only [this]
    have hvh0 : 0 < F32.val vh := lt_of_lt_of_le (by nlinarith only [hV]) hlo
    obtain ⟨fK, eK'⟩ := hK fh hvh0
    set γ := (1 + F32.val x - F32.val vh) / F32.val vh with hγ
    have hΓ : |γ| ≤ (1 + 1 / 2 ^ 22) / 2 ^ 23 := by
      rw [hγ, abs_div, abs_of_pos hvh0, div_le_iff₀ hvh0]
      rw [abs_sub_comm] at eh
      refine eh.trans ?_
      nlinarith only [hlo, hV]
    rw [hu] at ec
    have hδ : |val (lpC m (F32.wordOf x) x) - γ| ≤ 1 / 2 ^ 52 * ((1 + 1 / 2 ^ 22) / 2 ^ 23) + 2 * η := by
      have := mul_le_mul_of_nonneg_left hΓ (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
      linarith only [ec, this]
    have hLs : log2p1R (F32.val x) = Real.logb 2 (F32.val vh) + Real.logb 2 (1 + γ) := by
      have e1 : 1 + γ = (1 + F32.val x) / F32.val vh := by
        rw [hγ]; field_simp; ring
      rw [e1, log2p1R, ← Real.logb_mul hvh0.ne' (by positivity), mul_div_cancel₀ _ hvh0.ne']
    have hγ1 : |γ| < 1 := by linarith only [hΓ]
    have hg : |Real.logb 2 (1 + γ)| ≤ |log2p1R (F32.val x)| / 2 ^ 9 := by
      have h := abs_log_one_add_le hγ1
      obtain ⟨-, hl2⟩ := lam_bounds
      have e : Real.logb 2 (1 + γ) = Real.log (1 + γ) * (1 / Real.log 2) := by rw [Real.logb]; ring
      rw [e, abs_mul, abs_of_pos (by norm_num [Real.log_pos] : (0 : ℝ) < 1 / Real.log 2)]
      have h3 : |γ| / (1 - |γ|) ≤ (1 + 1 / 2 ^ 20) / 2 ^ 23 := by
        rw [div_le_iff₀ (by linarith only [hΓ])]; nlinarith only [hΓ, abs_nonneg γ]
      have h4 := h.trans h3
      have h5 : |Real.log (1 + γ)| * (1 / Real.log 2) ≤ (1 + 1 / 2 ^ 20) / 2 ^ 23 * 1.442695040888964 :=
        mul_le_mul h4 hl2 (by positivity) (by positivity)
      linarith only [h5, hL13]
    refine lpTail m fK fc hΓ (by norm_num) hδ (by linarith only [hη1]) (hKpos fh hvh0) hLs eK' heK
      heK1 ?_ hg (by linarith only [hη1, hL13])
    have : 7 / 2 * ((1 + 1 / 2 ^ 22) / 2 ^ 23) / 2 ^ 52 +
        3 / 2 * (1 / 2 ^ 52 * ((1 + 1 / 2 ^ 22) / 2 ^ 23) + 2 * η) +
        ((1 + 1 / 2 ^ 22) / 2 ^ 23) ^ 3 / 2 + 2 * ((1 + 1 / 2 ^ 22) / 2 ^ 23) ^ 4 + 8 * η ≤
        1 / 2 ^ 13 / 2 ^ 55 := by
      have : (11 : ℝ) * η ≤ 11 / 2 ^ 1000 := by linarith only [hη1]
      norm_num at this ⊢
    linarith only [this, hL13]
  · obtain ⟨fh, eh, fc, ec⟩ := lpFrontBig m hx hb
    have hx0 : 0 < F32.val x := by linarith only [hb]
    have hvh0 : 0 < F32.val vh := by rw [eh]; exact hx0
    obtain ⟨fK, eK'⟩ := hK fh hvh0
    rw [eh] at eK'
    have hΓ : |1 / F32.val x| ≤ 1 / 2 ^ 24 := by
      rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le (by norm_num) hb
    have hLs : log2p1R (F32.val x) = Real.logb 2 (F32.val x) + Real.logb 2 (1 + 1 / F32.val x) := by
      rw [log2p1R, ← Real.logb_mul hx0.ne' (by positivity)]
      congr 1; field_simp; ring
    have hL24 : 24 ≤ |log2p1R (F32.val x)| := by
      have h1 : Real.logb 2 ((2 : ℝ) ^ (24 : ℕ)) = 24 := by
        rw [Real.logb_pow]; simp
      have h2 : Real.logb 2 ((2 : ℝ) ^ (24 : ℕ)) ≤ log2p1R (F32.val x) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith only [hb])
      rw [h1] at h2
      exact h2.trans (le_abs_self _)
    have hg : |Real.logb 2 (1 + 1 / F32.val x)| ≤ |log2p1R (F32.val x)| / 2 ^ 9 := by
      have h := abs_log_one_add_le (by linarith only [hΓ] : |1 / F32.val x| < 1)
      obtain ⟨-, hl2⟩ := lam_bounds
      have e : Real.logb 2 (1 + 1 / F32.val x) = Real.log (1 + 1 / F32.val x) * (1 / Real.log 2) := by
        rw [Real.logb]; ring
      rw [e, abs_mul, abs_of_pos (by norm_num [Real.log_pos] : (0 : ℝ) < 1 / Real.log 2)]
      have h3 : |1 / F32.val x| / (1 - |1 / F32.val x|) ≤ 1 / 2 ^ 23 := by
        rw [div_le_iff₀ (by linarith only [hΓ])]; nlinarith only [hΓ, abs_nonneg (1 / F32.val x)]
      have h5 : |Real.log (1 + 1 / F32.val x)| * (1 / Real.log 2) ≤ 1 / 2 ^ 23 * 1.442695040888964 :=
        mul_le_mul (h.trans h3) hl2 (by positivity) (by positivity)
      linarith only [h5, hL24]
    refine lpTail m fK fc hΓ (by norm_num) ec (by norm_num) (hKpos fh hvh0) hLs eK' heK heK1 ?_ hg
      (by linarith only [hη1, hL24])
    have : 7 / 2 * (1 / 2 ^ 24) / 2 ^ 52 + 3 / 2 * ((1 + 1 / 2 ^ 20) / 2 ^ 52) +
        (1 / 2 ^ 24) ^ 3 / 2 + 2 * (1 / 2 ^ 24) ^ 4 + 8 * η ≤ 24 / 2 ^ 55 := by
      have : (8 : ℝ) * η ≤ 8 / 2 ^ 1000 := by linarith only [hη1]
      norm_num at this ⊢
    linarith only [this, hL24]

end Mathri.Log2p1

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The exact results**: at `1 + x = 2^k` below `2^24`, `vh = 2^k`, `c = 0`, and the main arm
is the kernel's exact `k`. -/
theorem lpMain_exact (m : Mode) {kerF : Binary32 → Binary64} {x : Binary32} (hx : F32.Fin32 x)
    (hl : -1 < F32.val x) (hb : F32.val x < 2 ^ 24) {k : ℤ} (hk : 1 + F32.val x = 2 ^ k)
    (hKe : F32.val (lpVh m (F32.wordOf x) x) = 2 ^ k →
      Fin64 (kerF (lpVh m (F32.wordOf x) x)) ∧ val (kerF (lpVh m (F32.wordOf x) x)) = k) :
    Fin64 (lpMainM m kerF lpW (F32.wordOf x) x) ∧ val (lpMainM m kerF lpW (F32.wordOf x) x) = k := by
  have hbig : lpBig (F32.wordOf x) = false := by
    rw [lpBig_eq hx]; simp only [decide_eq_false_iff_not, not_le]; exact hb
  have hV := one_add_ge hx hl
  have hk24 : -24 ≤ k ∧ k ≤ 24 := by
    rw [hk] at hV
    have h1 : (2 : ℝ) ^ (-24 : ℤ) ≤ 2 ^ k := by rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; exact hV
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ (25 : ℤ) := by rw [← hk]; norm_num; linarith only [hb]
    refine ⟨(zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1, ?_⟩
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    by_contra h
    have h3 : (2 : ℝ) ^ (25 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ k = 2 ^ (25 : ℤ) := le_antisymm h2 h3
    rw [← hk] at h4; norm_num at h4; linarith only [hb, h4]
  obtain ⟨fX, vX⟩ := extM_spec m hx
  obtain ⟨f1, v1⟩ := wOne_spec
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hsum : |val (f64w wOne) + val (extM m x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, vX, hk, abs_of_pos hpos]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hg2 : OnGrid ((2 : ℝ) ^ k) := by
    simpa using onGrid_of_int 1 k (by norm_num) (by omega)
  obtain ⟨fv, vv⟩ := addM_exact m f1 fX hsum (by rw [v1, vX, hk]; exact hg2)
  rw [v1, vX, hk] at vv
  set v := add64M m (f64w wOne) (extM m x) with hvd
  have hvh : lpVh m (F32.wordOf x) x = rndM m v := by
    unfold lpVh; rw [hbig]; rfl
  have hmax : |val v| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [vv, abs_of_pos hpos]
    refine le_trans ?_ F32.big_le_posMax
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega : k ≤ 24) : (2 : ℝ) ^ k ≤ 2 ^ (24 : ℤ)).trans
      (by norm_num)
  obtain ⟨fh, eh⟩ := rnd32M_spec m fv hmax
  rw [vv, Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2
    (by simpa using F32.onGrid_of_int 1 k (by norm_num) (by omega))) m] at eh
  rw [← hvh] at fh eh
  set vh := lpVh m (F32.wordOf x) x with hvhd
  obtain ⟨fK, eK⟩ := hKe eh
  obtain ⟨fd, vd⟩ := extM_spec m fh
  rw [eh] at vd
  obtain ⟨fdd, vdd⟩ := subM_exact m fv fd (by rw [vv, vd, sub_self, abs_zero]; positivity)
    (by rw [vv, vd, sub_self]; exact onGrid_zero)
  rw [vv, vd, sub_self] at vdd
  obtain ⟨fc, vc⟩ := divM_zero m fdd fd vdd (by rw [vd]; exact hpos.ne')
  obtain ⟨f2, -⟩ := lpW_t2
  obtain ⟨f1', -⟩ := lpW_t1
  have h0 : ∀ b : Binary64, Fin64 b → Fin64 (mul64M m (div64M m (sub64M m v (extM m vh)) (extM m vh)) b) ∧
      val (mul64M m (div64M m (sub64M m v (extM m vh)) (extM m vh)) b) = 0 := by
    intro b fb
    have := mulM_exact m fc fb (by rw [vc, zero_mul, abs_zero]; positivity) (by rw [vc, zero_mul]; exact onGrid_zero)
    rw [vc, zero_mul] at this; exact this
  obtain ⟨fr1, vr1⟩ := h0 _ f2
  obtain ⟨fr2, -⟩ := addM_spec m f1' fr1 (by
    rw [vr1, add_zero]
    obtain ⟨-, e⟩ := lpW_t1
    have := abs_le_of_sub e
    obtain ⟨-, h⟩ := lam_bounds
    rw [abs_of_pos (by norm_num [Real.log_pos] : (0 : ℝ) < 1 / Real.log 2)] at this
    have h2 : 1 / Real.log 2 + 1 / 2 ^ 53 ≤ (2 : ℝ) := by linarith only [h]
    exact (this.trans h2).trans (by norm_num))
  obtain ⟨fq, vq⟩ := h0 _ fr2
  have hk' : |(k : ℝ)| ≤ 24 := by
    have a : (-24 : ℝ) ≤ k := by exact_mod_cast hk24.1
    have b : (k : ℝ) ≤ 24 := by exact_mod_cast hk24.2
    rw [abs_le]; exact ⟨a, b⟩
  unfold lpMainM lpC
  rw [← hvd, ← hvhd]
  obtain ⟨fy, vy⟩ := addM_exact m fK fq (by rw [eK, vq, add_zero]; exact hk'.trans (by norm_num))
    (by rw [eK, vq, add_zero]; exact onGrid_int k (by
      have : |(k : ℤ)| ≤ 24 := by rw [abs_le]; omega
      omega))
  exact ⟨fy, by rw [vy, eK, vq, add_zero]⟩

end Mathri.Log2p1
