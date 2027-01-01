/-
`x/(√(1 + x) + 1)` in a directed mode, within `3.8` ulp of `√(1 + x) - 1` for `-1 ≤ x < 8` (`dirK_spec`).

For `x > 0` the mode rounds `1 + x`, its root and the sum to one side, the quotient so far to the other, and the last
rounding goes back: the errors of the divisor, at most `1.8·2^-52` of it, and of the quotient do not add up. For
`x < 0` they do, but there they are smaller.
-/
module

public import Mathri.F64.ModeRoot
public import Mathri.Special.Exprel.Real
import Mathri.F64.ModeDD
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDiv
import Mathri.F64.EFT
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.Exprel.F64.SqDir

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The quotient. -/
noncomputable def dirK (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.div x (ExecFloat.Binary.add
    (ExecFloat.Binary.sqrt (ExecFloat.Binary.add (f64w 0x3ff0000000000000) x m) m) (f64w 0x3ff0000000000000) m) m

private theorem pow_grid (E : ℤ) (hE : -1021 ≤ E) : OnGrid ((2 : ℝ) ^ E) := by
  simpa using onGrid_of_int 1 E (by norm_num) (by omega)

/-- One rounding of a value up to `2^E`. -/
private theorem absM (m : Mode) {z : ℝ} {E : ℤ} (hE : -1021 ≤ E) (h : |z| ≤ 2 ^ E) :
    |Model.roundAt fmt z m - z| ≤ 2 ^ (E - 53) := by
  have p := two_zpow_pos (E - 53)
  rcases h.lt_or_eq with h | h
  · rcases eq_or_ne z 0 with rfl | z0
    · rw [roundAtM_of_onGrid m onGrid_zero, sub_zero, abs_zero]; exact p.le
    · refine le_trans ?_ (ulp_le_of_lt z0 hE h)
      rw [Model.roundAt_eq_round]
      exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ _
  · have g : OnGrid z := by
      rcases le_total 0 z with c | c
      · rw [abs_of_nonneg c] at h; rw [h]; exact pow_grid E hE
      · rw [abs_of_nonpos c] at h
        rw [show z = -2 ^ E by linarith only [h]]; exact onGrid_neg (pow_grid E hE)
    rw [roundAtM_of_onGrid m g, sub_self, abs_zero]; exact p.le

/-- A multiple of `2^-53` between 1 and 2 rounds within `2^-53`. -/
private theorem half_step (m : Mode) {z : ℝ} (h : MulOf (-53) z) (h1 : 1 ≤ z) (h2 : z ≤ 2) :
    |Model.roundAt fmt z m - z| ≤ 1 / 2 ^ 53 := by
  obtain ⟨n, rfl⟩ := h
  have e : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by rw [zpow_neg, one_div]; norm_num
  rw [e] at h1 h2 ⊢
  have n1 : (2 ^ 53 : ℤ) ≤ n := by
    have : (2 ^ 53 : ℝ) ≤ n := by rw [mul_one_div, le_div_iff₀ (by positivity), one_mul] at h1; exact h1
    exact_mod_cast this
  have n2 : n ≤ (2 ^ 54 : ℤ) := by
    have : (n : ℝ) ≤ 2 ^ 54 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)] at h2; exact h2.trans (by norm_num)
    exact_mod_cast this
  have grid : ∀ k : ℤ, 0 ≤ k → k ≤ 2 ^ 53 → OnGrid (((2 * k : ℤ) : ℝ) * (1 / 2 ^ 53)) := fun k k0 k1 => by
    have := onGrid_of_int_le k (-52) (by rw [abs_of_nonneg k0]; exact k1) (by norm_num)
    convert this using 1
    rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by rw [zpow_neg, one_div]; norm_num]; push_cast; ring
  rcases Int.even_or_odd' n with ⟨k, hk | hk⟩
  · rw [hk, roundAtM_of_onGrid m (grid k (by omega) (by omega)), sub_self, abs_zero]; positivity
  · obtain ⟨a, b⟩ := roundAtM_between m (grid k (by omega) (by omega)) (grid (k + 1) (by omega) (by omega))
      (z := (n : ℝ) * (1 / 2 ^ 53)) (by rw [hk]; push_cast; linarith only) (by rw [hk]; push_cast; linarith only)
    rw [abs_le]; rw [hk] at a b ⊢; push_cast at a b ⊢
    constructor <;> linarith only [a, b]

/-- The divisor: `e1`, `e2`, `e3` bound its three errors, `r` is below the two roots of `1 + x`. -/
private theorem divisor {t t' s s' d' e1 e2 e3 r : ℝ} (r0 : 0 < r) (hs : 0 ≤ s) (ss : s ^ 2 = t) (t0' : 0 ≤ t')
    (h1 : |t' - t| ≤ e1) (hr : 2 * r ≤ Real.sqrt t' + s) (h2 : |s' - Real.sqrt t'| ≤ e2)
    (h3 : |d' - (s' + 1)| ≤ e3) : |d' - (s + 1)| ≤ e1 / (2 * r) + e2 + e3 := by
  have q : |Real.sqrt t' - s| ≤ e1 / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]
    have f : (Real.sqrt t' - s) * (Real.sqrt t' + s) = t' - t := by
      linear_combination Real.sq_sqrt t0' - ss
    calc |Real.sqrt t' - s| * (2 * r) ≤ |Real.sqrt t' - s| * (Real.sqrt t' + s) :=
          mul_le_mul_of_nonneg_left hr (abs_nonneg _)
      _ = |t' - t| := by
          rw [← f, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hs)]
      _ ≤ e1 := h1
  have e : d' - (s + 1) = (Real.sqrt t' - s) + (s' - Real.sqrt t') + (d' - (s' + 1)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add q h2)) h3)

/-- The quotient before its rounding. -/
private theorem quotient {x d d' k : ℝ} (d1 : 1 ≤ d) (d1' : 1 ≤ d') (hk : 0 ≤ k) (h : |d' - d| ≤ k * d') :
    |x / d' - x / d| ≤ k * |x / d| := by
  have e : x / d' - x / d = x / d * ((d - d') / d') := by
    have a : d ≠ 0 := by linarith only [d1]
    have b : d' ≠ 0 := by linarith only [d1']
    field_simp
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_div, abs_of_pos (by linarith only [d1'] : 0 < d'), div_le_iff₀ (by linarith only [d1']), abs_sub_comm]
  exact h

/-- **The kernel in a directed mode.** -/
theorem dirK_spec {m : Mode} (hm : Directed m) {x : Binary64} (fx : Fin64 x) (h1 : -1 ≤ val x)
    (h2 : val x < 8) (h0 : 1 / 2 ^ 60 ≤ |val x|) :
    Fin64 (dirK m x) ∧ |val (dirK m x) - sqrt1pm1 (val x)| ≤ 4 * ulp (sqrt1pm1 (val x)) := by
  have gx := onGrid_val fx
  obtain ⟨X, hX⟩ : ∃ X, X = val x := ⟨_, rfl⟩
  rw [← hX] at h1 h2 h0 gx ⊢
  have g1 : OnGrid (1 : ℝ) := by simpa using pow_grid 0 (by norm_num)
  have g9 : OnGrid (9 : ℝ) := by
    simpa using onGrid_of_int 9 0 (by norm_num) (by norm_num)
  have g3 : OnGrid (3 : ℝ) := by
    simpa using onGrid_of_int 3 0 (by norm_num) (by norm_num)
  have g4 : OnGrid (4 : ℝ) := by
    simpa using onGrid_of_int 4 0 (by norm_num) (by norm_num)
  have T : (16 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  generalize hTT : (2 : ℝ) ^ (1023 : ℤ) = TT at T
  obtain ⟨o1, o2⟩ : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  -- `1 + x`
  have t0 : 0 ≤ 1 + X := by linarith only [h1]
  obtain ⟨ft, vt⟩ := addM_spec m o1 fx (by
    rw [o2, ← hX, abs_of_nonneg t0, hTT]; linarith only [h2, T])
  have st := side_round hm t0
  rw [o2, ← hX] at vt
  rw [← vt] at st
  unfold dirK
  set t := ExecFloat.Binary.add (f64w 0x3ff0000000000000) x m with htd
  have t0' : 0 ≤ val t := by
    have := Model.roundAt_mono fmt t0 m; rwa [Model.roundAt_zero fmt m, ← vt] at this
  have t9' : val t ≤ 9 := by
    have := Model.roundAt_mono fmt (by linarith only [h2] : 1 + X ≤ 9) m
    rwa [roundAtM_of_onGrid m g9, ← vt] at this
  -- its root
  obtain ⟨fs, vs⟩ := sqrtM_spec m ft t0'
  have w0 := Real.sqrt_nonneg (val t)
  have w3 : Real.sqrt (val t) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; exact t9'.trans (by norm_num)
  have ss' := side_round hm w0
  rw [← vs] at ss'
  set s := ExecFloat.Binary.sqrt t m with hsd
  have s0' : 0 ≤ val s := by
    have := Model.roundAt_mono fmt w0 m; rwa [Model.roundAt_zero fmt m, ← vs] at this
  have s3' : val s ≤ 3 := by
    have := Model.roundAt_mono fmt w3 m; rwa [roundAtM_of_onGrid m g3, ← vs] at this
  -- the divisor
  have p0 : 0 ≤ val s + 1 := by linarith only [s0']
  obtain ⟨fd, vd⟩ := addM_spec m fs o1 (by rw [o2, abs_of_nonneg p0, hTT]; linarith only [s3', T])
  have sd := side_round hm p0
  rw [o2] at vd
  rw [← vd] at sd
  set d := ExecFloat.Binary.add s (f64w 0x3ff0000000000000) m with hdd
  have d1' : 1 ≤ val d := by
    have := Model.roundAt_mono fmt (by linarith only [s0'] : 1 ≤ val s + 1) m
    rwa [roundAtM_of_onGrid m g1, ← vd] at this
  have d4' : val d ≤ 4 := by
    have := Model.roundAt_mono fmt (by linarith only [s3'] : val s + 1 ≤ 4) m
    rwa [roundAtM_of_onGrid m g4, ← vd] at this
  have dp : 0 < val d := by linarith only [d1']
  have xabs : |X| ≤ 8 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
  obtain ⟨fq, vq⟩ := divM_spec m fx fd dp.ne' (by
    rw [← hX, abs_div, abs_of_pos dp, div_le_iff₀ dp, hTT]
    have := mul_le_mul T d1' (by norm_num) (by linarith only [T])
    linarith only [this, xabs])
  rw [← hX] at vq
  refine ⟨fq, ?_⟩
  rw [vq, sqrt1pm1_eq h1]
  clear vq fq fd hdd fs hsd ft htd fx
  set R := Real.sqrt (1 + X) with hR
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have RR : R ^ 2 = 1 + X := Real.sq_sqrt t0
  generalize hw : Real.sqrt (val t) = w at w0 w3 ss' vs
  have ww : w ^ 2 = val t := by rw [← hw]; exact Real.sq_sqrt t0'
  have d1 : 1 ≤ R + 1 := by linarith only [R0]
  have dd : 0 < R + 1 := by linarith only [R0]
  have E : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) = 1 / 2 ^ k := fun k => by rw [zpow_neg, zpow_natCast, one_div]
  have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := E 53
  have e0 : (2 : ℝ) ^ ((0 : ℤ) - 53) = 1 / 2 ^ 53 := E 53
  have e1 : (2 : ℝ) ^ ((1 : ℤ) - 53) = 1 / 2 ^ 52 := E 52
  have e2 : (2 : ℝ) ^ ((2 : ℤ) - 53) = 1 / 2 ^ 51 := E 51
  have e3 : (2 : ℝ) ^ ((3 : ℤ) - 53) = 1 / 2 ^ 50 := E 50
  have e4 : (2 : ℝ) ^ ((4 : ℤ) - 53) = 1 / 2 ^ 49 := E 49
  have em : (2 : ℝ) ^ ((-1 : ℤ) - 53) = 1 / 2 ^ 54 := E 54
  have rt : ∀ {E : ℤ}, -1021 ≤ E → 1 + X ≤ 2 ^ E → |val t - (1 + X)| ≤ 2 ^ (E - 53) := fun hE h => by
    rw [vt]; exact absM m hE (by rwa [abs_of_nonneg t0])
  have rs : ∀ {E : ℤ}, -1021 ≤ E → w ≤ 2 ^ E → |val s - w| ≤ 2 ^ (E - 53) := fun hE h => by
    rw [vs]; exact absM m hE (by rwa [abs_of_nonneg w0])
  have rd : ∀ {E : ℤ}, -1021 ≤ E → val s + 1 ≤ 2 ^ E → |val d - (val s + 1)| ≤ 2 ^ (E - 53) := fun hE h => by
    rw [vd]; exact absM m hE (by rwa [abs_of_nonneg p0])
  have dv := fun {e1 e2 e3 r : ℝ} (r0 : 0 < r) (h1 : |val t - (1 + X)| ≤ e1) (hr : 2 * r ≤ w + R)
    (h2 : |val s - w| ≤ e2) (h3 : |val d - (val s + 1)| ≤ e3) =>
    divisor (t := 1 + X) (e1 := e1) (e2 := e2) (e3 := e3) r0 R0 RR t0' h1 (by rw [hw]; exact hr) (by rw [hw]; exact h2) h3
  have root_ge : ∀ {c : ℝ}, 0 ≤ c → c ^ 2 ≤ 1 + X → c ≤ R := fun _ h => Real.le_sqrt_of_sq_le h
  have root_ge' : ∀ {c : ℝ}, 0 ≤ c → c ^ 2 ≤ val t → c ≤ w := fun _ h => by
    rw [← hw]; exact Real.le_sqrt_of_sq_le h
  have root_le' : ∀ {c : ℝ}, 0 ≤ c → val t ≤ c ^ 2 → w ≤ c := fun h0 h => by
    rw [← hw]; exact Real.sqrt_le_iff.2 ⟨h0, h⟩
  set v := X / (R + 1) with hv
  have uv := ulp_ge v
  rw [e53] at uv
  have v0 := abs_nonneg v
  -- the quotient of a value up to 9 by one in `[1, 4]` is normal
  have zn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |X / val d| := by
    rw [abs_div, abs_of_pos dp, le_div_iff₀ dp]
    have a : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 62 := by
      rw [← E 62]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have := mul_le_mul a d4' dp.le (by positivity)
    exact this.trans (le_trans (by norm_num) h0)
  rcases lt_or_ge X 0 with hn | hp
  · -- `x < 0`
    have tg : ∀ {z : ℝ}, OnGrid z → 1 + X ≤ z → val t ≤ z := fun g h => by
      have := Model.roundAt_mono fmt h m; rwa [roundAtM_of_onGrid m g, ← vt] at this
    have tg' : ∀ {z : ℝ}, OnGrid z → z ≤ 1 + X → z ≤ val t := fun g h => by
      have := Model.roundAt_mono fmt h m; rwa [roundAtM_of_onGrid m g, ← vt] at this
    have sg : ∀ {z : ℝ}, OnGrid z → w ≤ z → val s ≤ z := fun g h => by
      have := Model.roundAt_mono fmt h m; rwa [roundAtM_of_onGrid m g, ← vs] at this
    have sg' : ∀ {z : ℝ}, OnGrid z → z ≤ w → z ≤ val s := fun g h => by
      have := Model.roundAt_mono fmt h m; rwa [roundAtM_of_onGrid m g, ← vs] at this
    have gh : OnGrid (1 / 2 : ℝ) := by
      have := pow_grid (-1) (by norm_num); rwa [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at this
    have exact_t : X ≤ -(1 / 2) → val t = 1 + X := fun h => by
      obtain ⟨n, hn⟩ := mulOf_of_le gx (E := -1) (by
        rw [abs_of_neg hn]; norm_num; linarith only [h])
      have e : 1 + X = ((2 ^ 53 + n : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
        rw [hn, show (-1 : ℤ) - 52 = -53 by norm_num, e53]; push_cast; ring
      have g : OnGrid (1 + X) := by
        rw [e]; refine onGrid_of_int _ _ ?_ (by norm_num)
        have a : (0 : ℝ) ≤ ((2 ^ 53 + n : ℤ) : ℝ) := by
          rw [e] at t0; exact nonneg_of_mul_nonneg_left t0 (two_zpow_pos _)
        have b : ((2 ^ 53 + n : ℤ) : ℝ) < 2 ^ 53 := by
          have : ((2 ^ 53 + n : ℤ) : ℝ) * 2 ^ (-53 : ℤ) < 1 := by rw [← e]; linarith only [hn, h]
          rw [e53, mul_one_div, div_lt_one (by positivity)] at this; exact this
        rw [abs_of_nonneg (by exact_mod_cast a)]; exact_mod_cast b
      rw [vt, roundAtM_of_onGrid m g]
    have tri := abs_sub_le (Model.roundAt fmt (X / val d) m) (X / val d) v
    by_cases c : X ≤ -(3 / 4)
    · -- the root at most 1/2
      have et := exact_t (by linarith only [c])
      have wR : w = R := by rw [← hw, et]
      have R2 : R ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [c]⟩
      have a2 := rs (E := -1) (by norm_num) (by rw [wR]; norm_num; linarith only [R2])
      have a3 := rd (E := 1) (by norm_num) (by
        have := sg gh (by rw [wR]; exact R2); rw [zpow_one]; linarith only [this])
      rw [em] at a2
      rw [e1] at a3
      have a : |val d - (R + 1)| ≤ 5 / 4 / 2 ^ 52 := by
        have := abs_sub_le (val d) (val s + 1) (R + 1)
        rw [show val s + 1 - (R + 1) = val s - w by rw [wR]; ring] at this
        linarith only [this, a2, a3]
      have b := quotient (x := X) d1 d1' (k := 5 / 4 / 2 ^ 52) (by positivity)
        (a.trans (le_mul_of_one_le_right (by positivity) d1'))
      have v1 : |v| ≤ 1 := by
        rw [hv, abs_div, abs_of_pos dd, div_le_one dd, abs_of_neg hn]; linarith only [h1, R0]
      have v2 : (2 : ℝ) ^ (-1 : ℤ) ≤ |v| := by
        rw [hv, abs_div, abs_of_pos dd, le_div_iff₀ dd, abs_of_neg hn]; norm_num; linarith only [c, R2]
      have u := ulp_ge_pow v2
      rw [show (-1 : ℤ) - 52 = -53 by norm_num, e53] at u
      have q := absM m (z := X / val d) (E := 0) (by norm_num) (by
        rw [zpow_zero, abs_div, abs_of_pos dp, div_le_one dp, abs_of_neg hn]; linarith only [h1, d1'])
      rw [e0] at q
      linarith only [tri, q, b, v1, u]
    · -- the root from 1/2 to 1: the last sum has one bit to round
      push Not at c
      have R2 : 1 / 2 ≤ R := root_ge (by norm_num) (by linarith only [c])
      have w2 : 1 / 2 ≤ w := root_ge' (by norm_num) (by
        have g : OnGrid (1 / 4 : ℝ) := by
          have := pow_grid (-2) (by norm_num); rwa [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num] at this
        have := tg' g (by linarith only [c]); linarith only [this])
      have w1 : w ≤ 1 := root_le' (by norm_num) (by
        have := tg g1 (by linarith only [hn]); linarith only [this])
      have a2 := rs (E := 0) (by norm_num) (by rw [zpow_zero]; exact w1)
      have s1 := sg g1 w1
      have s2 := sg' gh w2
      have a3 : |val d - (val s + 1)| ≤ 1 / 2 ^ 53 := by
        rw [vd]
        refine half_step m (MulOf.add ?_ ⟨2 ^ 53, by rw [e53]; push_cast; norm_num⟩) (by linarith only [s0'])
          (by linarith only [s1])
        rw [vs]
        have := mulOf_of_le (onGrid_roundAtM m w) (E := -1) (by
          rw [← vs, abs_of_nonneg s0']; norm_num; linarith only [s2])
        exact this
      rw [e0] at a2
      have a : |val d - (R + 1)| ≤ 82 / 100 / 2 ^ 52 * val d := by
        by_cases c2 : X ≤ -(1 / 2)
        · have wR : w = R := by rw [← hw, exact_t c2]
          have := abs_sub_le (val d) (val s + 1) (R + 1)
          rw [show val s + 1 - (R + 1) = val s - w by rw [wR]; ring] at this
          have d2 : 3 / 2 - 1 / 2 ^ 53 ≤ val d := by linarith only [(abs_le.1 a3).1, s2]
          linarith only [this, a2, a3, d2]
        · push Not at c2
          have R3 : 7 / 10 ≤ R := root_ge (by norm_num) (by linarith only [c2])
          have w3 : 7 / 10 ≤ w := root_ge' (by norm_num) (by
            have := tg' gh (by linarith only [c2]); linarith only [this])
          have a1 := rt (E := 0) (by norm_num) (by rw [zpow_zero]; linarith only [hn])
          rw [e0] at a1
          have := dv (r := 7 / 10) (by norm_num) a1 (by linarith only [R3, w3]) a2 a3
          have d2 : 17 / 10 - 1 / 2 ^ 51 ≤ val d := by
            linarith only [(abs_le.1 a3).1, (abs_le.1 a2).1, w3]
          linarith only [this, d2]
      have b := quotient (x := X) d1 d1' (k := 82 / 100 / 2 ^ 52) (by positivity) a
      have q := relM m (.inr zn)
      have z := abs_sub_abs_le_abs_sub (X / val d) v
      linarith only [tri, q, b, z, uv, v0]
  · -- `x > 0`
    have hp : 0 < X := lt_of_le_of_ne hp (fun h => by rw [← h, abs_zero] at h0; norm_num at h0)
    have vp : 0 < v := div_pos hp dd
    have sdd : 0 ≤ side m * (val d - (R + 1)) := by
      have a : 0 ≤ side m * (w - R) := by
        have f : side m * (w - R) * (w + R) = side m * (val t - (1 + X)) := by
          rw [mul_assoc]; congr 1; linear_combination ww - RR
        have R1 : 1 ≤ R := root_ge (by norm_num) (by linarith only [hp])
        exact nonneg_of_mul_nonneg_left (by rw [f]; exact st) (by linarith only [R1, w0])
      have : side m * (val d - (R + 1)) =
        side m * (val d - (val s + 1)) + side m * (val s - w) + side m * (w - R) := by ring
      rw [this]; exact add_nonneg (add_nonneg sd ss') a
    have tg' : ∀ {n : ℕ}, n ≤ 9 → (n : ℝ) ≤ 1 + X → (n : ℝ) ≤ val t := fun {n} hn h => by
      have g : OnGrid (n : ℝ) := by
        have := onGrid_of_int n 0 (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : n < 2 ^ 53))
          (by norm_num)
        simpa using this
      have := Model.roundAt_mono fmt h m; rwa [roundAtM_of_onGrid m g, ← vt] at this
    have tg : ∀ {n : ℕ}, n ≤ 9 → 1 + X ≤ (n : ℝ) → val t ≤ (n : ℝ) := fun {n} hn h => by
      have g : OnGrid (n : ℝ) := by
        have := onGrid_of_int n 0 (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : n < 2 ^ 53))
          (by norm_num)
        simpa using this
      have := Model.roundAt_mono fmt h m; rwa [roundAtM_of_onGrid m g, ← vt] at this
    have a : |val d - (R + 1)| ≤ 19 / 10 / 2 ^ 52 * val d := by
      have fin : ∀ {k r : ℝ}, |val d - (R + 1)| ≤ k → r ≤ R → k ≤ 1 / 2 ^ 49 →
          k ≤ 19 / 10 / 2 ^ 52 * (r + 1 - 1 / 2 ^ 49) → |val d - (R + 1)| ≤ 19 / 10 / 2 ^ 52 * val d :=
        fun h hr hk h' => by linarith only [h, hr, hk, h', (abs_le.1 h).1]
      have a3 := rd (E := 2) (by norm_num) (by norm_num; linarith only [s3'])
      rw [e2] at a3
      by_cases c1 : X ≤ 1
      · have R1 : 1 ≤ R := root_ge (by norm_num) (by linarith only [hp])
        have w1 : 1 ≤ w := root_ge' (by norm_num) (by
          have := tg' (n := 1) (by norm_num) (by push_cast; linarith only [hp]); push_cast at this
          linarith only [this])
        have a1 := rt (E := 1) (by norm_num) (by rw [zpow_one]; linarith only [c1])
        have a2 := rs (E := 1) (by norm_num) (by
          rw [zpow_one]; refine root_le' (by norm_num) ?_
          have := tg (n := 2) (by norm_num) (by push_cast; linarith only [c1]); push_cast at this
          linarith only [this])
        rw [e1] at a1 a2
        exact fin (dv (r := 1) (by norm_num) a1 (by linarith only [R1, w1]) a2 a3) R1 (by norm_num) (by norm_num)
      push Not at c1
      by_cases c2 : X ≤ 3
      · have R1 : 14 / 10 ≤ R := root_ge (by norm_num) (by linarith only [c1])
        have w1 : 14 / 10 ≤ w := root_ge' (by norm_num) (by
          have := tg' (n := 2) (by norm_num) (by push_cast; linarith only [c1]); push_cast at this
          linarith only [this])
        have a1 := rt (E := 2) (by norm_num) (by norm_num; linarith only [c2])
        have a2 := rs (E := 1) (by norm_num) (by
          rw [zpow_one]; refine root_le' (by norm_num) ?_
          have := tg (n := 4) (by norm_num) (by push_cast; linarith only [c2]); push_cast at this
          linarith only [this])
        rw [e2] at a1
        rw [e1] at a2
        exact fin (dv (r := 14 / 10) (by norm_num) a1 (by linarith only [R1, w1]) a2 a3) R1 (by norm_num)
          (by norm_num)
      push Not at c2
      have a2 := rs (E := 2) (by norm_num) (by norm_num; linarith only [w3])
      rw [e2] at a2
      by_cases c3 : X ≤ 7
      · have R1 : 2 ≤ R := root_ge (by norm_num) (by linarith only [c2])
        have w1 : 2 ≤ w := root_ge' (by norm_num) (by
          have := tg' (n := 4) (by norm_num) (by push_cast; linarith only [c2]); push_cast at this
          linarith only [this])
        have a1 := rt (E := 3) (by norm_num) (by norm_num; linarith only [c3])
        rw [e3] at a1
        exact fin (dv (r := 2) (by norm_num) a1 (by linarith only [R1, w1]) a2 a3) R1 (by norm_num) (by norm_num)
      push Not at c3
      have R1 : 28 / 10 ≤ R := root_ge (by norm_num) (by linarith only [c3])
      have w1 : 28 / 10 ≤ w := root_ge' (by norm_num) (by
        have := tg' (n := 8) (by norm_num) (by push_cast; linarith only [c3]); push_cast at this
        linarith only [this])
      have a1 := rt (E := 4) (by norm_num) (by norm_num; linarith only [h2])
      rw [e4] at a1
      exact fin (dv (r := 28 / 10) (by norm_num) a1 (by linarith only [R1, w1]) a2 a3) R1 (by norm_num) (by norm_num)
    have b := quotient (x := X) d1 d1' (k := 19 / 10 / 2 ^ 52) (by positivity) a
    have zp : 0 < X / val d := div_pos hp dp
    -- the quotient is on the other side of `v`
    have sz : 0 ≤ side m * (v - X / val d) := by
      have e : side m * (v - X / val d) = X / ((R + 1) * val d) * (side m * (val d - (R + 1))) := by
        rw [hv]; field_simp
      rw [e]; exact mul_nonneg (by positivity) sdd
    have r1 := side_round hm zp.le
    have r2 := side_mono m sz
    have r3 : |Model.roundAt fmt v m - v| ≤ ulp v := by
      rw [Model.roundAt_eq_round]
      exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ _
    obtain ⟨b1, b2⟩ := abs_le.1 b
    obtain ⟨b3, b4⟩ := abs_le.1 r3
    rcases side_cases m with e | e <;> rw [e] at r1 r2 <;> rw [abs_le] <;>
      constructor <;> linarith only [r1, r2, b1, b2, b3, b4, uv, v0]

end Mathri.Special.Exprel.F64.SqDir
