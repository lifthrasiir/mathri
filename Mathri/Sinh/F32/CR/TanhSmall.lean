/-
The kernel of `mathri_tanhf_cr` on `2^-12 ≤ |x| < 2^-5` (`Mathri.Sinh.Tanh.smallF`, docs/exptab.md) in any
rounding mode: `x + x·w·Q(w)`, `w = x²`, `Q` of degree 4, within `3·2^-52` of `tanh x`, relatively
(`smallF_spec`). The polynomial is compared through `(1 + w·Q(w))·cosh x - sinh x / x`, with Taylor
polynomials for the two functions.
-/
module

public import Mathri.Sinh.F32.CR.TanhKer
import Mathri.Exp2.F32.CR.Tail8
import Mathri.F64.Err
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh.Tanh

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `Q(w)`, the values of `wT0 … wT4`. -/
private noncomputable def Qr (w : ℝ) : ℝ :=
  -6004799503160661 / 18014398509481984 + w * (2401919801264259 / 18014398509481984 +
    w * (-972205633798021 / 18014398509481984 + w * (6303448748922197 / 288230376151711744 +
      w * (-5104255200336939 / 576460752303423488))))

/-! ## The polynomial -/

/-- `(1 + w·Q(w))·C(w) - S(w)`, `C` and `S` the Taylor polynomials of `cosh √w` and `sinh √w/√w`. -/
private theorem poly {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (1 / 1024)) :
    |(1) / 54043195528445952 * w +
      (-161) / 540431955284459520 * w ^ 2 +
      (39509989) / 15132094747964866560 * w ^ 3 +
      (-3058572438967) / 408566558195051397120 * w ^ 4 +
      (294338847827983) / 34587645138205409280 * w ^ 5 +
      (-1302930126633432901) / 363170273951156797440 * w ^ 6 +
      (-11756358715726649) / 34587645138205409280 * w ^ 7 +
      (-27323139372102419) / 2324289753287403503616 * w ^ 8 +
      (-1701418400112313) / 7747632510958011678720 * w ^ 9| ≤ 1 / 4 / 2 ^ 52 := by
  interval (depth := 14) (precision := 128)

/-- The Taylor polynomials, the remainders relative to `r`. -/
private theorem taylor_small {r : ℝ} (hr : |r| ≤ 1 / 32) :
    |Real.cosh r - (1 + r ^ 2 / 2 + r ^ 4 / 24 + r ^ 6 / 720 + r ^ 8 / 40320)| ≤ 1 / 2 ^ 60 ∧
      |Real.sinh r - r * (1 + r ^ 2 / 6 + r ^ 4 / 120 + r ^ 6 / 5040 + r ^ 8 / 362880)| ≤
        |r| * (1 / 2 ^ 60) := by
  have b1 := Real.exp_bound (x := r) (hr.trans (by norm_num)) (n := 10) (by norm_num)
  have b2 := Real.exp_bound (x := -r) (by rw [abs_neg]; exact hr.trans (by norm_num)) (n := 10)
    (by norm_num)
  rw [abs_neg] at b2
  have hrem : |r| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤ |r| * (1 / 2 ^ 60) := by
    have h1 : |r| ^ 9 ≤ (1 / 32) ^ 9 := pow_le_pow_left₀ (abs_nonneg r) hr 9
    have hf : ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤ 1 / 2 ^ 20 := by
      simp [Nat.factorial]; norm_num
    rw [show |r| ^ 10 = |r| * |r| ^ 9 by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul h1 hf (by positivity) (by norm_num)).trans
      (by norm_num)) (abs_nonneg r)
  have es : ∑ i ∈ Finset.range 10, r ^ i / (i.factorial : ℝ) +
      ∑ i ∈ Finset.range 10, (-r) ^ i / (i.factorial : ℝ) = 2 * (1 + r ^ 2 / 2 + r ^ 4 / 24 +
        r ^ 6 / 720 + r ^ 8 / 40320) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  have ed : ∑ i ∈ Finset.range 10, r ^ i / (i.factorial : ℝ) -
      ∑ i ∈ Finset.range 10, (-r) ^ i / (i.factorial : ℝ) = 2 * (r * (1 + r ^ 2 / 6 + r ^ 4 / 120 +
        r ^ 6 / 5040 + r ^ 8 / 362880)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  have c1 := abs_le.1 (b1.trans hrem)
  have c2 := abs_le.1 (b2.trans hrem)
  have h32 : |r| * (1 / 2 ^ 60) ≤ 1 / 2 ^ 60 := by
    have := mul_le_mul_of_nonneg_right (hr.trans (by norm_num : (1 : ℝ) / 32 ≤ 1))
      (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
    linarith only [this]
  rw [Real.cosh_eq, Real.sinh_eq, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [c1.1, c1.2, c2.1, c2.2, es, ed, h32]

/-- The polynomial against `tanh`, which is at least `0.99·|r|` here. -/
private theorem poly_tanh {r : ℝ} (hr : |r| ≤ 1 / 32) :
    |r * (1 + r ^ 2 * Qr (r ^ 2)) - Real.tanh r| ≤ |r| * (1 / 2 / 2 ^ 52) ∧
      |r| ≤ 101 / 100 * |Real.tanh r| := by
  have hw : r ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 1024) := by
    refine ⟨sq_nonneg r, ?_⟩
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg r) hr 2).trans (by norm_num)
  obtain ⟨tc, ts⟩ := taylor_small hr
  have hp := poly hw
  have hr0 := abs_nonneg r
  have hc := Real.one_le_cosh r
  have hc0 := Real.cosh_pos r
  -- `Q` is about `-1/3`
  have hQ : |r ^ 2 * Qr (r ^ 2)| ≤ 1 / 1024 := by
    have h1 : |Qr (r ^ 2)| ≤ 1 := by
      unfold Qr; generalize r ^ 2 = w at hw; interval
    have := pm (show |r ^ 2| ≤ 1 / 1024 by rw [abs_of_nonneg hw.1]; exact hw.2) h1
    linarith only [this]
  set P := 1 + r ^ 2 * Qr (r ^ 2) with hP
  have hP2 : |P| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]; linarith only [hQ]
  set C := 1 + r ^ 2 / 2 + r ^ 4 / 24 + r ^ 6 / 720 + r ^ 8 / 40320 with hC
  set S := 1 + r ^ 2 / 6 + r ^ 4 / 120 + r ^ 6 / 5040 + r ^ 8 / 362880 with hS
  have hpe : P * C - S = (1) / 54043195528445952 * (r ^ 2) +
      (-161) / 540431955284459520 * (r ^ 2) ^ 2 +
      (39509989) / 15132094747964866560 * (r ^ 2) ^ 3 +
      (-3058572438967) / 408566558195051397120 * (r ^ 2) ^ 4 +
      (294338847827983) / 34587645138205409280 * (r ^ 2) ^ 5 +
      (-1302930126633432901) / 363170273951156797440 * (r ^ 2) ^ 6 +
      (-11756358715726649) / 34587645138205409280 * (r ^ 2) ^ 7 +
      (-27323139372102419) / 2324289753287403503616 * (r ^ 2) ^ 8 +
      (-1701418400112313) / 7747632510958011678720 * (r ^ 2) ^ 9 := by rw [hP, hC, hS]; unfold Qr; ring
  rw [← hpe] at hp
  have hth : Real.tanh r * Real.cosh r = Real.sinh r := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hc0.ne']
  have key : |(r * P - Real.tanh r) * Real.cosh r| ≤ |r| * (1 / 2 / 2 ^ 52) := by
    have e : (r * P - Real.tanh r) * Real.cosh r =
        r * (P * C - S) + r * (P * (Real.cosh r - C)) - (Real.sinh r - r * S) := by
      rw [sub_mul, hth]; ring
    rw [e]
    have k1 : |r * (P * C - S)| ≤ |r| * (1 / 4 / 2 ^ 52) := pm le_rfl hp
    have k2 : |r * (P * (Real.cosh r - C))| ≤ |r| * (2 * (1 / 2 ^ 60)) := pm le_rfl (pm hP2 tc)
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    linarith only [k1, k2, ts, hr0]
  have hd : |r * P - Real.tanh r| ≤ |r| * (1 / 2 / 2 ^ 52) := by
    rw [abs_mul, abs_of_pos hc0] at key
    have := mul_le_mul_of_nonneg_left hc (abs_nonneg (r * P - Real.tanh r))
    linarith only [key, this]
  refine ⟨hd, ?_⟩
  have h1 : r = Real.tanh r + (r * P - Real.tanh r) - r * (r ^ 2 * Qr (r ^ 2)) := by rw [hP]; ring
  have h2 : |r * (r ^ 2 * Qr (r ^ 2))| ≤ |r| * (1 / 1024) := pm le_rfl hQ
  have h3 := (abs_sub (Real.tanh r + (r * P - Real.tanh r)) (r * (r ^ 2 * Qr (r ^ 2)))).trans
    (add_le_add_left (abs_add_le _ _) _)
  rw [← h1] at h3
  linarith only [h2, h3, hd, hr0]

/-! ## The rounding error -/

/-- `z·p + c` rounded, `z` within `δ` of `w`: the error of one FMA of the scheme. -/
private theorem fma_real {z w p P c y H e : ℝ} (hz : |z - w| ≤ 1 / 500 / 2 ^ 52) (hw : |w| ≤ 1 / 1024)
    (hp : |p - P| ≤ e / 2 ^ 52) (he : e ≤ 2) (hP : |P| ≤ 1 / 2) (hc : |c| ≤ 1 / 3 + 1 / 1000)
    (hH : H ≤ 1 / 2 ^ 1000) (hy : |y - (z * p + c)| ≤ 1 / 2 ^ 52 * |z * p + c| + H) :
    |y - (w * P + c)| ≤ 4 / 10 / 2 ^ 52 := by
  have n0 : (2 : ℝ) / 2 ^ 52 ≤ 1 / 1000 := by norm_num
  have he' : e / 2 ^ 52 ≤ 2 / 2 ^ 52 := div_le_div_of_nonneg_right he (by positivity)
  have hpb : |p| ≤ 1 := by
    have := abs_le_of_sub hp
    linarith only [this, hP, he', n0]
  have h1 : |(z * p + c) - (w * P + c)| ≤ 1 / 200 / 2 ^ 52 := by
    rw [show (z * p + c) - (w * P + c) = (z - w) * p + w * (p - P) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [pm hz hpb, pm hw (hp.trans he')]
  have h2 : |w * P + c| ≤ 1 / 3 + 1 / 500 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [pm hw hP, hc]
  have h3 := abs_le_of_sub h1
  have n1 : (1 : ℝ) / 200 / 2 ^ 52 ≤ 1 / 1000 := by norm_num
  have n2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 1000 / 2 ^ 52 := by norm_num
  rw [show y - (w * P + c) = (y - (z * p + c)) + ((z * p + c) - (w * P + c)) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [hy, h1, h2, h3, hH, n1, n2]

/-- The last operations: `Y = r·(1 + w·Q)`. -/
private theorem last_real {r z2 w q Q t y H : ℝ} (hw : |w| ≤ 1 / 1024)
    (hz : |z2 - w| ≤ 1 / 500 / 2 ^ 52) (hq : |q - Q| ≤ 4 / 10 / 2 ^ 52) (hQ : |Q| ≤ 1 / 2)
    (hH : H ≤ |r| * (1 / 1000 / 2 ^ 52)) (ht : |t - r * z2| ≤ 1 / 2 ^ 52 * |r * z2| + H)
    (hy : |y - (t * q + r)| ≤ 1 / 2 ^ 52 * |t * q + r| + H) :
    |y - r * (1 + w * Q)| ≤ |r| * (102 / 100 / 2 ^ 52) := by
  have hr0 := abs_nonneg r
  have n0 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 10 ^ 6 := by norm_num
  have hz2 : |z2| ≤ 1 / 1000 := by
    have := abs_le_of_sub hz; linarith only [this, hw, n0]
  have h1 : |r * z2| ≤ |r| * (1 / 1000) := pm le_rfl hz2
  have h2 : |t - r * w| ≤ |r| * (4 / 1000 / 2 ^ 52) := by
    rw [show t - r * w = (t - r * z2) + r * (z2 - w) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [ht, h1, hH, pm (le_refl |r|) hz, hr0]
  have hq1 : |q| ≤ 1 := by
    have := abs_le_of_sub hq; linarith only [this, hQ, n0]
  have h3 : |(t * q + r) - r * (1 + w * Q)| ≤ |r| * (5 / 1000 / 2 ^ 52) := by
    rw [show (t * q + r) - r * (1 + w * Q) = (t - r * w) * q + r * (w * (q - Q)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [pm h2 hq1, pm (le_refl |r|) (pm hw hq), hr0]
  have h4 : |r * (1 + w * Q)| ≤ |r| * (1001 / 1000) := by
    refine pm le_rfl ((abs_add_le _ _).trans ?_)
    rw [abs_one]; linarith only [pm hw hQ]
  have h5 := abs_le_of_sub h3
  have h6 := mul_le_mul_of_nonneg_left n0 hr0
  rw [show y - r * (1 + w * Q) = (y - (t * q + r)) + ((t * q + r) - r * (1 + w * Q)) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [hy, h3, h4, h5, h6, hH, hr0]

private theorem consts : (Fin64 (f64w wT0) ∧ val (f64w wT0) = -6004799503160661 / 18014398509481984) ∧
    (Fin64 (f64w wT1) ∧ val (f64w wT1) = 2401919801264259 / 18014398509481984) ∧
    (Fin64 (f64w wT2) ∧ val (f64w wT2) = -972205633798021 / 18014398509481984) ∧
    (Fin64 (f64w wT3) ∧ val (f64w wT3) = 6303448748922197 / 288230376151711744) ∧
    (Fin64 (f64w wT4) ∧ val (f64w wT4) = -5104255200336939 / 576460752303423488) := by
  obtain ⟨a1, a2⟩ := of_decodes (w := wT0) (q := -6004799503160661 / 18014398509481984) (by decide +kernel)
  obtain ⟨b1, b2⟩ := of_decodes (w := wT1) (q := 2401919801264259 / 18014398509481984) (by decide +kernel)
  obtain ⟨c1, c2⟩ := of_decodes (w := wT2) (q := -972205633798021 / 18014398509481984) (by decide +kernel)
  obtain ⟨d1, d2⟩ := of_decodes (w := wT3) (q := 6303448748922197 / 288230376151711744) (by decide +kernel)
  obtain ⟨e1, e2⟩ := of_decodes (w := wT4) (q := -5104255200336939 / 576460752303423488) (by decide +kernel)
  exact ⟨⟨a1, a2.trans (by push_cast; norm_num)⟩, ⟨b1, b2.trans (by push_cast; norm_num)⟩,
    ⟨c1, c2.trans (by push_cast; norm_num)⟩, ⟨d1, d2.trans (by push_cast; norm_num)⟩,
    ⟨e1, e2.trans (by push_cast; norm_num)⟩⟩

/-- **The kernel below the cells.** -/
theorem smallF_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : 1 / 4096 ≤ |F32.val x|)
    (h2 : |F32.val x| < 1 / 32) :
    Fin64 (smallF m x) ∧ |val (smallF m x) - Real.tanh (F32.val x)| ≤
      3 / 2 ^ 52 * |Real.tanh (F32.val x)| := by
  obtain ⟨zf, zv⟩ := extM_spec m hx
  obtain ⟨⟨f0, v0⟩, ⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨f4, v4⟩⟩ := consts
  have hr : |val (extM m x)| ≤ 1 / 32 := by rw [zv]; exact h2.le
  have c0 : |val (f64w wT0)| ≤ 1 / 3 + 1 / 1000 := by rw [v0]; norm_num [abs_le]
  have c1 : |val (f64w wT1)| ≤ 1 / 3 + 1 / 1000 := by rw [v1]; norm_num [abs_le]
  have c2 : |val (f64w wT2)| ≤ 1 / 3 + 1 / 1000 := by rw [v2]; norm_num [abs_le]
  have c3 : |val (f64w wT3)| ≤ 1 / 3 + 1 / 1000 := by rw [v3]; norm_num [abs_le]
  have c4 : |val (f64w wT4)| ≤ 1 / 3 + 1 / 1000 := by rw [v4]; norm_num [abs_le]
  obtain ⟨g2, e2, b2⟩ := rm_mul m zf zf hr hr (by norm_num)
  obtain ⟨g4, e4, b4⟩ := rm_mul m g2 g2 b2 b2 (by norm_num)
  obtain ⟨pf, ep, bp⟩ := rm_fma m g2 f4 f3 b2 c4 c3 (by norm_num)
  obtain ⟨qf, eq, bq⟩ := rm_fma m g2 f2 f1 b2 c2 c1 (by norm_num)
  obtain ⟨sf, es, bs⟩ := rm_fma m g4 pf qf b4 bp bq (by norm_num)
  obtain ⟨tf, et, bt⟩ := rm_fma m g2 sf f0 b2 bs c0 (by norm_num)
  obtain ⟨uf, eu, bu⟩ := rm_mul m zf g2 hr b2 (by norm_num)
  obtain ⟨yf, ey, -⟩ := rm_fma m uf tf zf bu bt hr (by norm_num)
  refine ⟨yf, ?_⟩
  rw [two_u] at e2 e4 ep eq es et eu ey
  have hη := two_η
  have n9 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 10 ^ 6 / 2 ^ 52 := by norm_num
  have hlast := poly_tanh hr
  set r := val (extM m x) with hrd
  have ew : r * r = r ^ 2 := by ring
  rw [ew] at e2
  set w := r ^ 2 with hw
  have hw1 : |w| ≤ 1 / 1024 := by
    rw [← ew]; exact (pm hr hr).trans (by norm_num)
  have dz : |val (mul64M m (extM m x) (extM m x)) - w| ≤ 1 / 500 / 2 ^ 52 := by
    linarith only [e2, hw1, hη, n9]
  set z2 := val (mul64M m (extM m x) (extM m x)) with hz2
  have hz2b : |z2| ≤ 1 / 1000 := by
    have := abs_le_of_sub dz
    have n : (1 : ℝ) / 500 / 2 ^ 52 ≤ 1 / 10 ^ 6 := by norm_num
    linarith only [this, hw1, n]
  have dz4 : |val (mul64M m (mul64M m (extM m x) (extM m x)) (mul64M m (extM m x) (extM m x))) - w * w| ≤
      1 / 500 / 2 ^ 52 := by
    have k1 : |z2 * z2 - w * w| ≤ 1 / 500 / 2 ^ 52 * (1 / 100) := by
      rw [show z2 * z2 - w * w = (z2 - w) * (z2 + w) by ring]
      refine pm dz ((abs_add_le _ _).trans ?_)
      linarith only [hz2b, hw1]
    have k2 := pm hz2b hz2b
    rw [show val (mul64M m (mul64M m (extM m x) (extM m x)) (mul64M m (extM m x) (extM m x))) - w * w =
      (val (mul64M m (mul64M m (extM m x) (extM m x)) (mul64M m (extM m x) (extM m x))) - z2 * z2) +
        (z2 * z2 - w * w) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [e4, k1, k2, hη, n9]
  have hww : |w * w| ≤ 1 / 1024 := (pm hw1 hw1).trans (by norm_num)
  have z0 : ∀ a : ℝ, |a - a| ≤ (0 : ℝ) / 2 ^ 52 := fun a => by simp
  have c4' : |val (f64w wT4)| ≤ 1 / 2 := by rw [v4]; norm_num [abs_le]
  have c2' : |val (f64w wT2)| ≤ 1 / 2 := by rw [v2]; norm_num [abs_le]
  have r1 := fma_real dz hw1 (z0 _) (by norm_num) c4' c3 hη ep
  have r2 := fma_real dz hw1 (z0 _) (by norm_num) c2' c1 hη eq
  -- the two halves
  set p := val (fma64M m (mul64M m (extM m x) (extM m x)) (f64w wT4) (f64w wT3)) with hp
  set q := val (fma64M m (mul64M m (extM m x) (extM m x)) (f64w wT2) (f64w wT1)) with hq
  have n4 : (4 : ℝ) / 10 / 2 ^ 52 ≤ 1 / 10 ^ 4 := by norm_num
  have P1 : |w * val (f64w wT4) + val (f64w wT3)| ≤ 1 / 40 := by
    have k : |val (f64w wT3)| ≤ 1 / 45 := by rw [v3]; norm_num [abs_le]
    refine (abs_add_le _ _).trans ?_
    linarith only [pm hw1 c4', k]
  have Q1 : |w * val (f64w wT2) + val (f64w wT1)| ≤ 1 / 5 := by
    have k : |val (f64w wT1)| ≤ 1 / 7 := by rw [v1]; norm_num [abs_le]
    refine (abs_add_le _ _).trans ?_
    linarith only [pm hw1 c2', k]
  have qb : |q| ≤ 1 / 3 + 1 / 1000 := by
    have := abs_le_of_sub r2; linarith only [this, Q1, n4]
  have r3 := fma_real dz4 hww r1 (by norm_num) (P1.trans (by norm_num)) qb hη es
  set s := val (fma64M m (mul64M m (mul64M m (extM m x) (extM m x)) (mul64M m (extM m x) (extM m x)))
    (fma64M m (mul64M m (extM m x) (extM m x)) (f64w wT4) (f64w wT3))
    (fma64M m (mul64M m (extM m x) (extM m x)) (f64w wT2) (f64w wT1))) with hs
  set U := w * w * (w * val (f64w wT4) + val (f64w wT3)) + (w * val (f64w wT2) + val (f64w wT1)) with hU
  have r4 : |s - U| ≤ 8 / 10 / 2 ^ 52 := by
    rw [show s - U = (s - (w * w * (w * val (f64w wT4) + val (f64w wT3)) + q)) +
      (q - (w * val (f64w wT2) + val (f64w wT1))) by rw [hU]; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [r3, r2]
  have Ub : |U| ≤ 1 / 2 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [pm hww P1, Q1]
  have r5 := fma_real dz hw1 r4 (by norm_num) Ub c0 hη et
  have hQe : w * U + val (f64w wT0) = Qr w := by rw [hU, v0, v1, v2, v3, v4]; unfold Qr; ring
  rw [hQe] at r5
  have hQb : |Qr w| ≤ 1 / 2 := by
    rw [← hQe]
    refine (abs_add_le _ _).trans ?_
    linarith only [pm hw1 Ub, c0]
  have hH : 2 * η ≤ |r| * (1 / 1000 / 2 ^ 52) := by
    rw [← zv] at h1
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4096 * (1 / 1000 / 2 ^ 52) := by norm_num
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / 1000 / 2 ^ 52)
    linarith only [hη, n, this]
  have r6 := last_real hw1 dz r5 hQb hH eu ey
  obtain ⟨g1, g3⟩ := hlast
  rw [← zv]
  have hz := abs_add_le (val (smallF m x) - r * (1 + w * Qr w)) (r * (1 + w * Qr w) - Real.tanh r)
  rw [sub_add_sub_cancel] at hz
  refine hz.trans ((add_le_add r6 g1).trans ?_)
  linarith only [g3, abs_nonneg r]

end Mathri.Sinh.Tanh
