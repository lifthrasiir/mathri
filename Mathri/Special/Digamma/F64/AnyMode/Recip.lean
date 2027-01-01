/-
The pairs of `-1/(c + x)` in any rounding mode (`Mathri.Special.Digamma.F64.AnyMode.Fn`): `shM_spec` for `c + x`, `recM_spec`
for the quotient `q` of `-1` and what it lacks, `(1 + q·u)·q`, with FMA or without.
-/
module

public import Mathri.Special.Digamma.F64.AnyMode.Sum
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.F64.EFT
import Mathri.Tgamma.F64.AnyMode.NoFma.Steps

@[expose] public section

namespace Mathri.Special.Digamma.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem w1_spec : Fin64 (d64 w1) ∧ val (d64 w1) = 1 := by
  have := of_decodes (w := w1) (q := 1) (by decide +kernel); push_cast at this; exact this
theorem wN1_spec : Fin64 (d64 wN1) ∧ val (d64 wN1) = -1 := by
  have := of_decodes (w := wN1) (q := -1) (by decide +kernel); push_cast at this; exact this
theorem w2_spec : Fin64 (d64 w2) ∧ val (d64 w2) = 2 := by
  have := of_decodes (w := w2) (q := 2) (by decide +kernel); push_cast at this; exact this
theorem w3_spec : Fin64 (d64 w3) ∧ val (d64 w3) = 3 := by
  have := of_decodes (w := w3) (q := 3) (by decide +kernel); push_cast at this; exact this
theorem w0_spec : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); push_cast at this; exact this

/-- What `recM` needs of its argument `u + e`, near `U`. -/
structure Arg (b : Bool) (u e : Binary64) (U : ℝ) : Prop where
  fu : Fin64 u
  fe : Fin64 e
  near : |val u + val e - U| ≤ |U| / 2 ^ 100
  small : |val e| ≤ |U| / 2 ^ 50
  lo : 1 / 2 ^ 990 ≤ |U|
  lo' : b = false → 1 / 2 ^ 481 ≤ |U|
  hi : |U| ≤ 16

/-- The rest of the quotient, for `q·u` near `-1`. -/
private theorem resM_spec (m : Mode) (b : Bool) {q u : Binary64} (fq : Fin64 q) (fu : Fin64 u)
    (h : |val q * val u + 1| ≤ 1 / 2 ^ 50)
    (hq : b = false → (2 : ℝ) ^ (-484 : ℤ) ≤ |val q| ∧ |val q| ≤ 2 ^ (500 : ℤ))
    (hu : b = false → (2 : ℝ) ^ (-484 : ℤ) ≤ |val u| ∧ |val u| ≤ 2 ^ (500 : ℤ)) :
    Fin64 (resM m b q u) ∧ |val (resM m b q u) - (val q * val u + 1)| ≤ |val q * val u + 1| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have e := roundAtM_err m (val q * val u + 1)
  rw [u2_eq] at e
  have e0 := eta_le2
  cases b
  · obtain ⟨fn, vn⟩ := wN1_spec
    obtain ⟨q0, q1⟩ := hq rfl
    obtain ⟨u0, u1⟩ := hu rfl
    have h' := abs_le.1 h
    have l : 1 / 2 ≤ |val q * val u| := by
      rw [abs_of_neg (by linarith only [h'.2])]; linarith only [h'.2]
    obtain ⟨f, v⟩ := dkPM_resid m fq fu fn q0 q1 u0 u1 (by rw [vn, sub_neg_eq_add]; linarith only [h, l])
    rw [vn, sub_neg_eq_add] at v
    refine ⟨f, ?_⟩
    change |val (dkPM m q u (d64 wN1)) - _| ≤ _
    rw [v]; linarith only [e, e0]
  · obtain ⟨f1, v1⟩ := w1_spec
    obtain ⟨f, v⟩ := fmaM_val m fq fu f1 (by
      rw [v1]; exact h.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num))))
    rw [v1] at v
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma q u (d64 w1) m) - _| ≤ _
    rw [v]; linarith only [e, e0]

/-- `-1/U` as a pair, in units of `1/|U|`. -/
theorem recM_spec (m : Mode) (b : Bool) {u e : Binary64} {U : ℝ} (h : Arg b u e U) :
    Fin64 (recM m b u e).1 ∧ Fin64 (recM m b u e).2 ∧
      |val (recM m b u e).1 + val (recM m b u e).2 + 1 / U| ≤ 1 / |U| / 2 ^ 96 ∧
      |val (recM m b u e).2| ≤ 1 / |U| / 2 ^ 49 ∧ |val (recM m b u e).1 + 1 / U| ≤ 1 / |U| / 2 ^ 49 := by
  obtain ⟨fu, fe, near, small, lo, lo', hi⟩ := h
  obtain ⟨fn, vn⟩ := wN1_spec
  have A0 : 0 < |U| := lt_of_lt_of_le (by positivity) lo
  have hU : U ≠ 0 := abs_pos.1 A0
  set A := |U| with hA
  have k990 : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 990 / 2 ^ 10 := by rw [div_div, ← pow_add]
  -- `u` against `U`
  have uU : |val u - U| ≤ 101 / 100 * (A / 2 ^ 50) := by
    have := abs_sub (val u + val e - U) (val e)
    rw [show val u + val e - U - val e = val u - U by ring] at this
    linarith only [this, near, small, A0]
  have ua1 : 99 / 100 * A ≤ |val u| := by
    have := abs_sub_abs_le_abs_sub U (val u); rw [abs_sub_comm] at this; linarith only [this, uU, A0, hA]
  have ua2 : |val u| ≤ 101 / 100 * A := by have := abs_le_of_sub uU; linarith only [this, A0, hA]
  have u0 : val u ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by linarith only [A0]) ua1)
  have R1 : 1 / 16 ≤ 1 / A := one_div_le_one_div_of_le A0 hi
  have R0 : 0 < 1 / A := by positivity
  have R2 : 1 / A ≤ 2 ^ 990 := by rw [div_le_iff₀ A0]; rw [div_le_iff₀ (by positivity)] at lo; linarith only [lo]
  have RA : 1 / A * A = 1 := by field_simp
  have qq : |val (d64 wN1) / val u| ≤ 102 / 100 * (1 / A) := by
    rw [vn, abs_div, abs_neg, abs_one, div_le_iff₀ (abs_pos.2 u0)]
    have := mul_le_mul_of_nonneg_left ua1 R0.le
    linarith only [this, RA]
  have big : (102 : ℝ) / 100 * 2 ^ 990 ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨fq, eq⟩ := divM_err m fn fu u0 (qq.trans (by linarith only [R2, big]))
  have e0 := eta_le2
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := t0.trans t9
  rw [u2_eq] at eq
  unfold recM
  dsimp only
  set q := ExecFloat.Binary.div (d64 wN1) u m with hqd
  have qA : |val q| ≤ 103 / 100 * (1 / A) := by
    have := abs_le_of_sub eq; linarith only [this, qq, e0, t2, R1]
  -- `q·u + 1`
  have E1 : |val q * val u + 1| ≤ 11 / 10 / 2 ^ 52 := by
    have e1 : val q * val u + 1 = (val q - val (d64 wN1) / val u) * val u := by rw [vn]; field_simp; ring
    rw [e1, abs_mul]
    have m1 := mul_le_mul eq ua2 (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_right qq A0.le
    have m3 := mul_le_mul_of_nonneg_right (e0.trans t2) A0.le
    linarith only [m1, m2, m3, RA, hi]
  have qlo : 9 / 10 * (1 / A) ≤ |val q| := by
    have h1 := abs_le.1 E1
    have h2 : 98 / 100 ≤ |val q| * |val u| := by
      rw [← abs_mul, abs_of_neg (by linarith only [h1.2])]; linarith only [h1.2]
    have h3 := h2.trans (mul_le_mul_of_nonneg_left ua2 (abs_nonneg (val q)))
    have h4 := mul_le_mul_of_nonneg_right h3 R0.le
    rw [show |val q| * (101 / 100 * A) * (1 / A) = 101 / 100 * |val q| * (1 / A * A) by ring, RA] at h4
    linarith only [h4, R0]
  obtain ⟨fr, er⟩ := resM_spec m b fq fu (E1.trans (by norm_num))
    (fun hb => by
      have l := lo' hb
      have l2 : 1 / A ≤ 2 ^ 481 := by rw [div_le_iff₀ A0]; rw [div_le_iff₀ (by positivity)] at l; linarith only [l]
      constructor
      · refine le_trans ?_ qlo; refine le_trans ?_ (mul_le_mul_of_nonneg_left R1 (by norm_num)); norm_num
      · refine qA.trans (le_trans (mul_le_mul_of_nonneg_left l2 (by norm_num)) (by norm_num)))
    (fun hb => by
      have l := lo' hb
      constructor
      · refine le_trans ?_ ua1; refine le_trans ?_ (mul_le_mul_of_nonneg_left l (by norm_num)); norm_num
      · refine ua2.trans (le_trans (mul_le_mul_of_nonneg_left hi (by norm_num)) (by norm_num)))
  set r := resM m b q u
  -- `q·e`
  have qe : |val q * val e| ≤ 103 / 100 / 2 ^ 50 := by
    rw [abs_mul]
    have := mul_le_mul qA small (abs_nonneg _) (by positivity)
    rw [show 103 / 100 * (1 / A) * (A / 2 ^ 50) = 103 / 100 / 2 ^ 50 * (1 / A * A) by ring, RA] at this
    linarith only [this]
  have b1 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨fp, ep⟩ := mulM_err m fq fe (by linarith only [qe, b1])
  rw [u2_eq] at ep
  have hr := abs_le_of_sub er
  have hp := abs_le_of_sub ep
  have hs := abs_add_le (val r) (val (ExecFloat.Binary.mul q e m))
  obtain ⟨fs, es'⟩ := addM_err m fr fp (by linarith only [hs, hr, hp, E1, qe, b1, e0, t2])
  rw [u2_eq] at es'
  set p := ExecFloat.Binary.mul q e m
  set s := ExecFloat.Binary.add r p m
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = val q * U + 1 := ⟨_, rfl⟩
  have ds : |val s - δ| ≤ 1 / 2 ^ 99 := by
    have n1 : |val q * (val u + val e - U)| ≤ 103 / 100 / 2 ^ 100 := by
      rw [abs_mul]
      have := mul_le_mul qA near (abs_nonneg _) (by positivity)
      rw [show 103 / 100 * (1 / A) * (A / 2 ^ 100) = 103 / 100 / 2 ^ 100 * (1 / A * A) by ring, RA] at this
      linarith only [this]
    rw [show val s - δ = (val s - (val r + val p)) + (val r - (val q * val u + 1)) + (val p - val q * val e) +
      val q * (val u + val e - U) by rw [hδ]; ring]
    have q1 := abs_add_le ((val s - (val r + val p)) + (val r - (val q * val u + 1)) + (val p - val q * val e))
      (val q * (val u + val e - U))
    have q2 := abs_add_le ((val s - (val r + val p)) + (val r - (val q * val u + 1))) (val p - val q * val e)
    have q3 := abs_add_le (val s - (val r + val p)) (val r - (val q * val u + 1))
    linarith only [q1, q2, q3, n1, es', er, ep, hs, hr, hp, E1, qe, e0, t2]
  have dd : |δ| ≤ 7 / 5 / 2 ^ 50 := by
    have n1 : |val q * (U - val u)| ≤ 11 / 10 / 2 ^ 50 := by
      rw [abs_mul, abs_sub_comm]
      have := mul_le_mul qA uU (abs_nonneg _) (by positivity)
      rw [show 103 / 100 * (1 / A) * (101 / 100 * (A / 2 ^ 50)) = 103 / 100 * (101 / 100) / 2 ^ 50 * (1 / A * A) by ring, RA] at this
      linarith only [this]
    have q1 := abs_add_le (val q * val u + 1) (val q * (U - val u))
    rw [show val q * val u + 1 + val q * (U - val u) = δ by rw [hδ]; ring] at q1
    linarith only [q1, n1, E1]
  have sa : |val s| ≤ 3 / 2 / 2 ^ 50 := by have := abs_le_of_sub ds; linarith only [this, dd]
  have sq : |val s * val q| ≤ 8 / 5 / 2 ^ 50 * (1 / A) := by
    rw [abs_mul]
    have := mul_le_mul sa qA (abs_nonneg _) (by positivity)
    linarith only [this, R0]
  have b2 : (2 : ℝ) ^ 990 ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨fl, el⟩ := mulM_err m fs fq (by linarith only [sq, R2, b2, R0])
  rw [u2_eq] at el
  set l := ExecFloat.Binary.mul s q m
  -- the identities
  have iU : |1 / U| = 1 / A := by rw [abs_div, abs_one]
  have i1 : val q + 1 / U = δ * (1 / U) := by rw [hδ]; field_simp
  have i2 : val q + δ * val q + 1 / U = δ * δ * (1 / U) := by rw [hδ]; field_simp; ring
  have j1 : |δ * (1 / U)| ≤ 7 / 5 / 2 ^ 50 * (1 / A) := by
    rw [abs_mul, iU]; exact mul_le_mul_of_nonneg_right dd R0.le
  have j2 : |δ * δ * (1 / U)| ≤ 2 / 2 ^ 100 * (1 / A) := by
    rw [abs_mul, iU, abs_mul]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul dd dd (abs_nonneg _) (by positivity)).trans (by norm_num)) R0.le
  have j3 : |(val s - δ) * val q| ≤ 103 / 100 / 2 ^ 99 * (1 / A) := by
    rw [abs_mul]
    have := mul_le_mul ds qA (abs_nonneg _) (by positivity)
    linarith only [this]
  refine ⟨fq, fl, ?_, ?_, ?_⟩
  · rw [show val q + val l + 1 / U = (val q + δ * val q + 1 / U) + (val s - δ) * val q + (val l - val s * val q) by ring, i2]
    have q1 := abs_add_le (δ * δ * (1 / U) + (val s - δ) * val q) (val l - val s * val q)
    have q2 := abs_add_le (δ * δ * (1 / U)) ((val s - δ) * val q)
    linarith only [q1, q2, j2, j3, el, sq, e0, t2, R1]
  · have := abs_le_of_sub el
    linarith only [this, sq, e0, t2, R1]
  · rw [i1]; linarith only [j1, R0]

/-- **`c + x`** for `|x| ≤ c`, `c` small, off zero. -/
theorem shM_spec (m : Mode) (b : Bool) {c x : Binary64} (fc : Fin64 c) (fx : Fin64 x) (c1 : 1 ≤ val c) (c2 : val c ≤ 2)
    (h : |val x| ≤ val c) (h0 : 1 / 2 ^ 60 ≤ |val c + val x|) :
    Arg b (shM m c x).1 (shM m c x).2 (val c + val x) := by
  have ca : |val c| = val c := abs_of_nonneg (by linarith only [c1])
  have t0 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t1 : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f1, f2, -, e2, e3⟩ := Mathri.Tgamma.F64.AnyMode.NoFma.f2sM_spec m fc fx
    (by rw [ca]; exact c2.trans (by norm_num)) (by rw [ca]; exact h)
    (by rw [ca]; refine le_trans ?_ c1; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have s := abs_add_le (val c) (val x)
  refine ⟨f1, f2, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · exact e3.trans (by linarith only [t1, h0])
  · exact e2.trans (by linarith only [t0, h0])
  · refine le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h0
  · refine le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h0
  · linarith only [s, ca, h, c2]

/-- **`1 + x`** for `-2 < x < 1`; below `-1` it is exact. -/
theorem shM_one (m : Mode) (b : Bool) {x : Binary64} (fx : Fin64 x) (h1 : -2 < val x) (h2 : val x < 1)
    (h0 : 1 / 2 ^ 60 ≤ |1 + val x|) : Arg b (shM m (d64 w1) x).1 (shM m (d64 w1) x).2 (1 + val x) := by
  obtain ⟨g1, v1⟩ := w1_spec
  rcases le_or_gt (-1) (val x) with h | h
  · have := shM_spec m b g1 fx (by rw [v1]) (by rw [v1]; norm_num) (by rw [v1, abs_le]; exact ⟨h, h2.le⟩) (by rw [v1]; exact h0)
    rwa [v1] at this
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show (1 : ℤ) ≤ 1023 by norm_num)
    rwa [zpow_one] at this
  have g : OnGrid (val (d64 w1) + val x) := by
    have k := sterbenz (u := -val x) (v := 1) (onGrid_neg (onGrid_val fx)) (v1 ▸ onGrid_val g1) (by linarith only [h1]) (by linarith only [h])
    have := onGrid_neg (k ▸ onGrid_roundAtM .nearest (-val x - 1))
    rw [v1]; rwa [show -(-val x - 1) = 1 + val x by ring] at this
  obtain ⟨f1, e1⟩ := addM_exact m g1 fx (by rw [v1, abs_of_neg (by linarith only [h])]; linarith only [h1, big]) g
  have e2 : val (ExecFloat.Binary.add (d64 w1) x m) - val (d64 w1) = val x := by rw [e1]; ring
  obtain ⟨f2, e3⟩ := subM_exact m f1 g1 (by rw [e2, abs_of_neg (by linarith only [h])]; linarith only [h1, big])
    (by rw [e2]; exact onGrid_val fx)
  rw [e2] at e3
  obtain ⟨f3, e4⟩ := subM_exact m fx f2 (by rw [e3, sub_self, abs_zero]; positivity) (by rw [e3, sub_self]; exact onGrid_zero)
  rw [e3, sub_self] at e4
  rw [v1] at e1
  change Arg b (ExecFloat.Binary.add (d64 w1) x m) (ExecFloat.Binary.sub x (ExecFloat.Binary.sub (ExecFloat.Binary.add (d64 w1) x m) (d64 w1) m) m) _
  refine ⟨f1, f3, by rw [e1, e4, add_zero, sub_self, abs_zero]; positivity, by rw [e4, abs_zero]; positivity, ?_, fun _ => ?_, ?_⟩
  · refine le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h0
  · refine le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h0
  · rw [abs_of_neg (by linarith only [h])]; linarith only [h1]

end Mathri.Special.Digamma.F64.AnyMode
