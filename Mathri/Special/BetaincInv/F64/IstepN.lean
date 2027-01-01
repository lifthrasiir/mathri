/-
The sizes in the check of `istepT`: `n`, `√((a + b) x (1 - x))` and the step `t` (`scl_ok`, `chk3_ok`, `t3_ok`).
-/
module

public import Mathri.Special.BetaincInv.F64.Asm
public import Mathri.Special.GammaIncInv.F64.StepOk
import Mathri.F64.Exact
import Mathri.Special.F64.Plain
import Mathri.Special.BetaincInv.F64.Side
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc.F64 Mathri.Special.BetaincReg.F64 Mathri.Special.GammaIncInv.F64

/-- A comparison with a power of two, before the rounding. -/
private theorem lt_pow {x : Binary64} {w : ℕ} {q : ℝ} (fx : Fin64 x) (hw : Fin64 (d64 w) ∧ val (d64 w) = q) (h : decide (x < d64 w) = true) : val x < q := by
  have := (lt_iff fx hw.1).1 (of_decide_eq_true h)
  rwa [hw.2] at this

private theorem c128 : Fin64 (d64 0x47f0000000000000) ∧ val (d64 0x47f0000000000000) = 2 ^ 128 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x47f0000000000000) (q := 2 ^ 128) (by decide +kernel)
  exact ⟨f, by push_cast at v; exact v⟩
private theorem c50 : Fin64 (d64 0x4310000000000000) ∧ val (d64 0x4310000000000000) = 2 ^ 50 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4310000000000000) (q := 2 ^ 50) (by decide +kernel)
  exact ⟨f, by push_cast at v; exact v⟩
private theorem c32 : Fin64 (d64 0x3df0000000000000) ∧ val (d64 0x3df0000000000000) = 1 / 2 ^ 32 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3df0000000000000) (q := 1 / 2 ^ 32) (by decide +kernel)
  exact ⟨f, by push_cast at v; exact v⟩
private theorem c6 : Fin64 (d64 0x3f90000000000000) ∧ val (d64 0x3f90000000000000) = 1 / 2 ^ 6 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3f90000000000000) (q := 1 / 2 ^ 6) (by decide +kernel)
  exact ⟨f, by push_cast at v; exact v⟩
private theorem c64' : Fin64 (d64 0x3bf0000000000000) ∧ val (d64 0x3bf0000000000000) = 1 / 2 ^ 64 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3bf0000000000000) (q := 1 / 2 ^ 64) (by decide +kernel)
  exact ⟨f, by push_cast at v; exact v⟩

private theorem big {x : ℝ} {k : ℕ} (h : x ≤ 2 ^ k) (hk : k ≤ 1000) : x ≤ 2 ^ 1000 := h.trans (pow_le_pow_right₀ (by norm_num) hk)

/-- `n` over the reals: `A = a (1-z)`, `B = b z`, `X` the variance. -/
private theorem n_err {A B X N A' P Q n : ℝ} (A0 : 0 ≤ A) (hN : N = A - B) (hA : A ≤ X + |N|) (hB : B ≤ X + |N|) (h1 : |A' - A| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * A)
    (h2 : |P - A'| ≤ 1 / 2 ^ 53 * |A'| + 1 / 2 ^ 1000) (h3 : |Q - B| ≤ 1 / 2 ^ 53 * B + 1 / 2 ^ 1000) (h4 : |n - (P - Q)| ≤ 1 / 2 ^ 53 * |P - Q| + 1 / 2 ^ 1000) :
    |n - N| ≤ (301 / 100 * X + 401 / 100 * |N|) / 2 ^ 53 + 1 / 2 ^ 900 := by
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 910 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t' : (1 : ℝ) / 2 ^ 900 = 1024 * (1 / 2 ^ 910) := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 910 := by positivity
  rw [t']
  generalize (1 : ℝ) / 2 ^ 1000 = τ at *
  generalize (1 : ℝ) / 2 ^ 910 = υ at *
  have X0 := abs_nonneg N
  have a1 : |A'| ≤ A * (1 + 1 / 2 ^ 52) := by have := abs_sub_abs_le_abs_sub A' A; rw [abs_of_nonneg A0] at this; norm_num at h1 ⊢; linarith only [this, h1, A0]
  have pq : |P - Q - N| ≤ |P - A'| + |A' - A| + |Q - B| := by
    rw [show P - Q - N = (P - A') + (A' - A) - (Q - B) by rw [hN]; ring]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have pn := abs_sub_abs_le_abs_sub (P - Q) N
  have f := abs_add_le (n - (P - Q)) (P - Q - N)
  rw [sub_add_sub_cancel] at f
  norm_num at *
  linarith only [f, h4, pn, pq, h1, h2, h3, a1, hA, hB, t, t0, A0, X0]

/-- The variance: `r` the sum, `R`, `R1`, `R2` its products. -/
private theorem var_err {r z w X R R1 R2 : ℝ} (z0 : 0 < z) (z1 : z ≤ 1 / 2) (r0 : 0 < r) (hX : X = r * (z * (1 - z))) (X1 : 1 / 2 ^ 600 ≤ X) (w2 : 0 ≤ w)
    (dw : |w - (1 - z)| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * (1 - z)) (d1 : |R - r| ≤ 1 / 2 ^ 53 * r + 1 / 2 ^ 1000) (d2 : |R1 - R * z| ≤ 1 / 2 ^ 53 * (R * z) + 1 / 2 ^ 1000)
    (d3 : |R2 - R1 * w| ≤ 1 / 2 ^ 53 * (R1 * w) + 1 / 2 ^ 1000) : |R2 - X| ≤ 5 / 2 ^ 53 * X := by
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * X := by
    have a := mul_le_mul_of_nonneg_left X1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
    have b : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 600) := by norm_num
    exact b.trans a
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  generalize (1 : ℝ) / 2 ^ 1000 = τ at *
  obtain ⟨p, hp⟩ : ∃ p, p = r * z := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; exact mul_pos r0 z0
  have Xp : X = p * (1 - z) := by rw [hX, hp]; ring
  have X2 : 1 / 2 * p ≤ X := by rw [Xp]; have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - z by linarith only [z1]) p0.le; linarith only [this]
  have X3 : X ≤ p := by rw [Xp]; have := mul_pos p0 z0; linarith only [this]
  have a1 : |R * z - p| ≤ 1 / 2 ^ 53 * p + τ := by
    rw [hp, ← sub_mul, abs_mul, abs_of_pos z0]
    have a := mul_le_mul_of_nonneg_right d1 z0.le
    have b := mul_le_mul_of_nonneg_left z1 t0.le
    linarith only [a, b, t0]
  have a1' := abs_le.1 a1
  have a2 : |R1 - p| ≤ 21 / 10 / 2 ^ 53 * p := by
    have a := abs_sub_le R1 (R * z) p
    norm_num at a1' a1 d2 t ⊢; linarith only [a, a1, a1'.2, d2, t, X3, p0]
  have b1 : |p * w - X| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * X := by
    rw [Xp, ← mul_sub, abs_mul, abs_of_pos p0]; have := mul_le_mul_of_nonneg_left dw p0.le; linarith only [this]
  have b1' := (abs_le.1 b1).2
  have b2 : |R1 * w - p * w| ≤ 22 / 10 / 2 ^ 53 * X := by
    rw [← sub_mul, abs_mul, abs_of_nonneg w2]
    have a := mul_le_mul_of_nonneg_right a2 w2
    norm_num at b1' a ⊢; linarith only [a, b1', X2, p0]
  have b2' := (abs_le.1 b2).2
  have a := abs_sub_le R2 (R1 * w) (p * w)
  have b := abs_sub_le R2 (p * w) X
  norm_num at b1 b1' b2 b2' d3 t ⊢; linarith only [a, b, b1, b1', b2, b2', d3, t, X2, p0]

/-- **The sizes.** -/
theorem scl_ok {a b z n s3 : Binary64} {N s m : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fz : Fin64 z) (a0 : 0 < val a) (b0 : 0 < val b) (a1 : val a ≤ 2 ^ 300) (b1 : val b ≤ 2 ^ 300)
    (z0 : 0 < val z) (z1 : val z ≤ 1 / 2) (hr : decide (a + b < d64 0x47f0000000000000) = true) (h3 : decide (s3 < d64 0x4310000000000000) = true)
    (hs3 : s3 = ExecFloat.Binary.sqrt (((a + b) * z) * (d64 0x3ff0000000000000 - z))) (hn : n = (a * (d64 0x3ff0000000000000 - z)) - (b * z))
    (bg : 1 < val a ∨ 9 / 10 ≤ val z * (val a + val b)) (hN : N = val a - (val a + val b) * val z) (hs : s = √((val a + val b) * (val z * (1 - val z)))) (hm : m = max |N| s) :
    (val a ≤ 2 ^ 128 ∧ val b ≤ 2 ^ 128) ∧ (Fin64 n ∧ |val n| ≤ 2 ^ 200) ∧ (Fin64 s3 ∧ 0 ≤ val s3 ∧ val s3 ≤ 2 ^ 200) ∧ m ≤ 2 ^ 130 ∧
      (305 / 100 * |(val a + val b) * val z - val a| ≤ val b * val z + val a * (1 - val z) → val b * val z + val a * (1 - val z) ≤ 2 ^ 102) ∧
      |val n - N| ≤ (302 / 100 * m ^ 2 + 402 / 100 * m) / 2 ^ 53 ∧ m ≤ 1377 / 1000 * max |val n| (val s3) + 1 / 2 ^ 300 := by
  obtain ⟨o1, o2⟩ := one_num
  have w0 : 1 / 2 ≤ 1 - val z := by linarith only [z1]
  have w1 : 1 - val z ≤ 1 := by linarith only [z0]
  have p301 : (2 : ℝ) ^ 300 + 2 ^ 300 = 2 ^ 301 := by ring
  have t9 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t90 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- the sum
  have r0 : 0 < val a + val b := by linarith only [a0, b0]
  obtain ⟨fr, er, dr⟩ := op_add fa fb (by rw [abs_of_pos r0]; exact big (by linarith only [a1, b1, p301]) (by norm_num : 301 ≤ 1000))
  have r1 : val a + val b < 2 ^ 128 := by
    have := lt_pow fr c128 hr
    rw [er] at this
    exact rnd_mono_le (by simpa using onGrid_of_int 1 128 (by norm_num) (by norm_num)) this
  have a2 : val a ≤ 2 ^ 128 := by linarith only [r1, b0]
  have b2 : val b ≤ 2 ^ 128 := by linarith only [r1, a0]
  obtain ⟨fw, -, dw⟩ := op_sub o1 fz (by rw [o2, abs_of_pos (by linarith only [w0])]; exact big (k := 0) (by linarith only [w1]) (by norm_num))
  rw [o2, abs_of_pos (by linarith only [w0] : 0 < 1 - val z)] at dw
  have dw' : |val (d64 0x3ff0000000000000 - z) - (1 - val z)| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * (1 - val z) := by norm_num at dw t9 t90 ⊢; linarith only [dw, t9, t90, w0]
  obtain ⟨w, hw⟩ : ∃ w, w = val (d64 0x3ff0000000000000 - z) := ⟨_, rfl⟩
  rw [← hw] at dw'
  have dw2 := abs_le.1 dw'
  have w2 : 0 ≤ w := by norm_num at dw2; linarith only [dw2.1, w0]
  have w3 : w ≤ 2 := by norm_num at dw2; linarith only [dw2.2, w1, w0]
  -- `n`
  obtain ⟨A, hA⟩ : ∃ A, A = val a * (1 - val z) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = val b * val z := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (val a + val b) * (val z * (1 - val z)) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; exact mul_pos a0 (by linarith only [w0])
  have B0 : 0 < B := by rw [hB]; exact mul_pos b0 z0
  have X0 : 0 < X := by rw [hX]; exact mul_pos r0 (mul_pos z0 (by linarith only [w0]))
  have XA : X = val z * A + (1 - val z) * B := by rw [hX, hA, hB]; ring
  have NA : N = A - B := by rw [hN, hA, hB]; ring
  have A1 : A ≤ 2 ^ 128 := by rw [hA]; have := mul_le_mul_of_nonneg_left w1 a0.le; linarith only [this, a2]
  have B1 : B ≤ 2 ^ 128 := by rw [hB]; have := mul_le_mul_of_nonneg_left (by linarith only [z1] : val z ≤ 1) b0.le; linarith only [this, b2]
  have mn : min A B ≤ X := by
    rw [XA]
    have a := mul_le_mul_of_nonneg_left (min_le_left A B) z0.le
    have b := mul_le_mul_of_nonneg_left (min_le_right A B) (by linarith only [w0] : 0 ≤ 1 - val z)
    linarith only [a, b]
  have hAX : A ≤ X + |N| := by
    rcases le_total A B with h | h
    · rw [min_eq_left h] at mn; linarith only [mn, abs_nonneg N]
    · rw [min_eq_right h] at mn; rw [NA]; linarith only [mn, le_abs_self (A - B)]
  have hBX : B ≤ X + |N| := by
    rcases le_total A B with h | h
    · rw [min_eq_left h] at mn; rw [NA]; linarith only [mn, neg_abs_le (A - B)]
    · rw [min_eq_right h] at mn; linarith only [mn, abs_nonneg N]
  have aw : |val a * w| ≤ 2 ^ 300 := by
    rw [abs_of_nonneg (mul_nonneg a0.le w2)]
    exact (mul_le_mul a2 w3 w2 (by positivity)).trans (by norm_num)
  obtain ⟨f1, -, d1⟩ := op_mul fa fw (by rw [← hw]; exact big aw (by norm_num))
  obtain ⟨f2, -, d2⟩ := op_mul fb fz (by rw [← hB, abs_of_pos B0]; exact big B1 (by norm_num))
  rw [← hw] at d1
  rw [← hB, abs_of_pos B0] at d2
  have big2 : |val (a * (d64 0x3ff0000000000000 - z)) - val (b * z)| ≤ 2 ^ 302 := by
    have i := abs_sub_abs_le_abs_sub (val (a * (d64 0x3ff0000000000000 - z))) (val a * w)
    have j := abs_sub_abs_le_abs_sub (val (b * z)) B
    rw [abs_of_pos B0] at j
    have k := abs_sub (val (a * (d64 0x3ff0000000000000 - z))) (val (b * z))
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    norm_num at i j k d1 d2 aw B1 t ⊢; linarith only [i, j, k, d1, d2, aw, B1, t]
  obtain ⟨f3, -, d3⟩ := op_sub f1 f2 (big big2 (by norm_num))
  rw [← hn] at f3 d3
  have da : |val a * w - A| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * A := by
    rw [hA, ← mul_sub, abs_mul, abs_of_pos a0]
    have := mul_le_mul_of_nonneg_left dw' a0.le
    linarith only [this]
  have en := n_err A0.le NA hAX hBX da d1 d2 d3
  -- the scale is not small
  have Xs : X = s ^ 2 := by rw [hs, hX, Real.sq_sqrt (by rw [← hX]; exact X0.le)]
  have s0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have mN : |N| ≤ m := by rw [hm]; exact le_max_left _ _
  have ms : s ≤ m := by rw [hm]; exact le_max_right _ _
  have m0 : 0 ≤ m := s0.trans ms
  have Xm : X ≤ m ^ 2 := by rw [Xs]; exact pow_le_pow_left₀ s0 ms 2
  have m10 : 1 / 10 ≤ m := by
    by_contra k
    have k := not_le.1 k
    have m2 : m ^ 2 ≤ 1 / 100 := (pow_le_pow_left₀ m0 k.le 2).trans (by norm_num)
    rcases bg with h | h
    · have : 1 / 2 ≤ A := by rw [hA]; have := mul_le_mul h.le w0 (by norm_num) a0.le; linarith only [this]
      linarith only [this, hAX, mN, Xm, m2, k]
    · have : 9 / 20 ≤ X := by rw [hX, ← mul_assoc]; have := mul_le_mul h w0 (by norm_num) (by positivity); linarith only [this]
      linarith only [this, Xm, m2]
  -- the root
  have rz : |val (a + b) * val z| ≤ 2 ^ 300 := by
    have := abs_le.1 dr
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have e : |val (a + b)| ≤ 2 ^ 129 := by
      have := abs_sub_abs_le_abs_sub (val (a + b)) (val a + val b)
      rw [abs_of_pos r0] at this dr
      norm_num at this dr r1 t ⊢; linarith only [this, dr, r1, t]
    rw [abs_mul, abs_of_pos z0]
    exact (mul_le_mul e z1 z0.le (by positivity)).trans (by norm_num)
  obtain ⟨g1, -, c1⟩ := op_mul fr fz (big rz (by norm_num))
  have rzw : |val ((a + b) * z) * w| ≤ 2 ^ 302 := by
    have i := abs_sub_abs_le_abs_sub (val ((a + b) * z)) (val (a + b) * val z)
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have j : |val ((a + b) * z)| ≤ 2 ^ 301 := by norm_num at i c1 rz t ⊢; linarith only [i, c1, rz, t]
    rw [abs_mul, abs_of_nonneg w2]
    exact (mul_le_mul j w3 w2 (by positivity)).trans (by norm_num)
  obtain ⟨g2, v2, c2⟩ := op_mul g1 fw (by rw [← hw]; exact big rzw (by norm_num))
  rw [← hw] at v2 c2
  have r9 : 0 ≤ val (a + b) := by rw [er]; exact Model.roundAt_nonneg fmt r0.le
  have q0 : 0 ≤ val ((a + b) * z) := by
    obtain ⟨-, v, -⟩ := op_mul fr fz (big rz (by norm_num))
    rw [v]; exact Model.roundAt_nonneg fmt (mul_nonneg r9 z0.le)
  have q1 : 0 ≤ val ((a + b) * z * (d64 0x3ff0000000000000 - z)) := by rw [v2]; exact Model.roundAt_nonneg fmt (mul_nonneg q0 w2)
  have f4 : Fin64 s3 := by rw [hs3]; exact sqrt_fin g2 q1
  have v4 : 0 ≤ val s3 := by rw [hs3, sqrt_val g2 q1]; exact Model.roundAt_nonneg fmt (Real.sqrt_nonneg _)
  have v5 : val s3 < 2 ^ 50 := lt_pow f4 c50 h3
  have ss : s ≤ (1 + 1 / 2 ^ 49) * val s3 + 1 / 2 ^ 300 := by
    rcases le_total (1 / 2 ^ 600) X with h | h
    · have ηX : |val ((a + b) * z * (d64 0x3ff0000000000000 - z)) - X| ≤ 5 / 2 ^ 53 * X := by
        rw [abs_of_pos r0] at dr
        rw [abs_of_nonneg (mul_nonneg r9 z0.le)] at c1
        rw [abs_of_nonneg (mul_nonneg q0 w2)] at c2
        exact var_err z0 z1 r0 hX h w2 dw' dr c1 c2
      obtain ⟨-, e⟩ := sqrtN g2 ηX (by positivity) (by norm_num) h
      rw [← hs3, show √X = s by rw [hs, hX]] at e
      have := (abs_le.1 e).1
      have t : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
      norm_num at this t ⊢; linarith only [this, t, s0, v4]
    · have : s ≤ 1 / 2 ^ 300 := by
        rw [hs, ← hX]; refine Real.sqrt_le_iff.2 ⟨by positivity, h.trans (le_of_eq ?_)⟩
        rw [div_pow, ← pow_mul, one_pow]
      have t : 0 ≤ (1 + 1 / 2 ^ 49) * val s3 := by positivity
      linarith only [this, t]
  have s5 : s ≤ 2 ^ 50 * (1 + 1 / 2 ^ 48) := by
    have t : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    norm_num at ss v5 t ⊢; linarith only [ss, v5, t]
  have X5 : X ≤ 2 ^ 50 * (1 + 1 / 2 ^ 48) * s := by rw [Xs, sq]; exact mul_le_mul_of_nonneg_right s5 s0
  have t300 : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
  have t9' : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 20 * (1 / 2 ^ 300) := by norm_num
  obtain ⟨M, hM⟩ : ∃ M, M = max |val n| (val s3) := ⟨_, rfl⟩
  have Mn : |val n| ≤ M := by rw [hM]; exact le_max_left _ _
  have Ms : val s3 ≤ M := by rw [hM]; exact le_max_right _ _
  have M0 := v4.trans Ms
  have N5 : |N| ≤ 1377 / 1000 * M + 1 / 2 ^ 300 := by
    have a := abs_sub_abs_le_abs_sub N (val n)
    rw [abs_sub_comm] at a
    generalize (1 : ℝ) / 2 ^ 900 = τ at *
    generalize (1 : ℝ) / 2 ^ 300 = υ at *
    norm_num at a en X5 ss t9' ⊢; linarith only [a, en, X5, ss, t9', Mn, Ms, M0, t300]
  have n9 : |val n| ≤ 2 ^ 200 := by
    have i := abs_sub_abs_le_abs_sub (val n) N
    have X6 : X ≤ 2 ^ 101 := X5.trans ((mul_le_mul_of_nonneg_left s5 (by positivity)).trans (by norm_num))
    have N6 : |N| ≤ 2 ^ 129 := by rw [NA]; refine (abs_sub _ _).trans ?_; rw [abs_of_pos A0, abs_of_pos B0]; linarith only [A1, B1]
    have j : (301 / 100 * 2 ^ 101 + 401 / 100 * 2 ^ 129) / 2 ^ 53 + 1 / 2 ^ 900 + 2 ^ 129 ≤ (2 : ℝ) ^ 200 := by norm_num
    linarith only [i, en, X6, N6, j]
  refine ⟨⟨a2, b2⟩, ⟨f3, n9⟩, ⟨f4, v4, v5.le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩, ?_, ?_, ?_, ?_⟩
  · rw [hm]; refine max_le ?_ (s5.trans (by norm_num))
    rw [NA]; refine (abs_sub _ _).trans ?_
    rw [abs_of_pos A0, abs_of_pos B0]; norm_num at A1 B1 ⊢; linarith only [A1, B1]
  · rw [← hA, ← hB, show (val a + val b) * val z - val a = -N by rw [hN]; ring, abs_neg]
    intro h
    have : X ≤ 2 ^ 101 := X5.trans ((mul_le_mul_of_nonneg_left s5 (by positivity)).trans (by norm_num))
    rcases le_total A B with k | k
    · rw [min_eq_left k] at mn
      have := neg_abs_le N
      rw [NA] at this h
      have X7 : X ≤ 101 / 100 * 2 ^ 100 := X5.trans ((mul_le_mul_of_nonneg_left s5 (by positivity)).trans (by norm_num))
      norm_num at X7 ⊢; linarith only [this, h, mn, X7]
    · rw [min_eq_right k] at mn
      have := le_abs_self N
      rw [NA] at this h
      have X7 : X ≤ 101 / 100 * 2 ^ 100 := X5.trans ((mul_le_mul_of_nonneg_left s5 (by positivity)).trans (by norm_num))
      norm_num at X7 ⊢; linarith only [this, h, mn, X7]
  · have k : (1 : ℝ) / 2 ^ 900 ≤ 1 / 100 / 2 ^ 53 * (1 / 10) := by norm_num
    linarith only [en, mN, Xm, m10, k, sq_nonneg m]
  · rw [← hM, hm]
    refine max_le N5 ?_
    have : 0 ≤ M := M0
    norm_num at ss ⊢; linarith only [ss, Ms, this]

/-- **What the three limits say**, with `m` at most 1.377 of the scale in the program. -/
theorem chk3_ok {e n s3 : Binary64} {m : ℝ} (fe : Fin64 e) (fn : Fin64 n) (fs : Fin64 s3) (s0 : 0 ≤ val s3) (s1 : val s3 ≤ 2 ^ 200) (n1 : |val n| ≤ 2 ^ 200) (m0 : 0 ≤ m)
    (hm : m ≤ 1377 / 1000 * max |val n| (val s3) + 1 / 2 ^ 300) {u : Binary64} (hu : u = absD e * (if decide (s3 < absD n) = true then absD n else s3))
    (h1 : decide (absD e < d64 0x3df0000000000000) = true) (h2 : decide (u < d64 0x3f90000000000000) = true) (h3 : decide (u * u * absD e < d64 0x3bf0000000000000) = true) :
    |val e| ≤ 1 / 2 ^ 32 ∧ |val n| * |val e| ≤ 1 / 2 ^ 6 ∧ m * |val e| ≤ 1382 / 1000 / 2 ^ 6 ∧ (m * |val e|) ^ 2 * |val e| ≤ 191 / 100 / 2 ^ 64 := by
  obtain ⟨fe', ve⟩ := absD_val fe
  obtain ⟨fn', vn⟩ := absD_val fn
  obtain ⟨fM, vM⟩ := max_val fs fn'
  rw [vn, max_comm] at vM
  generalize (if decide (s3 < absD n) = true then absD n else s3) = Mf at *
  obtain ⟨M, hM⟩ : ∃ M, M = max |val n| (val s3) := ⟨_, rfl⟩
  rw [← hM] at hm vM
  obtain ⟨q, hq⟩ : ∃ q, q = |val e| := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; exact abs_nonneg _
  have M0 : 0 ≤ M := by rw [hM]; exact s0.trans (le_max_right _ _)
  have M1 : M ≤ 2 ^ 200 := by rw [hM]; exact max_le n1 s1
  have nM : |val n| ≤ M := by rw [hM]; exact le_max_left _ _
  have q1 : q < 1 / 2 ^ 32 := by have := lt_pow fe' c32 h1; rwa [ve, ← hq] at this
  rw [← hq]
  rw [← hq] at ve
  have t10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t30 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have v0 : 0 ≤ q * M := mul_nonneg q0 M0
  have v1 : q * M ≤ 2 ^ 200 := by have := mul_le_mul q1.le M1 M0 (by positivity); norm_num at this ⊢; linarith only [this]
  obtain ⟨fu, eu, du⟩ := op_mul fe' fM (by rw [ve, vM, abs_of_nonneg v0]; exact big v1 (by norm_num))
  rw [← hu, ve, vM] at eu du
  rw [← hu] at fu
  have v2 : q * M < 1 / 2 ^ 6 := by
    have := lt_pow fu c6 h2
    rw [eu] at this
    exact rnd_mono_le (onGrid_pow 6 (by norm_num)) this
  rw [abs_of_nonneg v0] at du
  have du' := abs_le.1 du
  have u0 : 0 ≤ val u := by rw [eu]; exact Model.roundAt_nonneg fmt v0
  have u1 : val u ≤ 1 / 2 ^ 5 := by norm_num at du' v2 t10 ⊢; linarith only [du'.2, v2, t10]
  have uu := mul_nonneg u0 u0
  have uu1 : val u * val u ≤ 1 / 2 ^ 10 := (mul_le_mul u1 u1 u0 (by positivity)).trans (by norm_num)
  obtain ⟨fU, eU, dU⟩ := op_mul fu fu (by rw [abs_of_nonneg uu]; exact big (k := 0) (uu1.trans (by norm_num)) (by norm_num))
  rw [abs_of_nonneg uu] at dU
  have U0 : 0 ≤ val (u * u) := by rw [eU]; exact Model.roundAt_nonneg fmt uu
  have dU' := abs_le.1 dU
  have U1 : val (u * u) ≤ 1 := by norm_num at dU' uu1 t10 ⊢; linarith only [dU'.2, uu1, t10]
  have U2 := mul_nonneg U0 q0
  obtain ⟨f3, e3, -⟩ := op_mul fU fe' (by rw [ve, abs_of_nonneg U2]; exact big (k := 0) ((mul_le_mul U1 (q1.le.trans (by norm_num : (1 : ℝ) / 2 ^ 32 ≤ 1)) q0 zero_le_one).trans (by norm_num)) (by norm_num))
  rw [ve] at e3
  have v3 : val (u * u) * q < 1 / 2 ^ 64 := by
    have := lt_pow f3 c64' h3
    rw [e3] at this
    exact rnd_mono_le (onGrid_pow 64 (by norm_num)) this
  have y1 : m * q ≤ 1377 / 1000 * (q * M) + 1 / 2 ^ 200 := by
    have a := mul_le_mul_of_nonneg_right hm q0
    have b : 1 / 2 ^ 300 * q ≤ 1 / 2 ^ 200 := by
      have := mul_le_mul t30 (q1.le.trans (by norm_num : (1 : ℝ) / 2 ^ 32 ≤ 1)) q0 (by positivity)
      linarith only [this]
    linarith only [a, b]
  have y0 := mul_nonneg m0 q0
  refine ⟨q1.le, (mul_le_mul_of_nonneg_right nM q0).trans (by linarith only [v2]), by norm_num at y1 v2 ⊢; linarith only [y1, v2], ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v = q * M := ⟨_, rfl⟩
  rw [← hv] at y1 v0 v2 du'
  have y2 : (m * q) ^ 2 ≤ 18962 / 10000 * v ^ 2 + 1 / 2 ^ 198 := by
    refine (pow_le_pow_left₀ y0 y1 2).trans ?_
    norm_num at v2 ⊢; linarith only [v2, v0, sq_nonneg v]
  have u2 : v ^ 2 * (1 - 1 / 2 ^ 51) - 1 / 2 ^ 198 ≤ val (u * u) := by
    have a : v * (1 - 1 / 2 ^ 53) ≤ val u + 1 / 2 ^ 200 := by linarith only [du'.1, t10]
    have b := pow_le_pow_left₀ (mul_nonneg v0 (by norm_num)) a 2
    norm_num at b dU' u1 t10 v2 ⊢; linarith only [b, dU'.1, u1, t10, sq_nonneg v, uu, v2, v0]
  have a := mul_le_mul_of_nonneg_right y2 q0
  have b := mul_le_mul_of_nonneg_right u2 q0
  have vq := mul_nonneg (sq_nonneg v) q0
  norm_num at a b v3 q1 ⊢; linarith only [a, b, v3, q1, q0, vq]

/-- **The step in the program.** -/
theorem t3_ok {e n : Binary64} (fe : Fin64 e) (fn : Fin64 n) (e1 : |val e| ≤ 1 / 2 ^ 32) (n1 : |val n| ≤ 2 ^ 200) (ne : |val n| * |val e| ≤ 1 / 2 ^ 6) :
    Fin64 (e - ((d64 0x3fe0000000000000 * n) * (e * e))) ∧ |val (e - ((d64 0x3fe0000000000000 * n) * (e * e))) - (val e - val n * val e ^ 2 / 2)| ≤ 1 / 2 ^ 80 := by
  obtain ⟨h1, h2⟩ := half_num
  have n0 := abs_nonneg (val n)
  have e0 := abs_nonneg (val e)
  have t10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  obtain ⟨f1, -, d1⟩ := op_mul h1 fn (by rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact big (k := 200) (by linarith only [n1, n0]) (by norm_num))
  have ee : |val e * val e| ≤ 1 / 2 ^ 64 := by rw [abs_mul]; exact (mul_le_mul e1 e1 e0 (by positivity)).trans (by norm_num)
  obtain ⟨f2, -, d2⟩ := op_mul fe fe (big (k := 0) (ee.trans (by norm_num)) (by norm_num))
  rw [h2] at d1
  have Q : |1 / 2 * val n| * |val e * val e| ≤ 1 / 2 ^ 39 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := mul_le_mul ne e1 e0 (by positivity)
    linarith only [this]
  have hA : |1 / 2 * val n| ≤ 2 ^ 200 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [n1, n0]
  obtain ⟨A, hA'⟩ : ∃ A, A = |1 / 2 * val n| := ⟨_, rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B, B = |val e * val e| := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA']; exact abs_nonneg _
  have B0 : 0 ≤ B := by rw [hB']; exact abs_nonneg _
  rw [← hA', ← hB'] at Q
  rw [← hA'] at hA d1
  rw [← hB'] at ee d2
  have bd : (A + (1 / 2 ^ 53 * A + 1 / 2 ^ 1000)) * (B + (1 / 2 ^ 53 * B + 1 / 2 ^ 1000)) ≤ 1 / 2 ^ 38 := by
    have x1 := mul_le_mul hA t10 t0.le (by positivity)
    have x2 := mul_le_mul t10 ee B0 (by positivity)
    generalize (1 : ℝ) / 2 ^ 1000 = τ at *
    have x3 := mul_le_mul t10 t10 t0.le (by positivity)
    norm_num at x1 x2 x3 Q ⊢; linarith only [x1, x2, x3, Q]
  obtain ⟨f3, d3⟩ := Mathri.Special.F64.mulN f1 f2 d1 d2 hA'.ge hB'.ge (bd.trans (big (k := 0) (by norm_num) (by norm_num)))
  have d3' : |val ((d64 0x3fe0000000000000 * n) * (e * e)) - 1 / 2 * val n * (val e * val e)| ≤ 1 / 2 ^ 88 := by
    refine d3.trans ?_
    have x1 := mul_le_mul hA t10 t0.le (by positivity)
    have x2 := mul_le_mul t10 ee B0 (by positivity)
    have x3 := mul_le_mul t10 t10 t0.le (by positivity)
    generalize (1 : ℝ) / 2 ^ 1000 = τ at *
    norm_num at x1 x2 x3 Q bd t10 ⊢; linarith only [x1, x2, x3, Q, bd, t10]
  have sz : |val e - 1 / 2 * val n * (val e * val e)| ≤ 1 / 2 ^ 31 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, ← hA', ← hB']; norm_num at Q e1 ⊢; linarith only [Q, e1]
  obtain ⟨f4, d4⟩ := Mathri.Special.F64.subN fe f3 (X := val e) (ex := 0) (by rw [sub_self, abs_zero]) d3' sz (big (k := 0) (by norm_num) (by norm_num))
  refine ⟨f4, ?_⟩
  rw [show val e - val n * val e ^ 2 / 2 = val e - 1 / 2 * val n * (val e * val e) by ring]
  exact d4.trans (by norm_num)

end Mathri.Special.BetaincInv.F64
