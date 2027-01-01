/-
The binary64 `rerf` is faithful (`rerfFn_spec`): `s + l` is within `2^-56` of `erf |x|` relatively
(`Mathri.Erf.erfRow_val`), and `q + q·r` before its last rounding within `2^-90` of `1/(s + l)`, less than half
an ulp together. Below `2^-30`, `RN(√π/2)/|x|` is within `7/8·2^-54` of `1/erf |x|`. No axiom.
-/
module

public import Mathri.Special.Rerf.F64.Fn
public import Mathri.Special.Rerf.Spec
public import Mathri.Erf.F64.Row.Spec
import Mathri.Special.Rerf.Real
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.Ovf
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.Erf.F64.Row.Tail
import Mathri.F64.Abs
import Mathri.Special.F64.NearU
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Special.Rerf.F64

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_pos erf_lt_one)

set_option exponentiation.threshold 2000

private theorem tiny_le (k : ℕ) (hk : k ≤ 1000) {z : ℝ} (hz : 1 / 2 ^ k ≤ z) : 1 / 2 ^ 1000 ≤ z := by
  refine le_trans ?_ hz
  rw [one_div, one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)

private theorem w1_ok : Fin64 (f64w w1) ∧ val (f64w w1) = 1 := by
  have := of_decodes (w := w1) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem big_of {z : ℝ} (h : |z| ≤ 2 ^ 40) : |z| ≤ 2 ^ 1000 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-! ## The quotient -/

/-- The residual `(1 - q·e) - q·d`. -/
private theorem resid (f : Bool) {q e d : Binary64} (fq : Fin64 q) (fe : Fin64 e) (fd : Fin64 d)
    (q0 : 1 / 2 ≤ val q) (q1 : val q ≤ 2 ^ 32) (e0 : 1 / 2 ^ 32 ≤ val e) (e1 : val e ≤ 2)
    (hqe : |val q * val e - 1| ≤ 1 / 2 ^ 52) (hqd : |val q * val d| ≤ 1 / 2 ^ 52) :
    let r := (if f then ExecFloat.Binary.fma (-q) e (f64w w1)
      else (f64w w1 - q * e) - dkP q e (q * e)) - q * d
    Fin64 r ∧ |val r - (1 - val q * val e - val q * val d)| ≤ 1 / 2 ^ 100 := by
  obtain ⟨f1, v1⟩ := w1_ok
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 110 := tiny_le 110 (by norm_num) le_rfl
  obtain ⟨a1, a2⟩ := abs_le.1 hqe
  obtain ⟨fqd, -, eqd⟩ := op_mul fq fd (big_of (hqd.trans (by norm_num)))
  obtain ⟨g1, g2⟩ := abs_le.1 eqd
  -- the first part
  obtain ⟨fz, ez⟩ : Fin64 (if f then ExecFloat.Binary.fma (-q) e (f64w w1)
      else (f64w w1 - q * e) - dkP q e (q * e)) ∧
      |val (if f then ExecFloat.Binary.fma (-q) e (f64w w1)
        else (f64w w1 - q * e) - dkP q e (q * e)) - (1 - val q * val e)| ≤ 1 / 2 ^ 102 := by
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have w : (2 : ℝ) ^ 32 ≤ 2 ^ (500 : ℤ) := by
        rw [show (500 : ℤ) = ((500 : ℕ) : ℤ) by norm_num, zpow_natCast]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      have w' : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 32 := by
        rw [show (1 : ℝ) / 2 ^ 32 = 2 ^ (-32 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have q0' : 0 ≤ val q := by linarith only [q0]
      have e0' : 0 ≤ val e := le_trans (by positivity) e0
      obtain ⟨fp, fpe, vpe⟩ := dkP_spec fq fe
        (by rw [abs_of_nonneg q0']; exact w'.trans (le_trans (by norm_num) q0))
        (by rw [abs_of_nonneg q0']; exact q1.trans w)
        (by rw [abs_of_nonneg e0']; exact w'.trans e0)
        (by rw [abs_of_nonneg e0']; exact e1.trans (le_trans (by norm_num) w))
        (by rw [show (1000 : ℤ) = ((1000 : ℕ) : ℤ) by norm_num, zpow_natCast]
            refine big_of (abs_le.2 ⟨by linarith only [a1, show (1 : ℝ) / 2 ^ 52 ≤ 1 by norm_num], ?_⟩)
            linarith only [a2, show (1 : ℝ) + 1 / 2 ^ 52 ≤ 2 ^ 40 by norm_num])
      obtain ⟨-, -, ep⟩ := op_mul fq fe (big_of (abs_le.2
        ⟨by linarith only [a1, show (1 : ℝ) / 2 ^ 52 ≤ 1 by norm_num],
          by linarith only [a2, show (1 : ℝ) + 1 / 2 ^ 52 ≤ 2 ^ 40 by norm_num]⟩))
      have ap : |val q * val e| ≤ 2 := abs_le.2
        ⟨by linarith only [a1, show (1 : ℝ) / 2 ^ 52 ≤ 1 by norm_num],
          by linarith only [a2, show (1 : ℝ) / 2 ^ 52 ≤ 1 by norm_num]⟩
      obtain ⟨p1, p2⟩ := abs_le.1 ep
      have bd : |val (f64w w1) - val (q * e)| ≤ 3 / 2 ^ 52 := by
        rw [v1, abs_le]
        constructor <;> linarith only [p1, p2, ap, a1, a2, t0]
      obtain ⟨fu, -, eu⟩ := op_sub f1 fp (big_of (bd.trans (by norm_num)))
      obtain ⟨u1, u2⟩ := abs_le.1 eu
      have hz : |val (f64w w1 - q * e) - val (dkP q e (q * e))| ≤ 3 / 2 ^ 52 := by
        obtain ⟨b1, b2⟩ := abs_le.1 bd
        rw [vpe, abs_le]
        rw [v1] at u1 u2 bd
        constructor <;> linarith only [u1, u2, bd, a1, a2, t0]
      obtain ⟨fr, -, er⟩ := op_sub fu fpe (big_of (hz.trans (by norm_num)))
      refine ⟨fr, ?_⟩
      obtain ⟨r1, r2⟩ := abs_le.1 er
      rw [vpe] at r1 r2 hz
      rw [v1] at u1 u2 bd
      rw [abs_le]
      constructor <;> linarith only [r1, r2, u1, u2, hz, bd, t0]
    · simp only [↓reduceIte]
      have hz : |val (-q) * val e + val (f64w w1)| ≤ 1 / 2 ^ 52 := by
        rw [val_neg fq, v1, abs_le]
        constructor <;> linarith only [a1, a2]
      have ff := fma_fin (neg_fin fq) fe f1 ((big_of (hz.trans (by norm_num))).trans big900)
      refine ⟨ff, ?_⟩
      have h := rerr (val (-q) * val e + val (f64w w1))
      rw [← fma_val ff] at h
      rw [val_neg fq, v1] at h hz
      rw [abs_le] at h ⊢
      constructor <;> linarith only [h.1, h.2, hz, t0]
  intro r
  obtain ⟨z1, z2⟩ := abs_le.1 ez
  have hb : |val (if f then ExecFloat.Binary.fma (-q) e (f64w w1)
      else (f64w w1 - q * e) - dkP q e (q * e)) - val (q * d)| ≤ 1 / 2 ^ 50 := by
    obtain ⟨c1, c2⟩ := abs_le.1 hqd
    rw [abs_le]
    constructor <;> linarith only [z1, z2, a1, a2, c1, c2, g1, g2, hqd, t0]
  obtain ⟨fr, -, er⟩ := op_sub fz fqd (big_of (hb.trans (by norm_num)))
  refine ⟨fr, ?_⟩
  obtain ⟨r1, r2⟩ := abs_le.1 er
  rw [abs_le]
  constructor <;> linarith only [r1, r2, hb, z1, z2, g1, g2, hqd, t0]

/-- `q + q·r`, rounded once from a value near `q·(1 + r)`. -/
private theorem last (f : Bool) {q r : Binary64} (fq : Fin64 q) (fr : Fin64 r)
    (q0 : 1 / 2 ≤ val q) (q1 : val q ≤ 2 ^ 32) (hr : |val r| ≤ 1 / 2 ^ 50) :
    ∃ V : ℝ, Fin64 (ma f q r q) ∧ val (ma f q r q) = Model.roundAt fmt V ∧
      |V - val q * (1 + val r)| ≤ 1 / 2 ^ 100 * val q := by
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 110 := tiny_le 110 (by norm_num) le_rfl
  have q0' : 0 ≤ val q := by linarith only [q0]
  have hp : |val q * val r| ≤ 1 / 2 ^ 50 * val q := by
    rw [abs_mul, abs_of_nonneg q0', mul_comm]; exact mul_le_mul_of_nonneg_right hr q0'
  have hs : |val q * val r + val q| ≤ 2 ^ 40 := by
    have := abs_add_le (val q * val r) (val q)
    rw [abs_of_nonneg q0'] at this
    linarith only [this, hp, q1, show (1 : ℝ) / 2 ^ 50 * 2 ^ 32 + 2 ^ 32 ≤ 2 ^ 40 by norm_num]
  cases f
  · obtain ⟨fp, -, ep⟩ := op_mul fq fr (big_of (hp.trans (by
      linarith only [q1, show (1 : ℝ) / 2 ^ 50 * 2 ^ 32 ≤ 2 ^ 40 by norm_num])))
    have hs' : |val (q * r) + val q| ≤ 2 ^ 1000 := by
      have h1 := abs_add_le (val (q * r) - val q * val r) (val q * val r + val q)
      rw [show val (q * r) - val q * val r + (val q * val r + val q) = val (q * r) + val q by ring] at h1
      have h2 : |val q * val r + val q| ≤ 2 ^ 33 := by
        have := abs_add_le (val q * val r) (val q)
        rw [abs_of_nonneg q0'] at this
        linarith only [this, hp, q1, show (1 : ℝ) / 2 ^ 50 * 2 ^ 32 + 2 ^ 32 ≤ 2 ^ 33 by norm_num]
      refine big_of ?_
      linarith only [h1, h2, ep, hp, q1, t0,
        show (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 50 * 2 ^ 32) + 1 / 2 ^ 110 + 2 ^ 33 ≤ 2 ^ 40 by norm_num]
    obtain ⟨fy, vy, -⟩ := op_add fp fq hs'
    refine ⟨_, fy, vy, ?_⟩
    rw [show val (q * r) + val q - val q * (1 + val r) = val (q * r) - val q * val r by ring]
    linarith only [ep, hp, q0, t0]
  · have fy := fma_fin fq fr fq ((big_of hs).trans big900)
    refine ⟨_, fy, fma_val fy, ?_⟩
    rw [show val q * val r + val q - val q * (1 + val r) = 0 by ring, abs_zero]
    positivity

/-- **The kernel** is the rounding of a value near `1/(s + l)`. -/
theorem rcK_ok (f : Bool) {s l : Binary64} (fs : Fin64 s) (fl : Fin64 l)
    (h0 : 1 / 2 ^ 31 ≤ val s + val l) (h1 : val s + val l ≤ 5 / 4)
    (hl : |val l| ≤ (val s + val l) / 6) :
    ∃ V : ℝ, Fin64 (rcK f s l) ∧ val (rcK f s l) = Model.roundAt fmt V ∧
      |V - 1 / (val s + val l)| ≤ 1 / 2 ^ 90 * (1 / (val s + val l)) := by
  obtain ⟨f1, v1⟩ := w1_ok
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 := tiny_le 150 (by norm_num) le_rfl
  have hS0 : 0 < val s + val l := lt_of_lt_of_le (by positivity) h0
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  obtain ⟨fe, -, ee⟩ := op_add fs fl (big_of (by
    rw [abs_of_pos hS0]; exact h1.trans (by norm_num)))
  rw [abs_of_pos hS0] at ee
  -- the error of the sum
  obtain ⟨e1, e2⟩ := abs_le.1 ee
  obtain ⟨fw, vw⟩ := sub_sterb fs fe (by linarith only [e1, l1, l2, t0, h0, hS0]) (by linarith only [e2, l1, l2, t0, h0, hS0])
    (by linarith only [l1, h1, show (2 : ℝ) ≤ 2 ^ 62 by norm_num])
  have hD : |val (s - (s + l)) + val l| ≤ 9 / 8 * (1 / 2 ^ 53) * (val s + val l) := by
    rw [vw, abs_le]; constructor <;> linarith only [e1, e2, t0, h0]
  obtain ⟨fd, -, ed⟩ := op_add fw fl (big_of (hD.trans (by
    linarith only [h1, show 9 / 8 * ((1 : ℝ) / 2 ^ 53) * (5 / 4) ≤ 2 ^ 40 by norm_num])))
  obtain ⟨d1, d2⟩ := abs_le.1 ed
  obtain ⟨D1, D2⟩ := abs_le.1 hD
  have hDd : |val (s - (s + l) + l) - (val s + val l - val (s + l))| ≤ 1 / 2 ^ 100 * (val s + val l) := by
    rw [vw] at d1 d2 hD
    rw [abs_le]; constructor <;> linarith only [d1, d2, hD, t0, h0]
  have hDa : |val (s - (s + l) + l)| ≤ 5 / 4 * (1 / 2 ^ 53) * (val s + val l) := by
    rw [abs_le]; constructor <;> linarith only [d1, d2, D1, D2, hD, t0, h0]
  -- the quotient
  have he0 : 0 < val (s + l) := by linarith only [e1, t0, h0, hS0]
  have he1 : 1 / 2 ^ 32 ≤ val (s + l) := by linarith only [e1, t0, h0]
  have he2 : val (s + l) ≤ 3 / 2 := by linarith only [e2, t0, h1]
  have hq2 : 1 / val (s + l) ≤ 2 ^ 32 := by
    rw [div_le_iff₀ he0]; linarith only [he1]
  have hq1 : 2 / 3 ≤ 1 / val (s + l) := by
    rw [le_div_iff₀ he0]; linarith only [he2]
  have hab : |val (f64w w1) / val (s + l)| ≤ 2 ^ 40 := by
    rw [v1, abs_of_pos (one_div_pos.2 he0)]; exact hq2.trans (by norm_num)
  have fq := div_fin f1 fe he0.ne' ((big_of hab).trans big900)
  have vq := div_val fe fq
  have eq := rerr (val (f64w w1) / val (s + l))
  rw [← vq, v1, abs_of_pos (one_div_pos.2 he0)] at eq
  set q := f64w w1 / (s + l) with hqd
  obtain ⟨q1, q2⟩ := abs_le.1 eq
  have q0 : 1 / 2 ≤ val q := by linarith only [q1, hq1, t0]
  have q3 : val q ≤ 2 ^ 32 := by
    have h := Model.roundAt_mono fmt (show val (f64w w1) / val (s + l) ≤ 2 ^ 32 by rw [v1]; exact hq2)
    rw [← vq, roundAt_of_onGrid (by simpa using onGrid_of_int 1 32 (by norm_num) (by norm_num))] at h
    exact h
  have hqe : |val q * val (s + l) - 1| ≤ 1 / 2 ^ 52 := by
    rw [show val q * val (s + l) - 1 = (val q - 1 / val (s + l)) * val (s + l) by field_simp, abs_mul,
      abs_of_pos he0]
    have h2 := mul_le_mul_of_nonneg_right eq he0.le
    rw [show (1 / 2 ^ 53 * (1 / val (s + l)) + 1 / 2 ^ 1000) * val (s + l) =
      1 / 2 ^ 53 + 1 / 2 ^ 1000 * val (s + l) by field_simp] at h2
    have h3 := mul_le_mul_of_nonneg_left he2 (show (0 : ℝ) ≤ 1 / 2 ^ 1000 by positivity)
    linarith only [h2, h3, t0]
  have hqpos : 0 < val q := by linarith only [q0]
  have hqd : |val q * val (s - (s + l) + l)| ≤ 1 / 2 ^ 52 := by
    rw [abs_mul, abs_of_pos hqpos]
    have h2 := mul_le_mul_of_nonneg_left hDa hqpos.le
    have h3 := mul_le_mul_of_nonneg_left (show val s + val l ≤ 9 / 8 * val (s + l) by
      linarith only [e1, t0, h0, hS0]) hqpos.le
    linarith only [h2, h3, (abs_le.1 hqe).2]
  obtain ⟨fr, er⟩ := resid f fq fe fd q0 q3 he1 (by linarith only [he2]) hqe hqd
  obtain ⟨k1, k2, k3⟩ := recip_step (S := val s + val l) hS0
    (show |val (s + l) - (val s + val l)| ≤ 1 / 2 ^ 52 * (val s + val l) by linarith only [ee, t0, h0])
    hDd hqpos hqe er
  obtain ⟨V, fy, vy, hV⟩ := last f fq fr q0 q3 k1
  refine ⟨V, fy, vy, ?_⟩
  have h3 := abs_sub_le V (val q * (1 + val ((if f then ExecFloat.Binary.fma (-q) (s + l) (f64w w1)
      else (f64w w1 - q * (s + l)) - dkP q (s + l) (q * (s + l))) - q * (s - (s + l) + l)))) (1 / (val s + val l))
  linarith only [h3, hV, k2, k3, one_div_pos.2 hS0]

/-! ## The two ranges -/

/-- `1/erf a` on the rows. -/
private theorem rows (f : Bool) {k : Binary64 × Binary64} {wc : ℕ} {a : ℝ} (ha : 0 < a)
    (hlo : 1 / 2 ^ 30 ≤ erf a) (h : RowVal k wc (erf a)) :
    Fin64 (rcK f k.1 k.2) ∧ |val (rcK f k.1 k.2) - rerf a| ≤ ulp (rerf a) := by
  obtain ⟨E, L, lo, fs, fl, fc, hE, h0, hl, hf, hL, hL8, hE2, hc1, hc2, he, -⟩ := h
  have hF := erf_pos ha
  have hF1 := erf_lt_one a
  rw [abs_of_pos hF] at hl
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  have l0 : 0 < lo := lt_of_lt_of_le (by positivity) h0
  have hE3 : E ≤ 1 / 2 ^ 56 * lo := by
    have h1 := mul_nonneg hE0 (sub_nonneg.2 (show 1 ≤ val (f64w wc) by
      linarith only [hc1, show (0 : ℝ) < 1 / 2 ^ 30 by positivity]))
    have h2 := mul_le_mul_of_nonneg_right hc2 l0.le
    -- `2^54·1001/1000·E·c < (c - 1)·lo`, and `(c - 1)/c ≤ 1/7`
    have h3 : 0 < val (f64w wc) := lt_of_lt_of_le (by norm_num) hc1
    have h4 : (val (f64w wc) - 1) * lo ≤ val (f64w wc) * (1 / 7 * lo) := by
      linarith only [h2]
    have h5 : 2 ^ 54 * (1001 / 1000 * E) < 1 / 7 * lo := by
      have := lt_of_lt_of_le he h4
      rw [mul_comm] at this
      exact lt_of_mul_lt_mul_left this h3.le
    linarith only [h5, l0]
  have hS : |val k.1 + val k.2 - erf a| ≤ 1 / 2 ^ 56 * erf a := by
    linarith only [hE, hE3, hl]
  obtain ⟨S1, S2⟩ := abs_le.1 hS
  obtain ⟨V, fy, vy, hV⟩ := rcK_ok f fs fl (by linarith only [S1, hlo, hF,
      h0, hl])
    (by linarith only [S2, hF1]) (by linarith only [hL, hL8, hl, S1, hF])
  refine ⟨fy, ?_⟩
  rw [vy]
  obtain ⟨p0, p1⟩ := recip_near hF (by positivity) (by norm_num) hS
  have hR := one_div_pos.2 hF
  unfold rerf
  refine Mathri.F64.faithful ?_
  have hu := ulp_ge (1 / erf a)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos hR] at hu
  have h1 := abs_sub_le V (1 / (val k.1 + val k.2)) (1 / erf a)
  have h2 := (abs_le.1 p1).2
  have h3 : 1 / (val k.1 + val k.2) ≤ 2 * (1 / erf a) := by linarith only [h2, hR]
  linarith only [h1, hV, p1, h3, hu, hR]

/-- A magnitude's result with the sign of `x`. -/
theorem sgn_close {x y : Binary64} (hx : Fin64 x) (h : Close64 y (rerf |val x|) 0)
    (h0 : 0 < |val x|) : Close64 (a64Sgn y x) (rerf (val x)) 0 := by
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  have hp := rerf_pos h0
  rw [sp64_sgn]
  split_ifs with hs
  · rw [abs_of_nonneg (s1 hs)] at h; exact h
  · have e : val x = -|val x| := by rw [abs_of_nonpos (s2 (by omega)), neg_neg]
    rw [e, rerf_neg]
    rcases h with ⟨fy, h⟩ | ⟨hy, h⟩
    · refine Or.inl ⟨neg_fin fy, ?_⟩
      rw [val_neg fy, ulp_neg, show -val y - -rerf |val x| = -(val y - rerf |val x|) by ring, abs_neg]
      exact h
    · refine Or.inr ⟨?_, by rw [ulp_neg, abs_neg]; exact h⟩
      rw [hy]; unfold infOf64
      rw [ite_eq_right (not_lt.2 hp.le), ite_eq_left (neg_lt_zero.2 hp)]
      decide +kernel

/-- `(c/(a·2^64))·2^64`, up to an ulp of a value near `c/a`. -/
private theorem quot {a c s : Binary64} (fa : Fin64 a) (fc : Fin64 c) (fs : Fin64 s)
    (hs : val s = 2 ^ (64 : ℤ)) (c0 : 1 / 2 ≤ val c) (c1 : val c ≤ 1) (a0 : 0 < val a)
    (a1 : val a ≤ 1 / 2 ^ 30) {R : ℝ} (hR : 0 < R)
    (h : |val c / val a - R| ≤ 7 / 8 * (1 / 2 ^ 54) * R) : Close64 (c / (a * s) * s) R 0 := by
  have eS : (2 : ℝ) ^ (64 : ℤ) = 18446744073709551616 := by norm_num
  -- `a·2^64` is exact and not small
  have aLo : (2 : ℝ) ^ (-1074 : ℤ) ≤ val a := by
    obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fa
    have hm0 : 0 < m := by
      by_contra hc
      have h1 : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hc
      have := mul_nonneg (neg_nonneg.2 h1) (two_zpow_pos e).le
      rw [hv] at a0; linarith only [this, a0]
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    rw [hv]
    have h2 := mul_le_mul_of_nonneg_right h1 (two_zpow_pos e).le
    rw [one_mul] at h2
    exact (zpow_le_zpow_right₀ (by norm_num) he).trans h2
  have hg : OnGrid (val a * val s) := by
    obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fa
    exact ⟨m, e + 64, by rw [hv, hs, zpow_add₀ (by norm_num)]; ring, hm, by omega⟩
  have hb1 : val a * val s ≤ 2 ^ (34 : ℤ) := by
    rw [hs]; have := mul_le_mul_of_nonneg_right a1 (two_zpow_pos 64).le
    refine this.trans (le_of_eq (by norm_num))
  have hb0 : (2 : ℝ) ^ (-1010 : ℤ) ≤ val a * val s := by
    rw [hs]; have := mul_le_mul_of_nonneg_right aLo (two_zpow_pos 64).le
    rwa [← zpow_add₀ (by norm_num), show (-1074 : ℤ) + 64 = -1010 by norm_num] at this
  have bp : 0 < val a * val s := (two_zpow_pos _).trans_le hb0
  have fb : Fin64 (a * s) := mul_fin fa fs (by
    rw [abs_of_pos bp]; exact hb1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have vb : val (a * s) = val a * val s := by rw [mul_val fb, roundAt_of_onGrid hg]
  have b0 : 0 < val (a * s) := vb ▸ bp
  have c0' : 0 < val c := by linarith only [c0]
  -- the quotient
  have hq1 : val c / val (a * s) ≤ 2 ^ (1010 : ℤ) := by
    rw [div_le_iff₀ b0, vb]
    have := mul_le_mul_of_nonneg_left hb0 (two_zpow_pos 1010).le
    rw [← zpow_add₀ (by norm_num), show (1010 : ℤ) + -1010 = 0 by norm_num, zpow_zero] at this
    linarith only [this, c1]
  have hq0 : (2 : ℝ) ^ (-35 : ℤ) ≤ val c / val (a * s) := by
    rw [le_div_iff₀ b0, vb]
    have := mul_le_mul_of_nonneg_left hb1 (two_zpow_pos (-35)).le
    rw [← zpow_add₀ (by norm_num)] at this
    refine this.trans (le_trans (by norm_num) c0)
  have qp : 0 < val c / val (a * s) := (two_zpow_pos _).trans_le hq0
  have fq := div_fin fc fb b0.ne' (by
    rw [abs_of_pos qp]; exact hq1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have vq := div_val fb fq
  -- scaled back
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-35 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have eV : val c / val (a * s) * 2 ^ (64 : ℤ) = val c / val a := by
    rw [vb, hs]; have := (two_zpow_pos (64 : ℤ)).ne'; field_simp
  have hV : val (c / (a * s)) * val s = Model.roundAt fmt (val c / val a) := by
    rw [vq, hs, ← roundAt_mul_two_zpow 64 (by rw [abs_of_pos qp]; exact hn.trans hq0) (by
      rw [abs_of_pos (mul_pos qp (two_zpow_pos _))]
      refine hn.trans (hq0.trans ?_)
      rw [eS]; linarith only [qp]), eV]
  have hf := Mathri.F64.faithful (z := val c / val a) (s := R) (by
    have hu := ulp_ge R
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos hR] at hu
    linarith only [h, hu, hR])
  have hpos : 0 < val (c / (a * s)) * val s := by
    rw [vq, hs]
    refine mul_pos (lt_of_lt_of_le (two_zpow_pos (-35)) ?_) (two_zpow_pos _)
    exact rn_ge (by simpa using onGrid_of_int 1 (-35) (by norm_num) (by norm_num)) hq0
  rcases mul_ovf fq fs hpos with ⟨fy, vy⟩ | ⟨hy, hb⟩
  · refine Or.inl ⟨fy, ?_⟩
    rw [vy, hV, roundAt_of_onGrid (onGrid_roundAt _), zpow_zero, one_mul]
    exact hf
  · refine Or.inr ⟨?_, ?_⟩
    · rw [hy]; unfold infOf64; rw [ite_eq_right (not_lt.2 hR.le)]
    · rw [hV, posMax_eq] at hb
      rw [zpow_zero, one_mul, abs_of_pos hR, max64_def]
      have h2 := (abs_le.1 hf).2
      refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_lt_of_le hb (by linarith only [h2]))
      rw [show (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ 971 by rw [← pow_add],
        show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast]
      generalize (2 : ℝ) ^ 971 = T
      ring

private theorem wC_ok : Fin64 (f64w wC) ∧ val (f64w wC) = 7982422502469483 / 2 ^ 53 := by
  have := of_decodes (w := wC) (q := 7982422502469483 / 2 ^ 53) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wS_ok : Fin64 (f64w wS) ∧ val (f64w wS) = 2 ^ (64 : ℤ) := by
  have := of_decodes (w := wS) (q := 2 ^ 64) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `1/erf |x|` where the rows end. -/
private theorem tail_ok {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (hr : ¬ (absW x - BitVec.ofNat 64 erLo).toNat < erN) : Close64 (rcTail (absW x)) (rerf |val x|) 0 := by
  have hp := abs_pos.2 h0
  have hw := sp64_absW x
  have hf := sp64_fin_lt hx
  unfold rcTail
  by_cases h : (absW x - BitVec.ofNat 64 erLo).toNat < 0x7ff0000000000001 - erLo
  · simp only [h, ↓reduceIte]
    obtain ⟨f1, v1⟩ := w1_ok
    have ha : 95 / 16 ≤ |val x| := by
      have := word_ge hx (c := 0x4017e00000000000) (by norm_num) (by
        rw [BitVec.toNat_sub, hw, BitVec.toNat_ofNat] at hr h
        unfold erLo erN at *; omega)
      refine le_trans ?_ this
      unfold wordAbs; norm_num
    obtain ⟨b1, b2⟩ := rerf_large ha
    refine Or.inl ⟨f1, ?_⟩
    have hu := ulp_ge (rerf |val x|)
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos (by linarith only [b1])] at hu
    rw [v1, zpow_zero, one_mul, abs_le]
    constructor <;> linarith only [b1, b2, hu]
  · simp only [h, ↓reduceIte]
    have ha : |val x| ≤ 1 / 2 ^ 30 := by
      rw [BitVec.toNat_sub, hw, BitVec.toNat_ofNat] at h
      have := ((word_cmp hx (c := erLo) (by unfold erLo; norm_num)).1 (by unfold erLo at *; omega)).le
      exact this.trans (le_of_eq (by unfold wordAbs erLo; norm_num))
    obtain ⟨fc, vc⟩ := wC_ok
    obtain ⟨fs, vs⟩ := wS_ok
    have ea : f64w (absW x).toNat = ExecFloat.Binary.abs x := Mathri.F64.absW_eq x
    rw [ea]
    have va := val_abs hx
    refine quot (abs_fin hx) fc fs vs (by rw [vc]; norm_num) (by rw [vc]; norm_num)
      (by rw [va]; exact hp) (by rw [va]; exact ha) (rerf_pos hp) ?_
    rw [va]
    exact rerf_small hp ha vc

/-- `erf` does not fall below `2^-30` on the rows. -/
theorem erf_low {a : ℝ} (h : 1 / 2 ^ 30 ≤ a) : 1 / 2 ^ 30 ≤ erf a := by
  have h1 := rerf_small (a := 1 / 2 ^ 30) (by positivity) le_rfl rfl
  have h2 := FloatLib.Numerics.strictMono_erf.monotone h
  have hF := erf_pos (show (0 : ℝ) < 1 / 2 ^ 30 by positivity)
  have h3 : rerf (1 / 2 ^ 30) ≤ 2 ^ 30 := by
    have := rerf_pos (show (0 : ℝ) < 1 / 2 ^ 30 by positivity)
    linarith only [(abs_le.1 h1).1, this,
      show (7982422502469483 : ℝ) / 2 ^ 53 / (1 / 2 ^ 30) ≤ 2 ^ 30 * (1 - 7 / 8 * (1 / 2 ^ 54)) by norm_num]
  unfold rerf at h3
  rw [div_le_iff₀ hF] at h3
  linarith only [h2, h3]

/-- **Every finite nonzero input.** -/
theorem rerfF_fin (f : Bool) {T : List (BitVec 64)} (hT : ErfRowOK T) {x : Binary64} (hx : Fin64 x)
    (h0 : val x ≠ 0) : Close64 (rerfF f T x) (rerf (val x)) 0 := by
  have hp := abs_pos.2 h0
  unfold rerfF
  by_cases hr : (absW x - BitVec.ofNat 64 erLo).toNat < erN
  · rw [ite_eq_left hr]
    obtain ⟨-, -, hv⟩ := erfRow_val f hT hr
    obtain ⟨-, -, -, a0, -⟩ := row_range (lo := erLo) (hi := 0x4017e00000000000)
      (by unfold erLo; norm_num) (by unfold erLo; norm_num) (by norm_num) hr
    have hl := erf_low (le_trans (le_of_eq (by unfold wordAbs erLo; norm_num)) a0)
    obtain ⟨fy, hy⟩ := rows f hp hl hv
    exact sgn_close hx (Or.inl ⟨fy, by rw [zpow_zero, one_mul]; exact hy⟩) hp
  · rw [ite_eq_right hr]
    exact sgn_close hx (tail_ok hx h0 hr) hp

/-! ## The ends -/

private theorem nan_div64 {y : Binary64} (h : ExecFloat.Binary.isNaN y = true) (x : Binary64) :
    ExecFloat.Binary.isNaN (x / y) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hDiv]
  exact Model.isNaN_div_of_isNaN (Or.inr h) _

private theorem ends (f : Bool) (T : List (BitVec 64)) : Ends64 (rerfF f T) := by
  have ho : ∀ w : ℕ, ¬ (absW (f64w w) - BitVec.ofNat 64 erLo).toNat < erN →
      rerfF f T (f64w w) = a64Sgn (rcTail (absW (f64w w))) (f64w w) := fun w h => ite_eq_right h
  refine ⟨fun x hx => ?_, (ho _ (by decide +kernel)).trans (by decide +kernel),
    (ho _ (by decide +kernel)).trans (by decide +kernel),
    (ho _ (by decide +kernel)).trans (by decide +kernel),
    (ho _ (by decide +kernel)).trans (by decide +kernel)⟩
  have h := sp64_nan_word hx
  have hw := sp64_absW x
  have h3 := ExecFloat.Binary.toNatBits x |>.mod_lt (show 0 < 2 ^ 63 by norm_num)
  have h1 : ¬ (absW x - BitVec.ofNat 64 erLo).toNat < 0x7ff0000000000001 - erLo := by
    rw [BitVec.toNat_sub, hw, BitVec.toNat_ofNat]; unfold erLo; omega
  unfold rerfF
  rw [ite_eq_right (fun h => h1 (h.trans (by unfold erN erLo; norm_num)))]
  have hn : ExecFloat.Binary.isNaN (rcTail (absW x)) = true := by
    unfold rcTail
    simp only [h1, ↓reduceIte]
    exact nan_mul64 (nan_div64 (nan_mul64 (absW_nan hx) _) _) _
  rw [sp64_sgn]
  split_ifs
  · exact hn
  · unfold ExecFloat.Binary.isNaN at *
    rw [ExecFloat.Binary.toModel_neg, Model.isNaN_neg]; exact hn

/-- **The program is faithful.** -/
theorem rerfFn_spec (f : Bool) {T : List (BitVec 64)} (hT : ErfRowOK T) (name : String) :
    Spec64 (rerfFn f T name).run 0 := by
  rw [show (rerfFn f T name).run = rerfF f T from funext (rerfFn_run f T name)]
  exact ⟨fun x hx h0 => rerfF_fin f hT hx h0, ends f T⟩

end Mathri.Special.Rerf.F64
