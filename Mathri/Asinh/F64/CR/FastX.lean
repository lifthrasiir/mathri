/-
The argument of the fast path of the binary64 correctly rounded `asinh`: `X + T ≈ a + √(1 + a²)` for
`a = |x|`, `2^-26 ≤ a < 2^1000` (`asX_spec`):

    a < 2^25:  p  = a·a,  pl = fma(a, a, -p)
               sh = 1 + p,  sl = (p - (sh - 1)) + pl       sh + (p - (sh - 1)) = 1 + p exactly
               r + rl = √(sh + sl)                         Mathri.Asinh.F64.CR.FastSqrt
               X  = r + a,  T = (a - (X - r)) + rl
    else:      X  = a + a,  T = 0.5/a
-/
module

public import Mathri.Asinh.F64.CR.FastSqrt
public import Mathri.Asinh.F64.CR.FastSum
public import Mathri.Log.F64.CR.FastDDFn
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^25`. -/
def wP25 : Nat := 0x4180000000000000

/-- `sh + sl ≈ 1 + a²`. -/
def asSq (a : Binary64) : Binary64 × Binary64 :=
  ((lfOnePlus (a * a)).1, (lfOnePlus (a * a)).2 + ExecFloat.Binary.fma a a (-(a * a)))

/-- `(X, T)`. -/
def asX (a : Binary64) : Binary64 × Binary64 :=
  if a < d64 wP25 then
    let s := asSq a
    let r := fsR s.1
    (r + a, a - ((r + a) - r) + fsRl s.1 s.2)
  else (a + a, d64 wHalf64 / a)

private theorem asSq_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a)
    (h1 : val a ≤ 2 ^ 25) :
    Fin64 (asSq a).1 ∧ Fin64 (asSq a).2 ∧
      |val (asSq a).1 - (1 + val a * val a)| ≤ 202 / 100 / 2 ^ 53 * (1 + val a * val a) ∧
      |val (asSq a).1 + val (asSq a).2 - (1 + val a * val a)| ≤ 1 / 2 ^ 102 * (1 + val a * val a) := by
  set A := val a with hA
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) h0
  have hAA1 : 1 / 2 ^ 52 ≤ A * A := by
    have := mul_le_mul h0 h0 (by norm_num) hA0.le; linarith only [this]
  have hAA2 : A * A ≤ 2 ^ 50 := by
    have := mul_le_mul h1 h1 hA0.le (by norm_num); linarith only [this]
  obtain ⟨fp, vp⟩ := mul_ok fa fa (by
    rw [abs_of_nonneg (by linarith only [hAA1] : 0 ≤ val a * val a)]; linarith only [hAA2])
  have ep := rn_err (val a * val a)
  rw [← vp, abs_of_nonneg (by linarith only [hAA1] : 0 ≤ val a * val a), ← hA] at ep
  obtain ⟨p1, p2⟩ := abs_le.1 ep
  set p := a * a
  have hp0 : 0 ≤ val p := by linarith only [p1, hAA1]
  -- `pl`, exact
  have hAE : (2 : ℝ) ^ (-26 : ℤ) ≤ |val a| := by
    rw [← hA, abs_of_pos hA0]; exact le_of_eq_of_le (by norm_num) h0
  have g := onGrid_neg (mul_err_onGrid (onGrid_val fa) (onGrid_val fa) hAE hAE (by norm_num))
  rw [← vp, neg_sub] at g
  have fnp := neg_fin fp
  have epl : val a * val a + val (-p) = val a * val a - val p := by rw [val_neg fp]; ring
  have fpl : Fin64 (ExecFloat.Binary.fma a a (-p)) := fma_fin fa fa fnp (big64 (by
    rw [epl, ← hA, abs_sub_comm]; linarith only [ep, hAA2]))
  have vpl : val (ExecFloat.Binary.fma a a (-p)) = A * A - val p := by
    rw [fma_exact fpl (by rw [epl]; exact g), epl]
  -- `sh`, `sl`
  obtain ⟨fh, fl0, vh, hsum⟩ := lfOnePlus_spec fp (by
    rw [abs_of_nonneg hp0]; linarith only [p2, hAA2]) (by
    rw [abs_of_nonneg hp0]; exact le_trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 53) (by linarith only [p1, hAA1]))
  have eh := rn_err (1 + val p)
  rw [← vh, abs_of_nonneg (by linarith only [hp0] : 0 ≤ 1 + val p)] at eh
  have hd : |val (lfOnePlus p).1 - (1 + A * A)| ≤ 202 / 100 / 2 ^ 53 * (1 + A * A) := by
    have := abs_add_le (val (lfOnePlus p).1 - (1 + val p)) (val p - A * A)
    rw [show val (lfOnePlus p).1 - (1 + val p) + (val p - A * A) = val (lfOnePlus p).1 - (1 + A * A) by
      ring] at this
    linarith only [this, eh, ep, p2, hAA1]
  have es : val (lfOnePlus p).2 + val (ExecFloat.Binary.fma a a (-p)) =
      -(val (lfOnePlus p).1 - (1 + A * A)) := by rw [vpl]; linarith only [hsum]
  obtain ⟨fl, vl⟩ := add_ok fl0 fpl (by rw [es, abs_neg]; linarith only [hd, hAA2])
  have el := rn_err (val (lfOnePlus p).2 + val (ExecFloat.Binary.fma a a (-p)))
  rw [← vl, es, abs_neg] at el
  refine ⟨fh, fl, hd, ?_⟩
  show |val (lfOnePlus p).1 + val ((lfOnePlus p).2 + ExecFloat.Binary.fma a a (-p)) - (1 + A * A)| ≤ _
  rw [show val (lfOnePlus p).1 + val ((lfOnePlus p).2 + ExecFloat.Binary.fma a a (-p)) - (1 + A * A) =
    val ((lfOnePlus p).2 + ExecFloat.Binary.fma a a (-p)) - -(val (lfOnePlus p).1 - (1 + A * A)) by ring]
  linarith only [el, hd, hAA1]

/-- `2A + 1/(2A)` against `A + √(1 + A²)`, for a large `A`. -/
private theorem as_big {A t : ℝ} (hA : 2 ^ 25 ≤ A)
    (ht : |t - 1 / 2 / A| ≤ |1 / 2 / A| / 2 ^ 53 + 1 / 2 ^ 200) :
    |A + A + t - (A + √(1 + A * A))| ≤ (A + √(1 + A * A)) / 2 ^ 99 := by
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA
  set q := √(1 + A * A)
  have hqq : q * q = 1 + A * A := Real.mul_self_sqrt (by linarith only [mul_self_nonneg A])
  have hAq : A ≤ q := Real.le_sqrt_of_sq_le (by linarith only [sq A])
  have hw := fs_inv hA
  set w := 1 / 2 / A
  have hwA : w * A = 1 / 2 := by simp only [w]; field_simp
  have hw0 : 0 < w := by positivity
  -- `δ = q - A`, `δ·(q + A) = 1`
  have hδ0 : 0 ≤ q - A := by linarith only [hAq]
  have hδ : (q - A) * (q + A) = 1 := by linarith only [hqq]
  have hδw : q - A ≤ w := by
    have h1 := mul_le_mul_of_nonneg_left (show A + A ≤ q + A by linarith only [hAq]) hδ0
    have h2 : (q - A) * A ≤ w * A := by linarith only [h1, hδ, hwA]
    exact le_of_mul_le_mul_right h2 hA0
  have e : w - (q - A) = w * ((q - A) * (q - A)) := by
    have : w = w * ((q - A) * (q + A)) := by rw [hδ, mul_one]
    calc w - (q - A) = w * ((q - A) * (q + A)) - 2 * (w * A) * (q - A) := by rw [hδ, hwA]; ring
      _ = _ := by ring
  have h3 : w * ((q - A) * (q - A)) ≤ 1 / 2 ^ 78 := by
    have m1 := mul_le_mul (hδw.trans hw) (hδw.trans hw) hδ0 (by norm_num)
    have m2 := mul_le_mul hw m1 (mul_self_nonneg _) (by norm_num)
    linarith only [m2]
  have h4 : 0 ≤ w * ((q - A) * (q - A)) := mul_nonneg hw0.le (mul_self_nonneg _)
  rw [abs_of_pos hw0] at ht
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  rw [show A + A + t - (A + q) = (t - w) + (w - (q - A)) by ring, e, abs_le]
  constructor <;> linarith only [t1, t2, h3, h4, hw, hA, hAq]

/-- **The argument.** -/
theorem asX_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a)
    (h1 : val a ≤ 2 ^ (1000 : ℤ)) : FsArg (asX a).1 (asX a).2 (val a + √(1 + val a * val a)) := by
  obtain ⟨f25, v25⟩ := of_decodes (w := wP25) (q := 2 ^ 25) (by decide +kernel)
  push_cast at v25
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hS0 : 0 ≤ 1 + val a * val a := by linarith only [mul_self_nonneg (val a)]
  set q := √(1 + val a * val a) with hqd
  have hqq : q * q = 1 + val a * val a := Real.mul_self_sqrt hS0
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by linarith only [mul_self_nonneg (val a)])
  unfold asX
  by_cases hc : a < d64 wP25
  · simp only [hc, ↓reduceIte]
    have h25 := (lt_iff fa f25).1 hc
    rw [v25] at h25
    obtain ⟨fh, fl, hh, hl⟩ := asSq_spec fa h0 h25.le
    have hqA : q ≤ 1 + val a := by
      rw [hqd, Real.sqrt_le_left (by linarith only [hA0])]
      linarith only [hA0]
    have hAq : val a ≤ q := by
      rw [hqd]; exact Real.le_sqrt_of_sq_le (by linarith only [sq (val a)])
    rw [← hqq] at hh hl
    obtain ⟨fr, frl, vr, e1, e2, e3⟩ := fsSqrt_spec fh fl (q := q) (by linarith only [hq1])
      (by linarith only [hqA, h25]) hh hl
    have hra : val a ≤ val (fsR (asSq a).1) := by
      rw [vr]
      refine rn_ge (onGrid_val fa) (Real.le_sqrt_of_sq_le ?_)
      have h2 := mul_le_mul h25.le h25.le hA0.le (by norm_num)
      linarith only [sq (val a), (abs_le.1 hh).1, hqq, h2]
    refine fsSum_spec fr fa frl hA0.le hra (by linarith only [hA0, hq1])
      (by linarith only [hqA, h25]) ?_ ?_
    · rw [show val (fsR (asSq a).1) + val a + val (fsRl (asSq a).1 (asSq a).2) - (val a + q) =
        val (fsR (asSq a).1) + val (fsRl (asSq a).1 (asSq a).2) - q by ring]
      linarith only [e2, hA0]
    · linarith only [e3, hA0]
  · simp only [hc, ↓reduceIte]
    have h25 : 2 ^ 25 ≤ val a := by
      by_contra h; push Not at h; exact hc ((lt_iff fa f25).2 (by rw [v25]; exact h))
    have ha2 : |val a + val a| ≤ 2 ^ (1001 : ℤ) := by
      rw [abs_of_pos (by linarith only [hA0]), show (1001 : ℤ) = 1000 + 1 by norm_num,
        zpow_add_one₀ (by norm_num)]
      linarith only [h1]
    have fX : Fin64 (a + a) := add_fin fa fa (ha2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have vX : val (a + a) = val a + val a :=
      add_exact fX (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fa))
    obtain ⟨f5, v5⟩ := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
    push_cast at v5
    have hw := fs_inv h25
    have hw0 : 0 < 1 / 2 / val a := by positivity
    obtain ⟨fT, vT⟩ := div_ok f5 fa hA0.ne' (by
      rw [v5, abs_of_pos hw0]; linarith only [hw])
    rw [v5] at vT
    have eT := rn_err (1 / 2 / val a)
    rw [← vT] at eT
    refine ⟨fX, fT, by rw [vX]; linarith only [h25], ?_, ?_, by rw [vX]; exact as_big h25 eT⟩
    · rw [vX]
      exact ((le_abs_self _).trans ha2).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    · have h2 := abs_sub_abs_le_abs_sub (val (d64 wHalf64 / a)) (1 / 2 / val a)
      rw [abs_of_pos hw0] at h2 eT
      rw [vX]; linarith only [h2, eT, hw, h25]

end Mathri.Asinh
