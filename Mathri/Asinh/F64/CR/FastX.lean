/-
The argument of the fast path of the binary64 correctly rounded `asinh`: `X + T ≈ a + √(1 + a²)` for
`a = |x|`, `2^-26 ≤ a < 2^1022` (`asX_spec`):

    a < 2^25:  sh = fma(a, a, 1),  sl = fma(a, a, 1 - sh)  1 - sh exact
               r = √sh,  n = fma(-r, r, sh) + sl           r + n·(0.5/r) ≈ √(sh + sl), FastSqrt
    else:      r = a,  n = 1
    X = r + a,  T = fma(n, 0.5/r, a - (X - r))             X = 2a and T = 0.5/a for a large a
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
  (ExecFloat.Binary.fma a a (d64 wOne64),
    ExecFloat.Binary.fma a a (d64 wOne64 - ExecFloat.Binary.fma a a (d64 wOne64)))

/-- `(r, n)`: `√(1 + a²) ≈ r + n·(0.5/r)`. -/
def asRN (a : Binary64) : Binary64 × Binary64 :=
  if a < d64 wP25 then (fsR (asSq a).1, fsN (asSq a).1 (asSq a).2) else (a, d64 wOne64)

/-- `(X, T)`, below `2^50`. -/
def asXM (a : Binary64) : Binary64 × Binary64 :=
  ((asRN a).1 + a, ExecFloat.Binary.fma (asRN a).2 (d64 wHalfFs / (asRN a).1)
    (a - (((asRN a).1 + a) - (asRN a).1)))

/-- `(X, T)`. -/
def asX (a : Binary64) : Binary64 × Binary64 :=
  if a < d64 wP50 then asXM a else (a + a, d64 wZero64)

/-- `x - 1` is a binary64 for `1 ≤ x < 2^53`. -/
theorem sub_one_grid {v : ℝ} (hg : OnGrid v) (h1 : 1 ≤ v) (h2 : v < 2 ^ 53) :
    OnGrid (v - 1) := by
  have hv0 : 0 < v := by linarith only [h1]
  obtain ⟨E, e1, e2⟩ := exists_binade hv0.ne'
  obtain ⟨n, hn⟩ := exists_int_of_le hg E e1
  rw [abs_of_pos hv0] at e1 e2
  have hE0 : 0 ≤ E := by
    by_contra hc
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : E + 1 ≤ 0)
    rw [zpow_zero] at this; linarith only [this, e2, h1]
  have hE1 : E ≤ 52 := by
    by_contra hc
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (53 : ℤ) ≤ E)
    rw [show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_cast] at this; linarith only [this, e1, h2]
  have hp := two_zpow_pos (E - 52)
  have hu : (2 : ℝ) ^ (52 - E).toNat * 2 ^ (E - 52) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    rw [show ((52 - E).toNat : ℤ) + (E - 52) = 0 by omega, zpow_zero]
  have hE : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * 2 ^ (E - 52) := by
    rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num)]; congr 1; ring
  refine ⟨n - 2 ^ (52 - E).toNat, E - 52, by push_cast; rw [sub_mul, hu, ← hn], ?_, by omega⟩
  have h3 : ((n - 2 ^ (52 - E).toNat : ℤ) : ℝ) * 2 ^ (E - 52) = v - 1 := by
    push_cast; rw [sub_mul, hu, ← hn]
  have h4 : |((n - 2 ^ (52 - E).toNat : ℤ) : ℝ)| < 2 ^ 53 := by
    refine lt_of_mul_lt_mul_right ?_ hp.le
    rw [← abs_of_pos hp, ← abs_mul, h3, abs_of_nonneg (by linarith only [h1]), abs_of_pos hp, ← hE]
    linarith only [e2]
  rw [← Int.cast_abs] at h4; exact_mod_cast h4

private theorem asSq_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a)
    (h1 : val a ≤ 2 ^ 25) :
    Fin64 (asSq a).1 ∧ Fin64 (asSq a).2 ∧
      |val (asSq a).1 - (1 + val a * val a)| ≤ 202 / 100 / 2 ^ 53 * (1 + val a * val a) ∧
      |val (asSq a).1 + val (asSq a).2 - (1 + val a * val a)| ≤ 1 / 2 ^ 102 * (1 + val a * val a) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have e2 : (asSq a).2 = ExecFloat.Binary.fma a a (d64 wOne64 - (asSq a).1) := rfl
  rw [e2]
  set S := 1 + val a * val a with hS
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hAA : 0 ≤ val a * val a := mul_self_nonneg _
  have hAA2 : val a * val a ≤ 2 ^ 50 := by
    have := mul_le_mul h1 h1 hA0.le (by norm_num); linarith only [this]
  have eS : val a * val a + val (d64 wOne64) = S := by rw [v1, hS]; ring
  have hS1 : 1 ≤ S := by linarith only [hS, hAA]
  have aS : |S| = S := abs_of_pos (by linarith only [hS1])
  have fh : Fin64 (asSq a).1 := fma_fin fa fa f1 (big64 (by rw [eS, aS]; linarith only [hS, hAA2]))
  have vh : val (asSq a).1 = Model.roundAt fmt S := by rw [← eS]; exact fma_val fh
  have eh := rn_err S
  rw [← vh, aS] at eh
  have hh1 : 1 ≤ val (asSq a).1 := by rw [vh]; exact rn_ge onGrid_one hS1
  -- `1 - sh`, exact
  have g : OnGrid (val (d64 wOne64) - val (asSq a).1) := by
    have := onGrid_neg (sub_one_grid (onGrid_val fh) hh1 (by
      linarith only [(abs_le.1 eh).2, hS, hAA2]))
    rwa [neg_sub, ← v1] at this
  obtain ⟨fc, vc⟩ := sub_ex f1 fh g (by
    rw [v1, abs_le]; constructor <;> linarith only [(abs_le.1 eh).2, hh1, hS, hAA2])
  have es : val a * val a + val (d64 wOne64 - (asSq a).1) = -(val (asSq a).1 - S) := by
    rw [vc, v1, hS]; ring
  have fl := fma_fin fa fa fc (big64 (by
    rw [es, abs_neg]; linarith only [eh, hS, hAA2]))
  have el := rn_err (val a * val a + val (d64 wOne64 - (asSq a).1))
  rw [← fma_val fl, es, abs_neg] at el
  refine ⟨fh, fl, by linarith only [eh, hS1], ?_⟩
  rw [show ∀ t : ℝ, val (asSq a).1 + t - S = t - -(val (asSq a).1 - S) from fun _ => by ring]
  linarith only [el, eh, hS1]

/-- `T` for a large argument: `fma(n, i, a - ((a + a) - a)) = n·i`, for `n = ±1`. -/
theorem fsBig_spec {a n i : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 2 ^ (1000 : ℤ))
    (fn : Fin64 n) (hn : val n = 1 ∨ val n = -1) (fi : Fin64 i)
    (hi : |val i| ≤ 1) :
    Fin64 (a + a) ∧ val (a + a) = val a + val a ∧
      Fin64 (ExecFloat.Binary.fma n i (a - ((a + a) - a))) ∧
      val (ExecFloat.Binary.fma n i (a - ((a + a) - a))) = val n * val i := by
  have m : (2 : ℝ) ^ (1000 : ℤ) * 2 = 2 ^ (1001 : ℤ) := by
    rw [← zpow_add_one₀ (by norm_num)]; norm_num
  have ha2 : |val a + val a| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_nonneg (by linarith only [h0])]
    exact le_trans (by linarith only [h1, m]) (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (1001 : ℤ) ≤ 1023))
  have ha1 : |val a| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_nonneg h0]; exact h1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have fX : Fin64 (a + a) := add_fin fa fa ha2
  have vX : val (a + a) = val a + val a :=
    add_exact fX (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fa))
  have e1 : val (a + a) - val a = val a := by rw [vX]; ring
  have f1 : Fin64 (a + a - a) := sub_fin fX fa (by rw [e1]; exact ha1)
  have v1 : val (a + a - a) = val a := by rw [sub_exact f1 (by rw [e1]; exact onGrid_val fa), e1]
  have e2 : val a - val (a + a - a) = 0 := by rw [v1, sub_self]
  have f2 : Fin64 (a - (a + a - a)) := sub_fin fa f1 (by rw [e2, abs_zero]; positivity)
  have v2 : val (a - (a + a - a)) = 0 := by rw [sub_exact f2 (by rw [e2]; exact onGrid_zero), e2]
  have e3 : val n * val i + val (a - (a + a - a)) = val n * val i := by rw [v2, add_zero]
  have hg : OnGrid (val n * val i) := by
    rcases hn with h | h <;> rw [h]
    · rw [one_mul]; exact onGrid_val fi
    · rw [neg_one_mul]; exact onGrid_neg (onGrid_val fi)
  have hb : |val n * val i| ≤ 1 := by
    rcases hn with h | h <;> rw [h] <;> simpa using hi
  have ff : Fin64 (ExecFloat.Binary.fma n i (a - ((a + a) - a))) := fma_fin fn fi f2 (big64 (by
    rw [e3]; exact hb.trans (by norm_num)))
  exact ⟨fX, vX, ff, by rw [fma_exact ff (by rw [e3]; exact hg), e3]⟩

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

/-- The argument below `2^1000`. -/
private theorem asXM_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a)
    (h1 : val a ≤ 2 ^ (1000 : ℤ)) : FsArg (asXM a).1 (asXM a).2 (val a + √(1 + val a * val a)) := by
  obtain ⟨f25, v25⟩ := of_decodes (w := wP25) (q := 2 ^ 25) (by decide +kernel)
  push_cast at v25
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hS0 : 0 ≤ 1 + val a * val a := by linarith only [mul_self_nonneg (val a)]
  set q := √(1 + val a * val a) with hqd
  have hqq : q * q = 1 + val a * val a := Real.mul_self_sqrt hS0
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by linarith only [mul_self_nonneg (val a)])
  unfold asXM asRN
  by_cases hc : a < d64 wP25
  · simp only [hc, ↓reduceIte]
    have h25 := (lt_iff fa f25).1 hc
    rw [v25] at h25
    obtain ⟨fh, fl, hh, hl⟩ := asSq_spec fa h0 h25.le
    have hqA : q ≤ 1 + val a := by
      rw [hqd, Real.sqrt_le_left (by linarith only [hA0])]
      linarith only [hA0]
    rw [← hqq] at hh hl
    obtain ⟨fr, fn, fi, vr, e1, e2, e3⟩ := fsSqrt_spec fh fl (q := q) (by linarith only [hq1])
      (by linarith only [hqA, h25]) hh hl
    have hra : val a ≤ val (fsR (asSq a).1) := by
      rw [vr]
      refine rn_ge (onGrid_val fa) (Real.le_sqrt_of_sq_le ?_)
      have h2 := mul_le_mul h25.le h25.le hA0.le (by norm_num)
      linarith only [sq (val a), (abs_le.1 hh).1, hqq, h2]
    refine fsSum_spec fr fa fn fi hA0.le hra (by linarith only [hA0, hq1])
      (by linarith only [hqA, h25]) ?_ ?_
    · rw [show ∀ t : ℝ, val (fsR (asSq a).1) + val a + t - (val a + q) = val (fsR (asSq a).1) + t - q from
        fun _ => by ring]
      linarith only [e2, hA0]
    · linarith only [e3, hA0]
  · simp only [hc, ↓reduceIte]
    have h25 : 2 ^ 25 ≤ val a := by
      by_contra h; push Not at h; exact hc ((lt_iff fa f25).2 (by rw [v25]; exact h))
    obtain ⟨f5, v5⟩ := of_decodes (w := wHalfFs) (q := 1 / 2) (by decide +kernel)
    push_cast at v5
    have hw := fs_inv h25
    have hw0 : 0 < 1 / 2 / val a := by positivity
    obtain ⟨fi, vi⟩ := div_ok f5 fa hA0.ne' (by
      rw [v5, abs_of_pos hw0]; linarith only [hw])
    rw [v5] at vi
    have eT := rn_err (1 / 2 / val a)
    rw [← vi] at eT
    obtain ⟨fX, vX, fT, vT⟩ := fsBig_spec fa hA0.le h1 wOne64_spec.1 (.inl wOne64_spec.2) fi (by
      have h2 := abs_sub_abs_le_abs_sub (val (d64 wHalfFs / a)) (1 / 2 / val a)
      rw [abs_of_pos hw0] at h2 eT
      linarith only [h2, eT, hw])
    rw [wOne64_spec.2, one_mul] at vT
    refine ⟨fX, fT, by rw [vX]; linarith only [h25], ?_, ?_, by rw [vX, vT]; exact as_big h25 eT⟩
    · rw [vX]
      have m : (2 : ℝ) ^ (1000 : ℤ) * 2 = 2 ^ (1001 : ℤ) := by
        rw [← zpow_add_one₀ (by norm_num)]; norm_num
      exact .inl (le_trans (by linarith only [h1, m])
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (1001 : ℤ) ≤ 1020)))
    · have h2 := abs_sub_abs_le_abs_sub (val (d64 wHalfFs / a)) (1 / 2 / val a)
      rw [abs_of_pos hw0] at h2 eT
      rw [vX, vT]; linarith only [h2, eT, hw, h25]

/-- **The argument.** -/
theorem asX_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a)
    (h1 : val a ≤ 2 ^ (1022 : ℤ)) : FsArg (asX a).1 (asX a).2 (val a + √(1 + val a * val a)) := by
  unfold asX
  split_ifs with h
  · obtain ⟨f50, v50⟩ := of_decodes (w := wP50) (q := 2 ^ 50) (by decide +kernel)
    push_cast at v50
    have h50 := (lt_iff fa f50).1 h
    rw [v50] at h50
    refine asXM_spec fa h0 (h50.le.trans ?_)
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · refine fsHuge_spec fa h h1 (Real.sqrt_nonneg _) (le_of_eq ?_)
    · rw [Real.mul_self_sqrt (by linarith only [mul_self_nonneg (val a)])]
      rw [show 1 + val a * val a - val a * val a = 1 by ring, abs_one]

end Mathri.Asinh
