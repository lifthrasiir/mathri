/-
The argument of the fast path of the binary64 correctly rounded `acosh`: `X + T ≈ x + √(x² - 1)` for
`1 < x < 2^1000` (`acX_spec`):

    x < 2^25:  g  = x - 1                                  exact
               p  = x + 1,  pl = 1 - (p - x)               p + pl = x + 1 exactly
               sh = g·p,  sl = fma(g, pl, fma(g, p, -sh))  sh + sl ≈ (x - 1)(x + 1)
               r + rl = √(sh + sl)                         Mathri.Asinh.F64.CR.FastSqrt
               X  = x + r,  T = (r - (X - x)) + rl
    else:      X  = x + x,  T = -0.5/x

`x² - 1` as a product has no cancellation, for `x` next to `1` as elsewhere.
-/
module

public import Mathri.Asinh.F64.CR.FastX
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `sh + sl ≈ x² - 1`. -/
def acSq (x : Binary64) : Binary64 × Binary64 :=
  let g := x - d64 wOne64
  let p := x + d64 wOne64
  (g * p, ExecFloat.Binary.fma g (d64 wOne64 - (p - x)) (ExecFloat.Binary.fma g p (-(g * p))))

/-- `(X, T)`. -/
def acX (x : Binary64) : Binary64 × Binary64 :=
  if x < d64 wP25 then
    let s := acSq x
    let r := fsR s.1
    (x + r, r - ((x + r) - x) + fsRl s.1 s.2)
  else (x + x, -(d64 wHalf64 / x))

/-- `x - 1` is a binary64 for `1 ≤ x < 2^53`. -/
private theorem sub_one_grid {v : ℝ} (hg : OnGrid v) (h1 : 1 ≤ v) (h2 : v < 2 ^ 53) :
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

private theorem acSq_spec {x : Binary64} (fx : Fin64 x) (h0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (h1 : val x ≤ 2 ^ 25) :
    Fin64 (acSq x).1 ∧ Fin64 (acSq x).2 ∧
      |val (acSq x).1 - (val x * val x - 1)| ≤ 202 / 100 / 2 ^ 53 * (val x * val x - 1) ∧
      |val (acSq x).1 + val (acSq x).2 - (val x * val x - 1)| ≤
        1 / 2 ^ 102 * (val x * val x - 1) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  -- `g`, exact
  obtain ⟨fg, vg⟩ := sub_ex fx f1 (by
    rw [v1]; exact sub_one_grid (onGrid_val fx) (by linarith only [h0]) (by linarith only [h1])) (by
    rw [v1, abs_of_nonneg (by linarith only [h0])]; linarith only [h1])
  rw [v1] at vg
  -- `p + pl = x + 1`
  obtain ⟨fp, vp⟩ := add_ok fx f1 (by
    rw [v1, abs_of_nonneg (by linarith only [h0])]; linarith only [h1])
  have bx : val x ≤ 2 ^ (1000 : ℤ) := by
    have : val x ≤ 2 ^ (25 : ℤ) := h1.trans (le_of_eq (by norm_cast))
    exact this.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fpl, vpl⟩ := f2s fx f1 fp vp (by rw [v1]; norm_num) (Or.inl (by rw [v1]; linarith only [h0]))
    bx (by rw [v1]; linarith only [bx, h0])
  have ep := rn_err (val x + 1)
  rw [v1] at vp vpl
  rw [← vp, abs_of_nonneg (by linarith only [h0] : 0 ≤ val x + 1)] at ep
  obtain ⟨p1, p2⟩ := abs_le.1 ep
  set g := x - d64 wOne64
  set p := x + d64 wOne64
  have hg0 : 1 / 2 ^ 52 ≤ val g := by rw [vg]; linarith only [h0]
  have hg1 : val g ≤ 2 ^ 25 := by rw [vg]; linarith only [h1]
  have hp0 : 2 ≤ val p := by
    rw [vp]; exact rn_ge (by simpa using onGrid_int 2 (by norm_num)) (by linarith only [h0])
  have hp1 : val p ≤ 2 ^ 26 := by linarith only [p2, h1]
  set H := val x * val x - 1 with hH
  have hS : H = val g * (val x + 1) := by rw [hH, vg]; ring
  have hS0 : 1 / 2 ^ 51 ≤ H := by
    rw [hS]
    have := mul_le_mul hg0 (show 2 ≤ val x + 1 by linarith only [h0]) (by norm_num)
      (by linarith only [hg0])
    linarith only [this]
  have hS1 : H ≤ 2 ^ 51 := by
    have := mul_le_mul h1 h1 (by linarith only [h0]) (by norm_num); linarith only [this, hH]
  -- `sh`
  have hgp0 : 0 ≤ val g * val p := mul_nonneg (by linarith only [hg0]) (by linarith only [hp0])
  have hgp : val g * val p ≤ H + H / 2 ^ 53 + 1 / 2 ^ 170 := by
    have := mul_le_mul_of_nonneg_left p2 (by linarith only [hg0] : 0 ≤ val g)
    rw [hS]; linarith only [this, hg1]
  obtain ⟨fh, vh⟩ := mul_ok fg fp (by rw [abs_of_nonneg hgp0]; linarith only [hgp, hS1])
  have eh := rn_err (val g * val p)
  rw [← vh, abs_of_nonneg hgp0] at eh
  -- the error of `sh`, exact
  have ge := onGrid_neg (mul_err_onGrid (Ea := -52) (Eb := 1) (onGrid_val fg) (onGrid_val fp)
    (by rw [abs_of_pos (by linarith only [hg0])]; exact le_of_eq_of_le (by norm_num) hg0)
    (by rw [abs_of_pos (by linarith only [hp0]), zpow_one]; exact hp0) (by norm_num))
  rw [← vh, neg_sub] at ge
  have fnh := neg_fin fh
  have ee : val g * val p + val (-(g * p)) = val g * val p - val (g * p) := by rw [val_neg fh]; ring
  have fe : Fin64 (ExecFloat.Binary.fma g p (-(g * p))) := fma_fin fg fp fnh (big64 (by
    rw [ee, abs_sub_comm]; linarith only [eh, hgp, hS1]))
  have ve : val (ExecFloat.Binary.fma g p (-(g * p))) = val g * val p - val (g * p) := by
    rw [fma_exact fe (by rw [ee]; exact ge), ee]
  -- `S - sh`
  have es : val g * val (d64 wOne64 - (p - x)) + val (ExecFloat.Binary.fma g p (-(g * p))) =
      -(val (g * p) - H) := by rw [ve, vpl, hS]; ring
  have hd : |val (g * p) - H| ≤ 202 / 100 / 2 ^ 53 * H := by
    have e : val (g * p) - H = (val (g * p) - val g * val p) + val g * (val p - (val x + 1)) := by
      rw [hS]; ring
    rw [e]
    have a1 := abs_add_le (val (g * p) - val g * val p) (val g * (val p - (val x + 1)))
    rw [abs_mul, abs_of_pos (by linarith only [hg0] : 0 < val g)] at a1
    have m1 := mul_le_mul_of_nonneg_left ep (by linarith only [hg0] : 0 ≤ val g)
    have m2 : val g * ((val x + 1) / 2 ^ 53 + 1 / 2 ^ 200) = H / 2 ^ 53 + val g / 2 ^ 200 := by
      rw [hS]; ring
    rw [m2] at m1
    linarith only [a1, m1, eh, hgp, hg1, hS0]
  have fl : Fin64 (acSq x).2 := fma_fin fg fpl fe (big64 (by rw [es, abs_neg]; linarith only [hd, hS1]))
  have el := rn_err (val g * val (d64 wOne64 - (p - x)) + val (ExecFloat.Binary.fma g p (-(g * p))))
  rw [← fma_val fl, es, abs_neg] at el
  refine ⟨fh, fl, hd, ?_⟩
  show |val (g * p) + val (ExecFloat.Binary.fma g (d64 wOne64 - (p - x))
    (ExecFloat.Binary.fma g p (-(g * p)))) - H| ≤ _
  rw [show ∀ a b : ℝ, a + b - H = b - -(a - H) from fun _ _ => by ring]
  linarith only [el, hd, hS0]

/-- `2A - 1/(2A)` against `A + √(A² - 1)`, for a large `A`. -/
private theorem ac_big {A t : ℝ} (hA : 2 ^ 25 ≤ A)
    (ht : |t - 1 / 2 / A| ≤ |1 / 2 / A| / 2 ^ 53 + 1 / 2 ^ 200) :
    |A + A + -t - (A + √(A * A - 1))| ≤ (A + √(A * A - 1)) / 2 ^ 99 := by
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hAA : 1 ≤ A * A := by
    have := mul_le_mul hA hA (by norm_num) hA0.le; linarith only [this]
  set q := √(A * A - 1)
  have hqq : q * q = A * A - 1 := Real.mul_self_sqrt (by linarith only [hAA])
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hAq : q ≤ A := by
    rw [Real.sqrt_le_left hA0.le]; linarith only [sq A]
  have hw := fs_inv hA
  set w := 1 / 2 / A
  have hwA : w * A = 1 / 2 := by simp only [w]; field_simp
  have hw0 : 0 < w := by positivity
  have hδ0 : 0 ≤ A - q := by linarith only [hAq]
  have hδ : (A - q) * (A + q) = 1 := by linarith only [hqq]
  have hδw : A - q ≤ 2 * w := by
    have h1 := mul_le_mul_of_nonneg_left (show A ≤ A + q by linarith only [hq0]) hδ0
    have h2 : (A - q) * A ≤ 2 * w * A := by linarith only [h1, hδ, hwA]
    exact le_of_mul_le_mul_right h2 hA0
  have e : (A - q) - w = w * ((A - q) * (A - q)) := by
    have : w = w * ((A - q) * (A + q)) := by rw [hδ, mul_one]
    calc (A - q) - w = 2 * (w * A) * (A - q) - w * ((A - q) * (A + q)) := by rw [hδ, hwA]; ring
      _ = _ := by ring
  have hδ1 : A - q ≤ 1 / 2 ^ 25 := by linarith only [hδw, hw]
  have h3 : w * ((A - q) * (A - q)) ≤ 1 / 2 ^ 76 := by
    have m1 := mul_le_mul hδ1 hδ1 hδ0 (by norm_num)
    have m2 := mul_le_mul hw m1 (mul_self_nonneg _) (by norm_num)
    linarith only [m2]
  have h4 : 0 ≤ w * ((A - q) * (A - q)) := mul_nonneg hw0.le (mul_self_nonneg _)
  rw [abs_of_pos hw0] at ht
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  rw [show A + A + -t - (A + q) = ((A - q) - w) - (t - w) by ring, e, abs_le]
  constructor <;> linarith only [t1, t2, h3, h4, hw, hA, hq0]

/-- **The argument.** -/
theorem acX_spec {x : Binary64} (fx : Fin64 x) (h0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (h1 : val x ≤ 2 ^ (1000 : ℤ)) : FsArg (acX x).1 (acX x).2 (val x + √(val x * val x - 1)) := by
  obtain ⟨f25, v25⟩ := of_decodes (w := wP25) (q := 2 ^ 25) (by decide +kernel)
  push_cast at v25
  have hA0 : 0 < val x := by linarith only [h0]
  have hS : 1 / 2 ^ 52 ≤ val x * val x - 1 := by
    have := mul_le_mul h0 h0 (by norm_num) hA0.le; linarith only [this]
  unfold acX
  by_cases hc : x < d64 wP25
  · simp only [hc, ↓reduceIte]
    have h25 := (lt_iff fx f25).1 hc
    rw [v25] at h25
    obtain ⟨fh, fl, hh, hl⟩ := acSq_spec fx h0 h25.le
    set q := √(val x * val x - 1) with hqd
    have hqq : q * q = val x * val x - 1 := Real.mul_self_sqrt (by linarith only [hS])
    have hq0 : 1 / 2 ^ 30 ≤ q := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hS)
    have hqx : q ≤ val x := by
      rw [hqd, Real.sqrt_le_left hA0.le]; linarith only [sq (val x)]
    rw [← hqq] at hh hl
    obtain ⟨fr, frl, vr, e1, e2, e3⟩ := fsSqrt_spec fh fl hq0 (by linarith only [hqx, h25]) hh hl
    have hrx : val (fsR (acSq x).1) ≤ val x := by
      rw [vr]
      refine rn_le (onGrid_val fx) ?_
      rw [Real.sqrt_le_left hA0.le]
      have h2 := mul_le_mul h25.le h25.le hA0.le (by norm_num)
      linarith only [sq (val x), (abs_le.1 hh).2, hqq, h2]
    refine fsSum_spec fx fr frl (by linarith only [(abs_le.1 e1).1, hq0]) hrx
      (by linarith only [h0, hq0]) (by linarith only [hqx, h25]) ?_ ?_
    · rw [show val x + val (fsR (acSq x).1) + val (fsRl (acSq x).1 (acSq x).2) - (val x + q) =
        val (fsR (acSq x).1) + val (fsRl (acSq x).1 (acSq x).2) - q by ring]
      linarith only [e2, hA0]
    · linarith only [e3, hA0]
  · simp only [hc, ↓reduceIte]
    have h25 : 2 ^ 25 ≤ val x := by
      by_contra h; push Not at h; exact hc ((lt_iff fx f25).2 (by rw [v25]; exact h))
    have ha2 : |val x + val x| ≤ 2 ^ (1001 : ℤ) := by
      rw [abs_of_pos (by linarith only [hA0]), show (1001 : ℤ) = 1000 + 1 by norm_num,
        zpow_add_one₀ (by norm_num)]
      linarith only [h1]
    have fX : Fin64 (x + x) := add_fin fx fx (ha2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have vX : val (x + x) = val x + val x :=
      add_exact fX (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fx))
    obtain ⟨f5, v5⟩ := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
    push_cast at v5
    have hw := fs_inv h25
    have hw0 : 0 < 1 / 2 / val x := by positivity
    obtain ⟨fT, vT⟩ := div_ok f5 fx hA0.ne' (by
      rw [v5, abs_of_pos hw0]; linarith only [hw])
    rw [v5] at vT
    have eT := rn_err (1 / 2 / val x)
    rw [← vT] at eT
    refine ⟨fX, neg_fin fT, by rw [vX]; linarith only [h25], ?_, ?_, by
      rw [vX, val_neg fT]; exact ac_big h25 eT⟩
    · rw [vX]
      exact ((le_abs_self _).trans ha2).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    · have h2 := abs_sub_abs_le_abs_sub (val (d64 wHalf64 / x)) (1 / 2 / val x)
      rw [abs_of_pos hw0] at h2 eT
      rw [vX, val_neg fT, abs_neg]; linarith only [h2, eT, hw, h25]

end Mathri.Asinh
