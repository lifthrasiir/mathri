/-
The binary64 `log` of `Mathri.Log.F64.Fn` against its promise, on the fast path.

* `lnw64_spec`: `LH = RN(log 2)` and `LL` are within `2^-108` of `log 2` together.
* `lnHead_spec`: `rh = RN(h·LH)`, its error `e1 = h·LH - rh` exact by the FMA, and
  `t = RN(h·LL + e1)`; with a kernel of `log2` within `K·|log2 x|` whose `|l|` is at most
  `Lr·|log2 x|` and `ln_sumG`, `rh + l·LH + t` is within `(K + 1.45·Lr·2^-55 + 2^-100)·|log x|` of
  `log x` (`lnTailG`); for `cr`'s kernel (`Mathri.Log2.l64Main_spec`), `43·2^-69` (`lnTail`).
* `lnP0`: `p0` adds one rounding of `l·LH + t` and the last one: faithful when
  `K + Lr·2^-52 + 2^-99 ≤ 2^-54`, so `p0` is faithful with no axiom (`lnFn_faithful`).
* `lnCRMainF_spec`: when Ziv's test passes, its result is `RN(log x)` (`ln_ziv_real`); otherwise the
  accurate path runs, which must keep `LnAccSpec`.
-/
import Mathri.Log.F64.Fn
import Mathri.Log.F64.Err
import Mathri.Log.Spec
import Mathri.Log2.F64.CR.Spec

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## `log 2` -/

set_option maxRecDepth 8000 in
/-- `LH + LL`: finite, within `2^-108` of `log 2`. -/
theorem lnw64_spec : Fin64 (d64 wLnH) ∧ Fin64 (d64 wLnL) ∧
    |val (d64 wLnH) + val (d64 wLnL) - Real.log 2| ≤ 1 / 2 ^ 108 ∧ |val (d64 wLnL)| ≤ 1 / 2 ^ 55 ∧
      69 / 100 ≤ val (d64 wLnH) ∧ val (d64 wLnH) ≤ 7 / 10 := by
  obtain ⟨fH, vH⟩ := of_decodes (w := wLnH) (q := 6243314768165359 / 2 ^ 53) (by decide +kernel)
  obtain ⟨fL, vL⟩ := of_decodes (w := wLnL) (q := 7525737178955839 / 2 ^ 108) (by decide +kernel)
  rw [show d64 wLnH = ExecFloat.Binary.ofNatBits wLnH from rfl,
    show d64 wLnL = ExecFloat.Binary.ofNatBits wLnL from rfl, vH, vL]
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  refine ⟨fH, fL, ?_, by push_cast; rw [abs_of_pos (by norm_num)]; norm_num, by push_cast; norm_num,
    by push_cast; norm_num⟩
  rw [abs_le]; push_cast
  constructor
  · have : ((Mathri.Real.ln2Hi : ℚ) : ℝ) - 1 / 2 ^ 108 ≤
        6243314768165359 / 2 ^ 53 + 7525737178955839 / 2 ^ 108 := by
      unfold Mathri.Real.ln2Hi; norm_num
    linarith only [this, h2]
  · have : (6243314768165359 / 2 ^ 53 + 7525737178955839 / 2 ^ 108 : ℝ) ≤
        ((Mathri.Real.ln2Lo : ℚ) : ℝ) + 1 / 2 ^ 108 := by
      unfold Mathri.Real.ln2Lo; norm_num
    linarith only [this, h1]

/-! ## The head of the product -/

set_option maxRecDepth 8000 in
/-- `rh = RN(h·LH)`, `e1 = fma(h, LH, -rh) = h·LH - rh` exactly, `t = RN(h·LL + e1)`. -/
theorem lnHead_spec {h : Binary64} (fh : Fin64 h) (hb : |val h| ≤ 1100)
    (h0 : val h = 0 ∨ 1 / 2 ^ 56 ≤ |val h|) :
    Fin64 (lnHead h).1 ∧ Fin64 (lnHead h).2 ∧
      |val (lnHead h).1 - val h * val (d64 wLnH)| ≤ 1 / 2 ^ 53 * |val h * val (d64 wLnH)| + η ∧
      ∃ e1 : ℝ, val (lnHead h).1 + e1 = val h * val (d64 wLnH) ∧
        |val (lnHead h).2 - (val h * val (d64 wLnL) + e1)| ≤
          1 / 2 ^ 53 * |val h * val (d64 wLnL) + e1| + η := by
  obtain ⟨fH, fL, -, hLL, hH1, hH2⟩ := lnw64_spec
  have hu : u = 1 / 2 ^ 53 := by norm_num
  set H := val (d64 wLnH)
  set L := val (d64 wLnL)
  have hHa : |H| ≤ 7 / 10 := by rw [abs_le]; constructor <;> linarith only [hH1, hH2]
  have hhH : |val h * H| ≤ 770 := by
    rw [abs_mul]; nlinarith only [hb, hHa, abs_nonneg (val h), abs_nonneg H]
  have frh : Fin64 (h * d64 wLnH) := mul_fin fh fH (hhH.trans (by norm_num))
  have erh : |val (h * d64 wLnH) - val h * H| ≤ 1 / 2 ^ 53 * |val h * H| + η := by
    rw [mul_val frh, ← hu]; exact roundAt_err _
  have brh : |val (h * d64 wLnH)| ≤ 771 := by
    have := abs_sub_abs_le_abs_sub (val (h * d64 wLnH)) (val h * H)
    have : η ≤ 1 := by norm_num
    linarith
  -- the exact error of the product
  have hg : OnGrid (val h * H + val (-(h * d64 wLnH))) := by
    rw [val_neg frh, mul_val frh, ← sub_eq_add_neg]
    rcases h0 with h0 | h0
    · rw [h0, zero_mul, roundAt_of_onGrid onGrid_zero, sub_zero]; exact onGrid_zero
    · have := mul_err_onGrid (onGrid_val fh) (onGrid_val fH) (Ea := -56) (Eb := -1)
        (by rw [show (2 : ℝ) ^ (-56 : ℤ) = 1 / 2 ^ 56 by norm_num]; exact h0)
        (by rw [abs_of_pos (by linarith only [hH1]), show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
            linarith only [hH1])
        (by norm_num)
      have := onGrid_neg this
      rwa [neg_sub] at this
  have fe1 : Fin64 (ExecFloat.Binary.fma h (d64 wLnH) (-(h * d64 wLnH))) :=
    fma_fin fh fH (neg_fin frh) (by
      rw [val_neg frh, ← sub_eq_add_neg]
      have := abs_sub (val h * H) (val (h * d64 wLnH))
      have : (2000 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith)
  have ve1 := fma_exact fe1 hg
  rw [val_neg frh] at ve1
  set e1 := val (ExecFloat.Binary.fma h (d64 wLnH) (-(h * d64 wLnH)))
  have he1 : val (h * d64 wLnH) + e1 = val h * H := by rw [ve1]; ring
  have hhL : |val h * L| ≤ 1 := by
    rw [abs_mul]; nlinarith only [hb, hLL, abs_nonneg (val h), abs_nonneg L]
  have be1 : |e1| ≤ 2000 := by
    rw [ve1, ← sub_eq_add_neg]; have := abs_sub (val h * H) (val (h * d64 wLnH)); linarith
  have ft : Fin64 (ExecFloat.Binary.fma h (d64 wLnL) (ExecFloat.Binary.fma h (d64 wLnH)
      (-(h * d64 wLnH)))) :=
    fma_fin fh fL fe1 (by
      have := abs_add_le (val h * L) e1
      have : (2001 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith)
  refine ⟨frh, ft, erh, e1, he1, ?_⟩
  rw [show (lnHead h).2 = ExecFloat.Binary.fma h (d64 wLnL) (ExecFloat.Binary.fma h (d64 wLnH)
    (-(h * d64 wLnH))) from rfl, fma_val ft, ← hu]
  exact roundAt_err _

/-! ## Zeros -/

theorem big1023 {v : ℝ} (h : |v| ≤ 4096) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

theorem z_mul {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : val a * val b = 0) :
    Fin64 (a * b) ∧ val (a * b) = 0 := by
  have f := mul_fin fa fb (big1023 (by rw [h, abs_zero]; norm_num))
  exact ⟨f, by rw [mul_val f, h]; exact roundAt_of_onGrid onGrid_zero⟩

theorem z_add {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : val a + val b = 0) :
    Fin64 (a + b) ∧ val (a + b) = 0 := by
  have f := add_fin fa fb (big1023 (by rw [h, abs_zero]; norm_num))
  exact ⟨f, by rw [add_val f, h]; exact roundAt_of_onGrid onGrid_zero⟩

theorem z_sub {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : val a - val b = 0) :
    Fin64 (a - b) ∧ val (a - b) = 0 := by
  have f := sub_fin fa fb (big1023 (by rw [h, abs_zero]; norm_num))
  exact ⟨f, by rw [sub_val f, h]; exact roundAt_of_onGrid onGrid_zero⟩

theorem z_fma {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h : val a * val b + val c = 0) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧ val (ExecFloat.Binary.fma a b c) = 0 := by
  have f := fma_fin fa fb fc (big1023 (by rw [h, abs_zero]; norm_num))
  exact ⟨f, by rw [fma_val f, h]; exact roundAt_of_onGrid onGrid_zero⟩

/-- At `h = 0`, `rh = t = 0`. -/
theorem lnHead_zero {h : Binary64} (fh : Fin64 h) (h0 : val h = 0) :
    Fin64 (lnHead h).1 ∧ val (lnHead h).1 = 0 ∧ Fin64 (lnHead h).2 ∧ val (lnHead h).2 = 0 := by
  obtain ⟨fH, fL, -⟩ := lnw64_spec
  obtain ⟨f1, v1⟩ := z_mul fh fH (by rw [h0, zero_mul])
  obtain ⟨f2, v2⟩ := z_fma fh fH (neg_fin f1) (by rw [val_neg f1, h0, v1]; ring)
  obtain ⟨f3, v3⟩ := z_fma fh fL f2 (by rw [h0, v2]; ring)
  exact ⟨f1, v1, f3, v3⟩

/-! ## The tail -/

theorem η_tiny : η ≤ 1 / 2 ^ 1000 := by norm_num

/-- **The head and the kernel together**: `rh + l·LH + t` against `ℓ = y·log 2`, for a kernel
within `K·|y|` whose `|l|` is at most `Lr·|y|`. -/
theorem lnTailG {h l : Binary64} {y K Lr : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 1 / 2 ^ 50) (hLr0 : 0 ≤ Lr)
    (hLr : Lr ≤ 1 / 64) (fh : Fin64 h) (hk : |val h + val l - y| ≤ K * |y|)
    (hl : |val l| ≤ Lr * |y|) (hy : 1 / 2 ^ 54 ≤ |y|) (hy1 : |y| ≤ 1074) :
    Fin64 (lnHead h).1 ∧ Fin64 (lnHead h).2 ∧
      |val (lnHead h).1 + val l * val (d64 wLnH) + val (lnHead h).2 - y * Real.log 2| ≤
        (K + 145 / 100 * Lr / 2 ^ 55 + 1 / 2 ^ 100) * |y * Real.log 2| ∧
      |val l * val (d64 wLnH)| ≤ 101 / 100 * Lr * |y * Real.log 2| ∧
      |val (lnHead h).2| ≤ 1 / 2 ^ 50 * |y * Real.log 2| := by
  have hy0 := abs_nonneg y
  have hKY : K * |y| ≤ 1 / 2 ^ 50 * |y| := mul_le_mul_of_nonneg_right hK hy0
  have hLY : Lr * |y| ≤ 1 / 64 * |y| := mul_le_mul_of_nonneg_right hLr hy0
  have hH1 : |val h| ≤ 1100 := by
    have h1 := abs_sub (val h + val l - y) (val l - y)
    rw [show val h + val l - y - (val l - y) = val h by ring] at h1
    have h2 := abs_sub (val l) y
    linarith only [h1, h2, hk, hl, hy1, hy0, hKY, hLY]
  have hH0 : 1 / 2 ^ 56 ≤ |val h| := by
    have h1 := abs_sub_abs_le_abs_sub y (val h)
    have h2 : |y - val h| ≤ |val h + val l - y| + |val l| := by
      have := abs_add_le (-(val h + val l - y)) (val l)
      rw [abs_neg, show -(val h + val l - y) + val l = y - val h by ring] at this; exact this
    linarith only [h1, h2, hk, hl, hy, hKY, hLY]
  obtain ⟨-, -, hL, hLL, hLH1, hLH2⟩ := lnw64_spec
  obtain ⟨f1, f2, e1, e, he, et⟩ := lnHead_spec fh hH1 (Or.inr hH0)
  have hLH : |val (d64 wLnH)| ≤ 7 / 10 := by rw [abs_le]; constructor <;> linarith only [hLH1, hLH2]
  obtain ⟨r1, r2, r3⟩ := ln_sumG Mathri.Real.log2_gt hK0 hK hLr0 hLr hk hl hL hLL hLH he e1 et hy
    (by positivity) η_tiny
  exact ⟨f1, f2, r1, r2, r3⟩

/-- **The head and the kernel together**, for the kernel of `cr`. -/
theorem lnTail {h l : Binary64} {y : ℝ} (fh : Fin64 h) (hk : |val h + val l - y| ≤ 37 / 2 ^ 69 * |y|)
    (hl : |val l| ≤ 1 / 2 ^ 12 * |y|) (hy : 1 / 2 ^ 54 ≤ |y|) (hy1 : |y| ≤ 1074) :
    Fin64 (lnHead h).1 ∧ Fin64 (lnHead h).2 ∧
      |val (lnHead h).1 + val l * val (d64 wLnH) + val (lnHead h).2 - y * Real.log 2| ≤
        43 / 2 ^ 69 * |y * Real.log 2| ∧
      |val l * val (d64 wLnH)| ≤ 101 / 100 / 2 ^ 12 * |y * Real.log 2| ∧
      |val (lnHead h).2| ≤ 1 / 2 ^ 50 * |y * Real.log 2| := by
  obtain ⟨f1, f2, r1, r2, r3⟩ := lnTailG (by norm_num) (by norm_num) (by norm_num) (by norm_num) fh
    hk hl hy hy1
  have h0 := abs_nonneg (y * Real.log 2)
  exact ⟨f1, f2, r1.trans (mul_le_mul_of_nonneg_right (by norm_num) h0), r2.trans_eq (by ring), r3⟩

/-! ## `p0` -/

/-- `p0`'s main path, given the kernel's facts: faithful when `K + Lr/2^52 + 2^-99 ≤ 2^-54`. -/
theorem lnP0 {h l : Binary64} {y K Lr : ℝ} (hK0 : 0 ≤ K) (hLr0 : 0 ≤ Lr) (hLr : Lr ≤ 1 / 64)
    (hKL : K + Lr / 2 ^ 52 + 1 / 2 ^ 99 ≤ 1 / 2 ^ 54) (fh : Fin64 h) (fl : Fin64 l)
    (hk : |val h + val l - y| ≤ K * |y|) (hl : |val l| ≤ Lr * |y|)
    (hy : y = 0 ∨ 1 / 2 ^ 54 ≤ |y|) (hy1 : |y| ≤ 1074) :
    Fin64 ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) ∧
      |val ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) - y * Real.log 2| ≤
        ulp (y * Real.log 2) := by
  obtain ⟨fH, -⟩ := lnw64_spec
  rcases hy with hy0 | hy
  · rw [hy0, abs_zero, mul_zero] at hk hl
    have l0 : val l = 0 := abs_nonpos_iff.1 hl
    have h0 : val h = 0 := abs_nonpos_iff.1 (by simpa [l0] using hk)
    obtain ⟨g1, v1, g2, v2⟩ := lnHead_zero fh h0
    obtain ⟨f3, v3⟩ := z_fma fl fH g2 (by rw [l0, v2]; ring)
    obtain ⟨f4, v4⟩ := z_add g1 f3 (by rw [v1, v3]; ring)
    refine ⟨f4, ?_⟩
    rw [v4, hy0, zero_mul, sub_zero, abs_zero]; exact (ulp_ge 0).trans' (by simp)
  have hK : K ≤ 1 / 2 ^ 50 := by
    have : 0 ≤ Lr / 2 ^ 52 := by positivity
    linarith only [hKL, this]
  obtain ⟨g1, g2, s1, s2, s3⟩ := lnTailG hK0 hK hLr0 hLr fh hk hl hy hy1
  set ℓ := y * Real.log 2
  set rh := val (lnHead h).1
  set A := val l * val (d64 wLnH)
  set t := val (lnHead h).2
  have hℓ1 : |ℓ| ≤ 750 := by
    rw [abs_mul, abs_of_pos Mathri.Real.log2_pos]
    nlinarith only [hy1, Mathri.Real.log2_lt, abs_nonneg y]
  have hℓ0' := abs_nonneg ℓ
  have hLℓ : Lr * |ℓ| ≤ 1 / 64 * |ℓ| := mul_le_mul_of_nonneg_right hLr hℓ0'
  have hA : |A + t| ≤ 101 / 100 * Lr * |ℓ| + 1 / 2 ^ 50 * |ℓ| := by
    have := abs_add_le A t; linarith only [this, s2, s3]
  have f3 : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) :=
    fma_fin fl fH g2 (big1023 (by linarith only [hA, hℓ1, hLℓ, hℓ0']))
  have e3 := roundAt_err (A + t)
  rw [← fma_val f3] at e3
  set d := val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2)
  have hη := η_tiny
  have hℓ0 : 1 / 2 ^ 55 ≤ |ℓ| := by
    rw [abs_mul, abs_of_pos Mathri.Real.log2_pos]
    nlinarith only [hy, Mathri.Real.log2_gt]
  have hu : u = 1 / 2 ^ 53 := by norm_num
  rw [hu] at e3
  have hηℓ : η ≤ 1 / 2 ^ 900 * |ℓ| := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 55) := by norm_num
    nlinarith only [this, hη, hℓ0]
  have ed : |rh + d - ℓ| ≤ (K + Lr / 2 ^ 52 + 1 / 2 ^ 99) * |ℓ| := by
    have : 1 / 2 ^ 53 * |A + t| ≤ 1 / 2 ^ 53 * (101 / 100 * Lr * |ℓ| + 1 / 2 ^ 50 * |ℓ|) :=
      mul_le_mul_of_nonneg_left hA (by norm_num)
    have := abs_add_le (rh + A + t - ℓ) (d - (A + t))
    rw [show rh + A + t - ℓ + (d - (A + t)) = rh + d - ℓ by ring] at this
    have hLℓ0 : 0 ≤ Lr * |ℓ| := mul_nonneg hLr0 hℓ0'
    linarith only [this, ‹1 / 2 ^ 53 * |A + t| ≤ _›, e3, s1, hηℓ, hLℓ0, hℓ0']
  have ed' : |rh + d - ℓ| ≤ 1 / 2 ^ 54 * |ℓ| :=
    ed.trans (mul_le_mul_of_nonneg_right hKL hℓ0')
  have f4 : Fin64 ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) :=
    add_fin g1 f3 (big1023 (by
      have := abs_sub_abs_le_abs_sub (rh + d) ℓ; linarith only [this, ed', hℓ1, hℓ0']))
  refine ⟨f4, ?_⟩
  rw [add_val f4]
  refine faithful (le_trans ed' ?_)
  have := ulp_ge ℓ
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this, hℓ0']

/-! ## Ziv's test -/

set_option maxRecDepth 8000 in
/-- **Ziv's test**: when the two ends round alike, `lb = RN(y·log 2)`. -/
theorem lnZiv {h l : Binary64} {y : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hk : |val h + val l - y| ≤ 37 / 2 ^ 69 * |y|) (hl : |val l| ≤ 1 / 2 ^ 12 * |y|)
    (hy : y = 0 ∨ 1 / 2 ^ 54 ≤ |y|) (hy1 : |y| ≤ 1074)
    (heq : (lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 - (lnHead h).1 * d64 wE63) =
      (lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + (lnHead h).1 * d64 wE63)) :
    Fin64 ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH)
        ((lnHead h).2 - (lnHead h).1 * d64 wE63)) ∧
      val ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH)
        ((lnHead h).2 - (lnHead h).1 * d64 wE63)) = Model.roundAt fmt (y * Real.log 2) := by
  obtain ⟨fH, -⟩ := lnw64_spec
  obtain ⟨fE, vE⟩ := e63_spec
  have g0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
  rcases hy with hy0 | hy
  · rw [hy0, abs_zero, mul_zero] at hk hl
    have l0 : val l = 0 := abs_nonpos_iff.1 hl
    have h0 : val h = 0 := abs_nonpos_iff.1 (by simpa [l0] using hk)
    obtain ⟨g1, v1, g2, v2⟩ := lnHead_zero fh h0
    obtain ⟨f3, v3⟩ := z_mul g1 fE (by rw [v1, zero_mul])
    obtain ⟨f4, v4⟩ := z_sub g2 f3 (by rw [v2, v3, sub_zero])
    obtain ⟨f5, v5⟩ := z_fma fl fH f4 (by rw [l0, v4]; ring)
    obtain ⟨f6, v6⟩ := z_add g1 f5 (by rw [v1, v5]; ring)
    exact ⟨f6, by rw [v6, hy0, zero_mul, g0]⟩
  obtain ⟨g1, g2, s1, s2, s3⟩ := lnTail fh hk hl hy hy1
  set ℓ := y * Real.log 2
  set rh := val (lnHead h).1
  set A := val l * val (d64 wLnH)
  set t := val (lnHead h).2
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη := η_tiny
  have hℓ1 : |ℓ| ≤ 750 := by
    rw [abs_mul, abs_of_pos Mathri.Real.log2_pos]
    nlinarith only [hy1, Mathri.Real.log2_lt, abs_nonneg y]
  have hℓ0 : 1 / 2 ^ 55 ≤ |ℓ| := by
    rw [abs_mul, abs_of_pos Mathri.Real.log2_pos]
    nlinarith only [hy, Mathri.Real.log2_gt]
  -- crude bounds for finiteness
  have brh : |rh| ≤ 760 := by
    have h1 := abs_add_le (rh + A + t - ℓ) (-(A + t) + ℓ)
    rw [show rh + A + t - ℓ + (-(A + t) + ℓ) = rh by ring] at h1
    have h2 := abs_add_le (-(A + t)) ℓ
    have h3 := abs_add_le A t
    rw [abs_neg] at h2
    linarith only [h1, h2, h3, s1, s2, s3, hℓ1, abs_nonneg ℓ]
  have bt : |t| ≤ 1 := by linarith only [s3, hℓ1, abs_nonneg ℓ]
  have bA : |A| ≤ 1 := by linarith only [s2, hℓ1, abs_nonneg ℓ]
  have fe : Fin64 ((lnHead h).1 * d64 wE63) := mul_fin g1 fE (big1023 (by
    rw [vE, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 63)]; linarith only [brh]))
  have ee := roundAt_err (rh * (1 / 2 ^ 63))
  rw [← vE, ← mul_val fe, vE, hu] at ee
  set e := val ((lnHead h).1 * d64 wE63)
  have be : |e| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub e (rh * (1 / 2 ^ 63))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 63)] at this ee
    linarith only [this, ee, brh, hη]
  have fm1 : Fin64 ((lnHead h).2 - (lnHead h).1 * d64 wE63) := sub_fin g2 fe (big1023 (by
    have := abs_sub t e; linarith only [this, bt, be]))
  have fm2 : Fin64 ((lnHead h).2 + (lnHead h).1 * d64 wE63) := add_fin g2 fe (big1023 (by
    have := abs_add_le t e; linarith only [this, bt, be]))
  have em1 := roundAt_err (t - e)
  have em2 := roundAt_err (t + e)
  rw [← sub_val fm1, hu] at em1
  rw [← add_val fm2, hu] at em2
  set m1 := val ((lnHead h).2 - (lnHead h).1 * d64 wE63)
  set m2 := val ((lnHead h).2 + (lnHead h).1 * d64 wE63)
  have bm1 : |m1| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub m1 (t - e); have := abs_sub t e
    linarith only [‹|m1| - |t - e| ≤ _›, this, em1, bt, be, hη]
  have bm2 : |m2| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub m2 (t + e); have := abs_add_le t e
    linarith only [‹|m2| - |t + e| ≤ _›, this, em2, bt, be, hη]
  have fd1 : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 - (lnHead h).1 * d64 wE63)) :=
    fma_fin fl fH fm1 (big1023 (by have := abs_add_le A m1; linarith only [this, bA, bm1]))
  have fd2 : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + (lnHead h).1 * d64 wE63)) :=
    fma_fin fl fH fm2 (big1023 (by have := abs_add_le A m2; linarith only [this, bA, bm2]))
  have ed1 := roundAt_err (A + m1)
  have ed2 := roundAt_err (A + m2)
  rw [← fma_val fd1, hu] at ed1
  rw [← fma_val fd2, hu] at ed2
  set d1 := val (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 - (lnHead h).1 * d64 wE63))
  set d2 := val (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + (lnHead h).1 * d64 wE63))
  have bd1 : |d1| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub d1 (A + m1); have := abs_add_le A m1
    linarith only [‹|d1| - |A + m1| ≤ _›, this, ed1, bA, bm1, hη]
  have bd2 : |d2| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub d2 (A + m2); have := abs_add_le A m2
    linarith only [‹|d2| - |A + m2| ≤ _›, this, ed2, bA, bm2, hη]
  have k1 : Fin64 ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH)
      ((lnHead h).2 - (lnHead h).1 * d64 wE63)) := add_fin g1 fd1 (big1023 (by
    have := abs_add_le rh d1; linarith only [this, brh, bd1]))
  have k2 : Fin64 ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH)
      ((lnHead h).2 + (lnHead h).1 * d64 wE63)) := add_fin g1 fd2 (big1023 (by
    have := abs_add_le rh d2; linarith only [this, brh, bd2]))
  obtain ⟨zp, zn, -, hne⟩ := ln_ziv_real s1 s2 s3 hℓ0 ee em1 ed1 em2 ed2 hη
  have v1 := add_val k1
  have v2 := add_val k2
  refine ⟨k1, ?_⟩
  rcases lt_trichotomy rh 0 with hn | h0 | hp
  · obtain ⟨c1, c2⟩ := zn hn
    have m1 := Model.roundAt_mono fmt c1
    have m2 := Model.roundAt_mono fmt c2
    rw [← v1] at m2; rw [← v2, ← heq] at m1
    exact le_antisymm m1 m2
  · exact absurd h0 hne
  · obtain ⟨c1, c2⟩ := zp hp
    have m1 := Model.roundAt_mono fmt c1
    have m2 := Model.roundAt_mono fmt c2
    rw [← v1] at m1; rw [← v2, ← heq] at m2
    exact le_antisymm m1 m2

/-- **`p0` is faithful**, with no axiom. -/
theorem lnFn_faithful {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (name : String) :
    LogSpec64 (lnFn W name).run 0 := by
  rw [show (lnFn W name).run = lnF W from funext (lnFn_run W name)]
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  unfold lnF
  rw [l64Shell_pos _ hx hpos, zpow_zero, one_mul, Mathri.Real.log_eq_logb2]
  obtain ⟨g1, g2, e1, e2, e3⟩ := l64Main_spec hI hx hpos
  exact lnP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) g1 g2 e1 e2 e3
    (abs_logb2_le64 hx hpos)

end Mathri.Log
