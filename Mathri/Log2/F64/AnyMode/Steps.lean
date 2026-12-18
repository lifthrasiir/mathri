/-
Steps of the body of the binary64 `log2` program of every rounding mode
(`Mathri.Log2.l2mBody`), each in any mode `m`:

* `rdM`, `rd_of`: a rounding in the mode `m` as `RD` (twice the error bound of round-to-nearest);
* `l2m_sub1`: Sterbenz near `1`, `v - 1` exact, and `0` or at least `2^-53` in magnitude;
* `l2m_f2s`: the first step of Fast2Sum on `s0` and `th`, then `e`;
* `addM0`, `mulM0`, `fmaM0`: an operation whose exact result is `0` gives `0`.
-/
module

public import Mathri.IR.Mode64
public import Mathri.Log2.F64.AnyMode.Err
public import Mathri.F64.ModeDD
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The error of a rounding in any mode as `RD`. -/
theorem rdM {x z : ℝ} (h : |x - z| ≤ 2 * u * |z| + 2 * η) : RD x z := by
  have := η_le; rw [u_eq] at h; unfold RD; linarith only [h, this]

/-- A rounding in the mode `m` as `RD`. -/
theorem rd_of (m : Mode) {x X : ℝ} (h : x = Model.roundAt fmt X m) : RD x X := by
  rw [h]; exact rdM (roundAtM_err m X)

/-- Sterbenz near `1` in any mode: `v - 1` is exact, and nonzero only from `2^-53` up. -/
theorem l2m_sub1 (m : Mode) {v one : Binary64} (fv : Fin64 v) (fone : Fin64 one)
    (vone : val one = 1) (h1 : 1 / 2 ≤ val v) (h2 : val v ≤ 2) :
    Fin64 (ExecFloat.Binary.sub v one m) ∧ val (ExecFloat.Binary.sub v one m) = val v - 1 ∧
      (val v - 1 = 0 ∨ 1 / 2 ^ 53 ≤ |val v - 1|) := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fv) (-1) (by
    rw [abs_of_pos (by linarith only [h1])]; norm_num; exact h1)
  rw [show (-1 : ℤ) - 52 = -53 by norm_num] at hn
  have hd : val v - 1 = ((n - 2 ^ 53 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
    rw [hn]; push_cast; ring_nf
  have hnb : |n - 2 ^ 53| ≤ 2 ^ 53 := by
    have hv1 : |val v - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
    rw [hd, abs_mul, abs_of_pos (two_zpow_pos _)] at hv1
    have : |((n - 2 ^ 53 : ℤ) : ℝ)| ≤ 2 ^ 53 := by
      have e : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
      rw [e] at hv1
      have := mul_le_mul_of_nonneg_right hv1 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      rwa [mul_assoc, one_div, inv_mul_cancel₀ (by norm_num), mul_one, one_mul] at this
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have hv1 : |val v - val one| ≤ 2 ^ (1023 : ℤ) := by
    rw [vone]
    have : |val v - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
    exact this.trans (by norm_num)
  obtain ⟨hf, hv⟩ := subM_exact m fv fone hv1
    (by rw [vone, hd]; exact onGrid_of_int_le _ _ hnb (by norm_num))
  refine ⟨hf, by rw [hv, vone], ?_⟩
  rcases eq_or_ne (n - 2 ^ 53) 0 with h0 | h0
  · left; rw [hd, h0]; simp
  · right
    rw [hd, abs_mul, abs_of_pos (two_zpow_pos _), ← Int.cast_abs]
    have : (1 : ℝ) ≤ ((|n - 2 ^ 53| : ℤ) : ℝ) := by
      have := Int.one_le_abs h0; exact_mod_cast this
    have e : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [e]
    calc (1 : ℝ) / 2 ^ 53 = 1 * (1 / 2 ^ 53) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by norm_num)

/-- The first step of Fast2Sum on `s0` and `th`, then `e`, in any mode. -/
theorem l2m_f2s (m : Mode) {s t : Binary64} (fs : Fin64 s) (ft : Fin64 t)
    (hsb : |val s| ≤ 1100) (htb : |val t| ≤ 1)
    (hts : val s = 0 ∨ (|val t| ≤ |val s| ∧ 6 / 1000 ≤ |val s|)) :
    Fin64 (ExecFloat.Binary.add s t m) ∧
      val (ExecFloat.Binary.add s t m) = Model.roundAt fmt (val s + val t) m ∧
      Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.sub s (ExecFloat.Binary.add s t m) m) t m) ∧
      val (ExecFloat.Binary.add (ExecFloat.Binary.sub s (ExecFloat.Binary.add s t m) m) t m) =
        Model.roundAt fmt (val s + val t - val (ExecFloat.Binary.add s t m)) m := by
  have hbig : (2202 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hst : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  obtain ⟨fh, vh⟩ := addM_spec m fs ft (hst.trans (by linarith only [hbig]))
  set h := ExecFloat.Binary.add s t m
  have hhb : |val h| ≤ 1102 := by
    have he := roundAtM_err m (val s + val t)
    rw [← vh] at he
    have he' := abs_le_of_sub he
    have hb : 2 * u * |val s + val t| + 2 * η ≤ 1 := by
      have := η_le; rw [u_eq]; linarith only [this, hst]
    linarith only [he', hb, hst]
  have hg : OnGrid (val s - val h) := by
    rcases hts with h0 | hts
    · rw [h0, zero_sub]; exact onGrid_neg (onGrid_val fh)
    · rw [vh]
      refine f2s_first_onGrid m (onGrid_val fs) (onGrid_val ft) hts.1 ?_
      exact le_trans (by norm_num) hts.2
  obtain ⟨fd, vd⟩ := subM_exact m fs fh (by
    have := abs_sub (val s) (val h); linarith only [this, hsb, hhb, hbig]) hg
  obtain ⟨fe, ve⟩ := addM_spec m fd ft (by
    rw [vd]; have := abs_add_le (val s - val h) (val t); have := abs_sub (val s) (val h)
    linarith only [this, ‹|val s - val h + val t| ≤ |val s - val h| + |val t|›, hsb, hhb, htb,
      hbig])
  refine ⟨fh, vh, fe, ?_⟩
  rw [ve, vd]; ring_nf

/-- An operation whose exact result is `0` gives `0` in any mode. -/
theorem addM0 (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : val a + val b = 0) : val (ExecFloat.Binary.add a b m) = 0 := by
  obtain ⟨-, v⟩ := addM_exact m fa fb (by rw [h, abs_zero]; positivity) (by rw [h]; exact onGrid_zero)
  rw [v, h]

theorem mulM0 (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : val a * val b = 0) : val (ExecFloat.Binary.mul a b m) = 0 := by
  obtain ⟨-, v⟩ := mulM_exact m fa fb (by rw [h, abs_zero]; positivity) (by rw [h]; exact onGrid_zero)
  rw [v, h]

theorem fmaM0 (m : Mode) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h : val a * val b + val c = 0) : val (ExecFloat.Binary.fma a b c m) = 0 := by
  obtain ⟨-, v⟩ := fmaM_val m fa fb fc (by rw [h, abs_zero]; positivity)
  rw [v, h]; exact roundAtM_of_onGrid m onGrid_zero

end Mathri.Log2
