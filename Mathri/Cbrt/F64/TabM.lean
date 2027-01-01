/-
The reduced argument `t` and the last multiply-add of the programs on the table of `cbrt` in any rounding mode, with FMA or
without: `t_errM` and `out_errM`, the counterparts of `t_err` and `out_err` of `Mathri.Cbrt.F64.Tab`. `rcbrt` uses them too.
-/
module

public import Mathri.F64.MulAddM
public import Mathri.Cbrt.F64.CR.FastD6
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.IR (Mode)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem neg1 : Fin64 (d64 wNeg1) ∧ val (d64 wNeg1) = -1 := by
  obtain ⟨f, v⟩ := of_decodes (show decodes wNeg1 (-1) = true by decide +kernel)
  exact ⟨f, (show val (d64 wNeg1) = _ from v).trans (by norm_num)⟩

/-- `t = s·r - 1`, by one FMA or by a product and a sum, in any mode. -/
theorem t_errM (m : Mode) (b : Bool) {s r : Binary64} (fs : Fin64 s) (fr : Fin64 r)
    (hX : |val s * val r - 1| ≤ 299 / 65536) :
    Fin64 (maM m b s r (d64 wNeg1)) ∧ |val (maM m b s r (d64 wNeg1)) - (val s * val r - 1)| ≤ 1 / 2 ^ 49 := by
  have s1 : |val s * val r| ≤ 2 := by
    have := abs_add_le (val s * val r - 1) 1
    rw [sub_add_cancel, abs_one] at this
    linarith only [this, hX]
  obtain ⟨fo, vo⟩ := neg1
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 60 := by norm_num [η]
  cases b with
  | true =>
    have hz : |val s * val r + val (d64 wNeg1)| ≤ 1 := by
      rw [vo, ← sub_eq_add_neg]; exact hX.trans (by norm_num)
    obtain ⟨f, v⟩ := fmaM_val m fs fr fo (hz.trans (by norm_num))
    have e := roundAtM_err m (val s * val r + val (d64 wNeg1))
    rw [← v, hu] at e
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma s r (d64 wNeg1) m) - _| ≤ _
    rw [show val s * val r - 1 =
      val s * val r + val (d64 wNeg1) by rw [vo]; ring]
    norm_num at e hη hz ⊢
    linarith only [e, hη, hz]
  | false =>
    obtain ⟨f1, e1⟩ := mulM_err m fs fr (s1.trans (by norm_num))
    rw [hu] at e1
    have a1 := abs_le_of_sub e1
    have w := abs_add_le (val (ExecFloat.Binary.mul s r m)) (val (d64 wNeg1))
    rw [show |val (d64 wNeg1)| = 1 by rw [vo]; norm_num] at w
    have s3 : |val (ExecFloat.Binary.mul s r m) + val (d64 wNeg1)| ≤ 2 := by
      have t := abs_add_le (val (ExecFloat.Binary.mul s r m) -
        val s * val r) (val s * val r - 1)
      rw [sub_add_sub_cancel, sub_eq_add_neg _ (1 : ℝ), ← vo] at t
      norm_num at e1 hη hX s1
      linarith only [t, e1, hη, hX, s1]
    obtain ⟨f, e⟩ := addM_err m f1 fo (s3.trans (by norm_num))
    rw [hu] at e
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.add (ExecFloat.Binary.mul s r m)
      (d64 wNeg1) m) - _| ≤ _
    refine (abs_sub_le _ (val (ExecFloat.Binary.mul s r m) +
      val (d64 wNeg1)) _).trans ?_
    rw [show val (ExecFloat.Binary.mul s r m) + val (d64 wNeg1) -
      (val s * val r - 1) =
      val (ExecFloat.Binary.mul s r m) -
        val s * val r by rw [vo]; ring]
    norm_num at e e1 hη s3 s1 ⊢
    linarith only [e, e1, hη, s3, s1]

/-- The underflow term against `h`. -/
theorem eta_leM {h : ℝ} (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |h|) : η ≤ 1 / 2 ^ 100 * |h| := by
  have : η ≤ 1 / 2 ^ 100 * (2 : ℝ) ^ (-900 : ℤ) := by norm_num [η]
  exact this.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))

/-- `h + h·p` in the mode `m`, relatively to `h`. -/
theorem out_errM (m : Mode) (b : Bool) {h p : Binary64} (fh : Fin64 h) (fp : Fin64 p)
    (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val h|) (h2 : |val h| ≤ 2 ^ (400 : ℤ)) (hp : |val p| ≤ 1 / 100) :
    Fin64 (maM m b h p h) ∧ |val (maM m b h p h) - val h * (1 + val p)| ≤ 1 / 2 ^ 51 * |val h| := by
  have g0 := abs_nonneg (val h)
  have hη := eta_leM h1
  have hz : |val h * val p| ≤ |val h| * (1 / 100) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp g0
  have big : 4 * (2 : ℝ) ^ (400 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  generalize (2 : ℝ) ^ (400 : ℤ) = T at *
  cases b with
  | true =>
    obtain ⟨f, v⟩ := fmaM_val m fh fp fh (by
      linarith only [abs_add_le (val h * val p) (val h), hz, h2, big, g0])
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma h p h m) - _| ≤ _
    have e := roundAtM_err m (val h * val p + val h)
    rw [← v, hu] at e
    have s := (abs_add_le (val h * val p) (val h)).trans (add_le_add_left hz _)
    rw [show val h * (1 + val p) = val h * val p + val h by ring]
    linarith only [e, s, hη, g0]
  | false =>
    obtain ⟨f1, e1⟩ := mulM_err m fh fp (by linarith only [hz, h2, big, g0])
    rw [hu] at e1
    have a1 := abs_le_of_sub e1
    have s := abs_add_le (val (ExecFloat.Binary.mul h p m)) (val h)
    obtain ⟨f, e⟩ := addM_err m f1 fh (by linarith only [s, a1, hz, hη, h2, big, g0])
    rw [hu] at e
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.add (ExecFloat.Binary.mul h p m) h m) - _| ≤ _
    have t := abs_sub_le (val (ExecFloat.Binary.add (ExecFloat.Binary.mul h p m) h m))
      (val (ExecFloat.Binary.mul h p m) + val h) (val h * (1 + val p))
    rw [show val (ExecFloat.Binary.mul h p m) + val h - val h * (1 + val p) =
      val (ExecFloat.Binary.mul h p m) - val h * val p by ring] at t
    linarith only [t, e, e1, s, a1, hz, hη, g0]

end Mathri.Cbrt.F64
