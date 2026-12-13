/-
The shell `e2FGW` of the binary32 `exp2`-family programs with their last rounding on the words, as
`Mathri.Exp2.F32.Spec` has it for `e2FG`: `+∞` from `hi` up, `+0` below `lo`, `fin x` between,
and the non-finite inputs. `e2_range45`: a kernel within `2^-45` below `2^(128 - 2^-17)` is within
the binary32 range.
-/
import Mathri.Exp2.F32.Spec
import Mathri.Exp2.F32.AnyMode.Fn

namespace Mathri.Exp2

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The shell from `hi` up. -/
theorem e2FGW_hi {hi lo : ℕ} (fin : Binary32 → Binary32)
    (hHf : F32.Fin32 (ExecFloat.Binary.ofNatBits hi : Binary32)) {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val (ExecFloat.Binary.ofNatBits hi : Binary32) ≤ F32.val x) :
    e2FGW hi lo fin x = inf32 := by
  have : ¬ x < (ExecFloat.Binary.ofNatBits hi : Binary32) := by
    rw [F32.lt_iff hx hHf]; linarith
  unfold e2FGW; simp only [e2_finlt hx, this, ite_true, ite_false]; rfl

/-- The shell below `lo`. -/
theorem e2FGW_lo {hi lo : ℕ} (fin : Binary32 → Binary32)
    (hHf : F32.Fin32 (ExecFloat.Binary.ofNatBits hi : Binary32))
    (hLf : F32.Fin32 (ExecFloat.Binary.ofNatBits lo : Binary32)) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32))
    (h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits lo : Binary32)) :
    e2FGW hi lo fin x = zero32 := by
  unfold e2FGW
  simp only [e2_finlt hx, (F32.lt_iff hx hHf).2 h1, (F32.lt_iff hx hLf).2 h2, ite_true]; rfl

/-- The shell between `lo` and `hi`: `fin x`. -/
theorem e2FGW_main {hi lo : ℕ} (fin : Binary32 → Binary32)
    (hHf : F32.Fin32 (ExecFloat.Binary.ofNatBits hi : Binary32))
    (hLf : F32.Fin32 (ExecFloat.Binary.ofNatBits lo : Binary32)) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32))
    (h2 : F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) ≤ F32.val x) :
    e2FGW hi lo fin x = fin x := by
  have : ¬ x < (ExecFloat.Binary.ofNatBits lo : Binary32) := by
    rw [F32.lt_iff hx hLf]; linarith
  unfold e2FGW
  simp only [e2_finlt hx, (F32.lt_iff hx hHf).2 h1, this, ite_true, ite_false]

/-- The shell on the non-finite inputs. -/
theorem e2FGW_special (hi lo : ℕ) (fin : Binary32 → Binary32) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (e2FGW hi lo fin x) = true) ∧
    e2FGW hi lo fin inf32 = inf32 ∧ e2FGW hi lo fin ninf32 = zero32 := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hnf : ¬ F32.Fin32 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hlt : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x7f800000#32).toNat := by
      have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
        by_contra h; exact hnf ((F32.fin_iff_word x).2 h)
      rw [word_abs_toNat _ (hw x), hinf]; have := hw x; omega
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold e2FGW
    simp only [hlt, hne 0x7f800000#32 (by decide), hne 0xff800000#32 (by decide), ite_false]
    decide
  · unfold e2FGW inf32; simp +decide only [ite_true, ite_false]
  · unfold e2FGW ninf32 zero32; simp +decide only [ite_true, ite_false]

/-- A value within `2^-50` of `2^X` is in binary32's finite range. -/
theorem e2_range45 {X y : ℝ} (hX : X ≤ 128 - 1 / 2 ^ 17)
    (hy : |y - (2 : ℝ) ^ X| ≤ 1 / 2 ^ 45 * (2 : ℝ) ^ X) :
    |y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
  rw [F32.posMax_eq]
  have h1 : (2 : ℝ) ^ X ≤ 2 ^ (128 : ℝ) * (1 - 1 / 2 ^ 20) := by
    calc (2 : ℝ) ^ X ≤ 2 ^ ((128 : ℝ) + -(1 / 2 ^ 17)) := Mathri.Real.two_rpow_le (by linarith)
      _ = 2 ^ (128 : ℝ) * 2 ^ (-(1 / 2 ^ 17 : ℝ)) := Mathri.Real.two_rpow_add _ _
      _ ≤ 2 ^ (128 : ℝ) * (1 - 1 / 2 ^ 20) :=
          mul_le_mul_of_nonneg_left two_rpow_m17 (by positivity)
  have e : (2 : ℝ) ^ (128 : ℝ) = 2 ^ (128 : ℕ) := by
    rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e] at h1
  have h0 := Mathri.Real.two_rpow_pos X
  have hy1 := (abs_le.1 hy).1
  have hy2 := (abs_le.1 hy).2
  have hy0 : 0 ≤ y := by
    have : 1 / 2 ^ 45 * (2 : ℝ) ^ X ≤ 2 ^ X := by
      have : (1 : ℝ) / 2 ^ 45 ≤ 1 := by norm_num
      nlinarith
    linarith
  rw [abs_of_nonneg hy0]
  norm_num at h1 hy2 ⊢
  linarith

end Mathri.Exp2
