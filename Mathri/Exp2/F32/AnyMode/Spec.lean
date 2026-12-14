/-
The shell `e2FGW` of the binary32 `exp2`-family programs with their last rounding on the words, as
`Mathri.Exp2.F32.Spec` has it for `e2FG`: `+∞` from `hi` up, `+0` below `lo`, `fin x` between,
and the non-finite inputs. `e2_range45`: a kernel within `2^-45` below `2^(128 - 2^-17)` is within
the binary32 range.
-/
module

public import Mathri.Exp2.F32.Spec
import Mathri.Exp2.F32.AnyMode.Fn
import Mathri.Exp2.F32.AnyMode.Red
public import Mathri.Exp2.F32.AnyMode.Kernel
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word32_toNat word_abs_toNat inf32 ninf32 zero32)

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

/-- **The kernel in any mode**: within `2^-45·2^x` of `2^x` for `-150 < x < 128`, from the
reduction in any mode (`e2RedM`) and the core in any mode (`e2CoreM_spec`, within `2^-46`). -/
private theorem e2KerM_spec (m : Mode) {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 < F32.val x) (hhi : F32.val x < 128) :
    Fin64 (e2KerM m W x) ∧
      |val (e2KerM m W x) - (2 : ℝ) ^ F32.val x| ≤ 1 / 2 ^ 45 * (2 : ℝ) ^ F32.val x := by
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits, -, -, -⟩ := e2RedM m hx hlo.le hhi
  obtain ⟨hf, hc⟩ := e2CoreM_spec m hI hP (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
  refine ⟨hf, ?_⟩
  set y := val (e2KerM m W x)
  set r := val (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH)) (f64w wSH)))
  set X := F32.val x with hXd
  set A := (2 : ℝ) ^ ((k : ℝ) / 64 + r) with hAd
  set B := (2 : ℝ) ^ X with hBd
  have hB0 : 0 < B := Mathri.Real.two_rpow_pos _
  have hAB : A = B * 2 ^ ((k : ℝ) / 64 + r - X) := by
    rw [hBd, hAd, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have hd : |(k : ℝ) / 64 + r - X| ≤ 1 / 2 ^ 56 := by
    rw [show (k : ℝ) / 64 + r - X = r - (X - k / 64) by ring]; exact hrd
  have hε := two_rpow_sub_one_small56 hd
  set ε := (2 : ℝ) ^ ((k : ℝ) / 64 + r - X) - 1 with hεd
  have hAB' : A - B = B * ε := by rw [hAB, hεd]; ring
  have hA : A ≤ B * (1 + 14 / 10 / 2 ^ 56) := by
    have : A = B + B * ε := by linarith
    rw [this]
    have : B * ε ≤ B * (14 / 10 / 2 ^ 56) :=
      mul_le_mul_of_nonneg_left ((le_abs_self ε).trans hε) hB0.le
    linarith
  have hyA : |y - A| ≤ 1 / 2 ^ 46 * A := hc
  have h2 : |A - B| ≤ B * (14 / 10 / 2 ^ 56) := by
    rw [hAB', abs_mul, abs_of_pos hB0]; exact mul_le_mul_of_nonneg_left hε hB0.le
  have h3 : 1 / 2 ^ 46 * A ≤ 1 / 2 ^ 46 * (B * (1 + 14 / 10 / 2 ^ 56)) :=
    mul_le_mul_of_nonneg_left hA (by norm_num)
  have h4 := abs_sub_le y A B
  have h5 : (1 : ℝ) / 2 ^ 46 * (1 + 14 / 10 / 2 ^ 56) + 14 / 10 / 2 ^ 56 ≤ 1 / 2 ^ 45 := by norm_num
  have h6 : 1 / 2 ^ 46 * (B * (1 + 14 / 10 / 2 ^ 56)) + B * (14 / 10 / 2 ^ 56) ≤ 1 / 2 ^ 45 * B := by
    have := mul_le_mul_of_nonneg_right h5 hB0.le
    linarith only [this]
  linarith only [h4, hyA, h2, h3, h6]

/-- The ends and the non-finite inputs of `exp2`, for any last step. -/
private theorem e2W_ends (fin : Binary32 → Binary32) : Exp2SpecEnds32 (e2FGW wHi32 wLo32 fin) := by
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := wLo_spec
  obtain ⟨hn, hi, hni⟩ := e2FGW_special wHi32 wLo32 fin
  refine ⟨fun x hx h => e2FGW_hi fin hHf hx (by rw [hHv]; exact h),
    fun x hx h => e2FGW_lo fin hHf hLf hx (by rw [hHv]; linarith) (by rw [hLv]; linarith), hn, hi,
    hni⟩

/-- **`mathri_exp2f_p0` is faithful in every rounding mode**, with no axiom. -/
theorem e2FnW_faithful {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) (name : String) (m : Mode) :
    Exp2Spec32 ((e2FnW W name).runM m) 0 := by
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := wLo_spec
  have hrun : (e2FnW W name).runM m = e2FGW wHi32 wLo32 (fun x => F32.rndWF (e2KerM m W x)) :=
    funext (e2FnW_runM m W name)
  rw [hrun]
  refine ⟨?_, e2W_ends _⟩
  intro x hx hhi
  rw [zpow_zero, one_mul]
  have h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHi32 : Binary32) := by
    rw [hHv]; exact hhi
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLo32 : Binary32)
  · rw [e2FGW_lo _ hHf hLf hx h1 h2]
    have hl : F32.val x ≤ -150 := f32_le_m150 hx (by rw [hLv] at h2; exact h2)
    obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    have := F32.faithful (z := (2 : ℝ) ^ F32.val x) (s := (2 : ℝ) ^ F32.val x)
      (by rw [sub_self, abs_zero]
          linarith [le_trans (by positivity) (F32.ulp_ge ((2 : ℝ) ^ F32.val x))])
    rw [roundAt_two_rpow_tiny hl] at this
    rw [zero32, hzv]; push_cast; exact this
  · push Not at h2
    rw [e2FGW_main _ hHf hLf hx h1 h2]
    have hlo : -150 < F32.val x := by rw [hLv] at h2; linarith
    obtain ⟨hf, hb⟩ := e2KerM_spec m hI hP hx hlo hhi
    obtain ⟨f', hw⟩ := F32.rndWF_spec hf (e2_range45 (f32_lt_128 hx hhi) hb)
    refine ⟨f', F32.faithful_of_le hw (hb.trans ?_)⟩
    have h := F32.half_ulp_rel ((2 : ℝ) ^ F32.val x)
    have h0 := Mathri.Real.two_rpow_pos (F32.val x)
    rw [abs_of_pos h0] at h
    have : (1 : ℝ) / 2 ^ 45 ≤ 2 ^ (-25 : ℤ) := by norm_num
    nlinarith

/-- The same in round-to-nearest, for `Mathri.Exp2.CertifiedExp2f`. -/
theorem e2FnW_faithful_rn {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) (name : String) :
    Exp2Spec32 (e2FnW W name).run 0 := by
  have h := e2FnW_faithful hI hP name .nearest
  rwa [show (e2FnW W name).runM .nearest = (e2FnW W name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Exp2
