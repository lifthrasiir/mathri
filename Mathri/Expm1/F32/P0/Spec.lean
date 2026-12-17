/-
The binary32 `expm1` `p0` programs are faithful in every rounding mode, with no axiom
(`em1P0F_spec`), with FMA and without:

* `0 < |x| < 2^-10`: the polynomial is within `2^-29·|e^x - 1|` (`em1SmallM_err`);
* `2^-10 ≤ |x|`, `-18 < x < 0x1.62e43p6`: the kernel `K` of `expf_p0` is within `2^-45·e^x` of
  `e^x` (`Mathri.Exp.efKerFmaM_spec`, `Mathri.Exp.efKerM_spec`), and `e^x ≤ 1025·|e^x - 1|`
  there (`exp_le_expm1`), so `K - 1`, rounded in the mode, is within `2^-34·|e^x - 1|`;
* `x ≤ -18`: `-1`, within half an ulp of `e^x - 1 ∈ (-1, -1 + 2^-25)`;
* the last rounding is at least as close as `RN` in every mode (`Mathri.F32.rndBF_spec`), which
  gives a result within one ulp (`Mathri.F32.NearLast.faithful`);
* `±0`, `±∞`, NaN and `x ≥ 128·log 2` by evaluation and the words.
-/
module

public import Mathri.Expm1.F32.P0.Fn
public import Mathri.Exp.F32.P0.Spec
import Mathri.Expm1.F32.P0.Small
import Mathri.Expm1.F32.Word
import Mathri.Expm1.F32.Bounds
import Mathri.Expm1.Real
import Mathri.Exp.F32.Spec
import Mathri.Exp2.F32.Spec
import Mathri.F32.LastRnd
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem two_u : 2 * u = 1 / 2 ^ 52 := by norm_num

private theorem two_eta : 2 * η = 1 / 2 ^ 1074 := by norm_num

/-- The kernel's range: `-150 < x/log 2 < 129`. -/
private theorem ker_range {X : ℝ} (hlo : -18 < X) (hhi : X < 11629080 / 2 ^ 17) :
    -150 < X / Real.log 2 ∧ X / Real.log 2 < 129 := by
  have l0 := Mathri.Real.log2_pos
  have l1 := log2_lo
  have l2 : (69 / 100 : ℝ) ≤ (Mathri.Real.ln2Lo : ℝ) := by unfold Mathri.Real.ln2Lo; norm_num
  constructor
  · rw [lt_div_iff₀ l0]; nlinarith only [hlo, l1, l2]
  · rw [div_lt_iff₀ l0]; nlinarith only [hhi, l1, l2]

/-- **The kernel path**: `K - 1` rounded in the mode, against `e^x - 1`. -/
theorem em1Main (m : Mode) (fma : Bool) {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : 1 / 2 ^ 10 ≤ |F32.val x|) (hlo : -18 < F32.val x)
    (hhi : F32.val x < 11629080 / 2 ^ 17) :
    Fin64 (sub64M m (em1KerM m fma E x) (f64w wOne)) ∧
      |val (sub64M m (em1KerM m fma E x) (f64w wOne)) - (Real.exp (F32.val x) - 1)| ≤
        1 / 2 ^ 34 * |Real.exp (F32.val x) - 1| ∧
      |val (sub64M m (em1KerM m fma E x) (f64w wOne))| ≤ 16777215 * 2 ^ (104 : ℤ) := by
  obtain ⟨r1, r2⟩ := ker_range hlo hhi
  have hK : Fin64 (em1KerM m fma E x) ∧
      |val (em1KerM m fma E x) - Real.exp (F32.val x)| ≤ 1 / 2 ^ 45 * Real.exp (F32.val x) := by
    cases fma
    · exact efKerM_spec m hI hP hx r1 r2
    · exact efKerFmaM_spec m hI hP x hx r1 r2
  obtain ⟨fK, eK⟩ := hK
  obtain ⟨f1, v1⟩ := wOne_spec
  set X := F32.val x
  set K := val (em1KerM m fma E x)
  have he := Real.exp_pos X
  have htop := exp_le_top hx hhi
  have hK1 : |K - val (f64w wOne)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1]
    have := abs_le.1 eK
    have h2 : (2 : ℝ) ^ 130 ≤ 2 ^ (1023 : ℤ) := by
      rw [show (2 : ℝ) ^ 130 = 2 ^ (130 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [abs_le]; constructor <;> nlinarith only [this, htop, he, h2]
  obtain ⟨fD, eD⟩ := subM_err m fK f1 hK1
  rw [v1, two_u, two_eta] at eD
  refine ⟨fD, ?_, ?_⟩
  · have hL := exp_le_expm1 h0
    set F := Real.exp X - 1
    have hF0 : 0 ≤ |F| := abs_nonneg F
    have hKF : |(K - 1) - F| ≤ 1 / 2 ^ 45 * Real.exp X := by
      rw [show (K - 1) - F = K - Real.exp X by simp only [F]; ring]; exact eK
    have hK1F : |K - 1| ≤ |F| + 1 / 2 ^ 45 * Real.exp X := by
      have := abs_sub_abs_le_abs_sub (K - 1) F; linarith only [this, hKF]
    have hFmin : 1 / 2 ^ 37 ≤ |F| := by
      have : Real.exp (-18) ≤ Real.exp X := Real.exp_le_exp.2 hlo.le
      have h18 : (1 : ℝ) / 2 ^ 26 ≤ Real.exp (-18) := by
        have e : Real.exp (-18) * Real.exp 18 = 1 := by rw [← Real.exp_add]; simp
        have : (0 : ℝ) < Real.exp 18 := Real.exp_pos _
        have h3 : Real.exp 18 ≤ 2 ^ 26 := by
          have := Real.exp_one_lt_d9
          have h4 : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h4]
          calc Real.exp 1 ^ 18 ≤ (2.7182818286 : ℝ) ^ 18 :=
                pow_le_pow_left₀ (Real.exp_pos 1).le this.le 18
            _ ≤ 2 ^ 26 := by norm_num
        rw [div_le_iff₀ (by norm_num)]
        nlinarith only [e, h3, this]
      nlinarith only [hL, this, h18]
    have t := abs_sub_le (val (sub64M m (em1KerM m fma E x) (f64w wOne))) (K - 1) F
    have a1 : 1 / 2 ^ 45 * Real.exp X ≤ 1 / 2 ^ 45 * (1025 * |F|) :=
      mul_le_mul_of_nonneg_left hL (by norm_num)
    have a2 : 1 / 2 ^ 52 * |K - 1| ≤ 1 / 2 ^ 52 * (|F| + 1 / 2 ^ 45 * (1025 * |F|)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hK1F, a1]) (by norm_num)
    have a3 : (1 : ℝ) / 2 ^ 1074 ≤ |F| / 2 ^ 1000 := by
      have := div_le_div_of_nonneg_right hFmin (by positivity : (0 : ℝ) ≤ 2 ^ 1000)
      linarith only [this, show (1 : ℝ) / 2 ^ 37 / 2 ^ 1000 = 1 / 2 ^ 1037 by norm_num]
    linarith only [t, eD, hKF, a1, a2, a3, hF0]
  · -- `|D| ≤ 2^128·(1 - 2^-21)`
    have hK0 := abs_le.1 eK
    have hKt : K - 1 ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) * (1 + 1 / 2 ^ 45) := by
      nlinarith only [hK0, htop, he]
    have hKb : -2 ≤ K - 1 := by nlinarith only [hK0, he]
    have hKa : |K - 1| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) * (1 + 1 / 2 ^ 45) := by
      rw [abs_le]; constructor <;> linarith only [hKt, hKb]
    have := abs_sub_abs_le_abs_sub (val (sub64M m (em1KerM m fma E x) (f64w wOne))) (K - 1)
    have h3 : 1 / 2 ^ 52 * |K - 1| ≤ 1 / 2 ^ 52 * (2 ^ 128 * (1 - 1 / 2 ^ 20) * (1 + 1 / 2 ^ 45)) :=
      mul_le_mul_of_nonneg_left hKa (by norm_num)
    rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]
    linarith only [this, eD, hKa, h3]

/-! ## The model's branches -/

private theorem mask_toNat : (0x7fffffff#32).toNat = 2 ^ 31 - 1 := rfl

/-- The branch of `|x| < 2^-10`. -/
private theorem em1P0F_small (m : Mode) (fma : Bool) (E : EfWords) {x : Binary32}
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3a800000) :
    em1P0F m fma E x = F32.rndBF m (em1SmallM m fma (extM m x)) := by
  unfold em1P0F
  dsimp only
  rw [F32.ax_toNat, ite_eq_left (by
    rw [show (BitVec.ofNat 32 wSmall).toNat = 0x3a800000 from rfl]; exact h)]

/-- The kernel's branch. -/
private theorem em1P0F_main (m : Mode) (fma : Bool) (E : EfWords) {x : Binary32}
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3a800000)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 <
      if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then 0x41900000 else 0x42b17218) :
    em1P0F m fma E x = F32.rndBF m (sub64M m (em1KerM m fma E x) (f64w wOne)) := by
  unfold em1P0F
  dsimp only
  rw [F32.ax_toNat, show (BitVec.ofNat 32 wSmall).toNat = 0x3a800000 from rfl, ite_eq_right h1,
    F32.word32_toNat, mask_toNat]
  rw [ite_eq_left]
  have hw := F32.bits32_lt x
  by_cases hn : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
  · rw [ite_eq_left hn] at h2
    rw [ite_eq_left (by omega)]; exact h2
  · rw [ite_eq_right hn] at h2
    rw [ite_eq_right (by omega)]; exact h2

/-- From the end of the kernel's range up to `∞`. -/
private theorem em1P0F_big (m : Mode) (fma : Bool) (E : EfWords) {x : Binary32}
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3a800000)
    (h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 <
      if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then 0x41900000 else 0x42b17218)
    (h3 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800001) :
    em1P0F m fma E x = if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then mone32 else F32.inf32 := by
  have hw := F32.bits32_lt x
  unfold em1P0F
  dsimp only
  rw [F32.ax_toNat, show (BitVec.ofNat 32 wSmall).toNat = 0x3a800000 from rfl, ite_eq_right h1,
    F32.word32_toNat, mask_toNat]
  by_cases hn : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
  · rw [ite_eq_left hn] at h2
    rw [ite_eq_left (by omega : 2 ^ 31 - 1 < ExecFloat.Binary.toNatBits x),
      show (BitVec.ofNat 32 wM18).toNat = 0x41900000 from rfl, ite_eq_right h2,
      ite_eq_left (by rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl]; exact h3),
      ite_eq_left (by omega), ite_eq_left hn]
    rfl
  · rw [ite_eq_right hn] at h2
    rw [ite_eq_right (by omega : ¬ 2 ^ 31 - 1 < ExecFloat.Binary.toNatBits x),
      show (BitVec.ofNat 32 wHi).toNat = 0x42b17218 from rfl, ite_eq_right h2,
      ite_eq_left (by rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl]; exact h3),
      ite_eq_right (by omega), ite_eq_right hn]
    rfl

/-! ## The ends -/

theorem em1P0F_nan (m : Mode) (fma : Bool) (E : EfWords) {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) : ExecFloat.Binary.isNaN (em1P0F m fma E x) = true := by
  have hn := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
  have hw := F32.bits32_lt x
  unfold em1P0F
  dsimp only
  rw [F32.ax_toNat, show (BitVec.ofNat 32 wSmall).toNat = 0x3a800000 from rfl,
    ite_eq_right (by omega), F32.word32_toNat, mask_toNat]
  by_cases hs : 2 ^ 31 - 1 < ExecFloat.Binary.toNatBits x
  · rw [ite_eq_left hs, show (BitVec.ofNat 32 wM18).toNat = 0x41900000 from rfl, ite_eq_right (by omega),
      ite_eq_right (by rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl]; exact hn)]
    decide
  · rw [ite_eq_right hs, show (BitVec.ofNat 32 wHi).toNat = 0x42b17218 from rfl, ite_eq_right (by omega),
      ite_eq_right (by rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl]; exact hn)]
    decide

theorem em1P0F_inf (m : Mode) (fma : Bool) (E : EfWords) :
    em1P0F m fma E F32.inf32 = F32.inf32 ∧ em1P0F m fma E F32.ninf32 = mone32 := by
  constructor <;>
  · unfold em1P0F
    simp +decide only [F32.inf32, F32.ninf32, mone32, ite_true, ite_false]

theorem em1P0F_zero (m : Mode) (fma : Bool) (E : EfWords) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x = 0) : em1P0F m fma E x = x := by
  rcases zero_cases hx h0 with rfl | rfl
  · rw [em1P0F_small m fma E (by decide)]
    cases fma <;> cases m <;>
      float_decide [em1SmallM, extM, F32.rndBF, F32.rndWF, mul64M, add64M, fma64M, f64w, wOne,
        wHalf, wC3]
  · rw [em1P0F_small m fma E (by decide)]
    cases fma <;> cases m <;>
      float_decide [em1SmallM, extM, F32.rndBF, F32.rndWF, mul64M, add64M, fma64M, f64w, wOne,
        wHalf, wC3]

/-- From `128·log 2` up, `+∞`. -/
theorem em1P0F_hi (m : Mode) (fma : Bool) (E : EfWords) {x : Binary32} (hx : F32.Fin32 x)
    (h : 128 * Real.log 2 ≤ F32.val x) : em1P0F m fma E x = F32.inf32 := by
  have h' := ef_hi' hx h
  rw [wHiE_spec.2] at h'
  have hX0 : 0 < F32.val x := lt_of_lt_of_le (by norm_num) h'
  have hpos : ¬ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := fun hn =>
    absurd ((neg_iff hx hX0.ne').1 hn) (not_lt.2 hX0.le)
  have habs : |F32.val x| = F32.val x := abs_of_pos hX0
  have hge : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b17218 := by
    rw [ax_lt_iff hx (by norm_num), waHi, habs]; exact not_lt.2 h'
  have hfin := F32.fin_ax hx
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hfin
  rw [em1P0F_big m fma E (by omega) (by rw [ite_eq_right hpos]; exact hge) (by omega), ite_eq_right hpos]

/-! ## The whole function -/

/-- **`p0` in every mode**, with or without FMA, for any instance of the kernel of `expf`. -/
theorem em1P0F_spec (m : Mode) (fma : Bool) {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) :
    Expm1Spec32 (em1P0F m fma E) 0 := by
  have hR : F32.NearLast (F32.rndBF m) := fun _ hy hr => F32.rndBF_spec m hy hr
  refine ⟨fun x hx hlt => ?_, fun x hx h => em1P0F_hi m fma E hx h, fun x hx => em1P0F_nan m fma E hx,
    (em1P0F_inf m fma E).1, (em1P0F_inf m fma E).2, fun x hx h0 => em1P0F_zero m fma E hx h0⟩
  rw [zpow_zero, one_mul]
  have hw := F32.bits32_lt x
  have hfin := F32.fin_ax hx
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hfin
  by_cases h0 : F32.val x = 0
  · rw [em1P0F_zero m fma E hx h0]
    refine ⟨hx, ?_⟩
    simp only [h0, Real.exp_zero, sub_self, abs_zero]
    simpa using F32.ulp_ge 0
  have hsign := neg_iff hx h0
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3a800000
  · -- the polynomial
    rw [em1P0F_small m fma E hs]
    have hX : |F32.val x| ≤ 1 / 2 ^ 10 := by
      have := (ax_lt_iff hx (by norm_num)).1 hs; rw [wa10] at this; exact this.le
    obtain ⟨fy, ey⟩ := em1SmallM_err m fma hx h0 hX
    refine hR.faithful fy ?_ (ey.trans ?_)
    · have hF : |Real.exp (F32.val x) - 1| ≤ 1 := by
        have := Real.abs_exp_sub_one_le (hX.trans (by norm_num)); linarith only [this, hX]
      have := abs_sub_abs_le_abs_sub (val (em1SmallM m fma (extM m x))) (Real.exp (F32.val x) - 1)
      have h1 : 1 / 2 ^ 29 * |Real.exp (F32.val x) - 1| ≤ 1 := by
        nlinarith only [hF, abs_nonneg (Real.exp (F32.val x) - 1)]
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]
      linarith only [this, ey, hF, h1]
    · rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 <
      if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then 0x41900000 else 0x42b17218
  · -- the kernel
    rw [em1P0F_main m fma E hs hm]
    have hX0 : 1 / 2 ^ 10 ≤ |F32.val x| := by
      have := mt (ax_lt_iff hx (by norm_num)).2 hs; rw [wa10] at this; exact not_lt.1 this
    have hb : -18 < F32.val x ∧ F32.val x < 11629080 / 2 ^ 17 := by
      by_cases hn : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
      · rw [ite_eq_left hn] at hm
        have := (ax_lt_iff hx (by norm_num)).1 hm; rw [wa18] at this
        have hneg := hsign.1 hn
        rw [abs_of_neg hneg] at this
        constructor <;> linarith only [this, hneg]
      · rw [ite_eq_right hn] at hm
        have := (ax_lt_iff hx (by norm_num)).1 hm; rw [waHi] at this
        have hpos : 0 ≤ F32.val x := by by_contra hc; exact hn (hsign.2 (not_le.1 hc))
        rw [abs_of_nonneg hpos] at this
        constructor <;> linarith only [this, hpos]
    obtain ⟨fD, eD, bD⟩ := em1Main m fma hI hP hx hX0 hb.1 hb.2
    refine hR.faithful fD bD (eD.trans ?_)
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  · -- from the end of the kernel's range on: only `x ≤ -18` is below `128·log 2`
    rw [em1P0F_big m fma E hs hm (by omega)]
    have hn : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra hn
      rw [ite_eq_right hn] at hm
      have := mt (ax_lt_iff hx (by norm_num)).2 hm
      rw [waHi, not_lt] at this
      have hpos : 0 ≤ F32.val x := by by_contra hc; exact hn (hsign.2 (not_le.1 hc))
      rw [abs_of_nonneg hpos] at this
      have h2 := ef_hi_of hlt
      rw [wHiE_spec.2] at h2
      linarith only [this, h2]
    rw [ite_eq_left hn] at hm ⊢
    have hneg := hsign.1 hn
    have h18 : F32.val x ≤ -18 := by
      have := mt (ax_lt_iff hx (by norm_num)).2 hm
      rw [wa18, not_lt, abs_of_neg hneg] at this; linarith only [this]
    obtain ⟨fm, vm⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
    refine ⟨fm, ?_⟩
    rw [show mone32 = ExecFloat.Binary.ofNatBits 0xbf800000 from rfl, vm]
    -- `e^x - 1 ∈ (-1, -1 + 2^-25)`, whose ulp is `2^-24`
    have he0 := Real.exp_pos (F32.val x)
    have he1 : Real.exp (F32.val x) ≤ 1 / 2 ^ 25 := by
      have h1 : Real.exp (F32.val x) ≤ Real.exp (-18) := Real.exp_le_exp.2 h18
      have h3 : 2 ^ 25 ≤ Real.exp 18 := by
        have := Real.exp_one_gt_d9
        have h4 : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        calc (2 : ℝ) ^ 25 ≤ (2.7182818283 : ℝ) ^ 18 := by norm_num
          _ ≤ Real.exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) this.le 18
      have e : Real.exp (-18) * Real.exp 18 = 1 := by rw [← Real.exp_add]; simp
      have h5 : (0 : ℝ) < Real.exp 18 := Real.exp_pos _
      have h6 : Real.exp (-18) ≤ 1 / 2 ^ 25 := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith only [e, h3, h5]
      linarith only [h1, h6]
    have hu := F32.half_ulp_rel (Real.exp (F32.val x) - 1)
    rw [abs_of_neg (by linarith only [he1]), show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at hu
    push_cast
    rw [show (-1 : ℝ) - (Real.exp (F32.val x) - 1) = -Real.exp (F32.val x) by ring, abs_neg,
      abs_of_pos he0]
    have hu0 : 0 ≤ F32.ulp (Real.exp (F32.val x) - 1) := by
      exact le_trans (by positivity) (F32.ulp_ge (Real.exp (F32.val x) - 1))
    nlinarith only [hu, he1, he0, hu0]

/-- A spec in round-to-nearest of `runM` is one of `run`. -/
theorem expm1Spec32_rn {f : Mathri.IR.Fn1} {p : ℤ} (h : Expm1Spec32 (f.runM .nearest) p) :
    Expm1Spec32 f.run p := by
  rwa [show f.runM .nearest = f.run from funext (Mathri.IR.Fn1.runM_nearest _)] at h

end Mathri.Expm1
