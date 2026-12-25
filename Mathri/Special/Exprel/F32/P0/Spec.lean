/-
The promises of the binary32 `exprel`, `log1mexp`, `log1pmx` and `sqrt1pm1` at `p0`: a binary64 value
within `2^-26` relatively, rounded to binary32, is within one ulp (`p0_rnd`); the special inputs by
the word of `x`, the ends of the domains by the value. `exprel` at `0x1.750868p+6`, the last input
of its domain, is below `2^128(1 - 2^-20)` (`exprel_top`), and above `2^128` past it
(`exprel_ovf`).
-/
module

public import Mathri.Special.Exprel.F32.P0.Fn
public import Mathri.Special.Logistic.F32.Shell
import FloatLib.Tactic.Interval
import Mathri.F32.EFT
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel

open Mathri.F64 Mathri.Special.Logistic FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32)

set_option exponentiation.threshold 2000

/-! ## The rounding -/

theorem ulp32_ge (v : ℝ) : 1 / 2 ^ 24 * |v| ≤ F32.ulp v := by
  obtain ⟨c, -, e, h, -⟩ := F32.ulp_spec v
  rw [e]
  rw [zpow_add₀ (by norm_num)] at h
  norm_num at h ⊢; linarith only [h]

/-- **A binary64 within `2^-26` of `F`, rounded, is within an ulp of `F`.** -/
theorem p0_rnd {v : Binary64} (hv : Fin64 v) {F : ℝ} (hm : |val v| ≤ F32.maxR)
    (h : |val v - F| ≤ 1 / 2 ^ 26 * |F|) :
    F32.Fin32 (rndF v) ∧ |F32.val (rndF v) - F| ≤ 2 ^ (0 : ℤ) * F32.ulp F := by
  obtain ⟨f, e⟩ := rnd_spec_max hv hm
  refine ⟨f, ?_⟩
  rw [zpow_zero, one_mul, e]
  refine F32.faithful (h.trans ?_)
  have := ulp32_ge F
  norm_num at this ⊢; linarith only [this, abs_nonneg F]

/-- The bound of `|v|` from one of `|F|`. -/
theorem max_of {v F : ℝ} (hF : |F| ≤ 2 ^ 126) (h : |v - F| ≤ 1 / 2 ^ 26 * |F|) : |v| ≤ F32.maxR := by
  have h1 := abs_sub_abs_le_abs_sub v F
  have h2 := maxR_ge
  have e : (2 : ℝ) ^ 127 = 2 * 2 ^ 126 := by norm_num
  have h3 : 1 / 2 ^ 26 * |F| ≤ 1 * |F| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  linarith only [h1, h2, h3, e, h, hF]

/-! ## The shell -/

section
variable {body : Binary32 → Binary64 → Binary32} {cp cn : BitVec 32}

theorem shG_fin {x : Binary32} (hx : F32.Fin32 x) : shG body cp cn x = body x (extF x) := by
  unfold shG
  simp only [F32.word_abs_toNat _ (F32.bits32_lt x), show (0x7f800000#32).toNat = 0x7f800000 from rfl,
    fin_word.1 hx, decide_true, ite_true]

theorem shG_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (shG body cp cn x) = true := by
  obtain ⟨h1, h2, h3⟩ := nan_word hx
  unfold shG
  simp only [F32.word_abs_toNat _ (F32.bits32_lt x), show (0x7f800000#32).toNat = 0x7f800000 from rfl,
    h1, decide_false, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (by rw [decide_eq_true_eq]; exact fun h => h2 ((word_eq_iff x _ (by norm_num)).1 h)),
    ite_eq_right (by rw [decide_eq_true_eq]; exact fun h => h3 ((word_eq_iff x _ (by norm_num)).1 h))]
  exact nan32

theorem shG_inf : shG body cp cn inf32 = cF32 cp := by
  unfold shG inf32; simp +decide only [ite_true, ite_false]

theorem shG_ninf : shG body cp cn ninf32 = cF32 cn := by
  unfold shG ninf32; simp +decide only [ite_true, ite_false]
end

/-- A nonzero binary32 is `2^-149` at least, and `2^128` at most, in magnitude. -/
theorem val_bounds {x : Binary32} (hx : F32.Fin32 x) :
    |F32.val x| ≤ 2 ^ 128 ∧ (F32.val x ≠ 0 → 1 / 2 ^ 149 ≤ |F32.val x|) := by
  constructor
  · refine (F32.abs_val_le_max hx).trans ?_
    rw [F32.maxR, F32.posMax_eq]; norm_num
  · intro h0
    obtain ⟨m, e, hm, -, he⟩ := F32.onGrid_val hx
    have hg : (0 : ℝ) < 2 ^ e := two_zpow_pos e
    have m0 : m ≠ 0 := by rintro rfl; apply h0; rw [hm]; simp
    have mp : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs m0
    have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    have h3 := mul_le_mul_of_nonneg_right mp hg.le
    rw [hm, abs_mul, abs_of_pos hg]
    norm_num at h2 ⊢; linarith only [h2, h3]

/-- The test `x ≠ 0` of the programs. -/
theorem nz_test {y : Binary64} (hy : Fin64 y) :
    (if decide (y < f64w 0) then true else decide (f64w 0 < y)) = decide (val y ≠ 0) := by
  have c1 := lt_w hy d0
  have c2 := w_lt hy d0
  push_cast at c1 c2
  by_cases h : val y < 0
  · simp only [c1, h, decide_true, ite_true, h.ne, ne_eq, not_false_eq_true]
  · simp only [c1, c2, h, decide_false, Bool.false_eq_true, ite_false]
    congr 1
    exact propext ⟨fun h2 => h2.ne', fun h2 => lt_of_le_of_ne (not_lt.1 h) (Ne.symm h2)⟩

theorem dM1 : decodes 0xbff0000000000000 (-1) = true := by decide +kernel

/-! ## `sqrt1pm1` -/

theorem sq_spec : Spec32 SqDom sqrt1pm1 SqEnds (shG sqB 0x7f800000#32 0x7fc00000#32) 0 := by
  have hbody : ∀ x : Binary32, F32.Fin32 x → shG sqB 0x7f800000#32 0x7fc00000#32 x =
      if F32.val x < -1 then cF32 0x7fc00000#32 else
        if F32.val x ≠ 0 then rndF (sqQ (extF x)) else x := by
    intro x hx
    obtain ⟨yf, yv⟩ := ext_spec hx
    have c1 := lt_w yf dM1
    push_cast at c1
    rw [shG_fin hx]; unfold sqB
    rw [nz_test yf]
    simp only [c1, yv, decide_eq_true_eq]
  refine ⟨fun x hx hd => ?_, fun x hx => shG_nan hx, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_⟩
  · have hd' : -1 ≤ F32.val x := hd
    rw [hbody x hx, ite_eq_right (not_lt.2 hd')]
    obtain ⟨yf, yv⟩ := ext_spec hx
    obtain ⟨b1, b2⟩ := val_bounds hx
    by_cases h0 : F32.val x = 0
    · rw [ite_eq_right (not_not.2 h0)]
      refine ⟨hx, ?_⟩
      rw [h0, show sqrt1pm1 0 = 0 by unfold sqrt1pm1; rw [add_zero, Real.sqrt_one, sub_self],
        sub_zero, abs_zero, zpow_zero, one_mul]
      have := ulp32_ge 0; rwa [abs_zero, mul_zero] at this
    · rw [ite_eq_left h0]
      obtain ⟨qf, qv⟩ := sqQ_spec yf (by rw [yv]; exact F32.onGrid_val hx) (by rw [yv]; exact hd')
        (by rw [yv]; exact b2 h0) (by rw [yv]; exact b1)
      rw [yv] at qv
      refine p0_rnd qf (max_of ?_ qv) qv
      -- `|√(1 + x) - 1| ≤ 2^65`
      unfold sqrt1pm1
      have s0 := Real.sqrt_nonneg (1 + F32.val x)
      have s1 : Real.sqrt (1 + F32.val x) ≤ 2 ^ 65 := by
        rw [show (2 : ℝ) ^ 65 = Real.sqrt (2 ^ 65 * 2 ^ 65) from (Real.sqrt_mul_self (by positivity)).symm]
        refine Real.sqrt_le_sqrt (le_trans ?_ (by norm_num : (1 : ℝ) + 2 ^ 128 ≤ 2 ^ 65 * 2 ^ 65))
        linarith only [(abs_le.1 b1).2]
      rw [abs_le]; norm_num at s1 ⊢; constructor <;> linarith only [s0, s1]
  · rw [hbody x hx, ite_eq_left h]; exact nan32
  · rw [hbody x hx, ite_eq_right (by rw [h]; norm_num), ite_eq_right (not_not.2 h)]
  · rw [shG_inf]; rfl
  · rw [shG_ninf]; exact nan32

/-! ## `log1pmx` -/

/-- `|L(x) - x| ≤ maxR` for a large `x`: `0 ≤ L(x) ≤ x ≤ maxR`. -/
theorem lp_big {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0) {x : Binary32}
    (hx : F32.Fin32 x) (h : 2 ^ 100 ≤ F32.val x) : |val (lpQ L (extF x))| ≤ F32.maxR := by
  obtain ⟨yf, yv⟩ := ext_spec hx
  have hmax := (abs_le.1 (F32.abs_val_le_max hx)).2
  have c3 := lt_w yf d16
  push_cast at c3
  rw [yv] at c3
  have h1 : (1 : ℝ) ≤ F32.val x := le_trans (by norm_num) h
  have k : ¬ F32.val x < 1 / 2 ^ 16 := by norm_num; linarith only [h1]
  unfold lpQ
  simp only [c3, k, decide_false, ite_self, Bool.false_eq_true, ite_false]
  obtain ⟨lf, lv⟩ := hL.1 (extF x) yf (by rw [yv]; linarith only [h1])
  rw [zpow_zero, one_mul, yv] at lv
  have l1 := log1p_ge (a := 1) (by norm_num) le_rfl
  have l2 : Real.log (1 + 1) ≤ Real.log (1 + F32.val x) :=
    Real.log_le_log (by norm_num) (by linarith only [h1])
  replace l1 := l1.trans l2
  -- `log(1 + x) ≤ x/4`
  have l3 : Real.log (1 + F32.val x) ≤ F32.val x / 4 := by
    have h8 := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + F32.val x) / 8)
    rw [Real.log_div (by linarith only [h1]) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow] at h8
    have hl := Real.log_two_lt_d9
    push_cast at h8
    norm_num at h; linarith only [h8, hl, h]
  have hu := ulp_rel (z := Real.log (1 + F32.val x)) (by
    rw [abs_of_pos (by linarith only [l1])]
    exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2) l1)
  rw [abs_of_pos (by linarith only [l1] : 0 < Real.log (1 + F32.val x))] at hu
  obtain ⟨v1, v2⟩ := abs_le.1 lv
  norm_num at hu
  have a0 : 0 ≤ val (L (extF x)) := by linarith only [v1, hu, l1]
  have a1 : val (L (extF x)) ≤ F32.val x / 2 := by linarith only [v2, hu, l1, l3]
  have hz : |val (L (extF x)) - val (extF x)| ≤ F32.val x := by
    rw [yv, abs_le]; constructor <;> linarith only [a0, a1, h1]
  have rf : Fin64 (L (extF x) - extF x) := sub_fin lf yf (hz.trans (by
    rw [two_1023]; exact ((abs_le.1 (val_bounds hx).1).2).trans (by norm_num)))
  rw [sub_val rf]
  -- rounding keeps `[-x, x]`: `x` is on the grid
  have hr := round_nearest (g := -val (extF x)) (by
    rw [← val_neg yf]; exact onGrid_val (neg_fin yf)) (val (L (extF x)) - val (extF x))
  rw [yv] at hr
  have hr2 := abs_le.1 hr
  have e : |-F32.val x - (val (L (extF x)) - F32.val x)| = val (L (extF x)) := by
    rw [show -F32.val x - (val (L (extF x)) - F32.val x) = -val (L (extF x)) by ring, abs_neg,
      abs_of_nonneg a0]
  rw [e] at hr2
  rw [yv, abs_le]
  constructor <;> linarith only [hr2.1, hr2.2, hmax, a0, a1, h1]

theorem lp_spec {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0) :
    Spec32 LpDom log1pmx LpEnds (shG (lpB L) 0xff800000#32 0x7fc00000#32) 0 := by
  have hbody : ∀ x : Binary32, F32.Fin32 x → shG (lpB L) 0xff800000#32 0x7fc00000#32 x =
      if -1 < F32.val x then (if F32.val x ≠ 0 then rndF (lpQ L (extF x)) else cF32 0#32) else
        if F32.val x < -1 then cF32 0x7fc00000#32 else cF32 0xff800000#32 := by
    intro x hx
    obtain ⟨yf, yv⟩ := ext_spec hx
    have c1 := lt_w yf dM1
    have c2 := w_lt yf dM1
    push_cast at c1 c2
    rw [shG_fin hx]; unfold lpB
    rw [nz_test yf]
    simp only [c1, c2, yv, decide_eq_true_eq]
  refine ⟨fun x hx hd => ?_, fun x hx => shG_nan hx, fun x hx h => ?_, fun x hx h => ?_,
    fun x hx h => ?_, ?_, ?_⟩
  · have hd' : -1 < F32.val x := hd
    rw [hbody x hx, ite_eq_left hd']
    obtain ⟨yf, yv⟩ := ext_spec hx
    obtain ⟨b1, b2⟩ := val_bounds hx
    by_cases h0 : F32.val x = 0
    · rw [ite_eq_right (not_not.2 h0), h0,
        show log1pmx 0 = 0 by unfold log1pmx; rw [add_zero, Real.log_one, sub_self]]
      obtain ⟨z1, z2⟩ := zero32_val
      have z2' : F32.val (cF32 0#32) = 0 := z2
      refine ⟨z1, ?_⟩
      rw [z2', sub_zero, abs_zero, zpow_zero, one_mul]
      have := ulp32_ge 0; rwa [abs_zero, mul_zero] at this
    · rw [ite_eq_left h0]
      have hg := gap_m1 (F32.onGrid_val hx) hd'
      obtain ⟨qf, qv⟩ := lpQ_spec hL yf (by rw [yv]; exact hg) (by rw [yv]; exact b2 h0)
        (by rw [yv]; exact b1)
      rw [yv] at qv
      -- `|F| ≤ |x| + 17 ≤ maxR(1 - 2^-26)`, by `x ≤ maxR`
      have hF : |log1pmx (F32.val x)| ≤ 2 ^ 126 ∨ 2 ^ 100 ≤ F32.val x := by
        by_cases hbig : 2 ^ 100 ≤ F32.val x
        · exact .inr hbig
        · left
          have l1 : -(17 : ℝ) ≤ Real.log (1 + F32.val x) := by
            have := Real.log_le_log (by positivity) hg
            rw [one_div, Real.log_inv, Real.log_pow] at this
            have hl := Real.log_two_lt_d9
            push_cast at this; linarith only [this, hl]
          have l2 := Real.log_le_sub_one_of_pos (by linarith only [hd'] : 0 < 1 + F32.val x)
          unfold log1pmx
          push Not at hbig
          rw [abs_le]; norm_num at hbig ⊢
          constructor <;> linarith only [l1, l2, hbig, hd']
      rcases hF with hF | hbig
      · exact p0_rnd qf (max_of hF qv) qv
      · refine p0_rnd qf ?_ qv
        -- `L(x) - x` with `0 ≤ L(x) ≤ x`
        exact lp_big hL hx hbig
  · rw [hbody x hx, ite_eq_right (by linarith only [h]), ite_eq_left h]; exact nan32
  · rw [hbody x hx, ite_eq_right (by linarith only [h]), ite_eq_right (by linarith only [h])]; rfl
  · rw [hbody x hx, ite_eq_left (by linarith only [h]), ite_eq_right (not_not.2 h)]; rfl
  · rw [shG_inf]; rfl
  · rw [shG_ninf]; exact nan32

/-! ## `log1mexp` -/

theorem lm_spec {E L G : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0)
    (hL : Mathri.Log1p.Log1pSpec64 L 0) (hG : Mathri.Log.LogSpec64 G 0) :
    Spec32 LmDom log1mexp LmEnds (shG (lmB E L G) 0x7fc00000#32 0x80000000#32) 0 := by
  have hbody : ∀ x : Binary32, F32.Fin32 x → shG (lmB E L G) 0x7fc00000#32 0x80000000#32 x =
      if F32.val x < 0 then (if -104 < F32.val x then rndF (lmQ E L G (extF x)) else
          cF32 0x80000000#32) else
        if 0 < F32.val x then cF32 0x7fc00000#32 else cF32 0xff800000#32 := by
    intro x hx
    obtain ⟨yf, yv⟩ := ext_spec hx
    have c1 := lt_w yf d0
    have c2 := w_lt yf d0
    have c3 := w_lt yf dM104
    push_cast at c1 c2 c3
    rw [shG_fin hx]; unfold lmB
    simp only [c1, c2, c3, yv, decide_eq_true_eq]
  refine ⟨fun x hx hd => ?_, fun x hx => shG_nan hx, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_⟩
  · have hd' : F32.val x < 0 := hd
    rw [hbody x hx, ite_eq_left hd']
    obtain ⟨yf, yv⟩ := ext_spec hx
    obtain ⟨b1, b2⟩ := val_bounds hx
    have Fn := log1mexp_neg hd'
    by_cases h104 : -104 < F32.val x
    · rw [ite_eq_left h104]
      obtain ⟨qf, qv⟩ := lmQ_spec hE hL hG yf (by rw [yv]; exact hd') (by rw [yv]; exact h104.le)
        (by rw [yv]; exact b2 hd'.ne)
      rw [yv] at qv
      refine p0_rnd qf (max_of ?_ qv) qv
      -- `1 - e^x ≥ 2^-151`
      have h3 : 1 / 2 ^ 151 ≤ 1 - Real.exp (F32.val x) := by
        have hb := b2 hd'.ne
        rw [abs_of_neg hd'] at hb
        by_cases hs : |F32.val x| ≤ 1
        · have := abs_expm1_ge hs
          rw [abs_of_neg hd', abs_of_neg (by linarith only [exp_lt hd'])] at this
          norm_num at hb ⊢; linarith only [this, hb]
        · have h5 : F32.val x ≤ -1 := by push Not at hs; rw [abs_of_neg hd'] at hs; linarith only [hs]
          have h4 := Real.exp_le_exp.2 h5
          have h6 := Real.exp_neg_one_lt_d9
          norm_num; linarith only [h4, h6]
      have h4 := Real.log_le_log (by positivity) h3
      rw [one_div, Real.log_inv, Real.log_pow] at h4
      have hl := Real.log_two_lt_d9
      have hF : -(151 * Real.log 2) ≤ log1mexp (F32.val x) := by
        unfold log1mexp; push_cast at h4; linarith only [h4]
      rw [abs_of_neg Fn]
      exact le_trans (by linarith only [hF, hl] : _ ≤ (151 : ℝ)) (by norm_num)
    · rw [ite_eq_right h104]
      obtain ⟨z1, z2⟩ := Mathri.F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
      have z2' : F32.val (cF32 0x80000000#32) = 0 := by
        have : F32.val (cF32 0x80000000#32) = ((0 : ℚ) : ℝ) := z2
        rw [this]; norm_num
      refine ⟨z1, ?_⟩
      rw [z2', zero_sub, abs_neg, abs_of_neg Fn, zpow_zero, one_mul]
      have e1 := exp_104 (not_lt.1 h104)
      have e0 := Real.exp_pos (F32.val x)
      have e2 := log1mexp_le hd'
      have e3 : Real.exp (F32.val x) / (1 - Real.exp (F32.val x)) ≤ 2 * Real.exp (F32.val x) := by
        have h5 : Real.exp (F32.val x) ≤ 1 / 2 := e1.le.trans (by norm_num)
        rw [div_le_iff₀ (by linarith only [h5])]
        have := mul_le_mul_of_nonneg_left (by linarith only [h5] : 1 / 2 ≤ 1 - Real.exp (F32.val x)) e0.le
        linarith only [this]
      obtain ⟨c, hc, eu, -, -⟩ := F32.ulp_spec (log1mexp (F32.val x))
      have h6 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
      rw [eu]; norm_num at e1 h6 ⊢; linarith only [e1, e2, e3, h6]
  · rw [hbody x hx, ite_eq_right (by linarith only [h]), ite_eq_left h]; exact nan32
  · rw [hbody x hx, ite_eq_right (by linarith only [h]), ite_eq_right (by linarith only [h])]; rfl
  · rw [shG_inf]; exact nan32
  · rw [shG_ninf]; rfl

/-! ## `exprel` -/

/-- `exprel` at the end of its domain: `e^c/c < 2^128(1 - 2^-20)`. -/
theorem exp_top : Real.exp ovfX ≤ (1 - 1 / 2 ^ 20) * 2 ^ 128 * ovfX := by
  unfold ovfX
  interval (precision := 128)

/-- Past it, `e^c' > (2^128 + 1)·c'`. -/
theorem exp_past : (2 ^ 128 * (1 + 1 / 2 ^ 20)) * (12223541 / 2 ^ 17) ≤ Real.exp (12223541 / 2 ^ 17) := by
  interval (precision := 128)

/-- **On the domain** `|exprel x| ≤ 2^128(1 - 2^-20)`. -/
theorem exprel_top {x : ℝ} (h : x ≤ ovfX) : |exprel x| ≤ (1 - 1 / 2 ^ 20) * 2 ^ 128 := by
  have he := Real.exp_pos x
  have big : (3 : ℝ) ≤ (1 - 1 / 2 ^ 20) * 2 ^ 128 := by norm_num
  have hc : ovfX = 12223540 / 2 ^ 17 := rfl
  by_cases h0 : x = 0
  · unfold exprel; rw [ite_eq_left h0, abs_one]; linarith only [big]
  unfold exprel
  rw [ite_eq_right h0]
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have h1 := Real.add_one_le_exp x
    rw [abs_of_nonneg (div_nonneg_of_nonpos (by linarith only [exp_lt hn]) hn.le),
      div_le_iff_of_neg hn]
    have := mul_le_mul_of_nonpos_right big hn.le
    linarith only [this, h1, hn]
  · have h1 := Real.add_one_le_exp x
    rw [abs_of_nonneg (div_nonneg (by linarith only [h1, hp]) hp.le), div_le_iff₀ hp]
    set M : ℝ := (1 - 1 / 2 ^ 20) * 2 ^ 128 with hM
    have ht := exp_top
    rw [← hM] at ht
    have ed : Real.exp x * Real.exp (ovfX - x) = Real.exp ovfX := by rw [← Real.exp_add]; congr 1; ring
    have hd := Real.add_one_le_exp (ovfX - x)
    by_cases h2 : 1 ≤ x
    · -- `e^x·c ≤ e^c·x`
      have k1 : ovfX ≤ (ovfX - x + 1) * x := by nlinarith only [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h2)]
      have k2 : ovfX ≤ Real.exp (ovfX - x) * x := k1.trans (mul_le_mul_of_nonneg_right hd hp.le)
      have k3 := mul_le_mul_of_nonneg_left k2 he.le
      have c0 : 0 < ovfX := by rw [hc]; norm_num
      have k4 : Real.exp x * ovfX ≤ M * x * ovfX := by
        calc Real.exp x * ovfX ≤ Real.exp x * (Real.exp (ovfX - x) * x) := k3
          _ = Real.exp ovfX * x := by rw [← mul_assoc, ed]
          _ ≤ M * ovfX * x := mul_le_mul_of_nonneg_right ht hp.le
          _ = M * x * ovfX := by ring
      have := le_of_mul_le_mul_right k4 c0
      linarith only [this]
    · push Not at h2
      -- `e^x - 1 ≤ x e^x ≤ 3x`
      have k1 := Real.add_one_le_exp (-x)
      have k2 : Real.exp x * (1 - x) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left k1 he.le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this; linarith only [this]
      have k3 : Real.exp x ≤ 3 := by
        have := Real.exp_le_exp.2 h2.le
        linarith only [this, Real.exp_one_lt_d9]
      have k4 := mul_le_mul_of_nonneg_right k3 hp.le
      have k5 := mul_le_mul_of_nonneg_right big hp.le
      linarith only [k2, k4, k5]

/-- **Past the domain** `exprel x > 2^128`: the true result overflows. -/
theorem exprel_ovf {x : ℝ} (h : 12223541 / 2 ^ 17 ≤ x) : 2 ^ 128 < exprel x := by
  have hp : 0 < x := lt_of_lt_of_le (by norm_num) h
  unfold exprel
  rw [ite_eq_right hp.ne', lt_div_iff₀ hp]
  have ht := exp_past
  set c : ℝ := 12223541 / 2 ^ 17 with hc
  have c1 : 1 ≤ c := by rw [hc]; norm_num
  have c0 : 0 < c := by linarith only [c1]
  have ed : Real.exp c * Real.exp (x - c) = Real.exp x := by rw [← Real.exp_add]; congr 1; ring
  have hd := Real.add_one_le_exp (x - c)
  have k1 : x ≤ (x - c + 1) * c := by nlinarith only [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 c1)]
  have k2 := k1.trans (mul_le_mul_of_nonneg_right hd c0.le)
  have k3 := mul_le_mul_of_nonneg_right ht (Real.exp_pos (x - c)).le
  rw [ed] at k3
  have k4 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 2 ^ 128 * (1 + 1 / 2 ^ 20))
  have e : 2 ^ 128 * (1 + 1 / 2 ^ 20) * (Real.exp (x - c) * c) =
      2 ^ 128 * (1 + 1 / 2 ^ 20) * c * Real.exp (x - c) := by ring
  rw [e] at k4
  have k5 : 1 < x := lt_of_lt_of_le (by rw [hc]; norm_num) h
  norm_num at k3 k4 ⊢
  linarith only [k3, k4, k5]

theorem dOvf : decodes wOvf (12223541 / 2 ^ 17) = true := by decide +kernel

/-- The program's test is that of the domain: no binary32 lies between. -/
theorem dom_iff {x : Binary32} (hx : F32.Fin32 x) :
    F32.val x < 12223541 / 2 ^ 17 ↔ F32.val x ≤ ovfX := by
  unfold ovfX
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 6 (by
      rw [abs_of_pos (lt_trans (by norm_num) hc)]; norm_num at hc ⊢; linarith only [hc])
    have e : F32.val x = n * (1 / 2 ^ 17) := by rw [hn]; norm_num
    have h1 : (n : ℝ) < 12223541 := by linarith only [h, e]
    have h2 : (12223540 : ℝ) < n := by linarith only [hc, e]
    have h1' : n < 12223541 := by exact_mod_cast h1
    have h2' : 12223540 < n := by exact_mod_cast h2
    omega
  · intro h; exact lt_of_le_of_lt h (by norm_num)

theorem ex_spec {E : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0) :
    Spec32 ExDom exprel ExEnds (shG (exB E) 0x7f800000#32 0#32) 0 := by
  have hbody : ∀ x : Binary32, F32.Fin32 x → shG (exB E) 0x7f800000#32 0#32 x =
      if F32.val x ≤ ovfX then rndF (exQ E (extF x)) else cF32 0x7f800000#32 := by
    intro x hx
    obtain ⟨yf, yv⟩ := ext_spec hx
    have c1 := lt_w yf dOvf
    push_cast at c1
    rw [yv, dom_iff hx] at c1
    rw [shG_fin hx]; unfold exB
    simp only [c1, decide_eq_true_eq]
  refine ⟨fun x hx hd => ?_, fun x hx => shG_nan hx, fun x hx h => ?_, ?_, ?_⟩
  · have hd' : F32.val x ≤ ovfX := hd
    rw [hbody x hx, ite_eq_left hd']
    obtain ⟨yf, yv⟩ := ext_spec hx
    have h94 : F32.val x ≤ 94 := hd'.trans (by unfold ovfX; norm_num)
    obtain ⟨qf, qv⟩ := exQ_spec hE yf (by rw [yv]; exact h94) (by rw [yv]; exact (val_bounds hx).1)
    rw [yv] at qv
    refine p0_rnd qf ?_ qv
    have h1 := exprel_top hd'
    have h2 := abs_sub_abs_le_abs_sub (val (exQ E (extF x))) (exprel (F32.val x))
    rw [F32.maxR, F32.posMax_eq]
    norm_num at h1 qv ⊢; linarith only [h1, h2, qv]
  · rw [hbody x hx, ite_eq_right (not_le.2 h)]; rfl
  · rw [shG_inf]; rfl
  · rw [shG_ninf]; rfl

end Mathri.Special.Exprel
