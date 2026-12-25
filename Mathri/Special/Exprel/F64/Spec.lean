/-
The promises of the binary64 `sqrt1pm1` (`2^2` ulp), `exprel` and `log1mexp` (`2^3` ulp): the kernels
of `Mathri.Special.Exprel.F64.Err` and `ErrSqrt` on their ranges, and the ends of the domains by one rounding of a simple
expression (`Mathri.F64.faithful`).
-/
module

public import Mathri.Special.Exprel.F64.Fn
public import Mathri.Special.Exprel.F64.Promise
import FloatLib.Tactic.Interval
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Sign
public import Mathri.Special.Logistic.F64.Fn
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel

open Mathri.F64 Mathri.Special.Logistic FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The shell and the tests -/

section
variable {body : Binary64 → Binary64} {cp cn : BitVec 64}

theorem shD_fin {x : Binary64} (hx : Fin64 x) : shD body cp cn x = body x := by
  unfold shD; simp only [fin_word64 hx, decide_true, ite_true]

theorem shD_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (shD body cp cn x) = true := by
  obtain ⟨h1, h2, h3⟩ := nan_word64 hx
  unfold shD
  simp only [h1, h2, h3, decide_false, Bool.false_eq_true, ite_false]
  exact nan64

theorem shD_inf : shD body cp cn inf64 = f64w cp.toNat := by
  unfold shD inf64; simp +decide only [ite_true, ite_false]

theorem shD_ninf : shD body cp cn ninf64 = f64w cn.toNat := by
  unfold shD ninf64; simp +decide only [ite_true, ite_false]
end

theorem c_lt {y : Binary64} (hy : Fin64 y) {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    f64w w < y ↔ (q : ℝ) < val y := by
  obtain ⟨h1, h2⟩ := of_decodes h
  rw [lt_iff h1 hy, h2]

theorem e0 : decodes 0 0 = true := by decide +kernel
theorem eM1 : decodes 0xbff0000000000000 (-1) = true := by decide +kernel
theorem eM60 : decodes wM60 (-(1 / 2 ^ 60)) = true := by decide +kernel
theorem eP60 : decodes wP60 (1 / 2 ^ 60) = true := by decide +kernel
theorem e110 : decodes w110 (2 ^ 110) = true := by decide +kernel
theorem e709 : decodes w709 709 = true := by decide +kernel
theorem eM64 : decodes wM64' (-64) = true := by decide +kernel
theorem eM40 : decodes wM40' (-40) = true := by decide +kernel
theorem eM45 : decodes wM45 (-(45 / 64)) = true := by decide +kernel
theorem eOvf : decodes wOvf64 (6301141853746999 / 2 ^ 43) = true := by decide +kernel

theorem tiny_iff {x : Binary64} (hx : Fin64 x) : tinyD x = decide (|val x| < 1 / 2 ^ 60) := by
  have c1 := c_lt hx eM60
  have c2 := lt_c hx eP60
  push_cast at c1 c2
  unfold tinyD
  by_cases h : -(1 / 2 ^ 60) < val x
  · simp only [c1, c2, h, decide_true, ite_true]
    congr 1
    exact propext ⟨fun h2 => abs_lt.2 ⟨h, h2⟩, fun h2 => (abs_lt.1 h2).2⟩
  · simp only [c1, h, decide_false, Bool.false_eq_true, ite_false]
    rw [eq_comm, decide_eq_false_iff_not]
    exact fun h2 => h (abs_lt.1 h2).1

/-- One rounding of `z` near `v`: within one ulp. -/
theorem near_round {z v : ℝ} (h : |z - v| ≤ 1 / 2 ^ 54 * |v|) :
    |Model.roundAt fmt z - v| ≤ ulp v := by
  refine faithful (h.trans ?_)
  have := ulp_ge' v
  norm_num at this ⊢; linarith only [this]

theorem ulp_mul {v : ℝ} {n : ℕ} (hn : 1 ≤ (2 : ℝ) ^ (n : ℤ)) {a : ℝ} (h : a ≤ ulp v) :
    a ≤ 2 ^ (n : ℤ) * ulp v := by
  have h0 : 0 ≤ ulp v := le_trans (by positivity) (ulp_ge' v)
  exact h.trans (le_mul_of_one_le_left h0 hn)

/-! ## `sqrt1pm1` -/

theorem nz_test64 {y : Binary64} (hy : Fin64 y) :
    (if decide (y < f64w 0) then true else decide (f64w 0 < y)) = decide (val y ≠ 0) := by
  have c1 := lt_c hy e0
  have c2 := c_lt hy e0
  push_cast at c1 c2
  by_cases h : val y < 0
  · simp only [c1, h, decide_true, ite_true, h.ne, ne_eq, not_false_eq_true]
  · simp only [c1, c2, h, decide_false, Bool.false_eq_true, ite_false]
    congr 1
    exact propext ⟨fun h2 => h2.ne', fun h2 => lt_of_le_of_ne (not_lt.1 h) (Ne.symm h2)⟩

/-- Near `0`: `|sqrt1pm1 x - x/2| ≤ 2^-55·|sqrt1pm1 x|`. -/
theorem sqrt1pm1_near {x : ℝ} (h : |x| < 1 / 2 ^ 60) :
    |x * (1 / 2) - sqrt1pm1 x| ≤ 1 / 2 ^ 54 * |sqrt1pm1 x| := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  norm_num at h1 h2
  have a0 : 0 ≤ 1 + x := by linarith only [h1]
  have s0 := Real.sqrt_nonneg (1 + x)
  have ss := Real.mul_self_sqrt a0
  rw [sqrt1pm1_eq (by linarith only [h1])]
  set s := Real.sqrt (1 + x)
  have hd : 0 < s + 1 := by linarith only [s0]
  -- `s - 1 = x/(s + 1)`
  have e1 : (s - 1) * (s + 1) = x := by linarith only [ss]
  have b1 : |s - 1| ≤ 1 / 2 ^ 60 := by
    have h3 : |s - 1| * (s + 1) = |x| := by rw [← abs_of_pos hd, ← abs_mul, e1]
    have h4 : |s - 1| * 1 ≤ |s - 1| * (s + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [s0]) (abs_nonneg _)
    linarith only [h3, h4, h]
  have e2 : x * (1 / 2) - x / (s + 1) = x / (s + 1) * ((s - 1) / 2) := by field_simp; ring
  rw [e2, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num at b1 ⊢; linarith only [b1]

theorem sqD_spec : Spec64 SqDom sqrt1pm1 SqEnds64
    (shD sqD 0x7ff0000000000000#64 0x7ff8000000000000#64) 2 := by
  have hbody : ∀ x : Binary64, Fin64 x → shD sqD 0x7ff0000000000000#64 0x7ff8000000000000#64 x =
      if val x < -1 then f64w (0x7ff8000000000000#64).toNat
      else if |val x| < 1 / 2 ^ 60 then
        (if val x ≠ 0 then x * f64w 0x3fe0000000000000 else x)
      else if 2 ^ 110 < val x then ExecFloat.Binary.sqrt x else sqK x := by
    intro x hx
    have c1 := lt_c hx eM1
    have c2 := c_lt hx e110
    push_cast at c1 c2
    rw [shD_fin hx]; unfold sqD
    rw [nz_test64 hx, tiny_iff hx]
    simp only [c1, c2, decide_eq_true_eq]
  refine ⟨fun x hx hd => ?_, fun x hx => shD_nan hx, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_⟩
  · have hd' : -1 ≤ val x := hd
    rw [hbody x hx, ite_eq_right (not_lt.2 hd')]
    by_cases ht : |val x| < 1 / 2 ^ 60
    · rw [ite_eq_left ht]
      by_cases h0 : val x = 0
      · rw [ite_eq_right (not_not.2 h0)]
        refine ⟨hx, p2_of_rel ?_⟩
        rw [h0, show sqrt1pm1 0 = 0 by unfold sqrt1pm1; rw [add_zero, Real.sqrt_one, sub_self]]
        simp
      · rw [ite_eq_left h0]
        obtain ⟨c1, c2⟩ := half_spec
        have hf : Fin64 (x * f64w 0x3fe0000000000000) := mul_fin hx c1 (by
          rw [c2, two_1023, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have : (1 : ℝ) ≤ 2 ^ 1023 := by norm_num
          have h5 : (1 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
          linarith only [ht, this, h5])
        refine ⟨hf, ulp_mul (n := 2) (by norm_num) ?_⟩
        rw [mul_val hf, c2]; exact near_round (sqrt1pm1_near ht)
    · rw [ite_eq_right ht]
      have ht' := not_lt.1 ht
      by_cases hb : 2 ^ 110 < val x
      · rw [ite_eq_left hb]
        have x0 : 0 ≤ val x := le_trans (by positivity) hb.le
        refine ⟨sqrt_fin hx x0, ulp_mul (n := 2) (by norm_num) ?_⟩
        rw [sqrt_val hx x0]
        refine near_round ?_
        unfold sqrt1pm1
        have s1 : (2 : ℝ) ^ 55 ≤ Real.sqrt (val x) := by
          rw [show (2 : ℝ) ^ 55 = Real.sqrt (2 ^ 55 * 2 ^ 55) from
            (Real.sqrt_mul_self (by positivity)).symm]
          exact Real.sqrt_le_sqrt (le_trans (by norm_num) hb.le)
        have s2 := Real.sqrt_le_sqrt (by linarith only : val x ≤ 1 + val x)
        have q1 := Real.mul_self_sqrt x0
        have q2 := Real.mul_self_sqrt (by linarith only [x0] : 0 ≤ 1 + val x)
        set s := Real.sqrt (val x)
        set t := Real.sqrt (1 + val x)
        have q3 : (t - s) * (t + s) = 1 := by linarith only [q1, q2]
        have q4 : t - s ≤ 1 := by
          by_contra hc
          push Not at hc
          have h6 : 1 * (t + s) ≤ (t - s) * (t + s) :=
            mul_le_mul_of_nonneg_right hc.le (by linarith only [s1, s2, (by norm_num : (0 : ℝ) ≤ 2 ^ 55)])
          norm_num at s1; linarith only [h6, q3, s1, s2]
        norm_num at s1
        rw [abs_of_nonneg (by linarith only [q4] : 0 ≤ s - (t - 1)),
          abs_of_pos (by linarith only [s1, s2] : 0 < t - 1)]
        norm_num; linarith only [s1, s2]
      · rw [ite_eq_right hb]
        have hb' := not_lt.1 hb
        obtain ⟨f, v⟩ := sq_ker hx hd' ((inv_pow_le' (by norm_num)).trans ht')
          (hb'.trans (by norm_num))
        exact ⟨f, p2_of_rel v⟩
  · rw [hbody x hx, ite_eq_left h]; exact nan64
  · rw [hbody x hx, ite_eq_right (by rw [h]; norm_num),
      ite_eq_left (by rw [h, abs_zero]; positivity), ite_eq_right (not_not.2 h)]
  · rw [shD_inf]; rfl
  · rw [shD_ninf]; exact nan64

/-! ## `exprel` -/

theorem exp_top64 : Real.exp ovfX64 ≤ (1 - 1 / 2 ^ 44) * 2 ^ 1024 * ovfX64 := by
  unfold ovfX64
  interval (precision := 256)

/-- **On the domain** from `709` on, `exprel x ≤ 2^1024(1 - 2^-44)`. -/
theorem exprel_top64 {x : ℝ} (h1 : 709 ≤ x) (h : x ≤ ovfX64) :
    exprel x ≤ (1 - 1 / 2 ^ 44) * 2 ^ 1024 := by
  have he := Real.exp_pos x
  have hp : 0 < x := by linarith only [h1]
  unfold exprel
  rw [ite_eq_right hp.ne', div_le_iff₀ hp]
  have ht := exp_top64
  set M : ℝ := (1 - 1 / 2 ^ 44) * 2 ^ 1024 with hM
  have ed : Real.exp x * Real.exp (ovfX64 - x) = Real.exp ovfX64 := by
    rw [← Real.exp_add]; congr 1; ring
  have hd := Real.add_one_le_exp (ovfX64 - x)
  have k1 : ovfX64 ≤ (ovfX64 - x + 1) * x := by
    nlinarith only [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (by linarith only [h1] : 1 ≤ x))]
  have k2 := k1.trans (mul_le_mul_of_nonneg_right hd hp.le)
  have k3 := mul_le_mul_of_nonneg_left k2 he.le
  have c0 : 0 < ovfX64 := by linarith only [h, hp]
  have k4 : Real.exp x * ovfX64 ≤ M * x * ovfX64 := by
    calc Real.exp x * ovfX64 ≤ Real.exp x * (Real.exp (ovfX64 - x) * x) := k3
      _ = Real.exp ovfX64 * x := by rw [← mul_assoc, ed]
      _ ≤ M * ovfX64 * x := mul_le_mul_of_nonneg_right ht hp.le
      _ = M * x * ovfX64 := by ring
  have := le_of_mul_le_mul_right k4 c0
  linarith only [this]

/-- The program's test is that of the domain: no binary64 lies between. -/
theorem dom_iff64 {x : Binary64} (hx : Fin64 x) :
    val x < 6301141853746999 / 2 ^ 43 ↔ val x ≤ ovfX64 := by
  unfold ovfX64
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) 9 (by
      rw [abs_of_pos (lt_trans (by norm_num) hc)]; norm_num at hc ⊢; linarith only [hc])
    have e : val x = n * (1 / 2 ^ 43) := by rw [hn]; norm_num
    have h1 : (n : ℝ) < 6301141853746999 := by linarith only [h, e]
    have h2 : (6301141853746998 : ℝ) < n := by linarith only [hc, e]
    have h1' : n < 6301141853746999 := by exact_mod_cast h1
    have h2' : 6301141853746998 < n := by exact_mod_cast h2
    omega
  · intro h; exact lt_of_le_of_lt h (by norm_num)

theorem exD_spec {E M : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0)
    (hM : Mathri.Expm1.Expm1Spec64 M 0) :
    Spec64 ExDom64 exprel ExEnds64 (shD (exD E M) 0x7ff0000000000000#64 0#64) 3 := by
  have hbody : ∀ x : Binary64, Fin64 x → shD (exD E M) 0x7ff0000000000000#64 0#64 x =
      if |val x| < 1 / 2 ^ 60 then f64w 0x3ff0000000000000
      else if val x < -64 then f64w 0xbff0000000000000 / x
      else if 709 < val x then (if val x ≤ ovfX64 then exTop E x else
        f64w (0x7ff0000000000000#64).toNat)
      else M x / x := by
    intro x hx
    have c1 := lt_c hx eM64
    have c2 := c_lt hx e709
    have c3 := lt_c hx eOvf
    push_cast at c1 c2 c3
    rw [dom_iff64 hx] at c3
    rw [shD_fin hx]; unfold exD
    rw [tiny_iff hx]
    simp only [c1, c2, c3, decide_eq_true_eq]
  have c717 : ovfX64 ≤ 717 := by unfold ovfX64; norm_num
  have c709 : 709 < ovfX64 := by unfold ovfX64; norm_num
  refine ⟨fun x hx hd => ?_, fun x hx => shD_nan hx, fun x hx h => ?_, ?_, ?_⟩
  · have hd' : val x ≤ ovfX64 := hd
    rw [hbody x hx]
    by_cases ht : |val x| < 1 / 2 ^ 60
    · rw [ite_eq_left ht]
      obtain ⟨o1, o2⟩ := one_spec
      refine ⟨o1, p3_of_rel ?_⟩
      rw [o2]
      have hb : |exprel (val x) - 1| ≤ 1 / 2 ^ 60 := by
        by_cases h0 : val x = 0
        · unfold exprel; rw [ite_eq_left h0, sub_self, abs_zero]; positivity
        · have h3 := Real.abs_exp_sub_one_sub_id_le (x := val x)
            (ht.le.trans (by norm_num))
          have yp := abs_pos.2 h0
          have e : exprel (val x) - 1 = (Real.exp (val x) - 1 - val x) / val x := by
            unfold exprel; rw [ite_eq_right h0]; field_simp
          rw [e, abs_div, div_le_iff₀ yp]
          refine h3.trans ?_
          rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right ht.le yp.le
      have h5 := abs_le.1 hb
      norm_num at h5
      rw [abs_sub_comm, abs_of_pos (by linarith only [h5.1] : 0 < exprel (val x))]
      norm_num at hb ⊢; linarith only [hb, h5.1]
    rw [ite_eq_right ht]
    have ht' := not_lt.1 ht
    have y0 : val x ≠ 0 := by
      intro h; rw [h, abs_zero] at ht'; exact absurd ht' (not_le.2 (by positivity))
    by_cases hn : val x < -64
    · rw [ite_eq_left hn]
      obtain ⟨n1, n2⟩ : Fin64 (f64w 0xbff0000000000000) ∧ val (f64w 0xbff0000000000000) = -1 := by
        obtain ⟨h1, h2⟩ := of_decodes eM1
        exact ⟨h1, by rw [show val (f64w 0xbff0000000000000) = _ from h2]; norm_num⟩
      have xn : val x < 0 := by linarith only [hn]
      have hf : Fin64 (f64w 0xbff0000000000000 / x) := div_fin n1 hx y0 (by
        rw [n2, two_1023, abs_div, abs_neg, abs_one, abs_of_neg xn, div_le_iff₀ (by linarith only [xn])]
        have : (2 : ℝ) ^ 1023 * 1 ≤ 2 ^ 1023 * -val x :=
          mul_le_mul_of_nonneg_left (by linarith only [hn]) (by positivity)
        exact le_trans (by norm_num) this)
      refine ⟨hf, ulp_mul (n := 3) (by norm_num) ?_⟩
      rw [div_val hx hf, n2]
      refine near_round ?_
      unfold exprel
      rw [ite_eq_right y0]
      have hs := exp_le_two_pow (x := val x) 60 (by push_cast; linarith only [hn])
      have hp := Real.exp_pos (val x)
      norm_num at hs
      rw [← sub_div, abs_div, abs_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_neg (by linarith only [hp] : -1 - (Real.exp (val x) - 1) < 0),
        abs_of_neg (by linarith only [hs] : Real.exp (val x) - 1 < 0)]
      norm_num; linarith only [hs, hp]
    rw [ite_eq_right hn]
    have hn' := not_lt.1 hn
    by_cases h7 : 709 < val x
    · rw [ite_eq_left h7, ite_eq_left hd']
      obtain ⟨f, v⟩ := ex_top hE hx h7.le (hd'.trans c717) ((exprel_top64 h7.le hd').trans (by norm_num))
      exact ⟨f, p3_of_rel v⟩
    · rw [ite_eq_right h7]
      have h7' := not_lt.1 h7
      obtain ⟨f, v⟩ := ex_ker hM hx h7' ((inv_pow_le' (by norm_num)).trans ht') (by
        refine le_trans (abs_le.2 ⟨?_, ?_⟩ : |val x| ≤ 1000) (by norm_num) <;> linarith only [hn', h7'])
      exact ⟨f, p3_of_rel v⟩
  · have h' : ovfX64 < val x := h
    have hp : 709 < val x := c709.trans h'
    rw [hbody x hx, ite_eq_right (by
        rw [abs_of_pos (by linarith only [hp])]; norm_num; linarith only [hp]),
      ite_eq_right (by linarith only [hp]), ite_eq_left hp, ite_eq_right (not_le.2 h')]
    rfl
  · rw [shD_inf]; rfl
  · rw [shD_ninf]; rfl

/-! ## `log1mexp` -/

theorem lmD_spec {E M L G : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0)
    (hM : Mathri.Expm1.Expm1Spec64 M 0) (hL : Mathri.Log1p.Log1pSpec64 L 0)
    (hG : Mathri.Log.LogSpec64 G 0) :
    Spec64 LmDom log1mexp LmEnds64
      (shD (lmD E M L G) 0x7ff8000000000000#64 0x8000000000000000#64) 3 := by
  have hbody : ∀ x : Binary64, Fin64 x →
      shD (lmD E M L G) 0x7ff8000000000000#64 0x8000000000000000#64 x =
      if val x < 0 then
        (if val x < -40 then -(E x) else if val x < -(45 / 64) then L (-(E x))
        else if -(1 / 2 ^ 60) < val x then G (-x) else G (-(M x)))
      else if 0 < val x then f64w (0x7ff8000000000000#64).toNat
      else f64w (0xfff0000000000000#64).toNat := by
    intro x hx
    have c1 := lt_c hx e0
    have c2 := c_lt hx e0
    have c3 := lt_c hx eM40
    have c4 := lt_c hx eM45
    have c5 := c_lt hx eM60
    push_cast at c1 c2 c3 c4 c5
    rw [shD_fin hx]; unfold lmD
    simp only [c1, c2, c3, c4, c5, decide_eq_true_eq]
  have hl := Real.log_two_gt_d9
  refine ⟨fun x hx hd => ?_, fun x hx => shD_nan hx, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_⟩
  · have hd' : val x < 0 := hd
    have Fn := log1mexp_neg hd'
    have Fg := log1mexp_ge hd'
    have A0 := Real.exp_pos (val x)
    rw [hbody x hx, ite_eq_left hd']
    by_cases h1 : val x < -40
    · rw [ite_eq_left h1]
      obtain ⟨ef, ev⟩ := hE.1 x hx (by linarith only [hd', hl])
      rw [zpow_zero, one_mul] at ev
      refine ⟨neg_fin ef, ?_⟩
      have h3 := exp_le_two_pow (x := val x) 57 (by push_cast; linarith only [h1])
      have h4 := log1mexp_le hd'
      -- `a/(1 - a) ≤ a + 2^-56·a`
      have h5 : Real.exp (val x) / (1 - Real.exp (val x)) ≤ (1 + 1 / 2 ^ 56) * Real.exp (val x) := by
        norm_num at h3
        rw [div_le_iff₀ (by linarith only [h3])]
        have := mul_le_mul_of_nonneg_left h3 A0.le
        have h6 : (1 + 1 / 2 ^ 56) * Real.exp (val x) * (1 - Real.exp (val x)) =
          (1 + 1 / 2 ^ 56) * Real.exp (val x) -
            (1 + 1 / 2 ^ 56) * (Real.exp (val x) * Real.exp (val x)) := by ring
        rw [h6]; norm_num; linarith only [this, A0]
      have := p2_of_near ev (v := -log1mexp (val x)) (by linarith only [Fn]) A0 (by
        rw [abs_of_nonpos (by linarith only [Fg])]
        norm_num at h5 ⊢; linarith only [h4, h5, Fg])
      rw [ulp_neg] at this
      rw [val_neg ef, show -val (E x) - log1mexp (val x) = -(val (E x) - -log1mexp (val x)) by ring,
        abs_neg]
      refine this.trans ?_
      have h0 : 0 ≤ ulp (log1mexp (val x)) := le_trans (by positivity) (ulp_ge' _)
      exact mul_le_mul_of_nonneg_right (by norm_num) h0
    rw [ite_eq_right h1]
    by_cases h2 : val x < -(45 / 64)
    · rw [ite_eq_left h2]
      have hh : Real.exp (val x) ≤ 1 / 2 := by
        rw [one_div, ← Real.exp_log (by norm_num : (0 : ℝ) < 2⁻¹), Real.exp_le_exp, Real.log_inv]
        linarith only [h2, Real.log_two_lt_d9]
      obtain ⟨f, v⟩ := lm_low hE hL hx (by linarith only [not_lt.1 h1]) hh
      exact ⟨f, p3_of_rel v⟩
    rw [ite_eq_right h2]
    have h2' := not_lt.1 h2
    have lb := Real.add_one_le_exp (val x)
    by_cases h3 : -(1 / 2 ^ 60) < val x
    · rw [ite_eq_left h3]
      have np : 0 < -val x := by linarith only [hd']
      have vz : val (-x) = -val x := val_neg hx
      obtain ⟨gf, gv⟩ := hG.1 (-x) (neg_fin hx) (by rw [vz]; exact np)
      rw [zpow_zero, one_mul, vz] at gv
      refine ⟨gf, ?_⟩
      have l1 : Real.log (-val x) ≤ -41 := by
        have := Real.log_le_log np (by linarith only [h3] : -val x ≤ 1 / 2 ^ 60)
        rw [one_div, Real.log_inv, Real.log_pow] at this
        push_cast at this; linarith only [this, hl]
      -- `-x(1 + x) ≤ 1 - e^x ≤ -x`
      have pt : 0 < 1 - Real.exp (val x) := by linarith only [exp_lt hd']
      have b1 : 1 - Real.exp (val x) ≤ -val x := by linarith only [lb]
      have b2 : -val x * (1 + val x) ≤ 1 - Real.exp (val x) := by
        have h4 := Real.abs_exp_sub_one_sub_id_le (x := val x) (by
          rw [abs_of_neg hd']; norm_num at h3; linarith only [h3])
        have := (abs_le.1 h4).2
        have e : -val x * (1 + val x) = -val x - val x ^ 2 := by ring
        rw [e]; linarith only [this]
      norm_num at h3
      have p1 : 0 < 1 + val x := by linarith only [h3]
      have c1 := Real.log_le_log pt b1
      have c2 := Real.log_le_log (mul_pos np p1) b2
      rw [Real.log_mul np.ne' p1.ne'] at c2
      have c3 := Real.one_sub_inv_le_log_of_pos p1
      have c4 : -(1 / 2 ^ 59) ≤ 1 - (1 + val x)⁻¹ := by
        have e : 1 - (1 + val x)⁻¹ = val x / (1 + val x) := by field_simp; ring
        rw [e, le_div_iff₀ p1]; norm_num; linarith only [h3, hd']
      have hF : log1mexp (val x) = Real.log (1 - Real.exp (val x)) := rfl
      rw [← hF] at c1 c2
      have := p2_of_near (a := -val (G (-x))) (v := -log1mexp (val x)) (w := -Real.log (-val x))
        (by rw [ulp_neg, show -val (G (-x)) - -Real.log (-val x) =
              -(val (G (-x)) - Real.log (-val x)) by ring, abs_neg]; exact gv)
        (by linarith only [Fn]) (by linarith only [l1]) (by
          have c5 := c4.trans c3
          rw [abs_le]
          constructor <;> linarith only [c1, c2, c5, l1])
      rw [ulp_neg, show -val (G (-x)) - -log1mexp (val x) =
        -(val (G (-x)) - log1mexp (val x)) by ring, abs_neg] at this
      refine this.trans ?_
      have h0 : 0 ≤ ulp (log1mexp (val x)) := le_trans (by positivity) (ulp_ge' _)
      exact mul_le_mul_of_nonneg_right (by norm_num) h0
    · rw [ite_eq_right h3]
      have h3' := not_lt.1 h3
      have hh : 49 / 100 ≤ Real.exp (val x) := by
        have k2 : (49 : ℝ) / 100 ≤ Real.exp (-(45 / 64)) := by
          interval (precision := 64)
        exact k2.trans (Real.exp_le_exp.2 h2')
      have hsm : 1 / 2 ^ 1000 ≤ 1 - Real.exp (val x) := by
        have k3 := abs_expm1_ge (x := val x) (by rw [abs_of_neg hd']; linarith only [h2'])
        rw [abs_of_neg hd', abs_of_neg (by linarith only [exp_lt hd'])] at k3
        refine le_trans (inv_pow_le' (by norm_num : 62 ≤ 1000)) ?_
        norm_num at h3' ⊢; linarith only [k3, h3']
      obtain ⟨f, v⟩ := lm_high hM hG hx hd' hh hsm
      exact ⟨f, p3_of_rel v⟩
  · rw [hbody x hx, ite_eq_right (by linarith only [h]), ite_eq_left h]; exact nan64
  · rw [hbody x hx, ite_eq_right (by linarith only [h]), ite_eq_right (by linarith only [h])]; rfl
  · rw [shD_inf]; exact nan64
  · rw [shD_ninf]; rfl

end Mathri.Special.Exprel
