/-
The fast paths of the binary64 `expm1`, given a slow program of the same promise: correctly rounded
(`quickMCR_spec`, `1 / 64 ≤ |x| < 620` and `-25 < x`), faithful (`quickMP0_spec`, from `9 / 1024`) and with strict ends
(`quickMIn_spec`, from `5 / 128`). The ends are those of `Mathri.Expm1.F64.M1Wide`, with FMA or without,
on any kernel that keeps `M1W` there. `quickMCR8_spec` is
`expm1_cr` with FMA, on `1/64 ≤ |x| < 8` where `t - 1` is exact (`Mathri.Expm1.F64.M1Fn`), which is faster there.
They need no axiom.
-/
module

public import Mathri.Expm1.F64.M1WideIn
public import Mathri.Expm1.F64.Ker
public import Mathri.Expm1.Spec
import Mathri.F64.Bits
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.NbrS
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The lower ends, `1 / 64`, `9 / 1024` and `5 / 128`, and the upper, `620`. -/
def quickMLoCR : BitVec 64 := 0x3f90000000000000#64
def quickMLoP0 : BitVec 64 := 0x3f82000000000000#64
def quickMLoIn : BitVec 64 := 0x3fa4000000000000#64
def quickMHiW : BitVec 64 := 0x4083600000000000#64
/-- `cr`'s limit for a negative `x`, `25`. -/
def quickMHnW : BitVec 64 := 0x4039000000000000#64
/-- The limit of `p0` and `in` for a negative `x`, `37`, and the word of its negative, below which `p0` is `-1`. -/
def quickMHpW : BitVec 64 := 0x4042800000000000#64
def quickMwn : Nat := 0xc042800000000000
/-- The word of `8`, and `0x1.f8p-62`, the half width of the rounding test there. -/
def quickMHi : BitVec 64 := 0x4020000000000000#64
def quickMDCR : Nat := 0x3c1f800000000000

theorem quickM_rngCR : M1Rng quickMLoCR quickMHiW (1 / 64) 620 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num
  · change wordAbs 0x4083600000000000 = 620; unfold wordAbs; norm_num

theorem quickM_rngP0 : M1Rng quickMLoP0 quickMHiW (9 / 1024) 620 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f82000000000000 = 9 / 1024; unfold wordAbs; norm_num
  · change wordAbs 0x4083600000000000 = 620; unfold wordAbs; norm_num

theorem quickM_rngIn : M1Rng quickMLoIn quickMHiW (5 / 128) 620 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3fa4000000000000 = 5 / 128; unfold wordAbs; norm_num
  · change wordAbs 0x4083600000000000 = 620; unfold wordAbs; norm_num

theorem quickM_rngN : M1Rng quickMLoCR quickMHnW (1 / 64) 25 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num
  · change wordAbs 0x4039000000000000 = 25; unfold wordAbs; norm_num

theorem quickM_rngP0N : M1Rng quickMLoP0 quickMHpW (9 / 1024) 37 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f82000000000000 = 9 / 1024; unfold wordAbs; norm_num
  · change wordAbs 0x4042800000000000 = 37; unfold wordAbs; norm_num

theorem quickM_rngInN : M1Rng quickMLoIn quickMHpW (5 / 128) 37 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3fa4000000000000 = 5 / 128; unfold wordAbs; norm_num
  · change wordAbs 0x4042800000000000 = 37; unfold wordAbs; norm_num

theorem quickM_rng8 : M1Rng quickMLoCR quickMHi (1 / 64) 8 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num
  · change wordAbs 0x4020000000000000 = 8; unfold wordAbs; norm_num

private theorem big_out {x : ℝ} (h : 1024 * Real.log 2 ≤ x) : 620 ≤ |x| := by
  have := Real.log_two_gt_d9
  exact le_abs.2 (.inl (by linarith only [this, h]))

theorem quickM_ends {f slow : Binary64 → Binary64} (hS : Expm1Ends64 slow)
    {Lo : ℝ} (hLo : 0 < Lo) (h : ∀ x : Binary64, (Fin64 x → |val x| < Lo ∨ 620 ≤ |val x|) → f x = slow x) :
    Expm1Ends64 f := by
  obtain ⟨hhi, hnan, hinf, hninf, h0⟩ := hS
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h1 => ?_⟩
  · rw [h x (fun _ => .inr (big_out h1))]; exact hhi x hx h1
  · rw [h x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [h inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [h ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [h x (fun _ => .inl (by rw [h1, abs_zero]; exact hLo))]; exact h0 x hx h1

/-- `e^x` from `-25` up. -/
private theorem low {X : ℝ} (h : -25 < X) : 102 / 100 / 2 ^ 37 ≤ Real.exp X - 1 + 1 := by
  rw [sub_add_cancel]
  refine le_trans ?_ (Real.exp_le_exp.2 h.le)
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 25 ≤ (2.7182818286 : ℝ) ^ 25 := by
    rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 25
  rw [Real.exp_neg, ← one_div]
  refine le_trans ?_ (one_div_le_one_div_of_le (Real.exp_pos 25) h2)
  norm_num

/-- `e^x` from `-37` down. -/
private theorem high {X : ℝ} (h : X ≤ -37) : Real.exp X - 1 + 1 ≤ 9 / 10 / 2 ^ 53 := by
  rw [sub_add_cancel]
  refine (Real.exp_le_exp.2 h).trans ?_
  have h2 : (2.7182818283 : ℝ) ^ 37 ≤ Real.exp 37 := by
    rw [show (37 : ℝ) = ((37 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 37
  rw [Real.exp_neg, ← one_div]
  refine (one_div_le_one_div_of_le (by positivity) h2).trans ?_
  norm_num

/-- `-1` for the low inputs keeps `p0`'s promise. -/
private theorem quickMNeg_spec {slow : Fn1D} (hS : Expm1Spec64 slow.run 0) :
    Expm1Spec64 (m1NegFn quickMwn slow).run 0 := by
  have h := m1Neg_spec (wn := quickMwn) (h := 37) (by decide +kernel) (by decide) slow
  push_cast at h
  have ho : ∀ x : Binary64, (Fin64 x → -37 ≤ val x) → x ≠ ninf64 → (m1NegFn quickMwn slow).run x = slow.run x :=
    fun x h1 h2 => (h x).resolve_left fun h3 => h3.1.elim (fun a => absurd (h1 a.1) (not_le.2 a.2)) h2
  obtain ⟨hm, hhi, hnan, hinf, hninf, h0⟩ := hS
  refine ⟨fun x hx h1024 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h1 => ?_⟩
  · rcases h x with ⟨h1, he⟩ | he
    · rcases h1 with ⟨-, h1⟩ | h1
      · rw [he, zpow_zero, one_mul]
        exact m1Neg_faithful (by rw [sub_add_cancel]; exact Real.exp_pos _) (high h1.le)
      · exact absurd hx (by rw [h1]; decide)
    · rw [he]; exact hm x hx h1024
  · rw [ho x (fun _ => by have := Real.log_two_gt_d9; linarith only [this, h1]) (fun he => absurd hx (by rw [he]; decide))]
    exact hhi x hx h1
  · rw [ho x (fun hf => absurd hf (not_fin_of_nan hx)) (fun he => by rw [he] at hx; exact absurd hx (by decide))]
    exact hnan x hx
  · rw [ho inf64 (fun hf => absurd hf (by decide)) (by decide)]; exact hinf
  · rcases h ninf64 with ⟨-, he⟩ | he
    · rw [he]; rfl
    · rw [he]; exact hninf
  · rw [ho x (fun _ => by rw [h1]; norm_num) (fun he => absurd hx (by rw [he]; decide))]; exact h0 x hx h1

variable (fma : Bool) {K : M1Ker} {ε : ℚ}
  (hK : ∀ x : Binary64, Fin64 x → |val x| < 620 → M1W (K.T x) (K.Q x) (Real.exp (val x) - 1) ε)
include hK

/-- **`expm1` with the fast path is correctly rounded**, given a correctly rounded slow path. -/
theorem quickMCR_spec {D : ℕ} {d : ℚ} (hD : decodes D d = true) (hd : ε + macβ fma / 2 ^ 53 + 1 / 2 ^ 66 ≤ d)
    (hd2 : d ≤ 1 / 2 ^ 59) {slow : Fn1D} (hS : Expm1Spec64CR slow.run) (slowName name : String) :
    Expm1Spec64CR (m1WCRFn fma K quickMLoCR quickMHiW quickMHnW D slow slowName name).run := by
  rw [funext (m1WCRFn_run K quickMLoCR quickMHiW D slowName name · fma quickMHnW slow)]
  have hε : (ε : ℝ) ≤ 1 / 2 ^ 50 := by
    have hβ : (0 : ℚ) ≤ macβ fma := by exact_mod_cast (mac_nn fma).1
    have h1 : ε ≤ 1 / 2 ^ 50 := by
      have := div_nonneg hβ (by norm_num : (0 : ℚ) ≤ 2 ^ 53)
      norm_num at this hd hd2 ⊢; linarith only [this, hd, hd2]
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  refine ⟨fun x hx h1024 => ?_, quickM_ends hS.2 (Lo := 1 / 64) (by norm_num) fun x hx =>
    (m1Shell2 quickM_rngCR quickM_rngN (by norm_num) _ _ x).resolve_left fun h =>
      (hx h.1).elim (fun a => absurd h.2.1 (not_le.2 a)) (fun a => absurd h.2.2.1 (not_lt.2 a))⟩
  rcases m1Shell2 quickM_rngCR quickM_rngN (by norm_num) (fun x => m1WCR fma D (K.T x) (K.Q x) (slow.run x)) slow.run x
    with ⟨-, -, hxa, hxn, he⟩ | he
  · rw [he]
    have h := hK x hx hxa
    refine m1WCR_spec fma hD hd hd2 h ?_ (hS.1 x hx h1024)
    have h1 := m1W_ge h hε
    have h2 := low hxn
    norm_num at h1 h2 ⊢; linarith only [h1, h2]
  · rw [he]; exact hS.1 x hx h1024

/-- **`expm1` on the kernel alone is faithful**, given a faithful slow path. -/
theorem quickMP0_spec (hε : ε + macβ fma / 2 ^ 53 ≤ 436 / 100 / 2 ^ 63) {slow : Fn1D} (hS : Expm1Spec64 slow.run 0)
    (name : String) :
    Expm1Spec64 (m1WPFn fma K quickMLoP0 quickMHiW quickMHpW (m1NegFn quickMwn slow) name).run 0 := by
  have hS := quickMNeg_spec hS
  set slow := m1NegFn quickMwn slow
  rw [funext (m1WPFn_run K quickMLoP0 quickMHiW name · fma quickMHpW slow)]
  have hε' : (ε : ℝ) + macβ fma / 2 ^ 53 ≤ 436 / 100 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hε; push_cast at this; exact this
  have hε50 : (ε : ℝ) ≤ 1 / 2 ^ 50 := by
    have := div_nonneg (mac_nn fma).1 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
    norm_num at this hε' ⊢; linarith only [this, hε']
  refine ⟨fun x hx h1024 => ?_, quickM_ends hS.2 (Lo := 9 / 1024) (by norm_num) fun x hx =>
    m1Shell2_out quickM_rngP0 quickM_rngP0N (by norm_num) _ _ hx⟩
  rcases m1Shell2 quickM_rngP0 quickM_rngP0N (by norm_num) (fun x => m1WP fma (K.T x) (K.Q x)) slow.run x
    with ⟨-, hxl, hxa, -, he⟩ | he
  · rw [he, zpow_zero, one_mul]
    have h := hK x hx hxa
    refine m1WP_faithful fma h ?_
    have hc : 9 / 1024 - (9 / 1024) ^ 2 ≤ |Real.exp (val x) - 1| := expm1_ge (by norm_num) (by norm_num) hxl
    have h1 := m1W_small (a := 436 / 100 / 2 ^ 63 + 1 / 2 ^ 90) (b := 1 / 2 ^ 54 * (1 - 1 / 2 ^ 20)) h hε50 hc
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right hε' (ε_nn h).1.le
    change _ ≤ |Real.exp (val x) - 1| / 2 ^ 54
    norm_num at h1 h2 hc ⊢; linarith only [h1, h2, hc]
  · rw [he]; exact hS.1 x hx h1024

/-- **`expm1_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quickMIn_spec {D : ℕ} {d : ℚ} (hD : decodes D d = true) (hd : ε + macβ fma / 2 ^ 53 ≤ d)
    (hd2 : d ≤ 279 / 2 ^ 69) {slow : Fn1DI} (hS : Expm1Spec64In slow.run) (slowName name : String) :
    Expm1Spec64In (m1WInFn fma K quickMLoIn quickMHiW quickMHpW D slow slowName name).run := by
  rw [funext (m1WInFn_run K quickMLoIn quickMHiW D slowName name · fma quickMHpW slow)]
  have hd2' : (d : ℝ) ≤ 279 / 2 ^ 69 := by
    have := (Rat.cast_le (K := ℝ)).2 hd2; push_cast at this; exact this
  have hε50 : (ε : ℝ) ≤ 1 / 2 ^ 50 := by
    have h0 := (Rat.cast_le (K := ℝ)).2 hd
    push_cast at h0
    have := div_nonneg (mac_nn fma).1 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
    norm_num at this h0 hd2' ⊢; linarith only [this, h0, hd2']
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hout : ∀ x : Binary64, ¬ Fin64 x → m1Shell2F quickMLoIn quickMHiW quickMHpW
      (fun x => nbrSelS (m1WIn fma D (K.T x) (K.Q x)) (slow.run x)) slow.run x = slow.run x :=
    fun x hx => m1Shell2_out quickM_rngIn quickM_rngInN (by norm_num) _ _ fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases m1Shell2 quickM_rngIn quickM_rngInN (by norm_num)
      (fun x => nbrSelS (m1WIn fma D (K.T x) (K.Q x)) (slow.run x)) slow.run x with ⟨-, hxl, hxa, -, he⟩ | he
    · rw [he]
      have h := hK x hx hxa
      refine nbrSelS_enclX (fun hn => m1WIn_spec fma hD hd (hd2.trans (by norm_num)) h ?_ hn) (hin x hx)
      have h1 := m1W_small (a := 279 / 2 ^ 69 + 2498 / 10000 / 2 ^ 54 * (7 / 10 ^ 4)) (b := 2498 / 10000 / 2 ^ 54)
        (c := 5 / 128 - (5 / 128) ^ 2) h hε50 (expm1_ge (by norm_num) (by norm_num) hxl)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left (m1W_sub h hε50) (by norm_num : (0 : ℝ) ≤ 2498 / 10000 / 2 ^ 54)
      have h3 := mul_le_mul_of_nonneg_right hd2' (ε_nn h).1.le
      norm_num at h1 h2 h3 ⊢; linarith only [h1, h2, h3]
    · rw [he]; exact hin x hx
  · rw [hout x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hout inf64 (by decide)]; exact hinf
  · rw [hout ninf64 (by decide)]; exact hninf

omit hK in
/-- **`expm1` with the fast path where `t - 1` is exact is correctly rounded**, given a correctly
rounded slow path. -/
theorem quickMCR8_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1D} (hS : Expm1Spec64CR slow.run) (slowName name : String) :
    Expm1Spec64CR (m1CRFn (kerE T) quickMLoCR quickMHi quickMDCR slow slowName name).run := by
  rw [funext (m1CRFn_run (kerE T) quickMLoCR quickMHi quickMDCR slowName name · slow)]
  refine ⟨fun x hx h1024 => ?_, quickM_ends hS.2 (Lo := 1 / 64) (by norm_num) fun x hx =>
    m1Shell_out quickM_rng8 _ _ fun hf => (hx hf).imp_right (le_trans (by norm_num))⟩
  unfold m1CRF
  rcases m1Shell quickM_rng8 (fun x => m1CREnd quickMDCR ((kerE T).T x) ((kerE T).Q x) (slow.run x)) slow.run x
    with ⟨-, -, hxa, he⟩ | he
  · rw [he]
    exact m1CREnd_spec (d := 63 / 2 ^ 67) (by decide +kernel) (by norm_num) (by norm_num [abs_of_pos])
      (kerE_ok hT hs hx hxa) (hS.1 x hx h1024)
  · rw [he]; exact hS.1 x hx h1024

end Mathri.Expm1
