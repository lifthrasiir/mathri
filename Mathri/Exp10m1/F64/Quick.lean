/-
The fast paths of the binary64 `exp10m1`, given a slow program of the same promise: correctly rounded
(`quick10mCR_spec`, `1 / 128 ≤ |x| < 18`, and `-43/4 < x`), faithful (`quick10mP0_spec`, from `1 / 128`) and with strict ends
(`quick10mIn_spec`, from `3 / 128`). The ends are those of `Mathri.Expm1.F64.M1Wide`, with FMA or without,
on any kernel that keeps `M1W` there. They need no axiom.
-/
module

public import Mathri.Expm1.F64.M1WideIn
public import Mathri.Exp10m1.Spec
import Mathri.Exp10m1.Real
import Mathri.F64.Bits
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.NbrS
import Mathri.F64.Scale
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Expm1 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The lower ends, `1 / 128`, `1 / 128` and `3 / 128`, and the upper, `18`. -/
def quick10mLoCR : BitVec 64 := 0x3f80000000000000#64
def quick10mLoP0 : BitVec 64 := 0x3f80000000000000#64
def quick10mLoIn : BitVec 64 := 0x3f98000000000000#64
def quick10mHiW : BitVec 64 := 0x4032000000000000#64
/-- The word of `43/4`: `cr`'s limit for a negative `x`. -/
def quick10mHnW : BitVec 64 := 0x4025800000000000#64

theorem quick10m_rngCR : M1Rng quick10mLoCR quick10mHiW (1 / 128) 18 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f80000000000000 = 1 / 128; unfold wordAbs; norm_num
  · change wordAbs 0x4032000000000000 = 18; unfold wordAbs; norm_num

theorem quick10m_rngP0 : M1Rng quick10mLoP0 quick10mHiW (1 / 128) 18 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f80000000000000 = 1 / 128; unfold wordAbs; norm_num
  · change wordAbs 0x4032000000000000 = 18; unfold wordAbs; norm_num

theorem quick10m_rngIn : M1Rng quick10mLoIn quick10mHiW (3 / 128) 18 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f98000000000000 = 3 / 128; unfold wordAbs; norm_num
  · change wordAbs 0x4032000000000000 = 18; unfold wordAbs; norm_num

theorem quick10m_rngN : M1Rng quick10mLoCR quick10mHnW (1 / 128) (43 / 4) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f80000000000000 = 1 / 128; unfold wordAbs; norm_num
  · change wordAbs 0x4025800000000000 = (43 / 4); unfold wordAbs; norm_num

/-- `|10^x - 1|` from `|x| ≥ L` on. -/
theorem quick10m_ge {L z0 x : ℝ} (h0 : 0 ≤ z0) (hx : L ≤ |x|) (h1 : z0 ≤ 1 ∧ z0 ≤ L * (23 / 10)) :
    z0 - z0 ^ 2 ≤ |e10m1 x| := by
  unfold e10m1
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine Mathri.Expm1.expm1_ge h0 h1.1 ?_
  have hl : 23 / 10 ≤ Real.log 10 := by have := Mathri.Exp10m1.ln10_gt; linarith only [this]
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hl), mul_comm]
  exact h1.2.trans (mul_le_mul hx hl (by norm_num) (abs_nonneg _))

theorem quick10m_ends {f slow : Binary64 → Binary64} (hS : Exp10m1Ends64 slow) {Lo : ℝ}
    (hLo : 0 < Lo) (h : ∀ x : Binary64, (Fin64 x → |val x| < Lo ∨ 18 ≤ |val x|) → f x = slow x) :
    Exp10m1Ends64 f := by
  obtain ⟨hhi, hnan, hinf, hninf, h0⟩ := hS
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h1 => ?_⟩
  · rw [h x (fun _ => .inr (le_abs.2 (.inl (by
      by_contra hc
      have h2 : (10 : ℝ) ^ val x ≤ 10 ^ (18 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hc])
      unfold e10m1 at h1
      norm_num at h1 h2; linarith only [h1, h2]))))]
    exact hhi x hx h1
  · rw [h x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [h inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [h ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [h x (fun _ => .inl (by rw [h1, abs_zero]; exact hLo))]; exact h0 x hx h1

/-- `10^x` from `-43/4` up. -/
private theorem low {X : ℝ} (h : -(43 / 4) < X) : 102 / 100 / 2 ^ 37 ≤ (10 : ℝ) ^ X - 1 + 1 := by
  rw [sub_add_cancel]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) h.le)
  rw [Real.rpow_neg (by norm_num), ← one_div]
  have h0 : (0 : ℝ) < 10 ^ (43 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : ((10 : ℝ) ^ (43 / 4 : ℝ)) ^ 4 = 10 ^ 43 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (10 : ℝ) ^ (43 / 4 : ℝ) ≤ 100 / 102 * 2 ^ 37 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [h1]; norm_num
  refine le_trans ?_ (one_div_le_one_div_of_le h0 h2)
  norm_num

variable (fma : Bool) {K : M1Ker} {ε : ℚ}
  (hK : ∀ x : Binary64, Fin64 x → |val x| < 18 → M1W (K.T x) (K.Q x) ((10 : ℝ) ^ val x - 1) ε)
include hK

/-- **`exp10m1` with the fast path is correctly rounded**, given a correctly rounded slow path. -/
theorem quick10mCR_spec {D : ℕ} {d : ℚ} (hD : decodes D d = true) (hd : ε + macβ fma / 2 ^ 53 + 1 / 2 ^ 66 ≤ d)
    (hd2 : d ≤ 1 / 2 ^ 59) {slow : Fn1D} (hS : Exp10m1Spec64CR slow.run) (slowName name : String) :
    Exp10m1Spec64CR (m1WCR2Fn fma K quick10mLoCR quick10mHiW quick10mHnW D slow slowName name).run := by
  rw [funext (m1WCR2Fn_run K quick10mLoCR quick10mHiW D slowName name · fma quick10mHnW slow)]
  have hε : (ε : ℝ) ≤ 1 / 2 ^ 50 := by
    have hβ : (0 : ℚ) ≤ macβ fma := by exact_mod_cast (mac_nn fma).1
    have h1 : ε ≤ 1 / 2 ^ 50 := by
      have := div_nonneg hβ (by norm_num : (0 : ℚ) ≤ 2 ^ 53)
      norm_num at this hd hd2 ⊢; linarith only [this, hd, hd2]
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  refine ⟨fun x hx h1024 => ?_, quick10m_ends hS.2 (Lo := 1 / 128) (by norm_num) fun x hx =>
    (m1Shell2 quick10m_rngCR quick10m_rngN (by norm_num) _ _ x).resolve_left fun h =>
      (hx h.1).elim (fun a => absurd h.2.1 (not_le.2 a)) (fun a => absurd h.2.2.1 (not_lt.2 a))⟩
  rcases m1Shell2 quick10m_rngCR quick10m_rngN (by norm_num) (fun x => m1WCR fma D (K.T x) (K.Q x) (slow.run x)) slow.run x
    with ⟨-, -, hxa, hxn, he⟩ | he
  · rw [he]
    have h := hK x hx hxa
    refine m1WCR_spec fma hD hd hd2 h ?_ (hS.1 x hx h1024)
    have h1 := m1W_ge h hε
    have h2 := low hxn
    norm_num at h1 h2 ⊢; linarith only [h1, h2]
  · rw [he]; exact hS.1 x hx h1024

/-- **`exp10m1` on the kernel alone is faithful**, given a faithful slow path. -/
theorem quick10mP0_spec (hε : ε + macβ fma / 2 ^ 53 ≤ 56 / 10 / 2 ^ 63) {slow : Fn1D} (hS : Exp10m1Spec64 slow.run 0)
    (name : String) : Exp10m1Spec64 (m1WPFn fma K quick10mLoP0 quick10mHiW slow name).run 0 := by
  rw [funext (m1WPFn_run K quick10mLoP0 quick10mHiW name · fma slow)]
  have hε' : (ε : ℝ) + macβ fma / 2 ^ 53 ≤ 56 / 10 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hε; push_cast at this; exact this
  have hε50 : (ε : ℝ) ≤ 1 / 2 ^ 50 := by
    have := div_nonneg (mac_nn fma).1 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
    norm_num at this hε' ⊢; linarith only [this, hε']
  refine ⟨fun x hx h1024 => ?_, quick10m_ends hS.2 (Lo := 1 / 128) (by norm_num) fun x hx =>
    m1Shell_out quick10m_rngP0 _ _ hx⟩
  rcases m1Shell quick10m_rngP0 (fun x => m1WP fma (K.T x) (K.Q x)) slow.run x with ⟨-, hxl, hxa, he⟩ | he
  · rw [he, zpow_zero, one_mul]
    have h := hK x hx hxa
    refine m1WP_faithful fma h ?_
    have hc : 1 / 128 * (23 / 10) - (1 / 128 * (23 / 10)) ^ 2 ≤ |(10 : ℝ) ^ val x - 1| := quick10m_ge (by norm_num) hxl (by norm_num)
    have h1 := m1W_small (a := 56 / 10 / 2 ^ 63 + 1 / 2 ^ 90) (b := 1 / 2 ^ 54 * (1 - 1 / 2 ^ 20)) h hε50 hc
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right hε' (ε_nn h).1.le
    change _ ≤ |(10 : ℝ) ^ val x - 1| / 2 ^ 54
    norm_num at h1 h2 hc ⊢; linarith only [h1, h2, hc]
  · rw [he]; exact hS.1 x hx h1024

/-- **`exp10m1_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quick10mIn_spec {D : ℕ} {d : ℚ} (hD : decodes D d = true) (hd : ε + macβ fma / 2 ^ 53 ≤ d)
    (hd2 : d ≤ 354 / 2 ^ 69) {slow : Fn1DI} (hS : Exp10m1Spec64In slow.run) (slowName name : String) :
    Exp10m1Spec64In (m1WInFn fma K quick10mLoIn quick10mHiW D slow slowName name).run := by
  rw [funext (m1WInFn_run K quick10mLoIn quick10mHiW D slowName name · fma slow)]
  have hd2' : (d : ℝ) ≤ 354 / 2 ^ 69 := by
    have := (Rat.cast_le (K := ℝ)).2 hd2; push_cast at this; exact this
  have hε50 : (ε : ℝ) ≤ 1 / 2 ^ 50 := by
    have h0 := (Rat.cast_le (K := ℝ)).2 hd
    push_cast at h0
    have := div_nonneg (mac_nn fma).1 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
    norm_num at this h0 hd2' ⊢; linarith only [this, h0, hd2']
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hout : ∀ x : Binary64, ¬ Fin64 x → quickShellF quick10mLoIn quick10mHiW
      (fun x => nbrSelS (m1WIn fma D (K.T x) (K.Q x)) (slow.run x)) slow.run x = slow.run x :=
    fun x hx => m1Shell_out quick10m_rngIn _ _ fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases m1Shell quick10m_rngIn (fun x => nbrSelS (m1WIn fma D (K.T x) (K.Q x)) (slow.run x)) slow.run x
      with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]
      have h := hK x hx hxa
      refine nbrSelS_enclX (fun hn => m1WIn_spec fma hD hd (hd2.trans (by norm_num)) h ?_ hn) (hin x hx)
      have h1 := m1W_small (a := 354 / 2 ^ 69 + 2498 / 10000 / 2 ^ 54 * (7 / 10 ^ 4)) (b := 2498 / 10000 / 2 ^ 54)
        (c := 3 / 128 * (23 / 10) - (3 / 128 * (23 / 10)) ^ 2) h hε50 (quick10m_ge (by norm_num) hxl (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left (m1W_sub h hε50) (by norm_num : (0 : ℝ) ≤ 2498 / 10000 / 2 ^ 54)
      have h3 := mul_le_mul_of_nonneg_right hd2' (ε_nn h).1.le
      norm_num at h1 h2 h3 ⊢; linarith only [h1, h2, h3]
    · rw [he]; exact hin x hx
  · rw [hout x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hout inf64 (by decide)]; exact hinf
  · rw [hout ninf64 (by decide)]; exact hninf

end Mathri.Exp10m1
