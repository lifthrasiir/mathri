/-
The fast paths of the binary64 `exp2m1`, given a slow program of the same promise: correctly rounded
(`quick2CR_spec`, `1 / 64 ≤ |x| < 900` and `-36 < x`), faithful (`quick2P0_spec`, from `27 / 2048`) and with strict ends
(`quick2In_spec`, from `15 / 256`). The ends are those of `Mathri.Expm1.F64.M1Wide`, with FMA or without,
on any kernel that keeps `M1W` there. They need no axiom.
-/
module

public import Mathri.Expm1.F64.M1WideIn
public import Mathri.Expm1.F64.M1WideRng
public import Mathri.Exp2m1.Spec
import Mathri.Exp2m1.Real
import Mathri.F64.Bits
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.NbrS
import Mathri.F64.Scale
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Expm1 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The lower ends, `1 / 64`, `27 / 2048` and `15 / 256`, and the upper, `900`. -/
def quick2LoCR : BitVec 64 := 0x3f90000000000000#64
def quick2LoP0 : BitVec 64 := 0x3f8b000000000000#64
def quick2LoIn : BitVec 64 := 0x3fae000000000000#64
def quick2HiW : BitVec 64 := 0x408c200000000000#64
/-- `cr`'s limit for a negative `x`, `36`. -/
def quick2HnW : BitVec 64 := 0x4042000000000000#64
/-- The limit of `p0` and `in` for a negative `x`, `54`, and the word of its negative, below which `p0` is `-1`. -/
def quick2HpW : BitVec 64 := 0x404b000000000000#64
def quick2wn : Nat := 0xc04b000000000000

theorem quick2_rngCR : M1Rng quick2LoCR quick2HiW (1 / 64) 900 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num
  · change wordAbs 0x408c200000000000 = 900; unfold wordAbs; norm_num

theorem quick2_rngP0 : M1Rng quick2LoP0 quick2HiW (27 / 2048) 900 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f8b000000000000 = 27 / 2048; unfold wordAbs; norm_num
  · change wordAbs 0x408c200000000000 = 900; unfold wordAbs; norm_num

theorem quick2_rngIn : M1Rng quick2LoIn quick2HiW (15 / 256) 900 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3fae000000000000 = 15 / 256; unfold wordAbs; norm_num
  · change wordAbs 0x408c200000000000 = 900; unfold wordAbs; norm_num

theorem quick2_rngN : M1Rng quick2LoCR quick2HnW (1 / 64) 36 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num
  · change wordAbs 0x4042000000000000 = 36; unfold wordAbs; norm_num

theorem quick2_rngP0N : M1Rng quick2LoP0 quick2HpW (27 / 2048) 54 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f8b000000000000 = 27 / 2048; unfold wordAbs; norm_num
  · change wordAbs 0x404b000000000000 = 54; unfold wordAbs; norm_num

theorem quick2_rngInN : M1Rng quick2LoIn quick2HpW (15 / 256) 54 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3fae000000000000 = 15 / 256; unfold wordAbs; norm_num
  · change wordAbs 0x404b000000000000 = 54; unfold wordAbs; norm_num

/-- `|2^x - 1|` from `|x| ≥ L` on. -/
theorem quick2_ge {L z0 x : ℝ} (h0 : 0 ≤ z0) (hx : L ≤ |x|) (h1 : z0 ≤ 1 ∧ z0 ≤ L * (6931 / 10000)) :
    z0 - z0 ^ 2 ≤ |(2 : ℝ) ^ x - 1| := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine Mathri.Expm1.expm1_ge h0 h1.1 ?_
  have hl : 6931 / 10000 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hl), mul_comm]
  exact h1.2.trans (mul_le_mul hx hl (by norm_num) (abs_nonneg _))

theorem quick2_ends {f slow : Binary64 → Binary64} (hS : Exp2m1SpecEnds64 slow) {Lo : ℝ}
    (hLo : 0 < Lo) (h : ∀ x : Binary64, (Fin64 x → |val x| < Lo ∨ 900 ≤ |val x|) → f x = slow x) :
    Exp2m1SpecEnds64 f := by
  obtain ⟨hhi, hnan, hinf, hninf, h0, h0'⟩ := hS
  have z0 : val zero64 = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this.2
  have z1 : val nzero64 = 0 := by
    have := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel); exact_mod_cast this.2
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rw [h x (fun _ => .inr (le_abs.2 (.inl (by linarith only [h1]))))]; exact hhi x hx h1
  · rw [h x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [h inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [h ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [h zero64 (fun _ => .inl (by rw [z0, abs_zero]; exact hLo))]; exact h0
  · rw [h nzero64 (fun _ => .inl (by rw [z1, abs_zero]; exact hLo))]; exact h0'

/-- `2^x` from `-36` up. -/
private theorem low {X : ℝ} (h : -36 < X) : 102 / 100 / 2 ^ 37 ≤ (2 : ℝ) ^ X - 1 + 1 := by
  rw [sub_add_cancel]
  refine le_trans ?_ (Mathri.Real.two_rpow_le h.le)
  rw [Real.rpow_neg (by norm_num), show (36 : ℝ) = ((36 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- `2^x` from `-54` down. -/
private theorem high {X : ℝ} (h : X ≤ -54) : (2 : ℝ) ^ X - 1 + 1 ≤ 9 / 10 / 2 ^ 53 := by
  rw [sub_add_cancel]
  refine (Mathri.Real.two_rpow_le h).trans ?_
  rw [Real.rpow_neg (by norm_num), show (54 : ℝ) = ((54 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- `-1` for the low inputs keeps `p0`'s promise. -/
private theorem quick2Neg_spec {slow : Fn1D} (hS : Exp2m1Spec64 slow.run 0) :
    Exp2m1Spec64 (m1NegFn quick2wn slow).run 0 := by
  have h := m1Neg_spec (wn := quick2wn) (h := 54) (by unfold quick2wn; norm_num) (by unfold quick2wn wordAbs; norm_num) slow
  push_cast at h
  have ho : ∀ x : Binary64, (Fin64 x → -54 ≤ val x) → x ≠ ninf64 → (m1NegFn quick2wn slow).run x = slow.run x :=
    fun x h1 h2 => (h x).resolve_left fun h3 => h3.1.elim (fun a => absurd (h1 a.1) (not_le.2 a.2)) h2
  obtain ⟨hm, hhi, hnan, hinf, hninf, h0, h0'⟩ := hS
  refine ⟨fun x hx h1024 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rcases h x with ⟨h1, he⟩ | he
    · rcases h1 with ⟨-, h1⟩ | h1
      · rw [he, zpow_zero, one_mul]
        exact m1Neg_faithful (by rw [sub_add_cancel]; exact Real.rpow_pos_of_pos (by norm_num) _) (high h1.le)
      · exact absurd hx (by rw [h1]; decide)
    · rw [he]; exact hm x hx h1024
  · rw [ho x (fun _ => by linarith only [h1]) (fun he => absurd hx (by rw [he]; decide))]
    exact hhi x hx h1
  · rw [ho x (fun hf => absurd hf (not_fin_of_nan hx)) (fun he => by rw [he] at hx; exact absurd hx (by decide))]
    exact hnan x hx
  · rw [ho inf64 (fun hf => absurd hf (by decide)) (by decide)]; exact hinf
  · rcases h ninf64 with ⟨-, he⟩ | he
    · rw [he]; rfl
    · rw [he]; exact hninf
  · rw [ho zero64 (fun _ => by
      have := of_decodes (w := 0) (q := 0) (by decide +kernel)
      rw [show val zero64 = 0 by exact_mod_cast this.2]; norm_num) (by decide)]; exact h0
  · rw [ho nzero64 (fun _ => by
      have := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
      rw [show val nzero64 = 0 by exact_mod_cast this.2]; norm_num) (by decide)]; exact h0'

variable (fma : Bool) {K : M1Ker} {ε : ℚ}
  (hK : ∀ x : Binary64, Fin64 x → |val x| < 900 → M1W (K.T x) (K.Q x) ((2 : ℝ) ^ val x - 1) ε)
include hK

/-- **`exp2m1` with the fast path is correctly rounded**, given a correctly rounded slow path. -/
theorem quick2CR_spec {D : ℕ} {d : ℚ} (hD : decodes D d = true) (hd : ε + macβ fma / 2 ^ 53 + 1 / 2 ^ 66 ≤ d)
    (hd2 : d ≤ 1 / 2 ^ 59) {slow : Fn1D} (hS : Exp2m1Spec64CR slow.run) (slowName name : String) :
    Exp2m1Spec64CR (m1WCRFn fma K quick2LoCR quick2HiW quick2HnW D slow slowName name).run := by
  rw [funext (m1WCRFn_run K quick2LoCR quick2HiW D slowName name · fma quick2HnW slow)]
  have hε : (ε : ℝ) ≤ 1 / 2 ^ 50 := by
    have hβ : (0 : ℚ) ≤ macβ fma := by exact_mod_cast (mac_nn fma).1
    have h1 : ε ≤ 1 / 2 ^ 50 := by
      have := div_nonneg hβ (by norm_num : (0 : ℚ) ≤ 2 ^ 53)
      norm_num at this hd hd2 ⊢; linarith only [this, hd, hd2]
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  refine ⟨fun x hx h1024 => ?_, quick2_ends hS.2 (Lo := 1 / 64) (by norm_num) fun x hx =>
    (m1Shell2 quick2_rngCR quick2_rngN (by norm_num) _ _ x).resolve_left fun h =>
      (hx h.1).elim (fun a => absurd h.2.1 (not_le.2 a)) (fun a => absurd h.2.2.1 (not_lt.2 a))⟩
  rcases m1Shell2 quick2_rngCR quick2_rngN (by norm_num) (fun x => m1WCR fma D (K.T x) (K.Q x) (slow.run x)) slow.run x
    with ⟨-, -, hxa, hxn, he⟩ | he
  · rw [he]
    have h := hK x hx hxa
    refine m1WCR_spec fma hD hd hd2 h ?_ (hS.1 x hx h1024)
    have h1 := m1W_ge h hε
    have h2 := low hxn
    norm_num at h1 h2 ⊢; linarith only [h1, h2]
  · rw [he]; exact hS.1 x hx h1024

/-- **`exp2m1` on the kernel alone is faithful**, given a faithful slow path. -/
theorem quick2P0_spec (hε : ε + macβ fma / 2 ^ 53 ≤ 4565 / 1000 / 2 ^ 63) {slow : Fn1D} (hS : Exp2m1Spec64 slow.run 0)
    (name : String) :
    Exp2m1Spec64 (m1WPFn fma K quick2LoP0 quick2HiW quick2HpW (m1NegFn quick2wn slow) name).run 0 := by
  have hS := quick2Neg_spec hS
  set slow := m1NegFn quick2wn slow
  rw [funext (m1WPFn_run K quick2LoP0 quick2HiW name · fma quick2HpW slow)]
  have hε' : (ε : ℝ) + macβ fma / 2 ^ 53 ≤ 4565 / 1000 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hε; push_cast at this; exact this
  have hε50 : (ε : ℝ) ≤ 1 / 2 ^ 50 := by
    have := div_nonneg (mac_nn fma).1 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
    norm_num at this hε' ⊢; linarith only [this, hε']
  refine ⟨fun x hx h1024 => ?_, quick2_ends hS.2 (Lo := 27 / 2048) (by norm_num) fun x hx =>
    m1Shell2_out quick2_rngP0 quick2_rngP0N (by norm_num) _ _ hx⟩
  rcases m1Shell2 quick2_rngP0 quick2_rngP0N (by norm_num) (fun x => m1WP fma (K.T x) (K.Q x)) slow.run x
    with ⟨-, hxl, hxa, -, he⟩ | he
  · rw [he, zpow_zero, one_mul]
    have h := hK x hx hxa
    refine m1WP_faithful fma h ?_
    have hc : 27 / 2048 * (6931 / 10000) - (27 / 2048 * (6931 / 10000)) ^ 2 ≤ |(2 : ℝ) ^ val x - 1| := quick2_ge (by norm_num) hxl (by norm_num)
    have h1 := m1W_small (a := 4565 / 1000 / 2 ^ 63 + 1 / 2 ^ 90) (b := 1 / 2 ^ 54 * (1 - 1 / 2 ^ 20)) h hε50 hc
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right hε' (ε_nn h).1.le
    change _ ≤ |(2 : ℝ) ^ val x - 1| / 2 ^ 54
    norm_num at h1 h2 hc ⊢; linarith only [h1, h2, hc]
  · rw [he]; exact hS.1 x hx h1024

/-- **`exp2m1_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quick2In_spec {D : ℕ} {d : ℚ} (hD : decodes D d = true) (hd : ε + macβ fma / 2 ^ 53 ≤ d)
    (hd2 : d ≤ 293 / 2 ^ 69) {slow : Fn1DI} (hS : Exp2m1Spec64In slow.run) (slowName name : String) :
    Exp2m1Spec64In (m1WInFn fma K quick2LoIn quick2HiW quick2HpW D slow slowName name).run := by
  rw [funext (m1WInFn_run K quick2LoIn quick2HiW D slowName name · fma quick2HpW slow)]
  have hd2' : (d : ℝ) ≤ 293 / 2 ^ 69 := by
    have := (Rat.cast_le (K := ℝ)).2 hd2; push_cast at this; exact this
  have hε50 : (ε : ℝ) ≤ 1 / 2 ^ 50 := by
    have h0 := (Rat.cast_le (K := ℝ)).2 hd
    push_cast at h0
    have := div_nonneg (mac_nn fma).1 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
    norm_num at this h0 hd2' ⊢; linarith only [this, h0, hd2']
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hout : ∀ x : Binary64, ¬ Fin64 x → m1Shell2F quick2LoIn quick2HiW quick2HpW
      (fun x => nbrSelS (m1WIn fma D (K.T x) (K.Q x)) (slow.run x)) slow.run x = slow.run x :=
    fun x hx => m1Shell2_out quick2_rngIn quick2_rngInN (by norm_num) _ _ fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases m1Shell2 quick2_rngIn quick2_rngInN (by norm_num)
      (fun x => nbrSelS (m1WIn fma D (K.T x) (K.Q x)) (slow.run x)) slow.run x with ⟨-, hxl, hxa, -, he⟩ | he
    · rw [he]
      have h := hK x hx hxa
      refine nbrSelS_enclX (fun hn => m1WIn_spec fma hD hd (hd2.trans (by norm_num)) h ?_ hn) (hin x hx)
      have h1 := m1W_small (a := 293 / 2 ^ 69 + 2498 / 10000 / 2 ^ 54 * (7 / 10 ^ 4)) (b := 2498 / 10000 / 2 ^ 54)
        (c := 15 / 256 * (6931 / 10000) - (15 / 256 * (6931 / 10000)) ^ 2) h hε50 (quick2_ge (by norm_num) hxl (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left (m1W_sub h hε50) (by norm_num : (0 : ℝ) ≤ 2498 / 10000 / 2 ^ 54)
      have h3 := mul_le_mul_of_nonneg_right hd2' (ε_nn h).1.le
      norm_num at h1 h2 h3 ⊢; linarith only [h1, h2, h3]
    · rw [he]; exact hin x hx
  · rw [hout x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hout inf64 (by decide)]; exact hinf
  · rw [hout ninf64 (by decide)]; exact hninf

end Mathri.Exp2m1
