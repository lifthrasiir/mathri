/-
The fast paths of the binary64 `exp2m1` on `Mathri.Exp2m1.ker2`, given a slow program of the same promise: correctly
rounded (`quick2CR_spec`, `1 / 64 ≤ |x| < 11`), faithful (`quick2P0_spec`, `3 / 256 ≤ |x| < 11`) and with
strict ends (`quick2In_spec`, `7 / 128 ≤ |x| < 11`). They need no axiom.
-/
module

public import Mathri.Exp2m1.F64.Ker
public import Mathri.Exp2m1.Spec
import Mathri.Exp2m1.Real
import Mathri.F64.Bits
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Scale
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Expm1 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The words of `1 / 64`, `3 / 256`, `7 / 128` and `11`. -/
def quick2LoCR : BitVec 64 := 0x3f90000000000000#64
def quick2LoP0 : BitVec 64 := 0x3f88000000000000#64
def quick2LoIn : BitVec 64 := 0x3fac000000000000#64
def quick2Hi : BitVec 64 := 0x4026000000000000#64
/-- `0x1.0cp-61`, the half width of the rounding test. -/
def quick2DCR : Nat := 0x3c20c00000000000
/-- `0x1.17p-61`, that of the neighbour test. -/
def quick2DIn : Nat := 0x3c21700000000000

theorem quick2_rngCR : M1Rng quick2LoCR quick2Hi (1 / 64) (11) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num
  · change wordAbs 0x4026000000000000 = 11; unfold wordAbs; norm_num

theorem quick2_rngP0 : M1Rng quick2LoP0 quick2Hi (3 / 256) (11) := by
  refine ⟨by decide, by decide, by decide, ?_, quick2_rngCR.hHi⟩
  change wordAbs 0x3f88000000000000 = 3 / 256; unfold wordAbs; norm_num

theorem quick2_rngIn : M1Rng quick2LoIn quick2Hi (7 / 128) (11) := by
  refine ⟨by decide, by decide, by decide, ?_, quick2_rngCR.hHi⟩
  change wordAbs 0x3fac000000000000 = 7 / 128; unfold wordAbs; norm_num

/-- `|2^x - 1|` from `|x| ≥ L` on. -/
theorem quick2_ge {L z0 x : ℝ} (h0 : 0 ≤ z0) (hx : L ≤ |x|) (h1 : z0 ≤ 1 ∧ z0 ≤ L * (6931 / 10000)) :
    z0 - z0 ^ 2 ≤ |(2 : ℝ) ^ x - 1| := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine Mathri.Expm1.expm1_ge h0 h1.1 ?_
  have hl : 6931 / 10000 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hl), mul_comm]
  exact h1.2.trans (mul_le_mul hx hl (by norm_num) (abs_nonneg _))

theorem quick2_ends {f slow : Binary64 → Binary64} (hS : Exp2m1SpecEnds64 slow) {Lo : ℝ}
    (hLo : 0 < Lo) (h : ∀ x : Binary64, (Fin64 x → |val x| < Lo ∨ 11 ≤ |val x|) → f x = slow x) :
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


variable {W : QuickWords} {T0 T : List (BitVec 64)}
  (hI : QuickInst W T0 (6243314768165359 / 9007199254740992) (8655072057804175 / 36028797018963968)
    (7998985218462123 / 144115188075855872) (5544473941134967 / 576460752303423488))
  (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
include hI hT hs

/-- **`exp2m1` with the fast path is correctly rounded**, given a correctly rounded slow path. -/
theorem quick2CR_spec {slow : Fn1D} (hS : Exp2m1Spec64CR slow.run) (slowName name : String) :
    Exp2m1Spec64CR (m1CRFn (ker2 W T) quick2LoCR quick2Hi quick2DCR slow slowName name).run := by
  rw [funext (m1CRFn_run (ker2 W T) quick2LoCR quick2Hi quick2DCR slowName name · slow)]
  refine ⟨fun x hx h1024 => ?_, quick2_ends hS.2 (by norm_num) fun x hx => m1Shell_out quick2_rngCR _ _ hx⟩
  unfold m1CRF
  rcases m1Shell quick2_rngCR (fun x => m1CREnd quick2DCR ((ker2 W T).T x) ((ker2 W T).Q x) (slow.run x)) slow.run x
    with ⟨-, -, hxa, he⟩ | he
  · rw [he]
    exact m1CREnd_spec (d := 67 / 2 ^ 67) (by decide +kernel) (by norm_num) (by norm_num [abs_of_pos])
      (ker2_ok hI hT hs hx hxa) (hS.1 x hx h1024)
  · rw [he]; exact hS.1 x hx h1024

/-- **`exp2m1` on the kernel alone is faithful**, given a faithful slow path. -/
theorem quick2P0_spec {slow : Fn1D} (hS : Exp2m1Spec64 slow.run 0) (slowName name : String) :
    Exp2m1Spec64 (m1PFn (ker2 W T) quick2LoP0 quick2Hi slow slowName name).run 0 := by
  rw [funext (m1PFn_run (ker2 W T) quick2LoP0 quick2Hi slowName name · slow)]
  refine ⟨fun x hx h1024 => ?_, quick2_ends hS.2 (by norm_num) fun x hx => m1Shell_out quick2_rngP0 _ _ hx⟩
  unfold m1PF
  rcases m1Shell quick2_rngP0 (fun x => ExecFloat.Binary.fma ((ker2 W T).T x) ((ker2 W T).Q x)
    ((ker2 W T).T x - d64 wOne64)) slow.run x with ⟨-, hxl, hxa, he⟩ | he
  · rw [he, zpow_zero, one_mul]
    have hK := ker2_ok hI hT hs hx hxa
    refine m1P_faithful hK ?_
    have := m1OK_small (a := 366 / 100 / 2 ^ 63) (b := 1 / 2 ^ 54)
      (c := 3 / 256 * (6931 / 10000) - (3 / 256 * (6931 / 10000)) ^ 2) hK
      (by push_cast; norm_num) (quick2_ge (by norm_num) hxl (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    push_cast; linarith only [this]
  · rw [he]; exact hS.1 x hx h1024

/-- **`exp2m1_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quick2In_spec {slow : Fn1DI} (hS : Exp2m1Spec64In slow.run) (slowName name : String) :
    Exp2m1Spec64In (m1InFn (ker2 W T) quick2LoIn quick2Hi quick2DIn slow slowName name).run := by
  rw [funext (m1InFn_run (ker2 W T) quick2LoIn quick2Hi quick2DIn slowName name · slow)]
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hout : ∀ x : Binary64, ¬ Fin64 x →
      m1InF (ker2 W T) quick2LoIn quick2Hi quick2DIn slow.run x = slow.run x :=
    fun x hx => m1Shell_out quick2_rngIn _ _ fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold m1InF
    rcases m1Shell quick2_rngIn (fun x => nbrSelS (m1InEnds quick2DIn ((ker2 W T).T x) ((ker2 W T).Q x)) (slow.run x))
      slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]
      have hK := ker2_ok hI hT hs hx hxa
      refine nbrSelS_enclX (fun hn => m1InEnds_spec (d := 279 / 2 ^ 69) (by decide +kernel)
        (by norm_num) (by norm_num) (by norm_num) hK ?_ hn) (hin x hx)
      have h1 := m1OK_small (a := 279 / 2 ^ 69 + 2499 / 10000 / 2 ^ 54 * (7 / 10 ^ 4))
        (b := 2499 / 10000 / 2 ^ 54) (c := 7 / 128 * (6931 / 10000) - (7 / 128 * (6931 / 10000)) ^ 2) hK (by push_cast; norm_num)
        (quick2_ge (by norm_num) hxl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left (m1OK_sub hK (by push_cast; norm_num))
        (by norm_num : (0 : ℝ) ≤ 2499 / 10000 / 2 ^ 54)
      push_cast; linarith only [h1, h2]
    · rw [he]; exact hin x hx
  · rw [hout x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hout inf64 (by decide)]; exact hinf
  · rw [hout ninf64 (by decide)]; exact hninf

end Mathri.Exp2m1
