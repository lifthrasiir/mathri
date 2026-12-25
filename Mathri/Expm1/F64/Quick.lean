/-
The fast paths of the binary64 `expm1` on `Mathri.Expm1.kerE`, given a slow program of the same
promise: correctly rounded (`quickMCR_spec`, `1/64 ≤ |x| < 8`), faithful (`quickMP0_spec`,
`2^-7 ≤ |x| < 8`) and with strict ends (`quickMIn_spec`, `5/128 ≤ |x| < 8`). They need no axiom.
-/
module

public import Mathri.Expm1.F64.Ker
public import Mathri.Expm1.Spec
import Mathri.F64.Bits
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The words of `1/64`, `2^-7`, `5/128` and `8`. -/
def quickMLoCR : BitVec 64 := 0x3f90000000000000#64
def quickMLoP0 : BitVec 64 := 0x3f80000000000000#64
def quickMLoIn : BitVec 64 := 0x3fa4000000000000#64
def quickMHi : BitVec 64 := 0x4020000000000000#64
/-- `0x1.f8p-62`, the half width of the rounding test. -/
def quickMDCR : Nat := 0x3c1f800000000000
/-- `0x1.09p-61`, that of the neighbour test. -/
def quickMDIn : Nat := 0x3c20900000000000

theorem quickM_rngCR : M1Rng quickMLoCR quickMHi (1 / 64) 8 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num
  · change wordAbs 0x4020000000000000 = 8; unfold wordAbs; norm_num

theorem quickM_rngP0 : M1Rng quickMLoP0 quickMHi (1 / 128) 8 := by
  refine ⟨by decide, by decide, by decide, ?_, quickM_rngCR.hHi⟩
  change wordAbs 0x3f80000000000000 = 1 / 128; unfold wordAbs; norm_num

theorem quickM_rngIn : M1Rng quickMLoIn quickMHi (5 / 128) 8 := by
  refine ⟨by decide, by decide, by decide, ?_, quickM_rngCR.hHi⟩
  change wordAbs 0x3fa4000000000000 = 5 / 128; unfold wordAbs; norm_num

private theorem big_out {x : ℝ} (h : 1024 * Real.log 2 ≤ x) : 8 ≤ |x| := by
  have := Real.log_two_gt_d9
  exact le_abs.2 (.inl (by linarith only [this, h]))

theorem quickM_ends {f slow : Binary64 → Binary64} (hS : Expm1Ends64 slow)
    {Lo : ℝ} (hLo : 0 < Lo) (h : ∀ x : Binary64, (Fin64 x → |val x| < Lo ∨ 8 ≤ |val x|) → f x = slow x) :
    Expm1Ends64 f := by
  obtain ⟨hhi, hnan, hinf, hninf, h0⟩ := hS
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h1 => ?_⟩
  · rw [h x (fun _ => .inr (big_out h1))]; exact hhi x hx h1
  · rw [h x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [h inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [h ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [h x (fun _ => .inl (by rw [h1, abs_zero]; exact hLo))]; exact h0 x hx h1

variable {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
include hT hs

/-- **`expm1` with the fast path is correctly rounded**, given a correctly rounded slow path. -/
theorem quickMCR_spec {slow : Fn1D} (hS : Expm1Spec64CR slow.run) (slowName name : String) :
    Expm1Spec64CR (m1CRFn (kerE T) quickMLoCR quickMHi quickMDCR slow slowName name).run := by
  rw [funext (m1CRFn_run (kerE T) quickMLoCR quickMHi quickMDCR slowName name · slow)]
  refine ⟨fun x hx h1024 => ?_, quickM_ends hS.2 (by norm_num) fun x hx => m1Shell_out quickM_rngCR _ _ hx⟩
  unfold m1CRF
  rcases m1Shell quickM_rngCR (fun x => m1CREnd quickMDCR ((kerE T).T x) ((kerE T).Q x) (slow.run x)) slow.run x
    with ⟨-, -, hxa, he⟩ | he
  · rw [he]
    exact m1CREnd_spec (d := 63 / 2 ^ 67) (by decide +kernel) (by norm_num) (by norm_num [abs_of_pos])
      (kerE_ok hT hs hx hxa) (hS.1 x hx h1024)
  · rw [he]; exact hS.1 x hx h1024

/-- **`expm1` on the kernel alone is faithful**, given a faithful slow path. -/
theorem quickMP0_spec {slow : Fn1D} (hS : Expm1Spec64 slow.run 0) (slowName name : String) :
    Expm1Spec64 (m1PFn (kerE T) quickMLoP0 quickMHi slow slowName name).run 0 := by
  rw [funext (m1PFn_run (kerE T) quickMLoP0 quickMHi slowName name · slow)]
  refine ⟨fun x hx h1024 => ?_, quickM_ends hS.2 (by norm_num) fun x hx => m1Shell_out quickM_rngP0 _ _ hx⟩
  unfold m1PF
  rcases m1Shell quickM_rngP0 (fun x => ExecFloat.Binary.fma ((kerE T).T x) ((kerE T).Q x)
    ((kerE T).T x - d64 wOne64)) slow.run x with ⟨-, hxl, hxa, he⟩ | he
  · rw [he, zpow_zero, one_mul]
    have hK := kerE_ok hT hs hx hxa
    refine m1P_faithful hK ?_
    have := m1OK_small (a := 343 / 100 / 2 ^ 63) (b := 1 / 2 ^ 54) (c := 1 / 128 - (1 / 128) ^ 2) hK
      (by push_cast; norm_num) (expm1_ge (by norm_num) (by norm_num) hxl) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    push_cast; linarith only [this]
  · rw [he]; exact hS.1 x hx h1024

/-- **`expm1_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quickMIn_spec {slow : Fn1DI} (hS : Expm1Spec64In slow.run) (slowName name : String) :
    Expm1Spec64In (m1InFn (kerE T) quickMLoIn quickMHi quickMDIn slow slowName name).run := by
  rw [funext (m1InFn_run (kerE T) quickMLoIn quickMHi quickMDIn slowName name · slow)]
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hout : ∀ x : Binary64, ¬ Fin64 x → m1InF (kerE T) quickMLoIn quickMHi quickMDIn slow.run x = slow.run x :=
    fun x hx => m1Shell_out quickM_rngIn _ _ fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold m1InF
    rcases m1Shell quickM_rngIn (fun x => nbrSelS (m1InEnds quickMDIn ((kerE T).T x) ((kerE T).Q x)) (slow.run x))
      slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]
      have hK := kerE_ok hT hs hx hxa
      refine nbrSelS_enclX (fun hn => m1InEnds_spec (d := 265 / 2 ^ 69) (by decide +kernel)
        (by norm_num) (by norm_num) (by norm_num) hK ?_ hn) (hin x hx)
      have h1 := m1OK_small (a := 265 / 2 ^ 69 + 2499 / 10000 / 2 ^ 54 * (7 / 10 ^ 4))
        (b := 2499 / 10000 / 2 ^ 54) (c := 5 / 128 - (5 / 128) ^ 2) hK (by push_cast; norm_num)
        (expm1_ge (by norm_num) (by norm_num) hxl) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left (m1OK_sub hK (by push_cast; norm_num))
        (by norm_num : (0 : ℝ) ≤ 2499 / 10000 / 2 ^ 54)
      push_cast; linarith only [h1, h2]
    · rw [he]; exact hin x hx
  · rw [hout x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hout inf64 (by decide)]; exact hinf
  · rw [hout ninf64 (by decide)]; exact hninf

end Mathri.Expm1
