/-
The fast paths of the binary64 `exp10m1` on `Mathri.Exp10m1.ker10`, given a slow program of the same promise: correctly
rounded (`quick10mCR_spec`, `1 / 128 ≤ |x| < 13 / 4`), faithful (`quick10mP0_spec`, `1 / 128 ≤ |x| < 13 / 4`) and with
strict ends (`quick10mIn_spec`, `3 / 128 ≤ |x| < 13 / 4`). They need no axiom.
-/
module

public import Mathri.Exp10m1.F64.Ker
public import Mathri.Exp10m1.Spec
import Mathri.Exp10m1.Real
import Mathri.F64.Bits
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Scale
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Expm1 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The words of `1 / 128`, `1 / 128`, `3 / 128` and `13 / 4`. -/
def quick10mLoCR : BitVec 64 := 0x3f80000000000000#64
def quick10mLoP0 : BitVec 64 := 0x3f80000000000000#64
def quick10mLoIn : BitVec 64 := 0x3f98000000000000#64
def quick10mHi : BitVec 64 := 0x400a000000000000#64
/-- `0x1.55p-61`, the half width of the rounding test. -/
def quick10mDCR : Nat := 0x3c25500000000000
/-- `0x1.61p-61`, that of the neighbour test. -/
def quick10mDIn : Nat := 0x3c26100000000000

theorem quick10m_rngCR : M1Rng quick10mLoCR quick10mHi (1 / 128) (13 / 4) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3f80000000000000 = 1 / 128; unfold wordAbs; norm_num
  · change wordAbs 0x400a000000000000 = 13 / 4; unfold wordAbs; norm_num

theorem quick10m_rngP0 : M1Rng quick10mLoP0 quick10mHi (1 / 128) (13 / 4) := by
  refine ⟨by decide, by decide, by decide, ?_, quick10m_rngCR.hHi⟩
  change wordAbs 0x3f80000000000000 = 1 / 128; unfold wordAbs; norm_num

theorem quick10m_rngIn : M1Rng quick10mLoIn quick10mHi (3 / 128) (13 / 4) := by
  refine ⟨by decide, by decide, by decide, ?_, quick10m_rngCR.hHi⟩
  change wordAbs 0x3f98000000000000 = 3 / 128; unfold wordAbs; norm_num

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
    (hLo : 0 < Lo) (h : ∀ x : Binary64, (Fin64 x → |val x| < Lo ∨ 13 / 4 ≤ |val x|) → f x = slow x) :
    Exp10m1Ends64 f := by
  obtain ⟨hhi, hnan, hinf, hninf, h0⟩ := hS
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h1 => ?_⟩
  · rw [h x (fun _ => .inr (le_abs.2 (.inl (by
      by_contra hc
      have h2 : (10 : ℝ) ^ val x ≤ 10 ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hc])
      unfold e10m1 at h1
      norm_num at h1 h2; linarith only [h1, h2]))))]
    exact hhi x hx h1
  · rw [h x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [h inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [h ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [h x (fun _ => .inl (by rw [h1, abs_zero]; exact hLo))]; exact h0 x hx h1


variable {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
  (hs : quickShortOK T = true)
include hT hs

/-- **`exp10m1` with the fast path is correctly rounded**, given a correctly rounded slow path. -/
theorem quick10mCR_spec {slow : Fn1D} (hS : Exp10m1Spec64CR slow.run) (slowName name : String) :
    Exp10m1Spec64CR (m1CRFn (ker10 T) quick10mLoCR quick10mHi quick10mDCR slow slowName name).run := by
  rw [funext (m1CRFn_run (ker10 T) quick10mLoCR quick10mHi quick10mDCR slowName name · slow)]
  refine ⟨fun x hx h1024 => ?_, quick10m_ends hS.2 (by norm_num) fun x hx => m1Shell_out quick10m_rngCR _ _ hx⟩
  unfold m1CRF
  rcases m1Shell quick10m_rngCR (fun x => m1CREnd quick10mDCR ((ker10 T).T x) ((ker10 T).Q x) (slow.run x)) slow.run x
    with ⟨-, -, hxa, he⟩ | he
  · rw [he]
    exact m1CREnd_spec (d := 341 / 2 ^ 69) (by decide +kernel) (by norm_num) (by norm_num [abs_of_pos])
      (ker10_ok hT hs hx hxa) (hS.1 x hx h1024)
  · rw [he]; exact hS.1 x hx h1024

/-- **`exp10m1` on the kernel alone is faithful**, given a faithful slow path. -/
theorem quick10mP0_spec {slow : Fn1D} (hS : Exp10m1Spec64 slow.run 0) (slowName name : String) :
    Exp10m1Spec64 (m1PFn (ker10 T) quick10mLoP0 quick10mHi slow slowName name).run 0 := by
  rw [funext (m1PFn_run (ker10 T) quick10mLoP0 quick10mHi slowName name · slow)]
  refine ⟨fun x hx h1024 => ?_, quick10m_ends hS.2 (by norm_num) fun x hx => m1Shell_out quick10m_rngP0 _ _ hx⟩
  unfold m1PF
  rcases m1Shell quick10m_rngP0 (fun x => ExecFloat.Binary.fma ((ker10 T).T x) ((ker10 T).Q x)
    ((ker10 T).T x - d64 wOne64)) slow.run x with ⟨-, hxl, hxa, he⟩ | he
  · rw [he, zpow_zero, one_mul]
    have hK : M1OK _ _ (e10m1 (val x)) _ := ker10_ok hT hs hx hxa
    refine m1P_faithful hK ?_
    have := m1OK_small (a := 482 / 100 / 2 ^ 63) (b := 1 / 2 ^ 54)
      (c := 1 / 128 * (23 / 10) - (1 / 128 * (23 / 10)) ^ 2) hK
      (by push_cast; norm_num) (quick10m_ge (by norm_num) hxl (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    push_cast; linarith only [this]
  · rw [he]; exact hS.1 x hx h1024

/-- **`exp10m1_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quick10mIn_spec {slow : Fn1DI} (hS : Exp10m1Spec64In slow.run) (slowName name : String) :
    Exp10m1Spec64In (m1InFn (ker10 T) quick10mLoIn quick10mHi quick10mDIn slow slowName name).run := by
  rw [funext (m1InFn_run (ker10 T) quick10mLoIn quick10mHi quick10mDIn slowName name · slow)]
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hout : ∀ x : Binary64, ¬ Fin64 x →
      m1InF (ker10 T) quick10mLoIn quick10mHi quick10mDIn slow.run x = slow.run x :=
    fun x hx => m1Shell_out quick10m_rngIn _ _ fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold m1InF
    rcases m1Shell quick10m_rngIn (fun x => nbrSelS (m1InEnds quick10mDIn ((ker10 T).T x) ((ker10 T).Q x)) (slow.run x))
      slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]
      have hK : M1OK _ _ (e10m1 (val x)) _ := ker10_ok hT hs hx hxa
      refine nbrSelS_enclX (fun hn => m1InEnds_spec (d := 353 / 2 ^ 69) (by decide +kernel)
        (by norm_num) (by norm_num) (by norm_num) hK ?_ hn) (hin x hx)
      have h1 := m1OK_small (a := 353 / 2 ^ 69 + 2499 / 10000 / 2 ^ 54 * (7 / 10 ^ 4))
        (b := 2499 / 10000 / 2 ^ 54) (c := 3 / 128 * (23 / 10) - (3 / 128 * (23 / 10)) ^ 2) hK (by push_cast; norm_num)
        (quick10m_ge (by norm_num) hxl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left (m1OK_sub hK (by push_cast; norm_num))
        (by norm_num : (0 : ℝ) ≤ 2499 / 10000 / 2 ^ 54)
      push_cast; linarith only [h1, h2]
    · rw [he]; exact hin x hx
  · rw [hout x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hout inf64 (by decide)]; exact hinf
  · rw [hout ninf64 (by decide)]; exact hninf

end Mathri.Exp10m1
