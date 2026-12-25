/-
The fast path of `mathri_rsqrtf_in` in round-to-nearest, on every finite `x > 0`: the kernel of
`mathri_rsqrtf_cr`, `y = √x·(1/x)` in binary64 within `2^-49/√x` of `1/√x` (`ker_err`), and the neighbour
test (`Mathri.F32.NbrAt`):

    w = half a binary32 unit of the binade of 1/√x (from the exponent of x), less a 2^-22nd part
    lo = (float)(y - w);  hi = (float)(y + w)
    [lo, hi] if they are neighbours in one binade, else slow(x)

`slow` is a whole `rsqrtf_in`, called cold: on the exact results (`lo = hi`), on about one other input
in `2^22`, and on the special `x`. No FMA.
-/
module

public import Mathri.Rsqrt.F32.CR.Fn
public import Mathri.Rsqrt.Spec
public import Mathri.F32.NbrAt
public import Mathri.Promise.DualIn
import Mathri.Rsqrt.F32.CR.Ker
import Mathri.Rsqrt.F32.CR.Spec
import Mathri.Rsqrt.F32.Shell
import Mathri.F32.Dual
import Mathri.F32.Bits
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Special

@[expose] public section

namespace Mathri.Rsqrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (nbrSel32 nbrF32S nbrF32SIR rsqrtScale rsqrtScaleIR)

set_option exponentiation.threshold 2000

/-- `24·2^52 + δ·2^53` for `δ = 2^-22`. -/
def wNbrRF : BitVec 64 := 0x0180000080000000#64

/-- `y = √x·(1/x)`. -/
def qY (x : Binary32) : Binary64 := ExecFloat.Binary.sqrt (extF x) * (d64 wOne64 / extF x)

/-- The test of `0 < x < ∞`. -/
def qRange (x : Binary32) : Prop :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat

instance (x : Binary32) : Decidable (qRange x) := inferInstanceAs (Decidable (_ < _))

/-- The Lean model. -/
def quickInF (slow : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if qRange x then nbrSel32 (nbrF32S wNbrRF (rsqrtScale (bits64 (extF x))) (qY x)) (slow x)
  else slow x

/-- The program. -/
def quickInFn (slow : Fn1I) (slowName name : String) : Fn1I := ⟨name,
  -- w: [w, x]
  .let_ "w" (.note (.rem "rsqrtf(x), finite x > 0, in binary64.") (.bits (v# 0)))
  (.ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    -- d: [d, w, x]
    (.let_ "d" (.ext (v# 1))
    -- s: [s, d, w, x]
    (.let_ "s" (.note (.rem "s: a power of two in the binade of 1/sqrt(x).") (rsqrtScaleIR (.bits64 (v# 0))))
    -- y: [y, s, d, w, x]
    (.let_ "y" (.mul64 (.sqrt64 (v# 1)) (.div64 (.f64 wOne64) (v# 1)))
      (.note (.rem "lo, hi = y -+ w, rounded: they enclose 1/sqrt(x) if they are neighbours.")
        (nbrF32SIR wNbrRF (.succ .zero) .zero (slow.cold slowName (v# 7)))))))
    (.note (.rem "\n+-0, x < 0, infinities and NaN.") (slow.cold slowName (v# 1))))⟩

theorem quickInFn_run (slow : Fn1I) (slowName name : String) (x : Binary32) :
    (quickInFn slow slowName name).run x = quickInF slow.run x := by
  unfold quickInFn quickInF Fn1I.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases h : qRange x
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h),
      Mathri.F32.nbrF32SIR_eval (z := slow.run x) wNbrRF _ _ _ (fun a b c => rfl)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

/-- The test holds on finite positive `x` only. -/
private theorem qRange_spec {x : Binary32} (h : qRange x) :
    Mathri.F32.Fin32 x ∧ 0 < Mathri.F32.val x := by
  have hw := (test_pos _ (Mathri.F32.bits32_lt x)).1 h
  have hx : Mathri.F32.Fin32 x := (Mathri.F32.fin_iff_word x).2 (by omega)
  obtain ⟨h1, -, h3, -⟩ := Mathri.F32.val_word_sign x hx
  exact ⟨hx, lt_of_le_of_ne (h1 (by omega)) (h3 (by omega)).symm⟩

/-- **The ends enclose strictly** when they pass the test. -/
private theorem quick_encl {x : Binary32} (h : qRange x)
    (hn : Mathri.F32.nbrOK32 (nbrF32S wNbrRF (rsqrtScale (bits64 (extF x))) (qY x)).1
      (nbrF32S wNbrRF (rsqrtScale (bits64 (extF x))) (qY x)).2) :
    Mathri.F32.EnclX (nbrF32S wNbrRF (rsqrtScale (bits64 (extF x))) (qY x)).1
      (nbrF32S wNbrRF (rsqrtScale (bits64 (extF x))) (qY x)).2 (rsqrtR (Mathri.F32.val x)) := by
  obtain ⟨hx, hpos⟩ := qRange_spec h
  obtain ⟨fy, ey⟩ := ker_err .nearest hx hpos
  have e : rsY .nearest (extM .nearest x) = qY x := rfl
  rw [e] at fy ey
  obtain ⟨fd, vd⟩ := ext_spec hx
  obtain ⟨r1, r2⟩ := rsqrt_range hx hpos
  have hlo : (2 : ℝ) ^ (-149 : ℤ) ≤ Mathri.F32.val x := by
    have := Mathri.F32.min_le_abs_val hx hpos.ne'
    rwa [abs_of_pos hpos] at this
  obtain ⟨fs, s0, s1, s2⟩ := Mathri.F32.rsqrtScale_spec fd (by
    rw [vd]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hlo)
  rw [vd] at s1 s2
  change _ ≤ rsqrtR (Mathri.F32.val x) at s1
  change rsqrtR (Mathri.F32.val x) ≤ _ at s2
  set Y := rsqrtR (Mathri.F32.val x)
  have hY0 : 0 < Y := s0.trans_le s1
  rw [abs_of_pos hY0] at r1 r2
  have ey' := abs_le.1 ey
  have y1 : Y * (1 - 1 / 2 ^ 40) ≤ val (qY x) := by linarith only [ey'.1, hY0]
  have y2 : val (qY x) ≤ Y * (1 + 1 / 2 ^ 40) := by linarith only [ey'.2, hY0]
  have y0 : 0 < val (qY x) := lt_of_lt_of_le (by linarith only [hY0]) y1
  refine Mathri.F32.nbr_enclX32S (D := 2 ^ 31) (ε := 11 / 10 / 2 ^ 49) (by decide) (by norm_num)
    (by norm_num) fs fy ?_ ?_ ?_ ?_ ?_ ?_ hn
  · rw [abs_of_pos y0, abs_of_pos s0]; linarith only [y2, s2, hY0, s0]
  · rw [abs_of_pos y0, abs_of_pos s0]; linarith only [y1, s1, hY0, s0]
  · rw [abs_of_pos y0]
    have k : (2 : ℝ) ^ (-125 : ℤ) * 2 ≤ 2 ^ (-100 : ℤ) := by norm_num
    linarith only [k, r1, y1, hY0]
  · rw [abs_of_pos y0]
    have k : (2 : ℝ) ^ (100 : ℤ) * 2 ≤ 3 * 2 ^ (126 : ℤ) := by norm_num
    linarith only [k, r2, y2, hY0]
  · rw [abs_of_pos y0]; linarith only [ey, y1, hY0]
  · rw [abs_of_pos y0, abs_of_pos s0]
    norm_num
    linarith only [y2, s2, hY0, s0]

/-- **The program encloses strictly**, given a slow path that does. -/
theorem quickInFn_spec {slow : Fn1I} (hS : RsqrtSpec32In slow.run) (slowName name : String) :
    RsqrtSpec32In (quickInFn slow slowName name).run := by
  rw [show (quickInFn slow slowName name).run = quickInF slow.run from
    funext (quickInFn_run slow slowName name)]
  obtain ⟨hin, e1, e2, e3, e4, e5, e6⟩ := hS
  have hslow : ∀ {x : Binary32}, ¬ qRange x → quickInF slow.run x = slow.run x := fun h => by
    unfold quickInF; rw [ite_eq_right h]
  refine ⟨fun x hx hpos => ?_, ?_, ?_, ?_, fun x hx hneg => ?_, ?_, fun x hx => ?_⟩
  · unfold quickInF
    split_ifs with h
    · exact Mathri.F32.nbrSel32_enclX (quick_encl h) (hin x hx hpos)
    · exact hin x hx hpos
  · rw [hslow (by decide)]; exact e1
  · rw [hslow (by decide)]; exact e2
  · rw [hslow (by decide)]; exact e3
  · rw [hslow (fun h => absurd (qRange_spec h).2 (not_lt.2 hneg.le))]; exact e4 x hx hneg
  · rw [hslow (by decide)]; exact e5
  · rw [hslow (fun h => ?_)]
    · exact e6 x hx
    · have h1 := FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN
        (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (h1.symm.trans (qRange_spec h).1)

end Mathri.Rsqrt.F32
