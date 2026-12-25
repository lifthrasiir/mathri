/-
`cexp10f_pe0`: `10^(x + iy)` in binary32, each part within one ulp, on the correctly rounded binary64
`exp10`, `sinpi` and `cospi`: the program of `Mathri.Complex.Exp2.F32.Core` on the table of
`Mathri.Complex.Exp10.F32.RedData`.
-/
module

public import Mathri.Complex.Exp10.Promise
public import Mathri.Complex.Exp2.F32.Core
public import Mathri.Complex.Exp10.F32.RedData
public import Mathri.Exp10.Spec

@[expose] public section

namespace Mathri.Complex.Exp10

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)
open Mathri.Complex.Exp2 (RedTab ExpOK cexpBFn cexpB_sound)

/-- The constants of base 10. -/
def tab : RedTab := ⟨F32.RedData.hi, F32.RedData.lo, F32.RedData.cw⟩

/-- The cut of `x`: 200. -/
def cutW : ℕ := 0x4069000000000000

private theorem tab_ok : tab.OK (2 * Real.log 10 / Real.pi) := by
  refine ⟨?_, fun y hy => ⟨fun h0 hs => ?_, fun w hw hb => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := F64.of_decodes (w := F32.RedData.cw) (q := F32.RedData.cq) (by decide +kernel)
    refine ⟨h1, ?_⟩
    change |val (F64.d64 F32.RedData.cw)| ≤ 1
    have h2' : val (F64.d64 F32.RedData.cw) = F32.RedData.cq := h2
    rw [h2']
    have h3 : |F32.RedData.cq| ≤ 1 := by decide +kernel
    exact_mod_cast h3
  · exact Exp2.red_small F32.RedData.c_ok F32.RedData.g_mem hy h0 hs
  · exact Exp2.red_big F32.RedData.hi_length F32.RedData.lo_length F32.RedData.rows_ok
      F32.RedData.g_mem hy hw hb

private theorem exp_ok (e : Mathri.Exp10.CertifiedExp10CR) : ExpOK e.fn (Real.log 10) cutW 200 := by
  obtain ⟨c1, c2⟩ := F64.of_decodes (w := cutW) (q := 200) (by decide +kernel)
  obtain ⟨h1, h2⟩ : 2 < Real.log 10 ∧ Real.log 10 < 3 := by
    have a1 := Real.log_two_gt_d9
    have a2 := Real.log_two_lt_d9
    have b1 : Real.log (2 ^ 3) ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have b2 : Real.log 10 ≤ Real.log (2 ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at b1 b2
    push_cast at b1 b2
    exact ⟨by linarith only [a1, b1], by linarith only [a2, b2]⟩
  refine ⟨c1, by rw [c2]; norm_num, by linarith only [h1], ?_, ?_, by norm_num, fun x hx hxK => ?_⟩
  · linarith only [h1]
  · linarith only [h2]
  · -- the promise of `exp10` below its overflow
    refine e.sound.1 x hx ?_ |>.imp id fun h => ?_
    · have := mul_le_mul_of_nonneg_right hxK (by linarith only [h1] : 0 ≤ Real.log 10)
      have h3 := Real.log_two_gt_d9
      linarith only [this, h2, h3]
    · rw [h, Real.rpow_def_of_pos (by norm_num), mul_comm]

section

variable (e : Mathri.Exp10.CertifiedExp10CR) (s c : Mathri.Pi.CertifiedPi64)

/-- The program: `e`, `s` and `c` are `exp10`, `sinpi` and `cospi`, correctly rounded. -/
def cexp10fFn : Fn2I := cexpBFn "mathri_cexp10f_pe0" "cexp10f_cis" e.fn s.fn c.fn tab cutW

/-- **`cexp10f_pe0`.** Each part within one ulp at every finite argument, and the special values of
`cexp`. -/
theorem cexp10f_sound (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) :
    Mathri.Complex.Exp2.CexpBSpec32 10 (cexp10fFn e s c).run 0 := by
  have h1 := s.sound
  have h2 := c.sound
  rw [hs.1, hs.2] at h1
  rw [hc.1, hc.2] at h2
  have := cexpB_sound "mathri_cexp10f_pe0" "cexp10f_cis" (B := 10) (by norm_num) (exp_ok e) h1 h2
    tab_ok
  exact_mod_cast this

/-- `mathri_cexp10f_pe0` on the certified `exp10`, `sinpi` and `cospi`. -/
def cexp10fImpl (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) :
    CImpl cexp10f where
  fn := cexp10fFn e s c
  p := 0
  theorem_ := "Mathri.Complex.Exp10.cexp10f_sound"
  sound := cexp10f_sound e s c hs hc

end

end Mathri.Complex.Exp10
