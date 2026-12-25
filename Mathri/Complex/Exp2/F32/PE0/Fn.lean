/-
`cexp2f_pe0`: `2^(x + iy)` in binary32, each part within one ulp, on the correctly rounded binary64
`exp2`, `sinpi` and `cospi`: the program of `Mathri.Complex.Exp2.F32.Core` on the table of
`Mathri.Complex.Exp2.F32.RedData`.
-/
module

public import Mathri.Complex.Exp2.Promise
public import Mathri.Complex.Exp2.F32.Core
public import Mathri.Complex.Exp2.F32.RedData
public import Mathri.Exp2.Spec

@[expose] public section

namespace Mathri.Complex.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)
open Mathri.Complex.Exp2 (RedTab ExpOK cexpBFn cexpB_sound)

/-- The constants of base 2. -/
def tab : RedTab := ⟨F32.RedData.hi, F32.RedData.lo, F32.RedData.cw⟩

/-- The cut of `x`: 401. -/
def cutW : ℕ := 0x4079100000000000

private theorem tab_ok : tab.OK (2 * Real.log 2 / Real.pi) := by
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

private theorem exp_ok (e : Mathri.Exp2.CertifiedExp2CR) : ExpOK e.fn (Real.log 2) cutW 401 := by
  obtain ⟨c1, c2⟩ := F64.of_decodes (w := cutW) (q := 401) (by decide +kernel)
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  refine ⟨c1, by rw [c2]; norm_num, by linarith only [h1], ?_, ?_, by norm_num, fun x hx hxK => ?_⟩
  · linarith only [h1]
  · linarith only [h2]
  · -- the promise of `exp2` below its overflow
    refine e.sound.1 x hx (hxK.trans_lt (by norm_num)) |>.imp id fun h => ?_
    rw [h, Real.rpow_def_of_pos (by norm_num), mul_comm]

section

variable (e : Mathri.Exp2.CertifiedExp2CR) (s c : Mathri.Pi.CertifiedPi64)

/-- The program: `e`, `s` and `c` are `exp2`, `sinpi` and `cospi`, correctly rounded. -/
def cexp2fFn : Fn2I := cexpBFn "mathri_cexp2f_pe0" "cexp2f_cis" e.fn s.fn c.fn tab cutW

/-- **`cexp2f_pe0`.** Each part within one ulp at every finite argument, and the special values of
`cexp`. -/
theorem cexp2f_sound (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) :
    Mathri.Complex.Exp2.CexpBSpec32 2 (cexp2fFn e s c).run 0 := by
  have h1 := s.sound
  have h2 := c.sound
  rw [hs.1, hs.2] at h1
  rw [hc.1, hc.2] at h2
  have := cexpB_sound "mathri_cexp2f_pe0" "cexp2f_cis" (B := 2) (by norm_num) (exp_ok e) h1 h2
    tab_ok
  exact_mod_cast this

/-- `mathri_cexp2f_pe0` on the certified `exp2`, `sinpi` and `cospi`. -/
def cexp2fImpl (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) :
    CImpl cexp2f where
  fn := cexp2fFn e s c
  p := 0
  theorem_ := "Mathri.Complex.Exp2.cexp2f_sound"
  sound := cexp2f_sound e s c hs hc

end

end Mathri.Complex.Exp2
