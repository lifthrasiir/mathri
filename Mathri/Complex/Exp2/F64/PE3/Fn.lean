/-
`cexp2_pe3`: `2^(x + iy)` in binary64, each part within 8 ulp, on the correctly rounded `exp2`,
`sinpi` and `cospi`: the program of `Mathri.Complex.Exp2.F64.Core` on the table of
`Mathri.Complex.Exp2.F64.RedData`.
-/
module

public import Mathri.Complex.Exp2.Promise
public import Mathri.Complex.Exp2.F64.Sound
public import Mathri.Complex.Exp2.F64.RedData
public import Mathri.Exp2.Spec

@[expose] public section

namespace Mathri.Complex.Exp2

open Mathri.IR FloatLib.Floats Mathri.Complex
open Mathri.F64 (Fin64 val)

/-- The constants of base 2: `x₀ = 1000`; `D = 1000` and the cut 1500; `H = 550` and the cut 2105. -/
def par : Par where
  x0 := 0x408f400000000000
  dD := 0x408f400000000000
  bD := 0x7e70000000000000
  mD := 0x4097700000000000
  dH := 0x4091300000000000
  bH := 0x6250000000000000
  lH := 0x62462e42fefa39ef
  mH := 0x40a0720000000000
  cL := 0x3fe62e42fefa39ef

private theorem const (w n : ℕ) (h : F64.decodes w n = true) :
    Fin64 (F64.d64 w) ∧ val (F64.d64 w) = n := by
  obtain ⟨h1, h2⟩ := F64.of_decodes h
  exact ⟨h1, by rw [F64.d64, h2]; exact_mod_cast rfl⟩

private theorem par_ok (e : Mathri.Exp2.CertifiedExp2CR) :
    par.OK e.fn (Real.log 2) 1000 1000 1500 550 2105 1005 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  obtain ⟨g1, g2⟩ := F64.RedData.ln_mem
  have hu : u = ((1 / 2 ^ 53 : ℚ) : ℝ) := by unfold Exp2.u; push_cast; rfl
  have hu' : 1 / 10 * u = ((1 / 10 / 2 ^ 53 : ℚ) : ℝ) := by rw [hu]; push_cast; ring
  have eD : Real.exp (1000 * Real.log 2) = ((2 ^ 1000 : ℚ) : ℝ) := by
    push_cast; exact_mod_cast exp_nat_log (B := 2) (by norm_num) 1000
  have eH : Real.exp (550 * Real.log 2) = ((2 ^ 550 : ℚ) : ℝ) := by
    push_cast; exact_mod_cast exp_nat_log (B := 2) (by norm_num) 550
  have hp : (0 : ℝ) ≤ ((2 ^ 550 : ℚ) : ℝ) := by push_cast; positivity
  exact {
    l0 := by linarith only [h1]
    l1 := by linarith only [h2]
    rn := fun x hx hxK => by
      refine e.sound.1 x hx (hxK.trans_lt (by norm_num)) |>.imp id fun h => ?_
      rw [h, Real.rpow_def_of_pos (by norm_num), mul_comm]
    x0 := const _ 1000 (by decide +kernel)
    dD := const _ 1000 (by decide +kernel)
    mD := const _ 1500 (by decide +kernel)
    dH := by
      have := const par.dH 1100 (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; norm_num⟩
    mH := const _ 2105 (by decide +kernel)
    bD := by
      rw [eD, hu']
      exact rel_const (F64.of_decodes (q := 1 * 2 ^ 1000) (by decide +kernel)) le_rfl le_rfl
        (by decide +kernel)
    bH := by
      rw [eH, hu']
      exact rel_const (F64.of_decodes (q := 1 * 2 ^ 550) (by decide +kernel)) le_rfl le_rfl
        (by decide +kernel)
    lH := by
      rw [eH, hu]
      refine rel_const (F64.of_decodes (q := 6243314768165359 * 2 ^ 497) (by decide +kernel))
        (a := 2 ^ 550 * F64.RedData.lnLo) (b := 2 ^ 550 * F64.RedData.lnHi) ?_ ?_
        (by decide +kernel)
      · rw [Rat.cast_mul]; exact mul_le_mul_of_nonneg_left g1 hp
      · rw [Rat.cast_mul]; exact mul_le_mul_of_nonneg_left g2 hp
    cL := by
      rw [hu]
      exact rel_const (F64.of_decodes (q := 6243314768165359 / 9007199254740992) (by decide +kernel)) g1 g2
        (by decide +kernel)
    rg := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h1, h2]
    shD := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
    shH := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
    rD := by refine ⟨?_, ?_, ?_⟩ <;> linarith only [h1, h2]
    rH := by refine ⟨?_, ?_, ?_⟩ <;> linarith only [h1, h2] }

section

variable (e : Mathri.Exp2.CertifiedExp2CR) (s c : Mathri.Pi.CertifiedPi64)

/-- The program: `e`, `s` and `c` are `exp2`, `sinpi` and `cospi`, correctly rounded. -/
def cexp2Fn : Fn2DI :=
  cexpBFn64 "mathri_cexp2_pe3" "cexp2_cis" e.fn s.fn c.fn F64.RedData.tab par

/-- **`cexp2_pe3`.** Each part within 8 ulp at every finite argument, and the special values of
`cexp`. -/
theorem cexp2_sound (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) :
    Mathri.Complex.Exp2.CexpBSpec64 2 (cexp2Fn e s c).run 3 := by
  have h1 := s.sound
  have h2 := c.sound
  rw [hs.1, hs.2] at h1
  rw [hc.1, hc.2] at h2
  exact cexpB64_sound "mathri_cexp2_pe3" "cexp2_cis" (par_ok e) h1 h2 F64.RedData.tab_ok
    (B := 2) (by norm_num) rfl

/-- `mathri_cexp2_pe3` on the certified `exp2`, `sinpi` and `cospi`. -/
def cexp2Impl (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) :
    CImpl cexp2 where
  fn := cexp2Fn e s c
  p := 3
  theorem_ := "Mathri.Complex.Exp2.cexp2_sound"
  sound := cexp2_sound e s c hs hc

end

end Mathri.Complex.Exp2
