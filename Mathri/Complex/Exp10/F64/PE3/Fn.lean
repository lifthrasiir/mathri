/-
`cexp10_pe3`: `10^(x + iy)` in binary64, each part within 8 ulp, on the correctly rounded `exp10`,
`sinpi` and `cospi`: the program of `Mathri.Complex.Exp2.F64.Core` on the table of
`Mathri.Complex.Exp10.F64.RedData`.
-/
module

public import Mathri.Complex.Exp10.Promise
public import Mathri.Complex.Exp2.F64.Sound
public import Mathri.Complex.Exp10.F64.RedData
public import Mathri.Exp10.Spec

@[expose] public section

namespace Mathri.Complex.Exp10

open Mathri.IR FloatLib.Floats Mathri.Complex
open Mathri.F64 (Fin64 val)
open Mathri.Complex.Exp2 (Par RedTab64 cexpBFn64 cexpB64_sound rel_const exp_nat_log u)

/-- The constants of base 10: `x₀ = 300`; `D = 303` and the cut 400; `H = 164` and the cut 634. -/
def par : Par where
  x0 := 0x4072c00000000000
  dD := 0x4072f00000000000
  bD := 0x7ed754e31cd072da
  mD := 0x4079000000000000
  dH := 0x4074800000000000
  bH := 0x61fbc8d3f7b3340c
  lH := 0x620ffcf223d10e25
  mH := 0x4083d00000000000
  cL := 0x40026bb1bbb55516

private theorem log10_bounds : 2.302585 < Real.log 10 ∧ Real.log 10 < 2.302586 := by
  obtain ⟨h1, h2⟩ := F64.RedData.ln_mem
  have a1 : (2302585 / 1000000 : ℚ) < F64.RedData.lnLo ∧ F64.RedData.lnHi < 2302586 / 1000000 := by
    decide +kernel
  have b1 : ((2302585 / 1000000 : ℚ) : ℝ) < F64.RedData.lnLo := by exact_mod_cast a1.1
  have b2 : (F64.RedData.lnHi : ℝ) < ((2302586 / 1000000 : ℚ) : ℝ) := by exact_mod_cast a1.2
  norm_num at b1 b2 ⊢
  exact ⟨b1.trans_le h1, h2.trans_lt b2⟩

private theorem const (w n : ℕ) (h : F64.decodes w n = true) :
    Fin64 (F64.d64 w) ∧ val (F64.d64 w) = n := by
  obtain ⟨h1, h2⟩ := F64.of_decodes h
  exact ⟨h1, by rw [F64.d64, h2]; exact_mod_cast rfl⟩

private theorem par_ok (e : Mathri.Exp10.CertifiedExp10CR) :
    par.OK e.fn (Real.log 10) 300 303 400 164 634 306 := by
  obtain ⟨h1, h2⟩ := log10_bounds
  obtain ⟨g1, g2⟩ := F64.RedData.ln_mem
  have hu : u = ((1 / 2 ^ 53 : ℚ) : ℝ) := by unfold Exp2.u; push_cast; rfl
  have hu' : 1 / 10 * u = ((1 / 10 / 2 ^ 53 : ℚ) : ℝ) := by rw [hu]; push_cast; ring
  have eD : Real.exp (303 * Real.log 10) = ((10 ^ 303 : ℚ) : ℝ) := by
    push_cast; exact_mod_cast exp_nat_log (B := 10) (by norm_num) 303
  have eH : Real.exp (164 * Real.log 10) = ((10 ^ 164 : ℚ) : ℝ) := by
    push_cast; exact_mod_cast exp_nat_log (B := 10) (by norm_num) 164
  have hp : (0 : ℝ) ≤ ((10 ^ 164 : ℚ) : ℝ) := by push_cast; positivity
  exact {
    l0 := by linarith only [h1]
    l1 := by linarith only [h2]
    rn := fun x hx hxK => by
      have hx1 := mul_le_mul_of_nonneg_right hxK (show 0 ≤ Real.log 10 by linarith only [h1])
      have h3 := Real.log_two_gt_d9
      refine e.sound.1 x hx (by linarith only [hx1, h2, h3]) |>.imp id fun h => ?_
      rw [h, Real.rpow_def_of_pos (by norm_num), mul_comm]
    x0 := const _ 300 (by decide +kernel)
    dD := const _ 303 (by decide +kernel)
    mD := const _ 400 (by decide +kernel)
    dH := by
      have := const par.dH 328 (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; norm_num⟩
    mH := const _ 634 (by decide +kernel)
    bD := by
      rw [eD, hu']
      exact rel_const (F64.of_decodes (q := 3283629441038701 * 2 ^ 955) (by decide +kernel)) le_rfl le_rfl
        (by decide +kernel)
    bH := by
      rw [eH, hu']
      exact rel_const (F64.of_decodes (q := 1955159272639747 * 2 ^ 494) (by decide +kernel)) le_rfl le_rfl
        (by decide +kernel)
    lH := by
      rw [eH, hu]
      refine rel_const (F64.of_decodes (q := 9003841191218725 * 2 ^ 493) (by decide +kernel))
        (a := 10 ^ 164 * F64.RedData.lnLo) (b := 10 ^ 164 * F64.RedData.lnHi) ?_ ?_
        (by decide +kernel)
      · rw [Rat.cast_mul]; exact mul_le_mul_of_nonneg_left g1 hp
      · rw [Rat.cast_mul]; exact mul_le_mul_of_nonneg_left g2 hp
    cL := by
      rw [hu]
      exact rel_const (F64.of_decodes (q := 2592480341699211 / 1125899906842624) (by decide +kernel)) g1 g2
        (by decide +kernel)
    rg := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h1, h2]
    shD := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
    shH := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
    rD := by refine ⟨?_, ?_, ?_⟩ <;> linarith only [h1, h2]
    rH := by refine ⟨?_, ?_, ?_⟩ <;> linarith only [h1, h2] }

section

variable (e : Mathri.Exp10.CertifiedExp10CR) (s c : Mathri.Pi.CertifiedPi64)

/-- The program: `e`, `s` and `c` are `exp10`, `sinpi` and `cospi`, correctly rounded. -/
def cexp10Fn : Fn2DI :=
  cexpBFn64 "mathri_cexp10_pe3" "cexp10_cis" e.fn s.fn c.fn F64.RedData.tab par

/-- **`cexp10_pe3`.** Each part within 8 ulp at every finite argument, and the special values of
`cexp`. -/
theorem cexp10_sound (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) :
    Mathri.Complex.Exp2.CexpBSpec64 10 (cexp10Fn e s c).run 3 := by
  have h1 := s.sound
  have h2 := c.sound
  rw [hs.1, hs.2] at h1
  rw [hc.1, hc.2] at h2
  exact cexpB64_sound "mathri_cexp10_pe3" "cexp10_cis" (par_ok e) h1 h2 F64.RedData.tab_ok
    (B := 10) (by norm_num) rfl

/-- `mathri_cexp10_pe3` on the certified `exp10`, `sinpi` and `cospi`. -/
def cexp10Impl (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) :
    CImpl cexp10 where
  fn := cexp10Fn e s c
  p := 3
  theorem_ := "Mathri.Complex.Exp10.cexp10_sound"
  sound := cexp10_sound e s c hs hc

end

end Mathri.Complex.Exp10
