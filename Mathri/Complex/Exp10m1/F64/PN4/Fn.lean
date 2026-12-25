/-
`mathri_cexp10m1_pn4`: `cm1Fn` (`Mathri.Complex.Expm1.F64.Core`) on the correctly rounded `exp10`,
`exp10m1`, `sinpi` and `cospi`, with the angle `y·log 10` of `cexp10`; each part within 16 ulp of the
modulus.
-/
module

public import Mathri.Complex.Exp10m1.Promise
public import Mathri.Complex.Expm1.F64.Base
public import Mathri.Complex.Exp10.F64.RedData
public import Mathri.Exp10.Spec
public import Mathri.Exp10m1.Spec
import Mathri.Complex.Exp2.F64.Sound
import Mathri.Complex.Sinh.F64.Last
import Mathri.Complex.Sinh.Special

@[expose] public section

namespace Mathri.Complex.Exp10m1.F64.PN4

open Mathri.IR FloatLib.Floats Mathri.Complex.Expm1
open Mathri.F64 (Fin64 val)

/-- The word of `log 10`, and bounds of it. -/
private theorem log_word : Rel (F64.d64 0x40026bb1bbb55516) (Real.log 10) uu := by
  obtain ⟨g1, g2⟩ := Exp10.F64.RedData.ln_mem
  rw [show uu = ((1 / 2 ^ 53 : ℚ) : ℝ) by rw [uu_eq]; norm_num]
  exact Exp2.rel_const (F64.of_decodes (q := 2592480341699211 / 1125899906842624) (by decide +kernel)) g1 g2 (by decide +kernel)

private theorem log_bounds : 2302585 / 1000000 < Real.log 10 ∧ Real.log 10 < 2302586 / 1000000 := by
  obtain ⟨h1, h2⟩ := Exp10.F64.RedData.ln_mem
  have a1 : (2302585 / 1000000 : ℚ) < Exp10.F64.RedData.lnLo ∧
      Exp10.F64.RedData.lnHi < 2302586 / 1000000 := by decide +kernel
  have b1 : ((2302585 / 1000000 : ℚ) : ℝ) < Exp10.F64.RedData.lnLo := by exact_mod_cast a1.1
  have b2 : (Exp10.F64.RedData.lnHi : ℝ) < ((2302586 / 1000000 : ℚ) : ℝ) := by exact_mod_cast a1.2
  norm_num at b1 b2 ⊢
  exact ⟨b1.trans_le h1, h2.trans_lt b2⟩

section

variable (e : Mathri.Exp10.CertifiedExp10CR) (m : Mathri.Exp10m1.CertifiedExp10m1CR)
  (s c : Mathri.Pi.CertifiedPi64)

/-- The program: `e`, `m`, `s` and `c` are `exp10`, `exp10m1`, `sinpi` and `cospi`, correctly
rounded. -/
def fn : Fn2DI := cm1Fn "mathri_cexp10m1_pn4" e.fn m.fn
  (angB "cexp10m1_cis" s.fn c.fn Exp10.F64.RedData.tab 0x40026bb1bbb55516) 0x4072c00000000000

private theorem par
    (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) :
    Par e.fn m.fn (angB "cexp10m1_cis" s.fn c.fn Exp10.F64.RedData.tab 0x40026bb1bbb55516) 0x4072c00000000000
      (Real.log 10) (43 / 10) 300 where
  κ1 := by norm_num
  κ5 := by norm_num
  hE x hx := by
    have ep : Real.exp (val x * Real.log 10) = (10 : ℝ) ^ val x := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]
    rcases lt_or_ge (val x * Real.log 10) (1024 * Real.log 2) with h | h
    · obtain ⟨f, v⟩ := e.sound.1 x hx h
      exact .inl ⟨f, by rw [v, ← ep]; exact rnd_roundAt _⟩
    · exact .inr ⟨e.sound.2.1 x hx h, by linarith only [max_lt_exp h]⟩
  hM x hx := by
    have ep : Real.exp (val x * Real.log 10) = (10 : ℝ) ^ val x := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]
    rcases lt_or_ge (Mathri.Exp10m1.e10m1 (val x)) (2 ^ 1024) with h | h
    · obtain ⟨f, v⟩ := m.sound.1 x hx h
      refine .inl ⟨f, ?_⟩
      rw [v, Mathri.Exp10m1.e10m1, ← ep]; exact rnd_roundAt _
    · refine .inr ⟨m.sound.2.1 x hx h, ?_⟩
      rw [Mathri.Exp10m1.e10m1, ← ep] at h
      have h1 := max_lt
      generalize (2 : ℝ) ^ 1024 = b at h h1
      linarith only [h1, h]
  mz := m.sound.2.2.2.2.2
  mi := ⟨m.sound.2.2.2.1, m.sound.2.2.2.2.1⟩
  mn := m.sound.2.2.1
  hw := word_nat _ 300 (by decide +kernel)
  small t ht := exp_le_two_pow 1010 (by
    have h := mul_le_mul_of_nonneg_right ht (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10))
    norm_num; linarith only [h, log_bounds.2])
  big t ht := ⟨by linarith only [ht], two_pow_le_exp 800 (by
    have h := mul_le_mul_of_nonneg_right ht.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10))
    norm_num; linarith only [h, log_bounds.1])⟩
  ang x _ hy h0 := by
    have h1 := s.sound
    have h2 := c.sound
    rw [hs.1, hs.2] at h1
    rw [hc.1, hc.2] at h2
    exact angB_ok _ h1 h2 Exp10.F64.RedData.tab_ok (by linarith only [log_bounds.1]) (by linarith only [log_bounds.2])
      log_word x hy h0

/-- **`cexp10m1_pn4`.** Each part within 16 ulp of the modulus at every finite argument, and the
special values. -/
theorem fn_spec
    (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) :
    Cm1Spec64 (fun z => (10 : ℂ) ^ z) (Real.log 10) (fn e m s c).run 16 :=
  (cm1_sound _ (par e m s c hs hc) (fun a b => by
    have h := Complex.cpow_def_of_ne_zero (by norm_num : (10 : ℂ) ≠ 0) ⟨a, b⟩
    refine h.trans (congrArg Complex.exp ?_)
    rw [show Complex.log (10 : ℂ) = ((Real.log 10 : ℝ) : ℂ) by
      rw [Complex.ofReal_log (by norm_num)]; norm_num]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, mul_comm]
    · rw [Complex.im_ofReal_mul, mul_comm])).mono (by norm_num)

/-- `mathri_cexp10m1_pn4` on the certified `exp10`, `exp10m1`, `sinpi` and `cospi`. -/
def impl
    (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) : CImpl cexp10m1 where
  fn := fn e m s c
  p := 4
  theorem_ := "Mathri.Complex.Exp10m1.F64.PN4.fn_spec"
  sound := (fn_spec e m s c hs hc).mono (by norm_num)

end

end Mathri.Complex.Exp10m1.F64.PN4
