/-
`mathri_cexpm1_pn3`: `cm1Fn` (`Mathri.Complex.Expm1.F64.Core`) on the correctly rounded `exp`,
`expm1`, `cos` and `sin`; each part within 8 ulp of the modulus.
-/
module

public import Mathri.Complex.Expm1.Promise
public import Mathri.Complex.Expm1.F64.Sound
public import Mathri.Exp.Spec
public import Mathri.Expm1.Spec
public import Mathri.Sin.Spec
public import Mathri.Cos.Spec
import Mathri.Complex.Sinh.F64.Ends
import Mathri.Complex.Sinh.F64.Last

@[expose] public section

namespace Mathri.Complex.Expm1.F64.PN3

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)

/-- `(cos y, sin y)`. -/
def angE (s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) := pairE (call1 c (v# 0)) (call1 s (v# 0))

private theorem ang_ok {s c : Fn1D} (hs : Sin.SinSpec64CR s.run) (hc : Cos.CosSpec64CR c.run)
    (x : Binary64) {y : Binary64} (hy : Fin64 y) (h0 : val y ≠ 0) :
    Ang (cosA (angE s c) x y) (sinA (angE s c) x y) (val y * 1) 1 := by
  have e1 : cosA (angE s c) x y = c.run y := (Sinh.pair_ev _ _ _).1
  have e2 : sinA (angE s c) x y = s.run y := (Sinh.pair_ev _ _ _).2
  rw [e1, e2, mul_one]
  have r1 := rel_cos hc hy
  have r2 := rel_sin hs hy
  have hs0 : Real.sin (val y) ≠ 0 := by
    have h1 := sin_lower64 hy (e := -1074) (by norm_num) (val_lower64 hy h0)
    exact abs_pos.1 (lt_of_lt_of_le (zpow_pos (by norm_num) _) h1)
  obtain ⟨n1, n2⟩ := sign_rel (by rw [uu_eq]; norm_num) r2.2 hs0
  refine ⟨r1.1, by rw [one_mul]; exact r1.2, ?_, r2.1, ?_, n1, n2⟩
  · exact abs_pos.1 (lt_of_lt_of_le (zpow_pos (by norm_num) _) (cos_lower64 hy))
  · rw [one_mul]; exact r2.2.trans (le_add_of_nonneg_right hh_pos.le)

section

variable (e : Mathri.Exp.CertifiedExpCR) (m : Mathri.Expm1.CertifiedExpm1CR)
  (s : Mathri.Sin.CertifiedSin64CR) (c : Mathri.Cos.CertifiedCos64CR)

private theorem par : Par e.fn m.fn (angE s.fn c.fn) 0x4085e00000000000 1 1 700 where
  κ1 := le_rfl
  κ5 := by norm_num
  hE x hx := by
    rw [mul_one]
    rcases lt_or_ge (val x) (1024 * Real.log 2) with h | h
    · obtain ⟨f, v⟩ := e.sound.1 x hx h
      exact .inl ⟨f, v ▸ rnd_roundAt _⟩
    · exact .inr ⟨e.sound.2.1 x hx h, by linarith only [max_lt_exp h]⟩
  hM x hx := by
    rw [mul_one]
    rcases lt_or_ge (val x) (1024 * Real.log 2) with h | h
    · obtain ⟨f, v⟩ := m.sound.1 x hx h
      exact .inl ⟨f, v ▸ rnd_roundAt _⟩
    · exact .inr ⟨m.sound.2.1 x hx h, by linarith only [max_lt_exp h]⟩
  mz := m.sound.2.2.2.2.2
  mi := ⟨m.sound.2.2.2.1, m.sound.2.2.2.2.1⟩
  mn := m.sound.2.2.1
  hw := word_nat _ 700 (by decide +kernel)
  small t ht := exp_le_two_pow 1010 (by rw [mul_one]; norm_num; linarith only [ht])
  big t ht := ⟨by linarith only [ht], two_pow_le_exp 800 (by rw [mul_one]; norm_num; linarith only [ht])⟩
  ang x _ hy h0 := ang_ok s.sound c.sound x hy h0

/-- The program: `e`, `m`, `s` and `c` are `exp`, `expm1`, `sin` and `cos`, correctly rounded. -/
def fn : Fn2DI := cm1Fn "mathri_cexpm1_pn3" e.fn m.fn (angE s.fn c.fn) 0x4085e00000000000

/-- **`cexpm1_pn3`.** Each part within 8 ulp of the modulus at every finite argument, and the
special values. -/
theorem fn_spec : Cm1Spec64 Complex.exp 1 (fn e m s c).run 8 :=
  (cm1_sound _ (par e m s c) (fun a b => by rw [mul_one, mul_one])).mono (by norm_num)

/-- `mathri_cexpm1_pn3` on the certified `exp`, `expm1`, `sin` and `cos`. -/
def impl : CImpl cexpm1 where
  fn := fn e m s c
  p := 3
  theorem_ := "Mathri.Complex.Expm1.F64.PN3.fn_spec"
  sound := (fn_spec e m s c).mono (by norm_num)

end

end Mathri.Complex.Expm1.F64.PN3
