/-
The kernel of the FMA-free binary32 `tanh`, on a binary64 `a` with `2^-149 ≤ a ≤ 10`:
`RN(nfSinhA a / nfCoshA a)` is within `tanh a / 2^26` of `tanh a` (`nfTanhA_spec`). The quotient of
kernels within `2^-28` and `2^-29` is within `2^-27` of `tanh a`, and one rounding adds `2^-53`, with
`tanh a ≥ 2^-164` below `10` (`e^a ≤ 2^15`) for the absolute part of the rounding error.
-/
module

public import Mathri.Sinh.F32.P0.NoFma.Kernel
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `e^a ≤ 2^15` on `a ≤ 10`. -/
private theorem nf_exp10 {a : ℝ} (ha : a ≤ 10) : Real.exp a ≤ 2 ^ 15 := by
  have h1 : Real.exp a ≤ Real.exp 10 := Real.exp_le_exp.2 ha
  have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 ^ 10 ≤ 2.7182818286 ^ 10 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 10
  have h4 : (2.7182818286 : ℝ) ^ 10 ≤ 2 ^ 15 := by norm_num
  linarith only [h1, h2, h3, h4]

/-- **`tanh`'s kernel**: `RN(sinh/cosh)`, within `2^-26` relative. -/
theorem nfTanhA_spec {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 149 ≤ val a)
    (ha1 : val a ≤ 10) :
    Fin64 (nfSinhA a / nfCoshA a) ∧
      |val (nfSinhA a / nfCoshA a) - Real.tanh (val a)| ≤ Real.tanh (val a) / 2 ^ 26 := by
  have ha0' : 0 ≤ val a := le_trans (by norm_num) ha0
  obtain ⟨fs, es, -⟩ := nfSinhA_spec fa ha0 (ha1.trans (by norm_num))
  obtain ⟨fc, ec, -⟩ := nfCoshA_spec fa ha0' (ha1.trans (by norm_num))
  set sh := Real.sinh (val a) with hshd
  set ch := Real.cosh (val a) with hchd
  set Ks := val (nfSinhA a)
  set Kc := val (nfCoshA a)
  have hch1 : 1 ≤ ch := Real.one_le_cosh _
  have hsh0 : val a ≤ sh := Real.self_le_sinh_iff.2 ha0'
  have he := nf_exp10 ha1
  have hen := Real.exp_pos (-val a)
  have hshu : sh ≤ 2 ^ 15 := by rw [hshd, Real.sinh_eq]; linarith only [he, hen]
  have hchu : ch ≤ 2 ^ 15 := by
    have : Real.exp (-val a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [ha0'])
    rw [hchd, Real.cosh_eq]; linarith only [he, this]
  have hKs : |Ks| ≤ 2 ^ 16 := by
    have := abs_le_of_sub es
    rw [abs_of_nonneg (a := sh) (by linarith only [hsh0, ha0'])] at this
    linarith only [this, hshu]
  have hKc : ch * (1 - 1 / 2 ^ 29) ≤ Kc := by
    have := (abs_le.1 ec).1; linarith only [this]
  have hKc0 : 1 / 2 ≤ Kc := by linarith only [hKc, hch1]
  obtain ⟨fT, eT, -⟩ := rn_div fs fc hKs hKc0 (by norm_num)
  refine ⟨fT, ?_⟩
  have eT' := weaken_η eT
  rw [Real.tanh_eq_sinh_div_cosh, ← hshd, ← hchd]
  have hch0 : 0 < ch := by linarith only [hch1]
  have hKc0' : 0 < Kc := by linarith only [hKc0]
  have hth0 : 0 ≤ sh / ch := div_nonneg (by linarith only [hsh0, ha0']) hch0.le
  -- the quotient of the kernels
  have n1 : |Ks - sh| * ch ≤ sh / 2 ^ 28 * ch := mul_le_mul_of_nonneg_right es hch0.le
  have n2 : sh * |Kc - ch| ≤ sh * (ch / 2 ^ 29) :=
    mul_le_mul_of_nonneg_left ec (by linarith only [hsh0, ha0'])
  have n3 : sh * (ch * (1 - 1 / 2 ^ 29)) ≤ sh * Kc :=
    mul_le_mul_of_nonneg_left hKc (by linarith only [hsh0, ha0'])
  have hq : |Ks / Kc - sh / ch| ≤ sh / ch / 2 ^ 27 := by
    rw [div_sub_div _ _ hKc0'.ne' hch0.ne', abs_div, abs_of_pos (mul_pos hKc0' hch0),
      div_le_iff₀ (mul_pos hKc0' hch0)]
    have e1 : sh / ch / 2 ^ 27 * (Kc * ch) = sh * Kc / 2 ^ 27 := by field_simp
    have e2 : Ks * ch - Kc * sh = (Ks - sh) * ch - sh * (Kc - ch) := by ring
    rw [e1, e2]
    have := abs_sub ((Ks - sh) * ch) (sh * (Kc - ch))
    rw [abs_mul, abs_mul, abs_of_pos hch0, abs_of_nonneg (a := sh) (by linarith only [hsh0, ha0'])]
      at this
    have n4 : 0 ≤ sh * ch := mul_nonneg (by linarith only [hsh0, ha0']) hch0.le
    linarith only [this, n1, n2, n3, n4]
  -- `tanh a ≥ 2^-164`
  have hth : 1 / 2 ^ 164 ≤ sh / ch := by
    have e : sh = sh / ch * ch := by field_simp
    have := mul_le_mul_of_nonneg_left hchu hth0
    rw [← e] at this
    have h2 : (1 : ℝ) / 2 ^ 149 = 1 / 2 ^ 164 * 2 ^ 15 := by norm_num
    nlinarith only [this, ha0, hsh0, h2]
  have hz : |Ks / Kc| ≤ 2 * (sh / ch) := by
    have := abs_le_of_sub hq; rw [abs_of_nonneg hth0] at this; linarith only [this, hth0]
  have e : val (nfSinhA a / nfCoshA a) - sh / ch =
      (val (nfSinhA a / nfCoshA a) - Ks / Kc) + (Ks / Kc - sh / ch) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  linarith only [eT', hq, hz, hth]

end Mathri.Sinh
