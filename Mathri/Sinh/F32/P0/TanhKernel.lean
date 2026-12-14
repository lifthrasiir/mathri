/-
The kernel of the binary32 `tanh` in any rounding mode `m` on any `exp` kernel `EK` and odd
polynomial `P` (`tanhKerGM`): `sinh a / cosh a` from `Mathri.Sinh.sinhKerGM` and
`Mathri.Sinh.coshKerGM`, with one rounding in `m`. On a nonzero `x` below `10` it is within
`2^-34·tanh a` (`tanhKerGM_spec`): the proof of `Mathri.Sinh.F32.AnyMode.Tanh`, whose private steps
are copied here.
-/
module

public import Mathri.Sinh.F32.P0.Kernel
import Mathri.F64.ModeDiv
import Mathri.Sinh.F32.Spec

@[expose] public section

namespace Mathri.Sinh

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.Exp FloatLib.Floats
open Mathri.F32 (ax_toNat wordOf)

/-- `tanh a` in the mode `m`, on `ax`. -/
def tanhKerGM (m : Mode) (EK : Binary32 → Binary64) (P : Binary64 → Binary64) (ax : BitVec 32) :
    Binary64 :=
  ExecFloat.Binary.div (sinhKerGM m EK P ax) (coshKerGM m EK ax) m

/-- The quotient of the two kernels, before its rounding. -/
private theorem tanh_quotM {S C sh ch th : ℝ} (hsh : 0 < sh) (hch : 1 ≤ ch) (hth : th = sh / ch)
    (eS : |S - sh| ≤ 1 / 2 ^ 41 * sh) (eC : |C - ch| ≤ 1 / 2 ^ 44 * ch) :
    |S / C - th| ≤ 1 / 2 ^ 40 * th ∧ 0 < C := by
  have hch0 : 0 < ch := by linarith only [hch]
  obtain ⟨c1, -⟩ := abs_le.1 eC
  have hC : (1 - 1 / 2 ^ 44) * ch ≤ C := by linarith only [c1]
  have hC0 : 0 < C := by linarith only [hC, hch0]
  have k1 : |S - sh| * ch ≤ 1 / 2 ^ 41 * sh * ch := mul_le_mul_of_nonneg_right eS hch0.le
  have k2 : sh * |C - ch| ≤ sh * (1 / 2 ^ 44 * ch) := mul_le_mul_of_nonneg_left eC hsh.le
  have k3 : sh * ((1 - 1 / 2 ^ 44) * ch) ≤ sh * C := mul_le_mul_of_nonneg_left hC hsh.le
  have hn : |S * ch - sh * C| ≤ |S - sh| * ch + sh * |C - ch| := by
    have : S * ch - sh * C = (S - sh) * ch - sh * (C - ch) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hch0, abs_of_pos hsh]
  refine ⟨?_, hC0⟩
  have e : S / C - th = (S * ch - sh * C) / (C * ch) := by rw [hth]; field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hC0 hch0), div_le_iff₀ (mul_pos hC0 hch0)]
  have : th * (C * ch) = sh * C := by rw [hth]; field_simp
  have e2 : 1 / 2 ^ 40 * th * (C * ch) = 1 / 2 ^ 40 * (sh * C) := by rw [mul_assoc, this]
  rw [e2]
  have e3 : sh * ((1 - 1 / 2 ^ 44) * ch) = (1 - 1 / 2 ^ 44) * (sh * ch) := by ring
  have e4 : 1 / 2 ^ 41 * sh * ch = 1 / 2 ^ 41 * (sh * ch) := by ring
  have e5 : sh * (1 / 2 ^ 44 * ch) = 1 / 2 ^ 44 * (sh * ch) := by ring
  have hp : 0 < sh * ch := mul_pos hsh hch0
  rw [e3] at k3; rw [e4] at k1; rw [e5] at k2
  linarith only [hn, k1, k2, k3, hp]

/-- The rounded quotient. -/
private theorem tanh_errM {T Q th E : ℝ} (hQ : |Q - th| ≤ 1 / 2 ^ 40 * th)
    (eT : |T - Q| ≤ 1 / 4503599627370496 * |Q| + E) (hE : E ≤ th / 2 ^ 35) :
    |T - th| ≤ 1 / 2 ^ 34 * th := by
  have h0 := (abs_nonneg (Q - th)).trans hQ
  obtain ⟨q1, q2⟩ := abs_le.1 hQ
  have hq : |Q| ≤ 2 * th := by rw [abs_le]; constructor <;> linarith only [q1, q2, h0]
  obtain ⟨t1, t2⟩ := abs_le.1 eT
  rw [abs_le]; constructor <;> linarith only [t1, t2, q1, q2, hq, hE, h0]

/-- **`tanh`'s kernel in the mode `m`**, on a nonzero `x` below `10`. -/
theorem tanhKerGM_spec (m : Mode) {EK : Binary32 → Binary64} {P : Binary64 → Binary64}
    (hE : EfKerOK EK) (hP : ShPolyOK P) {x : Binary32} (hx : F32.Fin32 x)
    (h10 : (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat) (h0 : F32.val x ≠ 0) :
    Fin64 (tanhKerGM m EK P (wordOf x &&& 0x7fffffff#32)) ∧
      |val (tanhKerGM m EK P (wordOf x &&& 0x7fffffff#32)) - Real.tanh (|F32.val x|)| ≤
        1 / 2 ^ 34 * Real.tanh (|F32.val x|) := by
  have hw : F32.wordAbs32 0x41200000 = 10 := by unfold F32.wordAbs32; norm_num
  have hlt : |F32.val x| < 10 := by
    have := (F32.word_cmp32 hx (c := 0x41200000) (by norm_num)).1
    rw [hw, ← ax_toNat] at this; exact this h10
  have hr : |F32.val x| ≤ 11719932 / 131072 := by linarith only [hlt]
  obtain ⟨fS, eS, -⟩ := sinhKerGM_spec m hE hP hx hr h0
  obtain ⟨fC, eC, -⟩ := coshKerGM_spec m hE hx hr
  rw [← Real.cosh_abs] at eC
  set a := |F32.val x| with ha
  have hm := f32_min hx h0
  rw [← ha] at hm
  have hmin : (1 : ℝ) / 2 ^ 149 ≤ a := by
    have : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
    rw [this] at hm; exact hm
  have hsh : a ≤ Real.sinh a := Real.self_le_sinh_iff.2 (abs_nonneg _)
  have hch : 1 ≤ Real.cosh a := Real.one_le_cosh a
  have hchu : Real.cosh a ≤ 2 ^ 15 := by
    have e1 : Real.cosh a ≤ Real.exp a := by
      rw [Real.cosh_eq]
      have := Real.exp_le_exp.2 (show -a ≤ a by linarith only [hmin])
      linarith only [this]
    exact e1.trans ((Real.exp_le_exp.2 hlt.le).trans exp_ten_le)
  have hth : Real.tanh a = Real.sinh a / Real.cosh a := Real.tanh_eq_sinh_div_cosh a
  have hth1 : a / 2 ^ 15 ≤ Real.tanh a := by
    rw [hth, div_le_div_iff₀ (by norm_num) (by linarith only [hch])]
    have h1 : a * Real.cosh a ≤ a * 2 ^ 15 := mul_le_mul_of_nonneg_left hchu (abs_nonneg _)
    have h2 : a * 2 ^ 15 ≤ Real.sinh a * 2 ^ 15 := mul_le_mul_of_nonneg_right hsh (by norm_num)
    linarith only [h1, h2]
  have hth0 : 0 < Real.tanh a := by
    have : 0 < a / 2 ^ 15 := by positivity
    linarith only [this, hth1]
  have hsh0 : 0 < Real.sinh a := by linarith only [hsh, hmin]
  obtain ⟨hQ, hC0⟩ := tanh_quotM hsh0 hch hth eS eC
  have hQ2 : |val (sinhKerGM m EK P (wordOf x &&& 0x7fffffff#32)) /
      val (coshKerGM m EK (wordOf x &&& 0x7fffffff#32))| ≤ 2 ^ (1023 : ℤ) := by
    have h1 := Real.tanh_lt_one a
    obtain ⟨q1, q2⟩ := abs_le.1 hQ
    have : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    rw [abs_le]; constructor <;> linarith only [q1, q2, h1, hth0, this]
  obtain ⟨fT, eT⟩ := divM_err m fS fC hC0.ne' hQ2
  refine ⟨fT, ?_⟩
  rw [two_u_eq] at eT
  have hE : 2 * η ≤ Real.tanh a / 2 ^ 35 := by
    have h1 := two_η_le
    have h2 : (1 : ℝ) / 2 ^ 199 ≤ a / 2 ^ 15 / 2 ^ 35 := by
      have : (1 : ℝ) / 2 ^ 199 = 1 / 2 ^ 149 / 2 ^ 15 / 2 ^ 35 := by norm_num
      rw [this]; gcongr
    have h3 : a / 2 ^ 15 / 2 ^ 35 ≤ Real.tanh a / 2 ^ 35 := by gcongr
    linarith only [h1, h2, h3]
  exact tanh_errM hQ eT hE

end Mathri.Sinh
