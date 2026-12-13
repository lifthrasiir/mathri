/-
`mathri_tanhf_p0` (`tanhfFnW`) keeps its promise in every rounding mode, with no axiom: the kernel
`sinh a / cosh a` in the mode `m` divides two kernels within `2^-41·sinh a` and `2^-44·cosh a`
(`sinhKerM_spec`, `coshKerM_spec`) with one rounding in `m` (`Mathri.F64.divM_err`), so it is within
`2^-34·tanh a`; the last rounding, on the words, is at least as close as rounding to nearest. From
`|x| ≥ 10` the program returns `±1`, which is `RN(tanh x)`. At `±0` it returns `x` once the kernel
at `+0` rounds to `+0` in each mode (checked by evaluation in the instance).
-/
module

public import Mathri.Sinh.F32.AnyMode.Spec
import Mathri.F64.ModeDiv
import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Sinh

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ax_toNat nan32_isNaN sgnOr wordOf inf32 ninf32)
open Mathri.Atan (odd_sign zeros_of)
open Mathri.Exp2 (e2PolyOK63)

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
private theorem tanhKerM_spec (m : Mode) {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ}
    {il d3 d5 d7 d9 : ℚ} (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) {x : Binary32} (hx : F32.Fin32 x)
    (h10 : (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat) (h0 : F32.val x ≠ 0) :
    Fin64 (tanhKerM m S (wordOf x &&& 0x7fffffff#32)) ∧
      |val (tanhKerM m S (wordOf x &&& 0x7fffffff#32)) - Real.tanh (|F32.val x|)| ≤
        1 / 2 ^ 34 * Real.tanh (|F32.val x|) := by
  have hw : F32.wordAbs32 0x41200000 = 10 := by unfold F32.wordAbs32; norm_num
  have hlt : |F32.val x| < 10 := by
    have := (F32.word_cmp32 hx (c := 0x41200000) (by norm_num)).1
    rw [hw, ← ax_toNat] at this; exact this h10
  have hr : |F32.val x| ≤ 11719932 / 131072 := by linarith only [hlt]
  obtain ⟨fS, eS, -⟩ := sinhKerM_spec m hI hP hx hr h0
  obtain ⟨fC, eC, -⟩ := coshKerM_spec m hI.exp hP hx hr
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
  have hQ2 : |val (sinhKerM m S (wordOf x &&& 0x7fffffff#32)) /
      val (coshKerM m S (wordOf x &&& 0x7fffffff#32))| ≤ 2 ^ (1023 : ℤ) := by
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

/-! ## tanhf -/

private theorem tanhfGW_ends (fin : BitVec 32 → Binary32) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (tanhfGW fin x) = true) ∧
    tanhfGW fin inf32 = one32 ∧ tanhfGW fin ninf32 = none32 := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · unfold tanhfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))),
      ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN
  · unfold tanhfGW; simp +decide only [ite_true, ite_false]
  · unfold tanhfGW; simp +decide only [ite_true, ite_false]

/-- `±0` give `±0` once the result at `ax = 0` is `+0`. -/
private theorem tanhfGW_zeros {fin : BitVec 32 → Binary32} (h : fin 0#32 = ExecFloat.Binary.ofNatBits 0) :
    ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → tanhfGW fin x = x := by
  apply zeros_of
  · have e : wordOf (ExecFloat.Binary.ofNatBits 0 : Binary32) &&& 0x7fffffff#32 = 0#32 := by decide
    unfold tanhfGW; rw [e, h]; decide
  · have e : wordOf (ExecFloat.Binary.ofNatBits 0x80000000 : Binary32) &&& 0x7fffffff#32 = 0#32 := by
      decide
    unfold tanhfGW; rw [e, h]; decide

/-- From `|x| ≥ 10`: `±1`, which is `RN(tanh x)`. -/
private theorem tanhfGW_big (fin : BitVec 32 → Binary32) {x : Binary32} (hx : F32.Fin32 x)
    (hbig : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat) :
    F32.Fin32 (tanhfGW fin x) ∧
      F32.val (tanhfGW fin x) = Model.roundAt F32.fmt (Real.tanh (F32.val x)) := by
  have hw : F32.wordAbs32 0x41200000 = 10 := by unfold F32.wordAbs32; norm_num
  have hc := F32.word_cmp32 hx (c := 0x41200000) (by norm_num)
  rw [hw, ← ax_toNat] at hc
  have h10 : 10 ≤ |F32.val x| := by
    have : ¬ (wordOf x &&& 0x7fffffff#32).toNat < 0x41200000 := hbig
    rcases Nat.lt_or_ge 0x41200000 (wordOf x &&& 0x7fffffff#32).toNat with h1 | h1
    · exact (hc.2.2 h1).le
    · exact (hc.2.1 (by omega)).ge
  unfold tanhfGW
  rw [ite_eq_right_of_eq_false _ _ (eq_false hbig),
    ite_eq_left_of_eq_true _ _ (eq_true (fin_lt_inf hx)), sgnOne_sgnOr]
  obtain ⟨f1, v1⟩ := one32_val
  exact odd_rn Real.tanh_neg hx f1 (by rw [v1, tanh_rn_one h10])

/-- **`tanhf`, faithful in every rounding mode**, with no axiom. -/
theorem tanhfFnW_faithful {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) (name : String) (m : Mode)
    (hz : F32.rndWF (tanhKerM m S 0#32) = ExecFloat.Binary.ofNatBits 0) :
    TanhSpec32 ((tanhfFnW S name).runM m) 0 := by
  have hrun : (tanhfFnW S name).runM m = tanhfGW (fun ax => F32.rndWF (tanhKerM m S ax)) :=
    funext (tanhfFnW_runM m S name)
  rw [hrun]
  have hzs := tanhfGW_zeros (fin := fun ax => F32.rndWF (tanhKerM m S ax)) hz
  obtain ⟨hn, hi, hni⟩ := tanhfGW_ends (fun ax => F32.rndWF (tanhKerM m S ax))
  refine ⟨fun x hx => ?_, hi, hni, hn, hzs⟩
  by_cases h0 : F32.val x = 0
  · rw [hzs x hx h0, h0, Real.tanh_zero, sub_zero, abs_zero]
    exact ⟨hx, mul_nonneg (by positivity) (ulp_nonneg 0)⟩
  by_cases hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat
  · have e : tanhfGW (fun ax => F32.rndWF (tanhKerM m S ax)) x =
        sgnOr (F32.rndWF (tanhKerM m S (wordOf x &&& 0x7fffffff#32))) (wordOf x) := by
      unfold tanhfGW; rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    rw [e]
    obtain ⟨fK, eK⟩ := tanhKerM_spec m hI hP hx hb h0
    have hF0 := tanh_nonneg' (abs_nonneg (F32.val x))
    have hK : val (tanhKerM m S (wordOf x &&& 0x7fffffff#32)) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
      have := (abs_le.1 eK).2
      have h1 := Real.tanh_lt_one (|F32.val x|)
      linarith only [this, h1, hF0]
    obtain ⟨f, eW⟩ := F32.rndWF_faithful_nonneg fK hF0 eK (by norm_num) hK
    obtain ⟨f', e'⟩ := odd_sign Real.tanh_neg hx f
    refine ⟨f', ?_⟩
    rw [e', abs_mul, zpow_zero, one_mul]
    have hu : F32.ulp (Real.tanh (F32.val x)) = F32.ulp (Real.tanh (|F32.val x|)) := by
      obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
      by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · rw [abs_of_nonneg (hs0 h)]
      · rw [abs_of_nonpos (hs1 (by omega)), Real.tanh_neg, Mathri.Sin.ulp_neg]
    rw [hu]
    have : |(if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by
      split_ifs <;> simp
    rw [this, one_mul]; exact eW
  · obtain ⟨f, v⟩ := tanhfGW_big (fun ax => F32.rndWF (tanhKerM m S ax)) hx hb
    refine ⟨f, ?_⟩
    rw [v, zpow_zero, one_mul]
    exact F32.faithful (by rw [sub_self, abs_zero]; exact div_nonneg (ulp_nonneg _) (by norm_num))

/-- The same in round-to-nearest, for `Mathri.Sinh.CertifiedTanhf`. -/
theorem tanhfFnW_faithful_rn {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) (name : String)
    (hz : F32.rndWF (tanhKerM .nearest S 0#32) = ExecFloat.Binary.ofNatBits 0) :
    TanhSpec32 (tanhfFnW S name).run 0 := by
  have h := tanhfFnW_faithful hI hP name .nearest hz
  rwa [show (tanhfFnW S name).runM .nearest = (tanhfFnW S name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Sinh
