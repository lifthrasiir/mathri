/-
`sinhcf` without FMA (`shcFn`): `1` below `|x| < 2^-14`, `+∞` from the word `0x42bbeaee` on, the first
whose `sinh(x)/x` is `2^128` or more, and between them, with `h = |x|/2` (exact),

    sinh(x)/x = sinh(h)·cosh(h)/h

in binary64, on the kernel of the FMA-free `mathri_sinhf_p0` (`Mathri.Sinh.nfSinhA`, `nfCoshA`, one
evaluation for both, within `2^-28` and `2^-29`), whose domain ends below that of `sinhcf`. The quotient is
within `2^-27` relatively, and the one binary32 rounding makes the result faithful (`shcFn_spec`).
-/
module

public import Mathri.Special.Sinhc.Spec
public import Mathri.Sinh.F32.P0.NoFma.Fn
public import Mathri.Special.F32.WideShell
import Mathri.Sinh.F32.P0.NoFma.Kernel
import Mathri.Special.F64.CallD
import Mathri.Special.Sinhc.Real
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinhc.F32

open Mathri.IR Mathri.F64 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `|x|/2`. -/
def halfX (x : Binary32) : Binary32 := ExecFloat.Binary.abs x * ExecFloat.Binary.ofNatBits 0x3f000000

/-- `rnd(sinh(h)·cosh(h)/h)`, `h = |x|/2`, below the overflow word, in the context
`[X, |x|'s word, x]`. -/
def shcK : Exp [.f64, .u32, .f32] .f32 :=
  .ite (.ult (v# 1) (.word (0x42bbeaee#32)))
    (.let_ "" (.bits (.mul (.abs (v# 2)) (.f32 0x3f000000)))
      (.rnd (nfKerIR (.div64 (.mul64 nfSinhB nfCoshB) (v# 11)))))
    (.ofBits (.word (0x7f800000#32)))

/-- `sinh(h)·cosh(h)/h`. -/
def shcQ (h : Binary64) : Binary64 := nfSinhA h * nfCoshA h / h

/-- The function of `|x|/2` in the arm of `shcK`. -/
def shcY (x : Binary32) : Binary64 := shcQ (F32.ofW (F32.wordOf (halfX x)))

/-- The program. -/
def shcFn (name : String) : Fn1 :=
  ⟨name, F32.wideIR (0x38800000#32) (0x3f800000#32) (0x7f800000#32) shcK⟩

theorem shcFn_run (name : String) :
    (shcFn name).run = F32.wideF (0x38800000#32) (0x3f800000#32) (0x7f800000#32)
      (fun w _ x => if w.toNat < (0x42bbeaee#32).toNat then rndF (shcY x) else F32.inf32) :=
  F32.wideIR_run _ _ _ _ _ _ fun X w x => by
    unfold shcK shcY shcQ
    simp only [Exp.eval, Exp.evalP, Env.get, nfKerIR, nfSinhB, nfCoshB, decide_eq_true_eq]
    split_ifs <;> rfl

theorem thr : F32.wordAbs32 (0x38800000#32).toNat = 1 / 2 ^ 14 := by
  rw [show (0x38800000#32).toNat = 0x38800000 from rfl, F32.wordAbs32]; norm_num

theorem ovf : F32.wordAbs32 0x42bbeaee = 12315374 / 131072 := by
  rw [F32.wordAbs32]; norm_num

theorem ovf' : F32.wordAbs32 (0x42bbeaee - 1) = 12315373 / 131072 := by
  rw [F32.wordAbs32]; norm_num

/-- `1` is within an ulp of a `v` within `2^-30` of it. -/
theorem one_p0 {v : ℝ} (h : |1 - v| ≤ 1 / 2 ^ 30) :
    F32.Fin32 one32 ∧ |F32.val one32 - v| ≤ 2 ^ (0 : ℤ) * F32.ulp v := by
  obtain ⟨f, e⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [one32, e, zpow_zero, one_mul]
  push_cast
  have h1 := F32.ulp_ge v
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
  have h2 := (abs_le.1 h).2
  have h3 := le_abs_self v
  norm_num at h h1 h2 ⊢
  linarith only [h, h1, h2, h3]

/-- `|x|/2` in binary64, exact. -/
theorem half_spec {x : Binary32} (hx : F32.Fin32 x) (h : 1 / 2 ^ 14 ≤ |F32.val x|) :
    Fin64 (F32.ofW (F32.wordOf (halfX x))) ∧
      val (F32.ofW (F32.wordOf (halfX x))) = |F32.val x| / 2 := by
  have fa := F32.abs_fin hx
  have va := F32.val_abs hx
  obtain ⟨fh, eh⟩ := F32.of_decodes (w := 0x3f000000) (q := 1 / 2) (by decide +kernel)
  push_cast at eh
  have hb := F32.abs_val_lt x hx
  have fy : F32.Fin32 (halfX x) := F32.mul_fin fa fh (by
    rw [va, eh, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num at hb ⊢
    linarith only [hb])
  have vy : F32.val (halfX x) = |F32.val x| / 2 := by
    unfold halfX at fy ⊢
    rw [F32.mul_val fy, F32.roundAt_of_onGrid ?_, va, eh]
    · ring
    · rw [va, eh, ← va]
      rw [← va] at h
      obtain ⟨m, e, hv, hm, he⟩ := F32.onGrid_val fa
      have hv0 : (2 : ℝ) ^ (-14 : ℤ) ≤ |F32.val (ExecFloat.Binary.abs x)| :=
        le_trans (by norm_num) (h.trans (le_abs_self _))
      have he' : -149 ≤ e - 1 := by
        by_contra hc
        have h1 : e ≤ -149 := by omega
        rw [hv, abs_mul, abs_of_pos (F32.two_zpow_pos e)] at hv0
        have h2 : |(m : ℝ)| ≤ 2 ^ 24 := by exact_mod_cast hm.le
        have h3 : (2 : ℝ) ^ e ≤ 2 ^ (-149 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h1
        have h4 : |(m : ℝ)| * 2 ^ e ≤ 2 ^ 24 * 2 ^ (-149 : ℤ) :=
          mul_le_mul h2 h3 (F32.two_zpow_pos e).le (by norm_num)
        norm_num at hv0 h4
        linarith only [hv0, h4]
      rw [hv, show (m : ℝ) * 2 ^ e * (1 / 2) = m * 2 ^ (e - 1) by
        rw [zpow_sub_one₀ (by norm_num)]; ring]
      exact F32.onGrid_of_int m (e - 1) hm he'
  have e : F32.ofW (F32.wordOf (halfX x)) = extF (halfX x) := by
    unfold F32.ofW
    rw [F32.wordOf_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [e]
  obtain ⟨f, v⟩ := ext_spec fy
  exact ⟨f, by rw [v, vy]⟩

/-- `sinh(h)·cosh(h)/h` is `sinhc(2h)`. -/
theorem sinhc_two {h : ℝ} (h0 : h ≠ 0) :
    sinhcR (2 * h) = Real.sinh h * Real.cosh h / h := by
  rw [sinhcR_of_ne (mul_ne_zero two_ne_zero h0), Real.sinh_two_mul]
  field_simp

/-- **The kernel** below the overflow word. -/
theorem shc_core {h : Binary64} (fh : Fin64 h) (hlo : 1 / 2 ^ 15 ≤ val h)
    (hhi : val h ≤ 12315373 / 262144) :
    F32.Fin32 (rndF (shcQ h)) ∧
      |F32.val (rndF (shcQ h)) - sinhcR (2 * val h)| ≤ 2 ^ (0 : ℤ) * F32.ulp (sinhcR (2 * val h)) := by
  have h0 : 0 < val h := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨fS, eS, -⟩ := nfSinhA_spec fh (le_trans (by norm_num) hlo) (hhi.trans (by norm_num))
  obtain ⟨fC, eC, -⟩ := nfCoshA_spec fh h0.le (hhi.trans (by norm_num))
  have hv1 := one_le_sinhcR (2 * val h)
  have hv2 : sinhcR (2 * val h) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 19) := by
    rw [sinhcR_of_ne (by linarith only [h0])]
    exact ovf_lo32 (by linarith only [h0]) (by linarith only [hhi])
  have hvd := sinhc_two h0.ne'
  set v := sinhcR (2 * val h)
  have s0 : 0 < Real.sinh (val h) := Real.sinh_pos_iff.2 h0
  have c0 : 0 < Real.cosh (val h) := Real.cosh_pos _
  set σ := Real.sinh (val h)
  set κ := Real.cosh (val h)
  set A := nfSinhA h
  set C := nfCoshA h
  have hp : σ * κ = v * val h := by rw [hvd]; field_simp
  have p0 : 0 < σ * κ := mul_pos s0 c0
  have hprod : |val A * val C - σ * κ| ≤ 1 / 2 ^ 27 * (σ * κ) := by
    have e : val A * val C - σ * κ = (val A - σ) * (val C - κ) + σ * (val C - κ) + κ * (val A - σ) := by
      ring
    have k1 : |(val A - σ) * (val C - κ)| ≤ (σ / 2 ^ 28) * (κ / 2 ^ 29) := by
      rw [abs_mul]; gcongr
    have k2 : |σ * (val C - κ)| ≤ σ * (κ / 2 ^ 29) := by
      rw [abs_mul, abs_of_pos s0]; gcongr
    have k3 : |κ * (val A - σ)| ≤ κ * (σ / 2 ^ 28) := by
      rw [abs_mul, abs_of_pos c0]; gcongr
    have k4 := abs_add_le ((val A - σ) * (val C - κ) + σ * (val C - κ)) (κ * (val A - σ))
    have k5 := abs_add_le ((val A - σ) * (val C - κ)) (σ * (val C - κ))
    rw [e]
    linarith only [k1, k2, k3, k4, k5, p0]
  have hpM : σ * κ ≤ 2 ^ 140 := by
    rw [hp]
    calc v * val h ≤ (2 ^ 128 * (1 - 1 / 2 ^ 19)) * (12315373 / 262144) := by gcongr
      _ ≤ 2 ^ 140 := by norm_num
  have b200 : (2 : ℝ) ^ 200 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 240 := by
    apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have rn : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 := rn64
  generalize (1 : ℝ) / 2 ^ 1000 = β at *
  have p1 : 1 / 2 ^ 15 ≤ σ * κ := by
    rw [hp]
    have : 1 * val h ≤ v * val h := by gcongr
    linarith only [this, hlo]
  have hAC : |val A * val C| ≤ 2 * (σ * κ) := by
    have := abs_sub_abs_le_abs_sub (val A * val C) (σ * κ)
    rw [abs_of_pos p0] at this
    linarith only [this, hprod, p0]
  have b2 : (2 : ℝ) * 2 ^ 140 ≤ 2 ^ 200 := by norm_num
  have fP : Fin64 (A * C) := mul_fin fS fC (by linarith only [hAC, hpM, b2, b200])
  have b3 : (1 : ℝ) / 2 ^ 240 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 15) := by norm_num
  have hP : |val (A * C) - σ * κ| ≤ 9 / 2 ^ 30 * (σ * κ) := by
    rw [mul_val fP]
    have h4 := rn (val A * val C)
    have := abs_sub_le (Model.roundAt fmt (val A * val C)) (val A * val C) (σ * κ)
    linarith only [this, h4, hprod, hAC, b1, b3, p1, p0]
  have hq : |val (A * C) / val h - v| ≤ 9 / 2 ^ 30 * v := by
    rw [hvd, ← sub_div, abs_div, abs_of_pos h0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hP h0.le
  have hqb : |val (A * C) / val h| ≤ 2 * v := by
    have := abs_sub_abs_le_abs_sub (val (A * C) / val h) v
    rw [abs_of_pos (by linarith only [hv1] : 0 < v)] at this
    linarith only [this, hq, hv1]
  have b4 : (2 : ℝ) * (2 ^ 128 * (1 - 1 / 2 ^ 19)) ≤ 2 ^ 200 := by norm_num
  have fq : Fin64 (A * C / h) := div_fin fP fh h0.ne' (by linarith only [hqb, hv2, b4, b200])
  have b5 : (1 : ℝ) / 2 ^ 240 ≤ 1 / 2 ^ 100 := by norm_num
  have h5 : |val (A * C / h) - v| ≤ 5 / 2 ^ 29 * v := by
    rw [div_val fh fq]
    have h4 := rn (val (A * C) / val h)
    have := abs_sub_le (Model.roundAt fmt (val (A * C) / val h)) (val (A * C) / val h) v
    linarith only [this, h4, hq, hqb, hv1, b1, b5]
  have h6 := abs_le.1 h5
  unfold shcQ
  obtain ⟨f, e⟩ := rnd_spec_ovf fq (by linarith only [h6.1, hv1]) (by
    have := h6.2
    norm_num at this hv2 ⊢
    linarith only [this, hv1, hv2])
  refine ⟨f, ?_⟩
  rw [e, zpow_zero, one_mul]
  refine F32.faithful (h5.trans ?_)
  have h7 := F32.ulp_ge v
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num, abs_of_pos (by linarith only [hv1] : 0 < v)] at h7
  linarith only [h7, hv1]

/-- From the overflow word on, `sinhc x ≥ 2^128`. -/
theorem big_ge {x : Binary32} (hx : F32.Fin32 x)
    (hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42bbeaee) : 2 ^ 128 ≤ sinhcR (F32.val x) := by
  have h : 12315374 / 131072 ≤ |F32.val x| := by
    obtain ⟨-, h2, h3⟩ := F32.word_cmp32 hx (c := 0x42bbeaee) (by norm_num)
    rw [ovf] at h2 h3
    rcases Nat.lt_or_eq_of_le (not_lt.1 hw) with h' | h'
    · exact (h3 h').le
    · exact (h2 h'.symm).ge
  have ha : 0 < |F32.val x| := lt_of_lt_of_le (by norm_num) h
  rw [← sinhcR_abs, sinhcR_of_ne ha.ne']
  exact ovf_hi32 h

/-- **`sinhcf` within an ulp** on every finite input whose result is finite. -/
theorem shcFn_spec (name : String) : SinhcSpec32 (shcFn name).run 0 := by
  have ht : 2 ^ 23 ≤ (0x38800000#32).toNat := by decide
  have ht' : (0x38800000#32).toNat ≤ 0x7f800000 := by decide
  have eo : (0x42bbeaee#32).toNat = 0x42bbeaee := rfl
  rw [shcFn_run]
  refine ⟨fun x hx hl => ?_, fun x hx h0 => ?_, (F32.wideF_inf ht').1, (F32.wideF_inf ht').2,
    fun x hx hl => ?_, fun x hx => F32.wideF_nan ht' hx⟩
  · rcases lt_or_ge |F32.val x| (F32.wordAbs32 (0x38800000#32).toNat) with h | h
    · rw [F32.wideF_small ht hx h]
      rw [thr] at h
      refine one_p0 ((sinhc_small (h.le.trans (by norm_num))).trans ?_)
      rw [← sq_abs]
      have := mul_self_le_mul_self (abs_nonneg _) h.le
      norm_num at this ⊢
      linarith only [this]
    · rw [F32.wideF_fin ht hx h]
      rw [thr] at h
      rw [F32.ax_toNat, eo]
      split_ifs with hw
      · have h2 := F32.word_lt_le32 hx (by norm_num) hw
        rw [ovf'] at h2
        obtain ⟨fh, eh⟩ := half_spec hx h
        have h3 := shc_core fh (by rw [eh]; linarith only [h]) (by rw [eh]; linarith only [h2])
        rw [eh, show 2 * (|F32.val x| / 2) = |F32.val x| by ring, sinhcR_abs] at h3
        exact h3
      · exfalso
        have h2 := big_ge hx hw
        linarith only [h2, hl]
  · refine F32.wideF_small ht hx ?_
    rw [h0, abs_zero, thr]; positivity
  · have h : F32.wordAbs32 (0x38800000#32).toNat ≤ |F32.val x| := by
      by_contra hc
      rw [not_le, thr] at hc
      have h1 := (abs_le.1 (sinhc_small (v := F32.val x) (hc.le.trans (by norm_num)))).1
      have h2 : F32.val x ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hc.le.trans (by norm_num))
      norm_num at hl
      linarith only [h1, h2, hl]
    rw [F32.wideF_fin ht hx h]
    rw [F32.ax_toNat, eo, ite_eq_right]
    intro hw
    have h2 := F32.word_lt_le32 hx (by norm_num) hw
    rw [ovf'] at h2
    rw [thr] at h
    have ha : 0 < |F32.val x| := lt_of_lt_of_le (by positivity) h
    have h3 := ovf_lo32 ha h2
    rw [← sinhcR_of_ne ha.ne', sinhcR_abs] at h3
    norm_num at h3 hl
    linarith only [h3, hl]

end Mathri.Special.Sinhc.F32
