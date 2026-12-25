/-
`sinhc` in binary64 (`shdFn`), within 8 ulp, from a binary64 `sinh` and `cosh` within an ulp whose bodies
the program calls. With `h = |x|/2` (exact):

    |x| < 2^-26                       1
    |x| ≥ the word 0x408668687662925c +∞, the first whose sinh(x)/x is 2^1024 or more
    otherwise                         (sinh(h)/h)·cosh(h) = sinh(x)/x

`sinh h` and `cosh h` are each within `2^-52` relatively, the quotient and the product within `2^-53`: `6·2^-53`
in all, below 8 ulp. No intermediate result overflows. It has an FMA only where `sinh` or `cosh` has.
-/
module

public import Mathri.Sinhc.Spec
public import Mathri.Sinh.Spec
public import Mathri.F64.WideShell
public import Mathri.F64.CallD
import Mathri.Sinhc.Real
import Mathri.Sinhc.F64.Ovf
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Ovf
import Mathri.F64.EFT
import Mathlib.Tactic.GCongr

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Sinhc.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `(sinh(h)/h)·cosh(h)` below the overflow word, in the context `[|x|'s word, x]`. -/
def shdK (sn cn : String) (s c : Fn1D) : Exp [.u64, .f64] .f64 :=
  .ite (.ult (v# 0) (.word (0x408668687662925c#64)))
    (.let_ "" (.mul64 (.ofBits64 (v# 0)) (.f64 0x3fe0000000000000))
      (.mul64 (.div64 (callD sn s (v# 0)) (v# 0)) (callD cn c (v# 0))))
    (.ofBits64 (.word (0x7ff0000000000000#64)))

/-- The arm below the overflow word, on `h`. -/
def shdQ (s c : Binary64 → Binary64) (h : Binary64) : Binary64 := s h / h * c h

/-- The model of `shdK`. -/
def shdKF (s c : Binary64 → Binary64) (w : BitVec 64) : Binary64 :=
  if w.toNat < (0x408668687662925c#64).toNat then
    shdQ s c (d64 w.toNat * d64 0x3fe0000000000000)
  else inf64

/-- The program. -/
def shdFn (name sn cn : String) (s c : Fn1D) : Fn1D :=
  ⟨name, shellIR (0x3e50000000000000#64) (0x7ff0000000000000#64) (.f64 0x3ff0000000000000)
    (shdK sn cn s c)⟩

theorem shdFn_run (name sn cn : String) (s c : Fn1D) : (shdFn name sn cn s c).run =
    shellF (0x3e50000000000000#64) (0x7ff0000000000000#64) (fun _ _ => one64)
      (fun w _ => shdKF s.run c.run w) := by
  refine shellIR_run _ _ _ _ _ _ _ (fun w x => rfl) (fun w x => ?_)
  unfold shdK shdKF
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

/-- The quotient and the product, on reals: `(A/h)·C` for `A ≈ σ`, `C ≈ κ`. -/
theorem real_err {A C Q R σ κ h β : ℝ} (h0 : 0 < h) (s0 : 0 < σ) (k0 : 0 < κ)
    (hβ1 : β ≤ 1 / 2 ^ 100) (hσ : h ≤ σ) (hκ : 1 ≤ κ)
    (hA : |A - σ| ≤ 1 / 2 ^ 52 * σ) (hC : |C - κ| ≤ 1 / 2 ^ 52 * κ)
    (hQ : |Q - A / h| ≤ 1 / 2 ^ 53 * |A / h| + β) (hR : |R - Q * C| ≤ 1 / 2 ^ 53 * |Q * C| + β) :
    |R - σ / h * κ| ≤ 7 / 2 ^ 53 * (σ / h * κ) ∧ |Q * C| ≤ (1 + 1 / 2 ^ 50) * (σ / h * κ) := by
  set q := σ / h with hq
  have q1 : 1 ≤ q := by rw [hq, le_div_iff₀ h0]; linarith only [hσ]
  have hβq : β ≤ 1 / 2 ^ 100 * q := by linarith only [hβ1, q1]
  have dA : |A / h - q| ≤ 1 / 2 ^ 52 * q := by
    rw [hq, ← sub_div, abs_div, abs_of_pos h0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hA h0.le
  have aq : |q| = q := abs_of_pos (by linarith only [q1])
  have bA : |A / h| ≤ (1 + 1 / 2 ^ 52) * q := by
    have := abs_sub_abs_le_abs_sub (A / h) q; rw [aq] at this; linarith only [this, dA]
  have dQ : |Q - q| ≤ 49 / 2 ^ 57 * q := by
    have := abs_sub_le Q (A / h) q; linarith only [this, dA, hQ, bA, hβq, q1]
  have p0 : 0 < q * κ := mul_pos (by linarith only [q1]) k0
  have dP : |Q * C - q * κ| ≤ 163 / 2 ^ 58 * (q * κ) := by
    have e : Q * C - q * κ = (Q - q) * (C - κ) + (q * (C - κ) + κ * (Q - q)) := by ring
    have k1 := abs_add_le ((Q - q) * (C - κ)) (q * (C - κ) + κ * (Q - q))
    have k2 := abs_add_le (q * (C - κ)) (κ * (Q - q))
    have q0 : 0 ≤ q := by linarith only [q1]
    have k3 : |(Q - q) * (C - κ)| ≤ (49 / 2 ^ 57 * q) * (1 / 2 ^ 52 * κ) := by rw [abs_mul]; gcongr
    have k4 : |q * (C - κ)| ≤ q * (1 / 2 ^ 52 * κ) := by rw [abs_mul, aq]; gcongr
    have k5 : |κ * (Q - q)| ≤ κ * (49 / 2 ^ 57 * q) := by rw [abs_mul, abs_of_pos k0]; gcongr
    rw [e]
    linarith only [k1, k2, k3, k4, k5, p0]
  have ap : |q * κ| = q * κ := abs_of_pos p0
  have bP : |Q * C| ≤ (1 + 1 / 2 ^ 50) * (q * κ) := by
    have := abs_sub_abs_le_abs_sub (Q * C) (q * κ); rw [ap] at this; linarith only [this, dP, p0]
  refine ⟨?_, bP⟩
  have p1 : 1 ≤ q * κ := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ q * κ := mul_le_mul q1 hκ (by norm_num) (by linarith only [q1])
  have := abs_sub_le R (Q * C) (q * κ)
  linarith only [this, dP, hR, bP, hβ1, p1]

/-- An error of an ulp, relatively, for a value `2^-60` or more. -/
theorem rel1 {y v : ℝ} (h : |y - v| ≤ 2 ^ (0 : ℤ) * ulp v) (hv : 1 / 2 ^ 60 ≤ v) :
    |y - v| ≤ 1 / 2 ^ 52 * v := by
  rw [zpow_zero, one_mul] at h
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  obtain ⟨E, h1, h2⟩ := exists_binade v0.ne'
  rw [abs_of_pos v0] at h1 h2
  have hE : -61 ≤ E := by
    by_contra hc
    have k : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at k hv
    linarith only [k, hv, h2]
  have h3 := ulp_le_of_lt (E := E + 1) v0.ne' (by omega) (by rw [abs_of_pos v0]; exact h2)
  have h4 : (2 : ℝ) ^ (E + 1 - 53) = 1 / 2 ^ 52 * 2 ^ E := by
    rw [show E + 1 - 53 = E + (-52) by ring, zpow_add₀ (by norm_num)]; norm_num; ring
  rw [h4] at h3
  linarith only [h, h3, h1]

set_option maxRecDepth 10000 in
/-- **The arm below the overflow word.** -/
theorem shd_core {s c : Binary64 → Binary64} (hs : Sinh.SinhSpec64 s 0) (hc : Sinh.CoshSpec64 c 0)
    {h : Binary64} (fh : Fin64 h) (hlo : 1 / 2 ^ 27 ≤ val h) (hhi : val h ≤ 6307247359693403 / 2 ^ 44) :
    Fin64 (shdQ s c h) ∧
      |val (shdQ s c h) - sinhcR (2 * val h)| ≤ 2 ^ (3 : ℤ) * ulp (sinhcR (2 * val h)) := by
  have h0 : 0 < val h := lt_of_lt_of_le (by positivity) hlo
  have h360 : val h ≤ 360 := hhi.trans (by norm_num)
  obtain ⟨b1, b2, b3⟩ := sinh_cosh_small h0.le h360
  have hσ : val h ≤ Real.sinh (val h) := Real.self_le_sinh_iff.2 h0.le
  have hκ := Real.one_le_cosh (val h)
  obtain ⟨fA, eA⟩ := hs.1 h fh b1
  obtain ⟨fC, eC⟩ := hc.1 h fh b2
  have eA' := rel1 eA (le_trans (le_trans (by norm_num) hlo) hσ)
  have eC' := rel1 eC (le_trans (by norm_num) hκ)
  have hv : sinhcR (2 * val h) = Real.sinh (val h) / val h * Real.cosh (val h) := by
    rw [sinhcR_of_ne (mul_ne_zero two_ne_zero h0.ne'), Real.sinh_two_mul]
    field_simp
  have hv2 : sinhcR (2 * val h) ≤ 2 ^ 1024 * (1 - 1 / 2 ^ 44) := by
    rw [sinhcR_of_ne (mul_ne_zero two_ne_zero h0.ne')]
    refine ovf_lo64 (by linarith only [h0]) ?_
    norm_num at hhi ⊢
    linarith only [hhi]
  rw [hv] at hv2 ⊢
  have hsc : Real.sinh (val h) ≤ 2 ^ 700 := (Real.sinh_lt_cosh (x := val h)).le.trans b3
  set σ := Real.sinh (val h)
  set κ := Real.cosh (val h)
  have s0 : 0 < σ := by linarith only [hσ, h0]
  have k0 : 0 < κ := by linarith only [hκ]
  have b100 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by
    apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have q700 : |val (s h) / val h| ≤ 2 ^ 1023 := by
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
    have k1 := abs_sub_abs_le_abs_sub (val (s h)) σ
    rw [abs_of_pos s0] at k1
    have k2 : |val (s h)| ≤ 2 ^ 701 := by
      rw [pow_succ]
      generalize (2 : ℝ) ^ 700 = P at *
      linarith only [k1, eA', hsc, s0]
    refine k2.trans ?_
    calc (2 : ℝ) ^ 701 = 2 ^ 728 * (1 / 2 ^ 27) := by
          rw [show (2 : ℝ) ^ 728 = 2 ^ 701 * 2 ^ 27 by rw [← pow_add]]; field_simp
      _ ≤ 2 ^ 1023 * val h := by
          gcongr
          · norm_num
          · norm_num
  have fQ : Fin64 (s h / h) := div_fin fA fh h0.ne' (q700.trans (le_of_eq (by norm_cast)))
  have eQ := div_val fh fQ
  have dQ := rn64 (val (s h) / val h)
  rw [← eQ] at dQ
  obtain ⟨-, bP⟩ := real_err (R := val (s h / h) * val (c h)) h0 s0 k0 b100 hσ hκ eA' eC'
    dQ (by rw [sub_self, abs_zero]; positivity)
  have p0 : 0 < σ / val h * κ := by positivity
  have fR : Fin64 (s h / h * c h) := mul_fin_max fQ fC (by
    rw [posMax_eq]
    refine bP.trans ?_
    have e : (9007199254740991 : ℝ) * 2 ^ (971 : ℤ) = 2 ^ 1024 * (1 - 1 / 2 ^ 53) := by
      rw [show (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ 971 by rw [← pow_add], show ((2 : ℝ) ^ (971 : ℤ)) = 2 ^ 971 by
        norm_cast]
      ring
    rw [e]
    have hP : (0 : ℝ) < 2 ^ 1024 := by positivity
    generalize (2 : ℝ) ^ 1024 = P at *
    norm_num at hv2 ⊢
    linarith only [hv2, hP])
  have eR := mul_val fR
  obtain ⟨hR, -⟩ := real_err (R := val (s h / h * c h)) h0 s0 k0 b100 hσ hκ eA' eC'
    dQ (by rw [eR]; exact rn64 _)
  unfold shdQ
  refine ⟨fR, hR.trans ?_⟩
  have h7 := ulp_ge (σ / val h * κ)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos p0] at h7
  rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  linarith only [h7, p0]

/-- `1` below `2^-26`. -/
theorem small_spec {v : ℝ} (h : |v| < 1 / 2 ^ 26) :
    Fin64 one64 ∧ |val one64 - sinhcR v| ≤ 2 ^ (3 : ℤ) * ulp (sinhcR v) := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at e
  refine ⟨f, ?_⟩
  rw [one64, e]
  have h1 := sinhc_small (h.le.trans (by norm_num))
  have h2 := mul_self_le_mul_self (abs_nonneg _) h.le
  rw [← sq_abs] at h1
  have h3 := ulp_ge (sinhcR v)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h3
  have h4 := one_le_sinhcR v
  rw [abs_of_pos (by linarith only [h4] : 0 < sinhcR v)] at h3
  norm_num at h1 h2 h3 ⊢
  linarith only [h1, h2, h3, h4]

theorem ovfW : wordAbs 0x408668687662925c = 6307247359693404 / 2 ^ 43 := by
  unfold wordAbs; norm_num

theorem ovfW' : wordAbs 0x408668687662925b = 6307247359693403 / 2 ^ 43 := by
  unfold wordAbs; norm_num

/-- **`sinhc` within 8 ulp** on every finite input whose result is finite. -/
theorem shdFn_spec {s c : Fn1D} (hs : Sinh.SinhSpec64 s.run 0) (hc : Sinh.CoshSpec64 c.run 0)
    (name sn cn : String) : SinhcSpec64 (shdFn name sn cn s c).run 3 := by
  have eT : (0x3e50000000000000#64).toNat = 0x3e50000000000000 := rfl
  have eW : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
  have eO : (0x408668687662925c#64).toNat = 0x408668687662925c := rfl
  rw [shdFn_run]
  refine ⟨fun x hx hl => ?_, fun x hx h0 => ?_, shellF_inf.1, shellF_inf.2, fun x hx hl => ?_,
    fun x hx => shellF_nan hx⟩
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
    · rw [shellF_small hx (by rw [eT]; exact h)]
      have h1 := (word_cmp hx (c := 0x3e50000000000000) (by norm_num)).1 h
      rw [eW] at h1
      exact small_spec h1
    · rw [shellF_fin hx (by rw [eT]; exact h)]
      have h1 := word_ge hx (c := 0x3e50000000000000) (by norm_num) h
      rw [eW] at h1
      have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408668687662925c := by
        by_contra hw
        have h2 := ovf_ge hx hw
        exact absurd hl (not_lt.2 h2)
      have h2 := le_of_lt_word hx hw
      unfold shdKF
      rw [ite_eq_left (by rw [word64_abs_toNat, eO]; exact hw)]
      obtain ⟨fh, vh⟩ := half_spec hx h1
      have h3 := shd_core hs hc fh (by rw [vh]; linarith only [h1]) (by
        rw [vh]; norm_num at h2 ⊢; linarith only [h2])
      rw [vh, show 2 * (|val x| / 2) = |val x| by ring, sinhcR_abs] at h3
      exact h3
  · exact shellF_small hx (by rw [sp64_zero hx h0, eT]; norm_num)
  · have hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408668687662925c := by
      intro hw
      have h2 := le_of_lt_word hx hw
      by_cases hv0 : val x = 0
      · rw [hv0, sinhcR, ite_eq_left rfl] at hl
        exact absurd hl (not_le.2 (one_lt_pow₀ (by norm_num) (by norm_num)))
      have ha : 0 < |val x| := abs_pos.2 hv0
      have h3 := ovf_lo64 ha h2
      rw [← sinhcR_of_ne ha.ne', sinhcR_abs] at h3
      have hP : (0 : ℝ) < 2 ^ 1024 := by positivity
      generalize (2 : ℝ) ^ 1024 = P at *
      norm_num at h3
      linarith only [h3, hl, hP]
    rw [shellF_fin hx (by rw [eT]; omega)]
    unfold shdKF
    rw [ite_eq_right (by rw [word64_abs_toNat, eO]; exact hw)]
where
  ovf_ge {x : Binary64} (hx : Fin64 x)
      (hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408668687662925c) : 2 ^ 1024 ≤ sinhcR (val x) := by
    have h := word_ge hx (c := 0x408668687662925c) (by norm_num) hw
    rw [ovfW] at h
    have ha : 0 < |val x| := lt_of_lt_of_le (by norm_num) h
    rw [← sinhcR_abs, sinhcR_of_ne ha.ne']
    exact ovf_hi64 h
  le_of_lt_word {x : Binary64} (hx : Fin64 x)
      (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408668687662925c) :
      |val x| ≤ 6307247359693403 / 2 ^ 43 := by
    obtain ⟨h1, h2, -⟩ := word_cmp hx (c := 0x408668687662925b) (by norm_num)
    rw [ovfW'] at h1 h2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hw) with h | h
    · exact (h1 h).le
    · exact (h2 h).le
  half_spec {x : Binary64} (hx : Fin64 x) (h : 1 / 2 ^ 26 ≤ |val x|) :
      Fin64 (d64 (absW x).toNat * d64 0x3fe0000000000000) ∧
        val (d64 (absW x).toNat * d64 0x3fe0000000000000) = |val x| / 2 := by
    have hn := word_normal (le_trans (by norm_num) h)
    obtain ⟨fa, -, e1, e3⟩ := sp64_abs hx hn
    rw [← e3] at e1
    obtain ⟨fh, eh⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    push_cast at eh
    have fy : Fin64 (d64 (absW x).toNat * d64 0x3fe0000000000000) := mul_fin_max fa fh (by
      have h1 := abs_val_le_max fa
      rw [eh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h2 := abs_nonneg (val (d64 (absW x).toNat))
      linarith only [h1, h2])
    refine ⟨fy, ?_⟩
    rw [mul_exact fy ?_, e1, eh]
    · ring
    · rw [eh]
      have h2 : (2 : ℝ) ^ (-26 : ℤ) ≤ |val (d64 (absW x).toNat)| := by
        rw [e1, abs_abs]; exact le_trans (by norm_num) h
      obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fa
      have he' : -1074 ≤ e - 1 := by
        by_contra hc
        have h1 : e ≤ -1000 := by omega
        rw [hv, abs_mul, abs_of_pos (two_zpow_pos e)] at h2
        have h3 : |(m : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hm.le
        have h4 : (2 : ℝ) ^ e ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h1
        have h5 : |(m : ℝ)| * 2 ^ e ≤ 2 ^ 53 * 2 ^ (-1000 : ℤ) :=
          mul_le_mul h3 h4 (two_zpow_pos e).le (by norm_num)
        have h6 : (2 : ℝ) ^ 53 * 2 ^ (-1000 : ℤ) = 2 ^ (-947 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
        have h7 : (2 : ℝ) ^ (-947 : ℤ) < 2 ^ (-26 : ℤ) :=
          zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
        rw [h6] at h5
        linarith only [h2, h5, h7]
      exact ⟨m, e - 1, by rw [hv, zpow_sub_one₀ (by norm_num)]; ring, hm, he'⟩

end Mathri.Sinhc.F64
