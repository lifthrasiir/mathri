/-
The double-doubles of `t128·π` in the fast shells of the binary64 `sinpi`, `cospi` and `tanpi`: those of
`Mathri.Pi.F64.Red` and its variants without FMA at `t = 128·t128`, bit for bit (`ppDD128_specT`,
`ppnDD128_spec`, `ppn1DD128_spec`).
-/
module

public import Mathri.Pi.F64.FastRed
public import Mathri.Pi.F64.Fn
public import Mathri.Pi.F64.Red
public import Mathri.Pi.F64.Spec
public import Mathri.Pi.F64.CR.Fn
public import Mathri.Pi.F64.CR.Spec
public import Mathri.Pi.F64.CR.NoFma
public import Mathri.Pi.F64.NoFma
public import Mathri.Pi.F64.NoFma.Red
public import Mathri.Pi.F64.NoFma.Short
public import Mathri.Pi.F64.IN.Fn
public import Mathri.Pi.F64.IN.Spec
public import Mathri.Pi.F64.IN.NoFma
import Mathri.Real.PiBounds
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Cos Mathri.F64 Mathri.NoFma Mathri.TMD FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Scaling bridge: `t128` with `(wPI, wPI2)` equals `t = 128·t128` with `(wP1, wP2)` -/

/-- Multiply `t128` (`|t128| ≤ 1/256`) by `128`: exact, same value as `128 * val t128`. -/
private theorem mul128_exact {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256) :
    Fin64 (t128 * ExecFloat.Binary.ofNatBits w128d) ∧
      val (t128 * ExecFloat.Binary.ofNatBits w128d) = 128 * val t128 := by
  obtain ⟨-, -, ⟨h128f, h128v⟩, -⟩ := ppConsts
  push_cast at h128v
  have hg : OnGrid (val t128 * 128) := by
    obtain ⟨m, e, hm, hmlt, he⟩ := onGrid_val ht
    refine ⟨m, e + 7, ?_, hmlt, by omega⟩
    rw [hm, zpow_add₀ (by norm_num)]; norm_num; ring
  have hf : Fin64 (t128 * ExecFloat.Binary.ofNatBits w128d) := mul_fin ht h128f (by
    refine fin_le ?_; rw [h128v, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)]; linarith only [hb])
  have hv : val (t128 * ExecFloat.Binary.ofNatBits w128d) = 128 * val t128 := by
    rw [mul_exact hf (by rw [h128v]; exact hg), h128v]; ring
  exact ⟨hf, hv⟩

/-- **FMA double-double `ppDD128` equals `ppDD` on `128·t128`.** -/
theorem ppDD128_specT {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppDD128 t128).1 ∧ Fin64 (ppDD128 t128).2 ∧ |val (ppDD128 t128).1| ≤ 1 / 80 ∧
      |val (ppDD128 t128).2| ≤ 1 / 2 ^ 51 * |val (ppDD128 t128).1| + 1 / 2 ^ 84 ∧
      (val (ppDD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppDD128 t128).1|) ∧
      |val (ppDD128 t128).1 + val (ppDD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 102 * |val t128 * Real.pi| + 1 / 2 ^ 135 := by
  obtain ⟨ft, vt⟩ := mul128_exact ht hb
  set t := t128 * ExecFloat.Binary.ofNatBits w128d
  have htb : |val t| ≤ 1 / 2 := by rw [vt, abs_mul, abs_of_pos (by norm_num)]; linarith only [hb]
  have htz : ∃ z : ℤ, val t = z * 2 ^ (-105 : ℤ) := by rw [vt]; exact hz
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := ppDD_specT ft htb htz
  obtain ⟨-, -, -, ⟨fP1, vP1⟩, ⟨fP2, vP2⟩, ⟨fPI, vPI⟩⟩ := ppConsts
  obtain ⟨-, ⟨fPI2, vPI2⟩⟩ := ppFastConsts
  push_cast at vP1 vP2 vPI vPI2
  have hprod1 : val t128 * val (ExecFloat.Binary.ofNatBits wPI : Binary64) =
      val t * val (ExecFloat.Binary.ofNatBits wP1 : Binary64) := by rw [vt, vPI, vP1]; ring
  have hprod2 : val t128 * val (ExecFloat.Binary.ofNatBits wPI2 : Binary64) =
      val t * val (ExecFloat.Binary.ofNatBits wP2 : Binary64) := by rw [vt, vPI2, vP2]; ring
  have hrh_fin : Fin64 (ppRH128 t128) := mul_fin ht fPI (by
    refine fin_le ?_; rw [hprod1, vP1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)]
    linarith only [htb])
  have hrh_val : val (ppRH128 t128) = val (ppRH t) := by
    have f1 : Fin64 (ppRH t) := frh
    rw [show ppRH128 t128 = t128 * ExecFloat.Binary.ofNatBits wPI from rfl, mul_val hrh_fin,
      hprod1, show ppRH t = t * ExecFloat.Binary.ofNatBits wP1 from rfl, mul_val f1]
  have hh' : |val (ppRH t)| ≤ 1 / 80 := hh
  -- `fma(t128, wPI, -ppRH128 t128)` has same value as `fma(t, wP1, -ppRH t)`
  have hfn1 : Fin64 (-ppRH128 t128) := neg_fin hrh_fin
  have hfn2 : Fin64 (-ppRH t) := neg_fin frh
  have hvn1 : val (-ppRH128 t128) = val (-ppRH t) := by rw [val_neg hrh_fin, val_neg frh, hrh_val]
  have hf1_a : Fin64 (ExecFloat.Binary.fma t128 (ExecFloat.Binary.ofNatBits wPI) (-ppRH128 t128)) :=
    fma_fin ht fPI hfn1 (by
      rw [hprod1, hvn1, val_neg frh, vP1]
      refine fin_le ?_; have := abs_add_le (val t * (7074237752028440 / 2 ^ 58)) (-val (ppRH t))
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)] at this
      linarith only [this, htb, hh'])
  have hf1_b : Fin64 (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP1) (-ppRH t)) :=
    fma_fin ft fP1 hfn2 (by
      rw [val_neg frh, vP1]
      refine fin_le ?_; have := abs_add_le (val t * (7074237752028440 / 2 ^ 58)) (-val (ppRH t))
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)] at this
      linarith only [this, htb, hh'])
  have hv1 : val (ExecFloat.Binary.fma t128 (ExecFloat.Binary.ofNatBits wPI) (-ppRH128 t128)) =
      val (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP1) (-ppRH t)) := by
    rw [fma_val hf1_a, fma_val hf1_b, hprod1, hvn1]
  have hrl_fin : Fin64 (ppRL128 t128) := fma_fin ht fPI2 hf1_a (by
    rw [hprod2, hv1]
    refine fin_le ?_
    have h1 : |val t * val (ExecFloat.Binary.ofNatBits wP2 : Binary64)| ≤ 1 := by
      rw [vP2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 2 ^ 112)]; linarith only [htb]
    have h2 : |val (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP1) (-ppRH t))| ≤ 1 := by
      rw [fma_val hf1_b, val_neg frh, vP1]
      have := rn_abs (val t * (7074237752028440 / 2 ^ 58) + -val (ppRH t))
      have h3 := abs_add_le (val t * (7074237752028440 / 2 ^ 58)) (-val (ppRH t))
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)] at h3
      linarith only [this, h3, htb, hh']
    have := abs_add_le (val t * val (ExecFloat.Binary.ofNatBits wP2 : Binary64))
      (val (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP1) (-ppRH t)))
    linarith only [this, h1, h2])
  have hrl_val : val (ppRL128 t128) = val (ppRL t) := by
    rw [show ppRL128 t128 = ExecFloat.Binary.fma t128 (ExecFloat.Binary.ofNatBits wPI2)
      (ExecFloat.Binary.fma t128 (ExecFloat.Binary.ofNatBits wPI) (-ppRH128 t128)) from rfl,
      fma_val hrl_fin, hprod2, hv1,
      show ppRL t = ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP2)
        (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wP1) (-ppRH t)) from rfl,
      fma_val frl]
  have hpi_eq : val t * Real.pi / 128 = val t128 * Real.pi := by rw [vt]; ring
  rw [hpi_eq] at hred
  refine ⟨hrh_fin, hrl_fin, ?_, ?_, ?_, ?_⟩
  · change |val (ppRH128 t128)| ≤ 1 / 80; rw [hrh_val]; exact hh
  · change |val (ppRL128 t128)| ≤ 1 / 2 ^ 51 * |val (ppRH128 t128)| + 1 / 2 ^ 84
    rw [hrh_val, hrl_val]; exact hl
  · change val (ppRH128 t128) = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppRH128 t128)|; rw [hrh_val]; exact hrh0
  · change |val (ppRH128 t128) + val (ppRL128 t128) - val t128 * Real.pi| ≤ _
    rw [hrh_val, hrl_val]; exact hred

/-- `ppDD128_specT` with the absolute parts the other kernels take. -/
theorem ppDD128_spec {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppDD128 t128).1 ∧ Fin64 (ppDD128 t128).2 ∧ |val (ppDD128 t128).1| ≤ 1 / 80 ∧
      |val (ppDD128 t128).2| ≤ 1 / 2 ^ 51 * |val (ppDD128 t128).1| + 1 / 2 ^ 76 ∧
      (val (ppDD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppDD128 t128).1|) ∧
      |val (ppDD128 t128).1 + val (ppDD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 102 * |val t128 * Real.pi| + 1 / 2 ^ 128 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ppDD128_specT ht hb hz
  exact ⟨h1, h2, h3, h4.trans (add_le_add le_rfl (by norm_num)), h5,
    h6.trans (add_le_add le_rfl (by norm_num))⟩

/-- **Short NoFma `ppn1DD128` equals `ppn1DD` on `128·t128`.** -/
theorem ppn1DD128_spec {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppn1DD128 t128).1 ∧ Fin64 (ppn1DD128 t128).2 ∧ |val (ppn1DD128 t128).1| ≤ 1 / 80 ∧
      |val (ppn1DD128 t128).2| ≤ 1 / 2 ^ 51 * |val (ppn1DD128 t128).1| + 1 / 2 ^ 76 ∧
      (val (ppn1DD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppn1DD128 t128).1|) ∧
      |val (ppn1DD128 t128).1 + val (ppn1DD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 52 * |val t128 * Real.pi| + 1 / 2 ^ 200 := by
  obtain ⟨ft, vt⟩ := mul128_exact ht hb
  set t := t128 * ExecFloat.Binary.ofNatBits w128d
  have htb : |val t| ≤ 1 / 2 := by rw [vt, abs_mul, abs_of_pos (by norm_num)]; linarith only [hb]
  have htz : ∃ z : ℤ, val t = z * 2 ^ (-105 : ℤ) := by rw [vt]; exact hz
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := ppn1DD_spec ft htb htz
  obtain ⟨-, -, -, ⟨fP1, vP1⟩, -, ⟨fPI, vPI⟩⟩ := ppConsts
  push_cast at vP1 vPI
  have hprod1 : val t128 * val (ExecFloat.Binary.ofNatBits wPI : Binary64) =
      val t * val (ExecFloat.Binary.ofNatBits wP1 : Binary64) := by rw [vt, vPI, vP1]; ring
  have hrh_fin : Fin64 (ppn1DD128 t128).1 := mul_fin ht fPI (by
    refine fin_le ?_; rw [hprod1, vP1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)]
    linarith only [htb])
  have hrh_val : val (ppn1DD128 t128).1 = val (ppn1DD t).1 := by
    rw [show (ppn1DD128 t128).1 = t128 * ExecFloat.Binary.ofNatBits wPI from rfl, mul_val hrh_fin,
      hprod1, show (ppn1DD t).1 = t * ExecFloat.Binary.ofNatBits wP1 from rfl, mul_val frh]
  have hpi_eq : val t * Real.pi / 128 = val t128 * Real.pi := by rw [vt]; ring
  rw [hpi_eq] at hred
  refine ⟨hrh_fin, frl, ?_, ?_, ?_, ?_⟩
  · rw [hrh_val]; exact hh
  · change |val (ppn1DD t).2| ≤ 1 / 2 ^ 51 * |val (ppn1DD128 t128).1| + 1 / 2 ^ 76
    rw [hrh_val]; exact hl
  · rw [hrh_val]; exact hrh0
  · change |val (ppn1DD128 t128).1 + val (ppn1DD t).2 - val t128 * Real.pi| ≤ _
    rw [hrh_val]; exact hred

/-- Clearing the low 26 bits of a normal `t128` (`|t128| ≥ 2^-112`) commutes with `* 128`. -/
private theorem hi_mul128 {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    let t := t128 * ExecFloat.Binary.ofNatBits w128d
    Fin64 (hi t128 26) ∧ Fin64 (hi t 26) ∧ val (hi t 26) = 128 * val (hi t128 26) := by
  intro t
  obtain ⟨ft, vt⟩ := mul128_exact ht hb
  by_cases h0 : val t128 = 0
  · have ht0 : val t = 0 := by rw [vt, h0, mul_zero]
    obtain ⟨f1, -, -, -, h1⟩ := hi_spec ht (Or.inl h0) 26 ⟨by norm_num, by norm_num⟩
    obtain ⟨f2, -, -, -, h2⟩ := hi_spec ft (Or.inl ht0) 26 ⟨by norm_num, by norm_num⟩
    rw [h0, abs_zero] at h1; rw [ht0, abs_zero] at h2
    exact ⟨f1, f2, by rw [abs_nonpos_iff.1 h1, abs_nonpos_iff.1 h2, mul_zero]⟩
  · obtain ⟨z, hz⟩ := hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact h0 hz
    have hlo128 : (1 : ℝ) / 2 ^ 112 ≤ |val t128| := by
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      have : |128 * val t128| = |(z : ℝ)| * 2 ^ (-105 : ℤ) := by
        rw [hz, abs_mul, abs_of_pos (two_zpow_pos _)]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128),
        show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num] at this
      linarith only [this, h1]
    have hlo_t : (1 : ℝ) / 2 ^ 105 ≤ |val t| := by
      rw [vt, abs_mul, abs_of_pos (by norm_num)]; linarith only [hlo128]
    obtain ⟨f1, -, -, -, -⟩ := hi_spec ht (Or.inr (hlo128.trans' (by norm_num))) 26 ⟨by norm_num, by norm_num⟩
    obtain ⟨f2, -, -, -, -⟩ := hi_spec ft (Or.inr (hlo_t.trans' (by norm_num))) 26 ⟨by norm_num, by norm_num⟩
    -- Compare the words of `t128` and `t`: same sign, same mantissa, exponent differs by 7!
    have he1 : ExecFloat.Binary.toNatBits t128 / 2 ^ 52 % 2048 ≠ 0 := by
      intro he; have hs := val_of_word_sub t128 he
      have hf : ((ExecFloat.Binary.toNatBits t128 % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 := by
        exact_mod_cast Nat.mod_lt _ (by norm_num)
      have : |val t128| < 1 / 2 ^ 112 := by
        rw [hs, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
        have hsg : |(if ExecFloat.Binary.toNatBits t128 / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
          split_ifs <;> simp
        rw [hsg, one_mul, abs_of_nonneg (by positivity)]
        calc ((ExecFloat.Binary.toNatBits t128 % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ)
            ≤ 2 ^ 52 * 2 ^ (-1074 : ℤ) := mul_le_mul_of_nonneg_right hf.le (by positivity)
          _ < 1 / 2 ^ 112 := by norm_num
      linarith only [this, hlo128]
    set w1 := ExecFloat.Binary.toNatBits t128
    set S := w1 / 2 ^ 63
    set E := w1 / 2 ^ 52 % 2048
    set F := w1 % 2 ^ 52
    have hv1 : val t128 = (if S = 1 then -1 else 1) * ((2 ^ 52 + F : ℕ) : ℝ) *
        (2 : ℝ) ^ ((E : ℤ) - 1075) := val_of_word t128 ht he1
    have hw1 : w1 < 2 ^ 64 := toNatBits_lt64 t128
    have hE_hi : E ≤ 1020 := by
      by_contra hc; push Not at hc
      have hF0 : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + F : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ^ 52 ≤ 2 ^ 52 + F)
      have h2e : (2 : ℝ) ^ (-54 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have : (1 : ℝ) / 4 ≤ |val t128| := by
        rw [hv1, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
        have hsg : |(if S = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
        rw [hsg, one_mul, abs_of_nonneg (by positivity)]
        calc (1 : ℝ) / 4 = 2 ^ 52 * 2 ^ (-54 : ℤ) := by norm_num
          _ ≤ _ := mul_le_mul hF0 h2e (by positivity) (by positivity)
      linarith only [this, hb]
    have hw2_eq : ExecFloat.Binary.toNatBits t = w1 + 7 * 2 ^ 52 := by
      have hlt : w1 + 7 * 2 ^ 52 < 2 ^ 64 := by
        have : w1 = S * 2 ^ 63 + E * 2 ^ 52 + F := by omega
        have : S ≤ 1 := by omega
        have : F < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
        omega
      set b : Binary64 := ExecFloat.Binary.ofNatBits (w1 + 7 * 2 ^ 52)
      have hbw : ExecFloat.Binary.toNatBits b = w1 + 7 * 2 ^ 52 :=
        ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ hlt
      have fb : Fin64 b := fin_ofNatBits _ hlt (by omega)
      have vb : val b = 128 * val t128 := by
        have hv := val_of_word b fb (by rw [hbw]; omega)
        rw [hbw] at hv
        have hS : (w1 + 7 * 2 ^ 52) / 2 ^ 63 = S := by omega
        have hE : (w1 + 7 * 2 ^ 52) / 2 ^ 52 % 2048 = E + 7 := by omega
        have hF : (w1 + 7 * 2 ^ 52) % 2 ^ 52 = F := by omega
        rw [hS, hE, hF] at hv
        rw [hv, hv1]
        have hpow : (2 : ℝ) ^ (((E + 7 : ℕ) : ℤ) - 1075) = 128 * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
          rw [show ((E + 7 : ℕ) : ℤ) - 1075 = ((E : ℤ) - 1075) + 7 by push_cast; ring,
            zpow_add₀ (by norm_num)]; norm_num; ring
        rw [hpow]; ring
      have htb_eq := toNatBits_eq_of_val_eq_normal ft fb (by rw [hbw]; omega) (by rw [vt, vb])
      rw [htb_eq, hbw]
    -- Now `hiWord t 26 = hiWord t128 26 + 7 * 2^52`, hence `val (hi t 26) = 128 * val (hi t128 26)`!
    have hhi1_eq := hiWord_eq t128 26 (by norm_num)
    have hhi2_eq := hiWord_eq t 26 (by norm_num)
    rw [hw2_eq] at hhi2_eq
    have hhi_w : hiWord t 26 = hiWord t128 26 + 7 * 2 ^ 52 := by
      rw [hhi2_eq, hhi1_eq]; change w1 + 7 * 2 ^ 52 - (w1 + 7 * 2 ^ 52) % 2 ^ 26 = w1 - w1 % 2 ^ 26 + 7 * 2 ^ 52
      omega
    have he_hi1 : hiWord t128 26 / 2 ^ 52 % 2048 = E := by rw [hhi1_eq]; omega
    have he_hi2 : hiWord t 26 / 2 ^ 52 % 2048 = E + 7 := by rw [hhi_w, hhi1_eq]; omega
    have hS_hi1 : hiWord t128 26 / 2 ^ 63 = S := by rw [hhi1_eq]; omega
    have hS_hi2 : hiWord t 26 / 2 ^ 63 = S := by rw [hhi_w, hhi1_eq]; omega
    have hF_hi : hiWord t 26 % 2 ^ 52 = hiWord t128 26 % 2 ^ 52 := by rw [hhi_w, hhi1_eq]; omega
    have h1w : ExecFloat.Binary.toNatBits (hi t128 26) = hiWord t128 26 := by
      unfold hi; exact toNatBits_ofNatBits64 _ (by rw [hhi1_eq]; omega)
    have h2w : ExecFloat.Binary.toNatBits (hi t 26) = hiWord t 26 := by
      unfold hi; exact toNatBits_ofNatBits64 _ (by rw [hhi_w, hhi1_eq]; omega)
    refine ⟨f1, f2, ?_⟩
    rw [val_of_word (hi t 26) f2 (by rw [h2w, he_hi2]; omega),
      val_of_word (hi t128 26) f1 (by rw [h1w, he_hi1]; omega),
      h2w, h1w, hS_hi2, hS_hi1, he_hi2, he_hi1, hF_hi]
    have hpow : (2 : ℝ) ^ (((E + 7 : ℕ) : ℤ) - 1075) = 128 * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
      rw [show ((E + 7 : ℕ) : ℤ) - 1075 = ((E : ℤ) - 1075) + 7 by push_cast; ring,
        zpow_add₀ (by norm_num)]; norm_num; ring
    rw [hpow]
    generalize (if S = 1 then (-1 : ℝ) else 1) = sg
    generalize ((2 ^ 52 + hiWord t128 26 % 2 ^ 52 : ℕ) : ℝ) = mf
    generalize (2 : ℝ) ^ ((E : ℤ) - 1075) = pe
    ring

/-- **NoFma double-double `ppnDD128` equals `ppnDD` on `128·t128`.** -/
theorem ppnDD128_spec {t128 : Binary64} (ht : Fin64 t128) (hb : |val t128| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppnDD128 t128).1 ∧ Fin64 (ppnDD128 t128).2 ∧ |val (ppnDD128 t128).1| ≤ 1 / 80 ∧
      |val (ppnDD128 t128).2| ≤ 1 / 2 ^ 51 * |val (ppnDD128 t128).1| + 1 / 2 ^ 76 ∧
      (val (ppnDD128 t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppnDD128 t128).1|) ∧
      |val (ppnDD128 t128).1 + val (ppnDD128 t128).2 - val t128 * Real.pi| ≤
        1 / 2 ^ 71 * |val t128 * Real.pi| + 1 / 2 ^ 180 := by
  obtain ⟨ft, vt⟩ := mul128_exact ht hb
  set t := t128 * ExecFloat.Binary.ofNatBits w128d
  have htb : |val t| ≤ 1 / 2 := by rw [vt, abs_mul, abs_of_pos (by norm_num)]; linarith only [hb]
  have htz : ∃ z : ℤ, val t = z * 2 ^ (-105 : ℤ) := by rw [vt]; exact hz
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := ppnDD_ok ft htb htz
  obtain ⟨-, -, -, ⟨fP1, vP1⟩, ⟨fP2, vP2⟩, ⟨fPI, vPI⟩⟩ := ppConsts
  obtain ⟨-, ⟨fPI2, vPI2⟩⟩ := ppFastConsts
  push_cast at vP1 vP2 vPI vPI2
  obtain ⟨fht1, fht2, vht⟩ := hi_mul128 ht hb hz
  set P1 : Binary64 := ExecFloat.Binary.ofNatBits wP1
  set PI : Binary64 := ExecFloat.Binary.ofNatBits wPI
  have hwa : hiWord PI 27 = 0x400921fb50000000 := by
    rw [hiWord_eq PI 27 (by norm_num), toNatBits_ofNatBits64 wPI (by norm_num [wPI])]; norm_num [wPI]
  have hwb : hiWord P1 27 = 0x3f9921fb50000000 := by
    rw [hiWord_eq P1 27 (by norm_num), toNatBits_ofNatBits64 wP1 (by norm_num [wP1])]; norm_num [wP1]
  set hiPI := hi PI 27
  set hiP1 := hi P1 27
  set ht1 := hi t128 26
  set ht2 := hi t 26
  have hhiP : Fin64 hiPI ∧ Fin64 hiP1 ∧ val hiPI = 128 * val hiP1 := by
    obtain ⟨fa, va⟩ := of_decodes (w := 0x400921fb50000000) (q := 52707178 / 2 ^ 24) (by decide +kernel)
    obtain ⟨fb, vb⟩ := of_decodes (w := 0x3f9921fb50000000) (q := 52707178 / 2 ^ 31) (by decide +kernel)
    have ha : hiPI = ExecFloat.Binary.ofNatBits 0x400921fb50000000 := by dsimp [hiPI, hi]; rw [hwa]
    have hb' : hiP1 = ExecFloat.Binary.ofNatBits 0x3f9921fb50000000 := by dsimp [hiP1, hi]; rw [hwb]
    rw [ha, hb']; refine ⟨fa, fb, ?_⟩; rw [va, vb]; push_cast; ring
  have hval_hiP1 : val hiP1 = (52707178 / 2 ^ 31 : ℝ) := by
    obtain ⟨-, vb⟩ := of_decodes (w := 0x3f9921fb50000000) (q := 52707178 / 2 ^ 31) (by decide +kernel)
    have hb' : hiP1 = ExecFloat.Binary.ofNatBits 0x3f9921fb50000000 := by dsimp [hiP1, hi]; rw [hwb]
    rw [hb', vb]; push_cast; rfl
  have hval_hiPI : val hiPI = (52707178 / 2 ^ 24 : ℝ) := by
    rw [hhiP.2.2, hval_hiP1]; ring
  set loPI := PI - hiPI
  set loP1 := P1 - hiP1
  have hloP : Fin64 loPI ∧ Fin64 loP1 ∧ val loPI = 128 * val loP1 := by
    have h1 : Fin64 loPI := sub_fin fPI hhiP.1 (by
      rw [vPI, hval_hiPI]; exact fin_le (by norm_num))
    have h2 : Fin64 loP1 := sub_fin fP1 hhiP.2.1 (by
      rw [vP1, hval_hiP1]; exact fin_le (by norm_num))
    have e : val PI - val hiPI = 128 * (val P1 - val hiP1) := by
      rw [vPI, vP1, hhiP.2.2]; ring
    have h1_ex : val loPI = val PI - val hiPI := by
      have : val PI - val hiPI = (7074237752028440 - 52707178 * 2 ^ 27 : ℤ) * 2 ^ (-51 : ℤ) := by
        rw [vPI, hval_hiPI]; push_cast; norm_num
      exact sub_exact h1 (this ▸ onGrid_of_int _ (-51) (by norm_num) (by norm_num))
    have h2_ex : val loP1 = val P1 - val hiP1 := by
      have : val P1 - val hiP1 = (7074237752028440 - 52707178 * 2 ^ 27 : ℤ) * 2 ^ (-58 : ℤ) := by
        rw [vP1, hval_hiP1]; push_cast; norm_num
      exact sub_exact h2 (this ▸ onGrid_of_int _ (-58) (by norm_num) (by norm_num))
    exact ⟨h1, h2, by rw [h1_ex, h2_ex, e]⟩
  have ht128_norm : val t128 = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val t128| := by
    by_cases h0 : val t128 = 0
    · exact Or.inl h0
    · right; obtain ⟨z, hz⟩ := hz
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact h0 hz
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      have h2 : |128 * val t128| = |(z : ℝ)| * 2 ^ (-105 : ℤ) := by
        rw [hz, abs_mul, abs_of_pos (two_zpow_pos _)]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128),
        show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num] at h2
      have h3 : (1 : ℝ) / 2 ^ 112 ≤ |val t128| := by linarith only [h2, h1]
      exact le_trans (by norm_num) h3
  have ht_norm : val t = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val t| := by
    rcases ht128_norm with h0 | h1
    · exact Or.inl (by rw [vt, h0, mul_zero])
    · right; rw [vt, abs_mul, abs_of_pos (by norm_num)]; linarith only [h1, two_zpow_pos (-1022)]
  -- Compare each intermediate step of `ppnDD128 t128` against `ppnDD t`
  have hht_bd : |val ht1| ≤ 1 := by
    obtain ⟨-, -, -, -, h⟩ := hi_spec ht ht128_norm 26 ⟨by norm_num, by norm_num⟩
    linarith only [h, hb]
  have hhiP_bd : |val hiPI| ≤ 4 := by rw [hval_hiPI]; norm_num
  have hloP_bd : |val loPI| ≤ 1 := by
    have := hloP.2.2
    have h2 : |val loP1| ≤ 1 / 128 := by
      rw [sub_val hloP.2.1, vP1, hval_hiP1]
      have := rn_abs (7074237752028440 / 2 ^ 58 - 52707178 / 2 ^ 31)
      linarith only [this]
    rw [this, abs_mul, abs_of_pos (by norm_num)]; linarith only [h2]
  -- `p`
  set p1 := hiPI * ht1
  set p2 := hiP1 * ht2
  have fp1 : Fin64 p1 := mul_fin hhiP.1 fht1 (fin_le (by
    rw [abs_mul]; exact (mul_le_mul hhiP_bd hht_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have fp2 : Fin64 p2 := mul_fin hhiP.2.1 fht2 (fin_le (by
    rw [vht, show val hiP1 * (128 * val ht1) = val hiPI * val ht1 by rw [hhiP.2.2]; ring, abs_mul]
    exact (mul_le_mul hhiP_bd hht_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have vp : val p1 = val p2 := by
    rw [mul_val fp1, mul_val fp2, hhiP.2.2, vht]
    exact congrArg (Model.roundAt fmt) (by ring)
  -- `d1 = t128 - ht1`, `d2 = t - ht2`
  set d1 := t128 - ht1
  set d2 := t - ht2
  have fd1 : Fin64 d1 := sub_fin ht fht1 (fin_le (by
    have := abs_sub (val t128) (val ht1); linarith only [this, hb, hht_bd]))
  have fd2 : Fin64 d2 := sub_fin ft fht2 (fin_le (by
    have := abs_sub (val t) (val ht2)
    have h2 : |val ht2| ≤ 128 := by rw [vht, abs_mul, abs_of_pos (by norm_num)]; linarith only [hht_bd]
    linarith only [this, htb, h2]))
  have vd : val d2 = 128 * val d1 := by
    have he1 : val d1 = val t128 - val ht1 :=
      sub_exact fd1 (hi_spec ht ht128_norm 26 ⟨by norm_num, by norm_num⟩).2.2.1
    have he2 : val d2 = val t - val ht2 :=
      sub_exact fd2 (hi_spec ft ht_norm 26 ⟨by norm_num, by norm_num⟩).2.2.1
    rw [he1, he2, vt, vht]; ring
  have hd1_bd : |val d1| ≤ 2 := by
    rw [sub_val fd1]; have := rn_abs (val t128 - val ht1)
    have h2 := abs_sub (val t128) (val ht1); linarith only [this, h2, hb, hht_bd]
  set A1 := hiPI * d1; set A2 := hiP1 * d2
  have fA1 : Fin64 A1 := mul_fin hhiP.1 fd1 (fin_le (by
    rw [abs_mul]; exact (mul_le_mul hhiP_bd hd1_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have fA2 : Fin64 A2 := mul_fin hhiP.2.1 fd2 (fin_le (by
    rw [vd, show val hiP1 * (128 * val d1) = val hiPI * val d1 by rw [hhiP.2.2]; ring, abs_mul]
    exact (mul_le_mul hhiP_bd hd1_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have vA : val A1 = val A2 := by
    rw [mul_val fA1, mul_val fA2, hhiP.2.2, vd]
    exact congrArg (Model.roundAt fmt) (by ring)
  set B1 := loPI * t128; set B2 := loP1 * t
  have fB1 : Fin64 B1 := mul_fin hloP.1 ht (fin_le (by
    rw [abs_mul]; exact (mul_le_mul hloP_bd hb (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have fB2 : Fin64 B2 := mul_fin hloP.2.1 ft (fin_le (by
    rw [vt, show val loP1 * (128 * val t128) = val loPI * val t128 by rw [hloP.2.2]; ring, abs_mul]
    exact (mul_le_mul hloP_bd hb (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have vB : val B1 = val B2 := by
    rw [mul_val fB1, mul_val fB2, hloP.2.2, vt]
    exact congrArg (Model.roundAt fmt) (by ring)
  have fA1_bd : |val A1| ≤ 10 := by
    rw [mul_val fA1]; have := rn_abs (val hiPI * val d1)
    have h2 : |val hiPI * val d1| ≤ 8 := by
      rw [abs_mul]; exact (mul_le_mul hhiP_bd hd1_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith only [this, h2]
  have fB1_bd : |val B1| ≤ 1 := by
    rw [mul_val fB1]; have := rn_abs (val loPI * val t128)
    have h2 : |val loPI * val t128| ≤ 1 / 256 := by
      rw [abs_mul]; linarith only [mul_le_mul hloP_bd hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
    linarith only [this, h2]
  set AB1 := A1 + B1; set AB2 := A2 + B2
  have fAB1 : Fin64 AB1 := add_fin fA1 fB1 (fin_le (by have := abs_add_le (val A1) (val B1); linarith only [this, fA1_bd, fB1_bd]))
  have fAB2 : Fin64 AB2 := add_fin fA2 fB2 (fin_le (by rw [← vA, ← vB]; have := abs_add_le (val A1) (val B1); linarith only [this, fA1_bd, fB1_bd]))
  have vAB : val AB1 = val AB2 := by rw [add_val fAB1, add_val fAB2, vA, vB]
  set C1 := t128 * ExecFloat.Binary.ofNatBits wPI2; set C2 := t * ExecFloat.Binary.ofNatBits wP2
  have fC1 : Fin64 C1 := mul_fin ht fPI2 (fin_le (by
    rw [vPI2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 2 ^ 105)]; linarith only [hb]))
  have fC2 : Fin64 C2 := mul_fin ft fP2 (fin_le (by
    rw [vP2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 2 ^ 112)]; linarith only [htb]))
  have vC : val C1 = val C2 := by
    rw [mul_val fC1, mul_val fC2, vt, vPI2, vP2]
    exact congrArg (Model.roundAt fmt) (by ring)
  have fAB1_bd : |val AB1| ≤ 12 := by
    rw [add_val fAB1]; have := rn_abs (val A1 + val B1); have h2 := abs_add_le (val A1) (val B1); linarith only [this, h2, fA1_bd, fB1_bd]
  have fC1_bd : |val C1| ≤ 1 := by
    rw [mul_val fC1, vPI2]; have := rn_abs (val t128 * (4967757600021511 / 2 ^ 105))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 2 ^ 105)] at this; linarith only [this, hb]
  set l1 := AB1 + C1; set l2 := AB2 + C2
  have fl1 : Fin64 l1 := add_fin fAB1 fC1 (fin_le (by have := abs_add_le (val AB1) (val C1); linarith only [this, fAB1_bd, fC1_bd]))
  have fl2 : Fin64 l2 := add_fin fAB2 fC2 (fin_le (by rw [← vAB, ← vC]; have := abs_add_le (val AB1) (val C1); linarith only [this, fAB1_bd, fC1_bd]))
  have vl : val l1 = val l2 := by rw [add_val fl1, add_val fl2, vAB, vC]
  have fp1_bd : |val p1| ≤ 5 := by
    rw [mul_val fp1]; have := rn_abs (val hiPI * val ht1)
    have h2 : |val hiPI * val ht1| ≤ 4 := by
      rw [abs_mul]; exact (mul_le_mul hhiP_bd hht_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith only [this, h2]
  have fl1_bd : |val l1| ≤ 14 := by
    rw [add_val fl1]; have := rn_abs (val AB1 + val C1); have h2 := abs_add_le (val AB1) (val C1); linarith only [this, h2, fAB1_bd, fC1_bd]
  have frh1 : Fin64 (p1 + l1) := add_fin fp1 fl1 (fin_le (by have := abs_add_le (val p1) (val l1); linarith only [this, fp1_bd, fl1_bd]))
  have vrh : val (p1 + l1) = val (p2 + l2) := by
    have frh2 : Fin64 (p2 + l2) := frh
    rw [add_val frh1, add_val frh2, vp, vl]
  have hh' : |val (p2 + l2)| ≤ 1 / 80 := hh
  have fsub1 : Fin64 (p1 - (p1 + l1)) := sub_fin fp1 frh1 (fin_le (by
    rw [vrh]; have := abs_sub (val p1) (val (p2 + l2)); linarith only [this, fp1_bd, hh']))
  have fsub2 : Fin64 (p2 - (p2 + l2)) := sub_fin fp2 frh (fin_le (by
    rw [← vp]; have := abs_sub (val p1) (val (p2 + l2)); linarith only [this, fp1_bd, hh']))
  have vsub : val (p1 - (p1 + l1)) = val (p2 - (p2 + l2)) := by
    rw [sub_val fsub1, sub_val fsub2, vp, vrh]
  have frl1 : Fin64 ((p1 - (p1 + l1)) + l1) := add_fin fsub1 fl1 (fin_le (by
    have h1 : |val (p1 - (p1 + l1))| ≤ 6 := by
      rw [sub_val fsub1, vrh]; have := rn_abs (val p1 - val (p2 + l2)); have h2 := abs_sub (val p1) (val (p2 + l2))
      linarith only [this, h2, fp1_bd, hh']
    have := abs_add_le (val (p1 - (p1 + l1))) (val l1); linarith only [this, h1, fl1_bd]))
  have vrl : val ((p1 - (p1 + l1)) + l1) = val ((p2 - (p2 + l2)) + l2) := by
    have frl2 : Fin64 ((p2 - (p2 + l2)) + l2) := frl
    rw [add_val frl1, add_val frl2, vsub, vl]
  have hpi_eq : val t * Real.pi / 128 = val t128 * Real.pi := by rw [vt]; ring
  rw [hpi_eq] at hred
  refine ⟨frh1, frl1, ?_, ?_, ?_, ?_⟩
  · change |val (p1 + l1)| ≤ 1 / 80; rw [vrh]; exact hh
  · change |val (p1 - (p1 + l1) + l1)| ≤ 1 / 2 ^ 51 * |val (p1 + l1)| + 1 / 2 ^ 76
    rw [vrh, vrl]; exact hl
  · change val (p1 + l1) = 0 ∨ 1 / 2 ^ 200 ≤ |val (p1 + l1)|; rw [vrh]; exact hrh0
  · change |val (p1 + l1) + val (p1 - (p1 + l1) + l1) - val t128 * Real.pi| ≤ _
    rw [vrh, vrl]; exact hred

/-- The low part of `t·π` is below `1.4·2^-53` of the high part. -/
theorem qp_rl {t : Binary64} (ht : Fin64 t) (hb : |val t| ≤ 1 / 256)
    (frh : Fin64 (ppRH128 t)) :
    |val (ppRL128 t)| ≤ 14 / 10 * (1 / 9007199254740992) * |val (ppRH128 t)| + 1 / 2 ^ 195 := by
  obtain ⟨-, -, -, -, -, ⟨fPI, vPI⟩⟩ := ppConsts
  obtain ⟨-, ⟨fPI2, vPI2⟩⟩ := ppFastConsts
  push_cast at vPI vPI2
  have bt : |val t| ≤ 1 := hb.trans (by norm_num)
  have bP : |val (ExecFloat.Binary.ofNatBits wPI : Binary64)| ≤ 4 := by rw [vPI]; norm_num [abs_le]
  have bP2 : |val (ExecFloat.Binary.ofNatBits wPI2 : Binary64)| ≤ 1 := by rw [vPI2]; norm_num [abs_le]
  obtain ⟨-, eh, bh⟩ := rn_mul ht fPI bt bP (by norm_num)
  have fn : Fin64 (-ppRH128 t) := neg_fin frh
  have bn : |val (-ppRH128 t)| ≤ 2 * (1 * 4) + 1 := by rw [val_neg frh, abs_neg]; exact bh
  obtain ⟨fe, ee, be⟩ := rn_fma ht fPI fn bt bP bn (by norm_num)
  obtain ⟨-, el, -⟩ := rn_fma ht fPI2 fe bt bP2 be (by norm_num)
  replace eh := weaken_η eh; replace ee := weaken_η ee; replace el := weaken_η el
  rw [val_neg frh] at ee
  change |val (ppRH128 t) - _| ≤ _ at eh
  change |val (ppRL128 t) - _| ≤ _ at el
  have h2 : |val t * val (ExecFloat.Binary.ofNatBits wPI2 : Binary64)| ≤
      36 / 100 * (1 / 9007199254740992) * |val t * val (ExecFloat.Binary.ofNatBits wPI : Binary64)| := by
    rw [abs_mul, abs_mul, vPI, vPI2]
    have h0 := abs_nonneg (val t)
    have c1 : |(4967757600021511 / 2 ^ 105 : ℝ)| ≤ 36 / 100 * (1 / 9007199254740992) * (3141 / 1000) := by
      norm_num [abs_le]
    have c2 : (3141 / 1000 : ℝ) ≤ |(7074237752028440 / 2 ^ 51 : ℝ)| := by
      rw [abs_of_pos (by norm_num)]; norm_num
    have := mul_le_mul_of_nonneg_left (c1.trans (mul_le_mul_of_nonneg_left c2 (by norm_num))) h0
    linarith only [this]
  generalize val t * val (ExecFloat.Binary.ofNatBits wPI : Binary64) = P at *
  generalize val t * val (ExecFloat.Binary.ofNatBits wPI2 : Binary64) = Q at *
  generalize val (ppRH128 t) = H at *
  generalize val (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wPI) (-ppRH128 t)) = e at *
  have hP : |P| ≤ |H| + (1 / 9007199254740992 * |P| + 1 / 2 ^ 200) := by
    have := abs_sub_abs_le_abs_sub P H; rw [abs_sub_comm] at this; linarith only [this, eh]
  have he0 : |P + -H| ≤ 1 / 9007199254740992 * |P| + 1 / 2 ^ 200 := by
    rw [← sub_eq_add_neg, abs_sub_comm]; exact eh
  have he : |e| ≤ (1 + 1 / 2 ^ 50) * (1 / 9007199254740992) * |P| + 1 / 2 ^ 198 := by
    have := abs_le_of_sub ee; linarith only [this, he0, abs_nonneg P]
  have hs := abs_add_le Q e
  have := abs_le_of_sub el
  linarith only [this, hs, he, h2, hP, abs_nonneg P, abs_nonneg H]

end Mathri.Pi
