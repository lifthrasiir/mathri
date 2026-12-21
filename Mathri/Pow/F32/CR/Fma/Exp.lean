/-
The exponential of `powf`'s core with FMA (`Mathri.Pow.pgE`): for `-151 ≤ t < 128`, `E` is within
`2^-50·2^t` of `2^t` (`pgE_spec`), against `3·2^-53` for the FMA-free `Mathri.Pow.pwE_spec`.

The reduction is that of `pwE` (`pw_red`): `s = t + SH`,
`r = t - (s - SH)`, exactly `t - k/64`. The core with FMA is within `2^-51·Q` of its real result
`Q = T[k mod 64]·2^⌊k/64⌋·(1 + P(r))` in every rounding mode (`Mathri.Exp2.e2CoreCPFma_spec`),
and `Q` within `2^-52·2^t` of `2^t` (`pgQ_acc`), from the table within `2^-53` and the polynomial
within `2^-53.9` of `2^r - 1`.
-/
module

public import Mathri.Pow.F32.CR.Fma.Fn
public import Mathri.Exp2.F32.Kernel
import Mathri.Pow.F32.Red
import Mathri.Exp2.F32.CR.CoreFma
import Mathri.Exp2.F32.CR.Err
import Mathri.Exp2.F32.Err
import Mathri.F64.Bits
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^r` is at least `99/100` on `|r| ≤ 1/128`. -/
private theorem two_rpow_ge' {r : ℝ} (hr : |r| ≤ 1 / 128) : 99 / 100 ≤ (2 : ℝ) ^ r := by
  obtain ⟨-, hL2⟩ := Mathri.Real.ln2_mem
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith only [hL2, this]
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Mathri.Real.two_rpow_eq]
  have h := Real.add_one_le_exp (r * Real.log 2)
  have : -(7 / 1280 : ℝ) ≤ r * Real.log 2 := by
    have := abs_le.1 hr
    nlinarith only [this.1, this.2, hL, hL0]
  linarith only [h, this]

/-- **The real result of the core against `2^x`**: for `|x - k/64| ≤ 1/128`,
`|Q - 2^x| ≤ 2^-52·2^x`. -/
theorem pgQ_acc {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5) {x : ℝ}
    {k : ℤ} (hr : |x - k / 64| ≤ 1 / 128) :
    |e2CPQ W c1 c2 c3 c4 c5 k (x - k / 64) - (2 : ℝ) ^ x| ≤ 1 / 2 ^ 52 * (2 : ℝ) ^ x := by
  set r := x - k / 64 with hrd
  set j := (k % 64).toNat with hjd
  have hj : j < 64 := by omega
  have hkj : (k : ℝ) = 64 * (k / 64 : ℤ) + j := by
    have : k = 64 * (k / 64) + (j : ℤ) := by rw [hjd]; omega
    exact_mod_cast this
  obtain ⟨-, htab⟩ := e2Tab_spec hI.tab
  obtain ⟨-, hT1, -, hTe⟩ := htab j hj
  have hT : e2TabV W j = val (ExecFloat.Binary.ofNatBits (W.T.getD j 0).toNat : Binary64) := rfl
  set T := e2TabV W j
  rw [← hT] at hT1 hTe
  set S := (2 : ℝ) ^ ((j : ℝ) / 64)
  set E := (2 : ℝ) ^ (k / 64 : ℤ)
  set G := (2 : ℝ) ^ r
  have hE0 : 0 < E := zpow_pos (by norm_num) _
  have hS0 : 0 < S := Mathri.Real.two_rpow_pos _
  have hG0 : 0 < G := Mathri.Real.two_rpow_pos _
  have hG1 : 99 / 100 ≤ G := two_rpow_ge' hr
  have hx : (2 : ℝ) ^ x = E * S * G := by
    have : x = (((k / 64 : ℤ) : ℝ) + (j : ℝ) / 64) + r := by rw [hrd, hkj]; ring
    rw [this, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]
  -- the polynomial
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hI.bnd
  have hra : |r| ≤ 1 / 127 := hr.trans (by norm_num)
  have hp0 := e2Approx (pwE2PolyOK_spec hI.poly) (r := r) hra
  set p := e2PolyR (c1 : ℝ) c2 c3 c4 c5 r
  have hp : |p - (G - 1)| ≤ 1 / 2 ^ 59 + 1 / 2 ^ 54 := hp0
  have hQ : e2CPQ W c1 c2 c3 c4 c5 k r = E * (T * (1 + p)) := by
    unfold e2CPQ; rw [← hjd]; ring
  rw [hQ, hx]
  -- the table: `|T - S| ≤ 1.01·S·2^-53`
  have hd : |T - S| ≤ S * (101 / 100 / 2 ^ 53) := by
    have h1 := abs_sub_le_iff.1 (abs_le.1 hTe |> fun h => abs_le.2 h)
    have h2 : T ≤ S + |T - S| := by have := le_abs_self (T - S); linarith only [this]
    have h3 : |T - S| * 2 ^ 53 ≤ T := by
      have := mul_le_mul_of_nonneg_right hTe (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      rw [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ^ 53 ≠ 0)] at this
      exact this
    have h4 : 0 ≤ |T - S| := abs_nonneg _
    have : |T - S| * (2 ^ 53 - 1) ≤ S := by linarith only [h2, h3]
    have h5 : |T - S| * 2 ^ 53 ≤ S * (101 / 100) := by
      have : |T - S| ≤ S / (2 ^ 53 - 1) := by rw [le_div_iff₀ (by norm_num)]; exact this
      have h6 : S / (2 ^ 53 - 1) ≤ S * (101 / 100 / 2 ^ 53) := by
        rw [show S * (101 / 100 / 2 ^ 53) = S / (2 ^ 53 / (101 / 100)) by field_simp]
        exact div_le_div_of_nonneg_left hS0.le (by norm_num) (by norm_num)
      have := this.trans h6
      have := mul_le_mul_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      rw [show S * (101 / 100 / 2 ^ 53) * 2 ^ 53 = S * (101 / 100) by field_simp] at this
      exact this
    rw [show S * (101 / 100 / 2 ^ 53) = S * (101 / 100) / 2 ^ 53 by ring,
      le_div_iff₀ (by norm_num)]
    exact h5
  have h1p : |1 + p| ≤ 101 / 100 * G := by
    have h := abs_le.1 hp
    rw [abs_le]; constructor <;> nlinarith only [h.1, h.2, hG1]
  have t1 : |(T - S) * (1 + p)| ≤ S * (101 / 100 / 2 ^ 53) * (101 / 100 * G) := by
    rw [abs_mul]; exact mul_le_mul hd h1p (abs_nonneg _) (by positivity)
  have t2 : |S * ((1 + p) - G)| ≤ S * (1 / 2 ^ 59 + 1 / 2 ^ 54) := by
    rw [abs_mul, abs_of_pos hS0, show (1 + p) - G = p - (G - 1) by ring]
    exact mul_le_mul_of_nonneg_left hp hS0.le
  have t3 : S * (1 / 2 ^ 59 + 1 / 2 ^ 54) ≤ S * G * (53 / 100 / 2 ^ 53) := by
    have : (1 / 2 ^ 59 + 1 / 2 ^ 54 : ℝ) ≤ G * (53 / 100 / 2 ^ 53) := by
      have : (1 / 2 ^ 59 + 1 / 2 ^ 54 : ℝ) ≤ 99 / 100 * (53 / 100 / 2 ^ 53) := by norm_num
      nlinarith only [this, hG1]
    have := mul_le_mul_of_nonneg_left this hS0.le
    linarith only [this]
  have tot : |(T - S) * (1 + p) + S * ((1 + p) - G)| ≤ 1 / 2 ^ 52 * (S * G) := by
    refine (abs_add_le _ _).trans ?_
    have e1 : S * (101 / 100 / 2 ^ 53) * (101 / 100 * G) =
        S * G * (10201 / 10000 / 2 ^ 53) := by ring
    have hSG : 0 ≤ S * G := (mul_pos hS0 hG0).le
    have := mul_le_mul_of_nonneg_left
      (by norm_num : (10201 / 10000 / 2 ^ 53 + 53 / 100 / 2 ^ 53 : ℝ) ≤ 1 / 2 ^ 52) hSG
    linarith only [t1, t2, t3, e1, this]
  have e : E * (T * (1 + p)) - E * S * G = E * ((T - S) * (1 + p) + S * ((1 + p) - G)) := by ring
  rw [e, abs_mul, abs_of_pos hE0]
  calc E * |(T - S) * (1 + p) + S * ((1 + p) - G)| ≤ E * (1 / 2 ^ 52 * (S * G)) :=
        mul_le_mul_of_nonneg_left tot hE0.le
    _ = 1 / 2 ^ 52 * (E * S * G) := by ring

/-- **The exponential with FMA**: `E` within `2^-50·2^t` of `2^t` for `-151 ≤ t < 128`. -/
theorem pgE_spec {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst E c1 c2 c3 c4 c5)
    {t : Binary64} (htf : Fin64 t) (hlo : -151 ≤ val t) (hhi : val t < 128) :
    Fin64 (pgE E t) ∧ |val (pgE E t) - (2 : ℝ) ^ val t| ≤ 1 / 2 ^ 50 * (2 : ℝ) ^ val t := by
  obtain ⟨k, hk1, hk2, hrf, hrv, hkX, hbits⟩ := pw_red htf hlo hhi
  have hra : |val (t - (t + f64w wSH - f64w wSH))| ≤ 1 / 63 := by
    rw [hrv]; exact hkX.trans (by norm_num)
  have hCP : CPInst E c1 c2 c3 c4 c5 := ⟨hI.dec, hI.bnd, hI.tab⟩
  obtain ⟨hf, hb, -⟩ := e2CoreCPFma_spec .nearest hCP (toNatBits_lt64 _) (by omega) (by omega)
    hbits hrf hra
  have hQ := pgQ_acc hI (x := val t) (k := k) hkX
  rw [← hrv] at hQ
  have hX : 0 < (2 : ℝ) ^ val t := Mathri.Real.two_rpow_pos _
  refine ⟨hf, ?_⟩
  rw [hrv] at hb
  set Q := e2CPQ E c1 c2 c3 c4 c5 k (val t - k / 64)
  rw [hrv] at hQ
  have hQ1 := (abs_le.1 hQ).2
  have e : val (e2CoreCPFmaM .nearest E
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + f64w wSH)))
      (t - (t + f64w wSH - f64w wSH))) - (2 : ℝ) ^ val t =
      (val (e2CoreCPFmaM .nearest E (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + f64w wSH)))
        (t - (t + f64w wSH - f64w wSH))) - Q) + (Q - (2 : ℝ) ^ val t) := by ring
  change |val (e2CoreCPFmaM .nearest E (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + f64w wSH)))
    (t - (t + f64w wSH - f64w wSH))) - (2 : ℝ) ^ val t| ≤ _
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h1 : 1 / 2 ^ 51 * Q ≤ 1 / 2 ^ 51 * ((2 : ℝ) ^ val t + 1 / 2 ^ 52 * (2 : ℝ) ^ val t) :=
    mul_le_mul_of_nonneg_left (by linarith only [hQ1]) (by norm_num)
  have h2 : 1 / 2 ^ 51 * ((2 : ℝ) ^ val t + 1 / 2 ^ 52 * (2 : ℝ) ^ val t) +
      1 / 2 ^ 52 * (2 : ℝ) ^ val t ≤
      1 / 2 ^ 50 * (2 : ℝ) ^ val t := by
    have : (1 / 2 ^ 51 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 52 : ℝ) ≤ 1 / 2 ^ 50 := by norm_num
    nlinarith only [this, hX]
  linarith only [hb, hQ, h1, h2]

end Mathri.Pow
