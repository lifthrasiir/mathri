/-
**The accurate path of the binary64 `cosh_in` truncates strictly**: for `Y±` at most `2` below
`(±X + 2048)·2^128`, `2^-26 ≤ X ≤ 1025 - 2^-44`, the low 63 bits of `chAccInW D Y⁺ Y⁻` are the word of
a strict truncation of `c = 2^X/2 + 2^-X/2` when no binary64 lies within `2^-118·c` of `c`
(`chAccIn_spec`).

As in `Mathri.Sinh.chAcc_spec`, `z = N·2^(IE - 2048 - 128)`, `N = 2^128 + R`, lies within
`2^-123·c` below `c`; the output is `⌊N/2^76⌋·2^(IE - 2100)` (`chOutIn_word`), the binary64 at or
below `z`, and every binary64 above it lies above `z`, hence above `c` (`truncOK_floor`).
-/
module

public import Mathri.Sinh.F64.IN.CoshLinAcc
public import Mathri.F64.EndsZ
import Mathri.Sinh.F64.CR.AccT
import Mathri.Sinh.F64.Kernel
import Mathri.Exp2.F64.CR.AccOut
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.Sinh.F64.CR.AccSpec

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **A floor near `s` is a strict truncation**: a normal binary64 `c = Q·2^e` with
`c ≤ z < c + 2^e`, `z` within `s/2^123` below `s > 0`, and no binary64 within `s/2^118` of `s`. -/
theorem truncOK_floor {c : Binary64} (fc : Fin64 c) {Q : ℕ} {e : ℤ} {z s : ℝ} (he : -1074 ≤ e)
    (hQ : 2 ^ 52 ≤ Q) (hc : val c = Q * 2 ^ e) (hcz : val c ≤ z) (hzc : z < val c + 2 ^ e)
    (hz1 : s - s / 2 ^ 123 ≤ z) (hz2 : z ≤ s) (hs0 : 0 < s)
    (hfar : ∀ w : Binary64, Fin64 w → s / 2 ^ 118 < |val w - s|) :
    TruncOK c s := by
  have hB : s / 2 ^ 123 < s / 2 ^ 118 := div_lt_div_of_pos_left hs0 (by positivity) (by norm_num)
  have near : ∀ g : Binary64, Fin64 g → z ≤ val g → val g ≤ s → False := by
    intro g fg h1 h2
    have := hfar g fg
    rw [abs_of_nonpos (by linarith only [h2])] at this
    linarith only [this, h1, hz1, hB]
  have h2e := two_zpow_pos e
  have hQr : (2 : ℝ) ^ 52 ≤ Q := by exact_mod_cast hQ
  have hc0 : 0 < val c := by rw [hc]; positivity
  have hcs : val c < s := lt_of_le_of_ne (hcz.trans hz2) fun h => near c fc (h ▸ hz2) h.le
  refine ⟨fc, mul_pos hc0 hs0, by rw [abs_of_pos hc0, abs_of_pos hs0]; exact hcs, fun w fw hcw => ?_,
    fun w fw hw => ?_⟩
  · rw [abs_of_pos hs0]
    have fa := abs_fin fw
    have va := val_abs fw
    rw [abs_of_pos hc0] at hcw
    by_contra hgs
    rw [not_lt] at hgs
    obtain ⟨n, hn⟩ := roundAt_mul_of_step (y := |val w|) (e := e) he (by
      right
      have : (2 : ℝ) ^ (e + 52) = 2 ^ 52 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
      rw [this]
      rw [hc] at hcw
      nlinarith only [hcw, hQr, h2e])
    rw [← va, roundAt_of_onGrid (onGrid_val fa), va] at hn
    rw [hc, hn] at hcw
    have hnQ : (Q : ℝ) < n := lt_of_mul_lt_mul_right hcw h2e.le
    have hnQ' : (Q : ℤ) + 1 ≤ n := by
      have : (Q : ℤ) < n := by exact_mod_cast hnQ
      omega
    have hnQ'' : ((Q : ℝ) + 1) ≤ n := by exact_mod_cast hnQ'
    have hgz : z < val (ExecFloat.Binary.abs w) := by
      rw [va, hn]
      rw [hc] at hzc
      nlinarith only [hzc, hnQ'', h2e]
    exact near _ fa hgz.le (by rw [va]; exact hgs)
  · have := hfar w fw
    rw [hw, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 (by positivity))

/-- The output word of `_in` in the normal range: `Q = ⌊(2^128 + R)/2^76⌋` at the exponent
`IE - 2100`. -/
theorem chOutIn_word {R IE : ℕ} (hR : R < 2 ^ 128) (h1 : 1026 ≤ IE) (h2 : IE ≤ 3071) :
    Fin64 (ExecFloat.Binary.ofNatBits (a64OutIn R IE % 2 ^ 63) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (a64OutIn R IE % 2 ^ 63) : Binary64) =
        (((2 ^ 128 + R) / 2 ^ 76 : ℕ) : ℝ) * 2 ^ ((IE : ℤ) - 2100) ∧
      2 ^ 52 ≤ (2 ^ 128 + R) / 2 ^ 76 ∧ (2 ^ 128 + R) / 2 ^ 76 < 2 ^ 53 := by
  set Q := (2 ^ 128 + R) / 2 ^ 76 with hQd
  have hJ : (2 ^ 53 + R / 2 ^ 75) / 2 ^ 0 / 2 = Q := by
    have e1 : 2 ^ 53 + R / 2 ^ 75 = (2 ^ 128 + R) / 2 ^ 75 := by
      rw [show 2 ^ 128 + R = R + 2 ^ 53 * 2 ^ 75 by ring, Nat.add_mul_div_right _ _ (by positivity)]
      ring
    rw [e1, pow_zero, Nat.div_one, Nat.div_div_eq_div_mul, hQd]; norm_num
  have hQ1 : 2 ^ 52 ≤ Q := by rw [hQd, Nat.le_div_iff_mul_le (by positivity)]; norm_num
  have hQ2 : Q < 2 ^ 53 := by rw [hQd, Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hw : a64OutIn R IE = (Q + (IE - 1026) * 2 ^ 52) + (if R = 0 then 0 else 2 ^ 63) := by
    unfold a64OutIn
    simp only [ite_eq_left h1]
    rw [hJ]
  have hL : Q + (IE - 1026) * 2 ^ 52 < 2 ^ 63 := by omega
  have hm : a64OutIn R IE % 2 ^ 63 = 0 + (IE - 1026 + 1) * 2 ^ 52 + (Q - 2 ^ 52) := by
    rw [hw]; split_ifs
    · rw [Nat.add_zero, Nat.mod_eq_of_lt hL]; omega
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hL]; omega
  obtain ⟨hf, hv⟩ := val_ofNatBits_normal false (IE - 1026 + 1) (Q - 2 ^ 52) (by omega) (by omega)
    (by omega)
  simp only [Bool.false_eq_true, ite_false] at hf hv
  rw [hm]
  refine ⟨hf, ?_, hQ1, hQ2⟩
  rw [hv, show 2 ^ 52 + (Q - 2 ^ 52) = Q by omega, one_mul]
  congr 1
  push_cast [show 1026 ≤ IE from h1]
  ring_nf

/-- **The accurate path of `cosh_in` truncates strictly.** -/
theorem chAccIn_spec {D : A64Data} (hD : A64DataOK D = true) {Yp Yn : ℕ} {X : ℝ}
    (hp1 : (Yp : ℝ) ≤ (X + 2048) * 2 ^ 128) (hp2 : (X + 2048) * 2 ^ 128 ≤ (Yp : ℝ) + 2)
    (hn1 : (Yn : ℝ) ≤ (-X + 2048) * 2 ^ 128) (hn2 : (-X + 2048) * 2 ^ 128 ≤ (Yn : ℝ) + 2)
    (hX0 : 1 / 2 ^ 26 ≤ X) (hX1 : X ≤ 1025 - 1 / 2 ^ 44)
    (hfar : ∀ w : Binary64, Fin64 w → ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2) / 2 ^ 118 <
      |val w - ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2)|) :
    Yp < 2 ^ 140 ∧ Yn < 2 ^ 140 ∧ 1 ≤ Yp / 2 ^ 128 ∧ chT D Yp Yn < 2 ^ 129 ∧
      973 ≤ chIE Yp (chT D Yp Yn) ∧ chIE Yp (chT D Yp Yn) ≤ 3071 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (chAccInW D Yp Yn % 2 ^ 63) : Binary64)
        ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2) := by
  obtain ⟨hip1, hip2, hYp, hYn, hT, hcp, hup, hlo⟩ := chT_real hD hp1 hp2 hn1 hn2 hX0 hX1
  set ip := Yp / 2 ^ 128 with hipd
  set T := chT D Yp Yn
  obtain ⟨hR, hIE1, hz1, hz2⟩ := chOut_cases (T := T) hipd (by omega) hT
  set IE := chIE Yp T
  set R := chR T
  set E := (2 : ℝ) ^ X
  set F := (2 : ℝ) ^ (-X)
  set C := E / 2 + F / 2 with hCd
  have hE0 : 0 < E := Mathri.Real.two_rpow_pos X
  have hF0 : 0 < F := Mathri.Real.two_rpow_pos (-X)
  have hC0 : 0 < C := by positivity
  set N := 2 ^ 128 + R with hNd
  have hNr : (N : ℝ) = 2 ^ 128 + R := by rw [hNd]; push_cast; ring
  set z := (N : ℝ) * 2 ^ ((IE : ℤ) - 2048 - 128) with hzd
  have hzC : z ≤ C := by rw [hzd, hNr]; linarith only [hz2, hup, hCd]
  have hzC1 : C - C / 2 ^ 123 ≤ z := by rw [hzd, hNr]; linarith only [hz1, hlo, hcp, hCd, hE0, hF0]
  have hc128 : (2 : ℝ) ^ ((IE : ℤ) - 2048) = 2 ^ 128 * 2 ^ ((IE : ℤ) - 2048 - 128) := by
    rw [show (2 : ℝ) ^ 128 = 2 ^ (128 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hIEz : (2 : ℝ) ^ ((IE : ℤ) - 2048) ≤ z := by
    rw [hc128, hzd, hNr]
    exact mul_le_mul_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ R by positivity]) (by positivity)
  have hzN : z < 2 * 2 ^ ((IE : ℤ) - 2048) := by
    rw [hzd, hNr, hc128]
    have : (R : ℝ) < 2 ^ 128 := by exact_mod_cast hR
    have hp : (0 : ℝ) < 2 ^ ((IE : ℤ) - 2048 - 128) := by positivity
    nlinarith only [this, hp]
  have hCh : C ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2 := chC_hi (by linarith only [hX0]) hX1
  have hIE2 : IE ≤ 3071 := by
    by_contra hc
    have : (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ ((IE : ℤ) - 2048) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h47 : (2 : ℝ) ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2 < 2 ^ (1024 : ℤ) := by norm_num
    linarith only [this, hIEz, hzC, hCh, h47]
  -- `C ≥ 1`, so `IE ≥ 2047`
  have hC1 : 1 ≤ C := by
    have hEF : E * F = 1 := by
      rw [← Mathri.Real.two_rpow_add, add_neg_cancel, Real.rpow_zero]
    nlinarith only [hEF, hE0, hF0, sq_nonneg (E - F), hCd]
  have hIE3 : 2047 ≤ IE := by
    by_contra hc
    have : (2 : ℝ) ^ ((IE : ℤ) - 2048) ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [h4] at this
    have hz : z < 1 / 2 := by linarith only [this, hzN]
    have hc' : C - C / 2 ^ 123 ≥ 1 / 2 := by linarith only [hC1]
    linarith only [hz, hc', hzC1]
  refine ⟨hYp, hYn, by omega, hT, by omega, hIE2, ?_⟩
  obtain ⟨hf, hv, hQ1, hQ2⟩ := chOutIn_word hR (by omega) hIE2
  set Q := (2 ^ 128 + R) / 2 ^ 76 with hQd
  have hq1 : Q * 2 ^ 76 ≤ N := by rw [hQd]; exact Nat.div_mul_le_self _ _
  have hq2 : N < (Q + 1) * 2 ^ 76 := by
    rw [hQd, add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hg : (2 : ℝ) ^ ((IE : ℤ) - 2100) = 2 ^ 76 * 2 ^ ((IE : ℤ) - 2048 - 128) := by
    rw [show (2 : ℝ) ^ 76 = 2 ^ (76 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hgk : (0 : ℝ) < 2 ^ ((IE : ℤ) - 2048 - 128) := by positivity
  refine truncOK_floor hf (Q := Q) (e := (IE : ℤ) - 2100) (z := z) (by omega) hQ1 hv ?_ ?_ hzC1 hzC hC0 hfar
  · rw [hv, hzd, hg]
    have : ((Q * 2 ^ 76 : ℕ) : ℝ) ≤ N := by exact_mod_cast hq1
    push_cast at this
    nlinarith only [this, hgk]
  · rw [hv, hzd, hg]
    have : (N : ℝ) < ((Q + 1) * 2 ^ 76 : ℕ) := by exact_mod_cast hq2
    push_cast at this
    nlinarith only [this, hgk]

end Mathri.Sinh
