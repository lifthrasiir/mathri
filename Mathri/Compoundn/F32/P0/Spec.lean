/-
`compoundnf` within an ulp, around any exponential core within `2^-34` of `2^t`, with no axiom.

The core (`Mathri.Compoundn.cmMag`) computes `t = RN((double)n · L)` where `L`, the arms of
`log2p1f_cr`, is within `2^-48` of `ℓ = log2 (1 + x)` relatively (`Mathri.Log2p1.lpCR_arm`), and
`(double)n` within `2^-53` of `n` relatively: `|t - n·ℓ| ≤ 2^-47·|n·ℓ| + 2^-190` (`cm_t_real`).
Then (`cm_cases`):

* `t < -151` → `n·ℓ < -150`, so `(1 + x)^n = 2^(n·ℓ) < 2^-150` rounds to `+0`;
* `t ≥ 128` → `n·ℓ ≥ 128 - 2^-38`, so `(1 + x)^n` is above the largest finite value;
* otherwise `|t - n·ℓ| ≤ 2^-39`, and `E` is within `2^-25` of `(1 + x)^n` relatively.

`Mathri.Rootn.magWord_close` turns these into the faithful word (`cmMag_p0`), and the shell
(`cmfG_dom`, `cmfG_ends`) into the promise (`compoundnf_p0`).
-/
module

public import Mathri.Compoundn.F32.Shell
public import Mathri.Log2.F32.CR.CellPoly.Err
public import Mathri.Log2p1.Spec
import Mathri.Log2p1.F32.CR.Spec
import Mathri.Log2p1.F32.P0.Spec
import Mathri.Log2p1.F32.Word
import Mathri.Pow.F32.Kernel
import Mathri.F64.Cvt
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow Mathri.Log2p1
open Mathri.Log2 (L2Words CPWords CPC CPInst CPAcc l2TabOK)
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## The real bounds -/

/-- `t = RN(N·L)` against `n·ℓ`. -/
private theorem cm_t_real {t N L a l e : ℝ} (hη0 : 0 ≤ η)
    (ht : |t - N * L| ≤ u * |N * L| + η) (hN : |N - a| ≤ u * |a| + η)
    (hL : |L - l| ≤ e * |l|) (he : e ≤ 1 / 2 ^ 48) (hl : |l| ≤ 130) :
    |t - a * l| ≤ 1 / 2 ^ 47 * |a * l| + 1 / 2 ^ 190 := by
  have hu : u = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
  rw [hu] at ht hN
  set A := |a| with hA
  set B := |l| with hB
  have hA0 : 0 ≤ A := abs_nonneg _
  have hB0 : 0 ≤ B := abs_nonneg _
  have hP : |a * l| = A * B := abs_mul _ _
  have hNa : |N| ≤ (1 + 1 / 2 ^ 53) * A + η := by
    have := abs_sub_abs_le_abs_sub N a; linarith only [this, hN]
  have hLa : |L| ≤ (1 + e) * B := by
    have := abs_sub_abs_le_abs_sub L l; linarith only [this, hL]
  have hNL : |N * L| ≤ ((1 + 1 / 2 ^ 53) * A + η) * ((1 + e) * B) := by
    rw [abs_mul]; exact mul_le_mul hNa hLa (abs_nonneg _) (by positivity)
  have h2 : |(N - a) * L| ≤ (1 / 2 ^ 53 * A + η) * ((1 + e) * B) := by
    rw [abs_mul]; exact mul_le_mul hN hLa (abs_nonneg _) (by positivity)
  have h3 : |a * (L - l)| ≤ A * (e * B) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hL hA0
  have hsplit : t - a * l = (t - N * L) + (N - a) * L + a * (L - l) := by ring
  have htri : |t - a * l| ≤ |t - N * L| + |(N - a) * L| + |a * (L - l)| := by
    rw [hsplit]
    have q1 := abs_add_le (t - N * L + (N - a) * L) (a * (L - l))
    have q2 := abs_add_le (t - N * L) ((N - a) * L)
    linarith only [q1, q2]
  have hηB : η * B ≤ 130 * η := by nlinarith only [hl, hη0, hB0]
  have hAB0 : 0 ≤ A * B := mul_nonneg hA0 hB0
  have hηB0 : 0 ≤ η * B := mul_nonneg hη0 hB0
  have e1 : ((1 + 1 / 2 ^ 53) * A + η) * ((1 + e) * B) =
      (1 + 1 / 2 ^ 53) * ((1 + e) * (A * B)) + (1 + e) * (η * B) := by ring
  have e2 : (1 / 2 ^ 53 * A + η) * ((1 + e) * B) = 1 / 2 ^ 53 * ((1 + e) * (A * B)) + (1 + e) * (η * B) := by
    ring
  have e3 : A * (e * B) = e * (A * B) := by ring
  rw [e1] at hNL
  rw [e2] at h2
  rw [e3] at h3
  have k1 : (1 + e) * (A * B) ≤ (1 + 1 / 2 ^ 48) * (A * B) := by gcongr
  have k2 : (1 + e) * (η * B) ≤ (1 + 1 / 2 ^ 48) * (130 * η) := by gcongr
  have k3 : e * (A * B) ≤ 1 / 2 ^ 48 * (A * B) := by gcongr
  rw [hP]
  linarith only [htri, ht, hNL, h2, h3, k1, k2, k3, hAB0, hη0]

/-- The three cases of `t` against `P = n·ℓ`. -/
private theorem cm_cases {t P : ℝ} (h : |t - P| ≤ 1 / 2 ^ 47 * |P| + 1 / 2 ^ 190) :
    (t < -151 → P < -150) ∧ (128 ≤ t → 128 - 1 / 2 ^ 38 ≤ P) ∧
      (-151 ≤ t → t < 128 → |t - P| ≤ 1 / 2 ^ 39) := by
  have h' := abs_le.1 h
  refine ⟨fun ht => ?_, fun ht => ?_, fun h1 h2 => ?_⟩
  · by_contra hc; push Not at hc
    rcases abs_cases P with ⟨hP, -⟩ | ⟨hP, -⟩
    · rw [hP] at h'; linarith only [h'.1, hc, ht]
    · rw [hP] at h'; linarith only [h'.1, hc, ht]
  · by_contra hc; push Not at hc
    rcases abs_cases P with ⟨hP, -⟩ | ⟨hP, -⟩
    · rw [hP] at h'; linarith only [h'.2, hc, ht]
    · rw [hP] at h'; linarith only [h'.2, hc, ht]
  · have hPb : |P| ≤ 152 := by
      rcases abs_cases P with ⟨hP, -⟩ | ⟨hP, -⟩
      · rw [hP] at h' ⊢; linarith only [h'.1, h2]
      · rw [hP] at h' ⊢; linarith only [h'.2, h1]
    calc |t - P| ≤ 1 / 2 ^ 47 * 152 + 1 / 2 ^ 190 := by linarith only [h, hPb]
      _ ≤ 1 / 2 ^ 39 := by norm_num

/-- `|2^d - 1| ≤ 1/2^38` for `|d| ≤ 1/2^39`. -/
theorem two_rpow_sub_one_39 {d : ℝ} (hd : |d| ≤ 1 / 2 ^ 39) :
    |(2 : ℝ) ^ d - 1| ≤ 1 / 2 ^ 38 := by
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have hL0 := Mathri.Real.log2_pos
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hdL : |d * Real.log 2| ≤ 7 / 10 / 2 ^ 39 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |d| * Real.log 2 ≤ 1 / 2 ^ 39 * (7 / 10) := mul_le_mul hd hL hL0.le (by positivity)
      _ = 7 / 10 / 2 ^ 39 := by ring
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (hdL.trans (by norm_num))
  linarith

/-- `2^-d ≥ 1 - d` for `d ≥ 0`. -/
theorem two_rpow_neg_ge {d : ℝ} (hd : 0 ≤ d) : 1 - d ≤ (2 : ℝ) ^ (-d) := by
  have hL0 := Mathri.Real.log2_pos
  have hL1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  rw [Mathri.Real.two_rpow_eq]
  have := Real.add_one_le_exp (-d * Real.log 2)
  nlinarith only [this, hd, hL0, hL1]

/-! ## The core -/

private theorem max32_eq' : max32 = 340282346638528859811704183484516925440 := by
  rw [max32_def]; norm_num

set_option maxRecDepth 8000 in
/-- **`t` against `P = n·log2 (1 + x)`**: `t` is finite, `(1 + x)^n = 2^P`, and the three cases
of `cm_cases`. -/
theorem cmT_spec {W : L2Words} {C : CPWords} {c : CPC} (htab : l2TabOK W.R W.Lh W.Ll = true)
    (hI : CPInst C c) (hacc : CPAcc c) {x : Binary32} {n : BitVec 64} (hd : CompoundnDom32 x n) :
    Fin64 (cvt64F n * cmLU W C (wordOf x) x) ∧
      (1 + F32.val x) ^ n.toInt = (2 : ℝ) ^ ((n.toInt : ℝ) * log2p1R (F32.val x)) ∧
      (val (cvt64F n * cmLU W C (wordOf x) x) < -151 →
        (n.toInt : ℝ) * log2p1R (F32.val x) < -150) ∧
      (128 ≤ val (cvt64F n * cmLU W C (wordOf x) x) →
        128 - 1 / 2 ^ 38 ≤ (n.toInt : ℝ) * log2p1R (F32.val x)) ∧
      (-151 ≤ val (cvt64F n * cmLU W C (wordOf x) x) →
        val (cvt64F n * cmLU W C (wordOf x) x) < 128 →
        |val (cvt64F n * cmLU W C (wordOf x) x) - (n.toInt : ℝ) * log2p1R (F32.val x)| ≤
          1 / 2 ^ 39) := by
  obtain ⟨hx, hl, h0, -⟩ := hd
  -- L
  obtain ⟨hLf, hLe⟩ := lpCR_arm .nearest htab hI hacc hx hl h0
  have hLeq : cmLU W C (wordOf x) x = (if |F32.val x| < 1 / 2 ^ 13 then lpSmallM .nearest lpW x
      else lpMainM .nearest (Mathri.Log2.lcpKerM .nearest W C) lpW (F32.wordOf x) x) := by
    unfold cmLU
    rw [lpSmall_eq hx]
    by_cases h : |F32.val x| < 1 / 2 ^ 13 <;> simp
  rw [← hLeq] at hLf hLe
  set L := cmLU W C (wordOf x) x with hLd
  set ℓ := log2p1R (F32.val x) with hℓd
  have hB : Mathri.TMD.log2p1fCellB (F32.val x) ≤ 1 / 2 ^ 48 * |ℓ| := by
    unfold Mathri.TMD.log2p1fCellB
    have := abs_nonneg ℓ
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right (by norm_num) this
  have hLb : |val L - ℓ| ≤ 1 / 2 ^ 48 * |ℓ| := hLe.le.trans hB
  have hℓ := abs_log2p1_le hx hl
  -- N
  obtain ⟨hNf, hNv⟩ := cvt64_spec n
  have hNb : |val (cvt64F n) - (n.toInt : ℝ)| ≤ u * |(n.toInt : ℝ)| + η := by
    rw [hNv]; exact roundAt_err _
  have hn63 : |(n.toInt : ℝ)| ≤ 2 ^ 63 := by
    rw [← Int.cast_abs]
    have h1 := n.toInt_le
    have h2 := n.le_toInt
    have : |n.toInt| ≤ 2 ^ 63 := abs_le.2 ⟨by simpa using h2, by simp at h1; omega⟩
    exact_mod_cast this
  -- t
  have hu : u = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  have hNa : |val (cvt64F n)| ≤ 2 ^ 64 := by
    have q1 := abs_sub_abs_le_abs_sub (val (cvt64F n)) (n.toInt : ℝ)
    have q2 : u * |(n.toInt : ℝ)| ≤ 1 / 2 ^ 53 * 2 ^ 63 := by
      rw [hu]; exact mul_le_mul_of_nonneg_left hn63 (by norm_num)
    have h1 : |val (cvt64F n)| ≤ |(n.toInt : ℝ)| + u * |(n.toInt : ℝ)| + η := by
      linarith only [q1, hNb]
    have h2 : |(n.toInt : ℝ)| + u * |(n.toInt : ℝ)| + η ≤ 2 ^ 63 + 1 / 2 ^ 53 * 2 ^ 63 + 1 / 2 ^ 200 := by
      linarith only [q2, hn63, hη1]
    have h3 : (2 : ℝ) ^ 63 + 1 / 2 ^ 53 * 2 ^ 63 + 1 / 2 ^ 200 ≤ 2 ^ 64 := by norm_num
    exact h1.trans (h2.trans h3)
  have hLa : |val L| ≤ 131 := by
    have := abs_sub_abs_le_abs_sub (val L) ℓ
    have : 1 / 2 ^ 48 * |ℓ| ≤ 1 := by
      calc 1 / 2 ^ 48 * |ℓ| ≤ 1 / 2 ^ 48 * 130 := mul_le_mul_of_nonneg_left hℓ (by norm_num)
        _ ≤ 1 := by norm_num
    linarith
  set t := cvt64F n * L with htd
  have htf : Fin64 t := mul_fin hNf hLf (by
    rw [abs_mul]
    calc |val (cvt64F n)| * |val L| ≤ 2 ^ 64 * 131 := mul_le_mul hNa hLa (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
  have htv : |val t - val (cvt64F n) * val L| ≤ u * |val (cvt64F n) * val L| + η := by
    rw [htd, mul_val htf]; exact roundAt_err _
  have hD := cm_t_real hη0 htv hNb hLb le_rfl hℓ
  obtain ⟨hlo, hhi, hmid⟩ := cm_cases hD
  -- R
  have hV : 0 < 1 + F32.val x := by linarith only [hl]
  set P := (n.toInt : ℝ) * ℓ with hPd
  have hR : (1 + F32.val x) ^ n.toInt = (2 : ℝ) ^ P := by
    rw [← Real.rpow_intCast, rpow_eq_two_rpow hV, hPd, hℓd, log2p1R]
  exact ⟨htf, hR, hlo, hhi, hmid⟩

set_option maxRecDepth 8000 in
/-- **The faithful core**: below `2^31` and within an ulp of `(1 + x)^n`, or `+∞` past the largest
finite value, around an exponential core within `2^-34` of `2^t` on `[-151, 128)`. -/
theorem cmMag_p0 {W : L2Words} {C : CPWords} {c : CPC} (htab : l2TabOK W.R W.Lh W.Ll = true)
    (hI : CPInst C c) (hacc : CPAcc c) {ecF : BitVec 64 → Binary64 → Binary64}
    (hE : ∀ t : Binary64, Fin64 t → -151 ≤ val t → val t < 128 →
      Fin64 (cmE ecF t) ∧ |val (cmE ecF t) - (2 : ℝ) ^ val t| ≤ 1 / 2 ^ 34 * (2 : ℝ) ^ val t)
    {x : Binary32} {n : BitVec 64} (hd : CompoundnDom32 x n) :
    (cmMag W C ecF x n).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (cmMag W C ecF x n)) ((1 + F32.val x) ^ n.toInt) 0 := by
  obtain ⟨htf, hR, hlo, hhi, hmid⟩ := cmT_spec htab hI hacc hd
  unfold cmMag
  generalize cvt64F n * cmLU W C (wordOf x) x = t at htf hlo hhi hmid
  generalize (n.toInt : ℝ) * log2p1R (F32.val x) = P at hR hlo hhi hmid
  rw [hR]
  have hR0 : (0 : ℝ) < 2 ^ P := Mathri.Real.two_rpow_pos _
  refine Mathri.Rootn.magWord_close hR0 htf (fun h => ?_) (fun h => ?_) (fun a b => ?_)
  · have := hlo h
    calc (2 : ℝ) ^ P ≤ 2 ^ ((-149 : ℤ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [this])
      _ = 2 ^ (-149 : ℤ) := Mathri.Real.two_rpow_int _
  · have hP := hhi h
    have hu' : 0 ≤ F32.ulp ((2 : ℝ) ^ P) := le_trans (by positivity) (F32.ulp_ge _)
    have h1 : (2 : ℝ) ^ ((128 : ℤ) : ℝ) * 2 ^ (-(1 / 2 ^ 38 : ℝ)) ≤ 2 ^ P := by
      rw [← Mathri.Real.two_rpow_add]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hP])
    have h2 := two_rpow_neg_ge (d := 1 / 2 ^ 38) (by norm_num)
    rw [Mathri.Real.two_rpow_int] at h1
    generalize (2 : ℝ) ^ (-(1 / 2 ^ 38 : ℝ)) = q at h1 h2
    have h3 : (2 : ℝ) ^ (128 : ℤ) * (1 - 1 / 2 ^ 38) ≤ (2 : ℝ) ^ (128 : ℤ) * q :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : max32 < (2 : ℝ) ^ (128 : ℤ) * (1 - 1 / 2 ^ 38) := by rw [max32_eq']; norm_num
    linarith only [h1, h3, h4, hu']
  · obtain ⟨hEf, hEb⟩ := hE t htf a b
    refine ⟨hEf, ?_⟩
    have hd := hmid a b
    have h2t : (2 : ℝ) ^ val t = 2 ^ P * 2 ^ (val t - P) := by
      rw [← Mathri.Real.two_rpow_add]; congr 1; ring
    have hs := two_rpow_sub_one_39 hd
    rw [h2t] at hEb
    generalize (2 : ℝ) ^ (val t - P) = q at hEb hs
    generalize (2 : ℝ) ^ P = R at hEb hR0 ⊢
    have hq := abs_le.1 hs
    have hq1 : R * q ≤ R * (1 + 1 / 2 ^ 38) := mul_le_mul_of_nonneg_left (by linarith only [hq.2]) hR0.le
    have hq2 : R * (1 - 1 / 2 ^ 38) ≤ R * q := mul_le_mul_of_nonneg_left (by linarith only [hq.1]) hR0.le
    have hEb' := abs_le.1 hEb
    have h3 : 1 / 2 ^ 34 * (R * q) ≤ 1 / 2 ^ 34 * (R * (1 + 1 / 2 ^ 38)) :=
      mul_le_mul_of_nonneg_left hq1 (by norm_num)
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith only [hEb'.1, hEb'.2, hq1, hq2, h3, hR0]

/-- **`compoundnf` within an ulp**, around an exponential core within `2^-34` of `2^t`. -/
theorem compoundnf_p0 {W : L2Words} {C : CPWords} {c : CPC} (htab : l2TabOK W.R W.Lh W.Ll = true)
    (hI : CPInst C c) (hacc : CPAcc c) {ecF : BitVec 64 → Binary64 → Binary64}
    (hE : ∀ t : Binary64, Fin64 t → -151 ≤ val t → val t < 128 →
      Fin64 (cmE ecF t) ∧ |val (cmE ecF t) - (2 : ℝ) ^ val t| ≤ 1 / 2 ^ 34 * (2 : ℝ) ^ val t) :
    CompoundnSpec32 (cmfG (cmMag W C ecF)) 0 := by
  refine ⟨fun x n hd => ?_, cmfG_ends _⟩
  rw [cmfG_dom _ hd]
  exact (cmMag_p0 htab hI hacc hE hd).2

end Mathri.Compoundn
