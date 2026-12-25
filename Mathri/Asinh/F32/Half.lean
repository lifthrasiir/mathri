/-
The half-angle kernel (`Mathri.Asinh.HalfReal`) in binary32: its last part, common to `asinh`, `acosh` and
`atanh`. No table, FMA.

    haEnd c Q k0 sL s:   t = s·s;  fma(k0, c, fma(sL·t, Q(t), sL))          sL = s, or s + s

`haP` and `haK` are `P = 2^k` and `k0 = k` from the word `kk = k + 127`.
-/
module

public import Mathri.Asinh.HalfReal
public import Mathri.Asinh.F32.HalfOps
public import Mathri.F32.Cvt
import Mathri.Log2.F32.P1.Red
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Asinh.F32

open Mathri.Log2 (d32)
open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Relative rounding -/

/-- The relative error of an operation whose result is above `2^-100`, or `0`. -/
noncomputable def hU : ℝ := 1 / 2 ^ 24 + 1 / 2 ^ 50

theorem hU_pos : 0 ≤ hU := by unfold hU; positivity
theorem hU_le : hU ≤ 1 / 2 ^ 20 := by unfold hU; norm_num

theorem rel_round {x : ℝ} (h : x = 0 ∨ 1 / 2 ^ 100 ≤ |x|) : Rel hU (Model.roundAt fmt x) x := by
  rcases h with h | h
  · rw [h, Rel, roundAt_of_onGrid onGrid_zero]; simp
  · refine (rn_err x).trans ?_
    unfold hU
    linarith only [h]

theorem rel_of_small {x : ℝ} {n : ℕ} (hn : n ≤ 100) (h : x = 0 ∨ 1 / 2 ^ n ≤ |x|) :
    x = 0 ∨ 1 / 2 ^ 100 ≤ |x| :=
  h.imp_right fun h => le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hn)) h

/-! ## The last part -/

/-- `-1023`-biased exponents. -/
def haEnd (c : Nat) (Q : Binary32 → Binary32) (k0 sL s : Binary32) : Binary32 :=
  ExecFloat.Binary.fma k0 (d32 c) (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)

/-- A polynomial of the kernel: for `|s| ≤ 0.2735` and `t ≈ s²`, `Q(t)` is within `3u` of a `p` with
`s + s³·p` within `ε·|s|` of `artanh s`. -/
def HalfQ (Q : Binary32 → Binary32) (ε : ℝ) : Prop :=
  ∀ (s : ℝ) (t : Binary32), Fin32 t → |s| ≤ 2735 / 10000 → Rel hU (val t) (s * s) →
    Fin32 (Q t) ∧ |val (Q t)| ≤ 36 / 100 ∧
      ∃ p : ℝ, |val (Q t) - p| ≤ 3 * hU ∧ |s + s * (s * s) * p - Real.artanh s| ≤ ε * |s|

/-- The inner FMA, for `half_arg`. -/
theorem haInner {Q : Binary32 → Binary32} {ε L : ℝ} (hQ : HalfQ Q ε) (hL : 1 ≤ L) (hL2 : L ≤ 2)
    {sL s : Binary32} (fs : Fin32 s) (fL : Fin32 sL) (vL : val sL = L * val s)
    (h0 : val s = 0 ∨ 1 / 2 ^ 30 ≤ |val s|) (h26 : |val s| ≤ 2735 / 10000) :
    Fin32 (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL) ∧
      |val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)| ≤ 1 ∧
      |val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL) - L * Real.artanh (val s)| ≤
        (ε + 132 / 100 * hU) * (L * |val s|) := by
  have hU1 := hU_le
  have hU0 := hU_pos
  have hss : |val s * val s| ≤ 2735 / 10000 * (2735 / 10000) := by
    rw [abs_mul]; exact mul_le_mul h26 h26 (abs_nonneg _) (by norm_num)
  obtain ⟨ft, vt⟩ := mul_ok fs fs (hss.trans (by norm_num))
  have rt : Rel hU (val (s * s)) (val s * val s) := by
    rw [vt]
    refine rel_round (rel_of_small (n := 60) (by norm_num) (h0.imp (fun h => by rw [h, zero_mul]) fun h => ?_))
    rw [abs_mul]
    have := mul_le_mul h h (by norm_num) (abs_nonneg _)
    exact le_trans (by norm_num) this
  have bt := rt.abs_le
  have bt1 : |val (s * s)| ≤ 75 / 1000 := by
    have := mul_le_mul_of_nonneg_right (show 1 + hU ≤ 1001 / 1000 by linarith only [hU1]) (abs_nonneg (val s * val s))
    linarith only [bt, this, hss]
  have bL : |val sL| ≤ 55 / 100 := by
    rw [vL, abs_mul, abs_of_nonneg (by linarith only [hL])]
    have := mul_le_mul hL2 h26 (abs_nonneg _) (by norm_num); linarith only [this]
  have bm : |val sL * val (s * s)| ≤ 42 / 1000 := by
    rw [abs_mul]
    have := mul_le_mul bL bt1 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fm, vm⟩ := mul_ok fL ft (bm.trans (by norm_num))
  have rm : Rel hU (val (sL * (s * s))) (L * val s * val (s * s)) := by
    rw [vm, vL]
    refine rel_round (rel_of_small (n := 92) (by norm_num) (h0.imp (fun h => by rw [h]; ring) fun h => ?_))
    have h1 : 1 / 2 ^ 61 ≤ |val (s * s)| := by
      have h2 := abs_sub_abs_le_abs_sub (val s * val s) (val (s * s))
      rw [abs_sub_comm] at h2
      have h3 : 1 / 2 ^ 60 ≤ |val s * val s| := by
        rw [abs_mul]; exact le_trans (by norm_num) (mul_le_mul h h (by norm_num) (abs_nonneg _))
      have h4 := mul_le_mul_of_nonneg_right hU1 (abs_nonneg (val s * val s))
      have h5 : (1 : ℝ) / 2 ^ 61 = 1 / 2 ^ 60 / 2 := by norm_num
      rw [h5]
      linarith only [h2, h3, h4, rt]
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hL])]
    have h2 := mul_le_mul (mul_le_mul hL h (by norm_num) (by linarith only [hL])) h1 (by norm_num)
      (mul_nonneg (by linarith only [hL]) (abs_nonneg _))
    exact le_trans (by norm_num) h2
  have bm1 : |val (sL * (s * s))| ≤ 5 / 100 := by
    have h1 := rm.abs_le
    rw [← vL] at h1
    have := mul_le_mul_of_nonneg_right (show 1 + hU ≤ 1001 / 1000 by linarith only [hU1])
      (abs_nonneg (val sL * val (s * s)))
    linarith only [h1, this, bm]
  obtain ⟨fq, bq, p, hp1, hp2⟩ := hQ (val s) (s * s) ft h26 rt
  have bmq : |val (sL * (s * s)) * val (Q (s * s))| ≤ 2 / 100 := by
    rw [abs_mul]
    have := mul_le_mul bm1 bq (abs_nonneg _) (by norm_num); linarith only [this]
  have bi : |val (sL * (s * s)) * val (Q (s * s)) + val sL| ≤ 6 / 10 := by
    have := abs_add_le (val (sL * (s * s)) * val (Q (s * s))) (val sL); linarith only [this, bmq, bL]
  have fi := fma_fin fm fq fL (big32 (bi.trans (by norm_num)))
  have vi := fma_val fi
  have ri : Rel hU (val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL))
      (val (sL * (s * s)) * val (Q (s * s)) + L * val s) := by
    rw [vi, vL]
    refine rel_round (rel_of_small (n := 40) (by norm_num) (h0.imp (fun h => ?_) fun h => ?_))
    · have : val (sL * (s * s)) = 0 := by
        have h1 := rm.abs_le
        rw [h, mul_zero, zero_mul, abs_zero, mul_zero] at h1
        exact abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
      rw [this, h]; ring
    · have h1 : |val (sL * (s * s)) * val (Q (s * s))| ≤ 1 / 2 * (L * |val s|) := by
        rw [abs_mul]
        have h2 := rm.abs_le
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hL] : 0 ≤ L)] at h2
        have h3 := mul_nonneg (by linarith only [hL] : 0 ≤ L) (abs_nonneg (val s))
        have h4 : |val (sL * (s * s))| ≤ L * |val s| := by
          have h5 := mul_le_mul_of_nonneg_left bt1 h3
          have h6 := mul_le_mul (show 1 + hU ≤ 1001 / 1000 by linarith only [hU1]) h5
            (mul_nonneg h3 (abs_nonneg _)) (by norm_num)
          linarith only [h2, h6, h3]
        have := mul_le_mul h4 bq (abs_nonneg _) h3
        linarith only [this, h3]
      have h2 := abs_sub_abs_le_abs_sub (L * val s) (-(val (sL * (s * s)) * val (Q (s * s))))
      rw [abs_neg, sub_neg_eq_add, abs_mul L, abs_of_nonneg (by linarith only [hL] : 0 ≤ L), add_comm (L * val s)] at h2
      have h3 := mul_le_mul hL h (by norm_num) (by linarith only [hL])
      refine le_trans (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1 / 2 * (1 * (1 / 2 ^ 30))) ?_
      linarith only [h1, h2, h3]
  refine ⟨fi, ?_, half_inner hU0 hU1 (by linarith only [hL]) h26 rt rm hp1 bq hp2 ri⟩
  have h1 := ri.abs_le
  rw [← vL] at h1
  have := mul_le_mul_of_nonneg_right (show 1 + hU ≤ 1001 / 1000 by linarith only [hU1])
    (abs_nonneg (val (sL * (s * s)) * val (Q (s * s)) + val sL))
  linarith only [h1, this, bi]

/-! ## The power of two -/

/-- `2^k`. -/
def haP (kk : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits (kk <<< 23).toNat

/-- `2^23 + 128`. -/
def wMag : Nat := 0x4b000080

/-- `kk - c`, `k` for `c = 127`: `2^23 + 128 + (kk - c)`, whose low bits are the word's, minus `2^23 + 128`. The
conversion of a word takes a dozen instructions in a vector with AVX2, and these are two on every target. -/
def haKC (c kk : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (kk + (0x4b000080#32 - c)).toNat - d32 wMag

/-- `k`. -/
def haK (kk : BitVec 32) : Binary32 := haKC 127#32 kk

theorem haKC_spec {c kk : BitVec 32} {k : ℕ} (hs : (kk - c).toNat = k) (h1 : k ≤ 140) :
    Fin32 (haKC c kk) ∧ val (haKC c kk) = k := by
  have hw : (kk + (0x4b000080#32 - c)).toNat = 0x4b000080 + k := by
    have e : kk + (0x4b000080#32 - c) = (kk - c) + 0x4b000080#32 := by
      generalize 0x4b000080#32 = m; ring
    rw [e, BitVec.toNat_add, hs]
    simp only [BitVec.toNat_ofNat]; omega
  unfold haKC
  generalize (kk + (0x4b000080#32 - c)).toNat = w at hw ⊢
  obtain ⟨fa, va⟩ := Mathri.Log2.f32_word (a := w) (by omega) (by omega)
  have hv : Mathri.Log2.wordAbs32 w = 2 ^ 23 + 128 + (k : ℝ) := by
    unfold Mathri.Log2.wordAbs32
    rw [show w % 2 ^ 23 = 128 + k by omega, show w / 2 ^ 23 = 150 by omega]
    push_cast; norm_num; ring
  obtain ⟨fm, vm⟩ := F32.of_decodes (w := wMag) (q := 2 ^ 23 + 128) (by decide +kernel)
  push_cast at vm
  have e : val (ExecFloat.Binary.ofNatBits w : Binary32) - val (d32 wMag) = (k : ℤ) := by
    rw [va, hv, show val (d32 wMag) = _ from vm]; push_cast; ring
  have hk : (k : ℝ) ≤ 140 := by exact_mod_cast h1
  have f := sub_fin fa fm (by
    refine (congrArg abs e).trans_le ?_
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg k)]; exact hk.trans (by norm_num))
  refine ⟨f, (sub_exact f ?_).trans (e.trans (by push_cast; rfl))⟩
  rw [e]; exact onGrid_int k (by rw [Nat.abs_cast]; exact_mod_cast (by omega : k < 2 ^ 24))

/-- The word of `2^k` and `k`, for `0 ≤ k ≤ 126`. -/
theorem haPK_spec {kk : BitVec 32} {k : ℕ} (hk : kk.toNat = k + 127) (h1 : k ≤ 126) :
    Fin32 (haP kk) ∧ val (haP kk) = 2 ^ (k : ℤ) ∧ Fin32 (haK kk) ∧ val (haK kk) = k := by
  have hw : (kk <<< 23).toNat = (k + 127) * 2 ^ 23 := by
    rw [BitVec.toNat_shiftLeft, hk, Nat.shiftLeft_eq]; omega
  have hs : (kk - 127#32).toNat = k := by
    rw [BitVec.toNat_sub, hk]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨f1, v1⟩ := val32_ofNatBits_normal false (k + 127) 0 (by omega) (by omega) (by norm_num)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, one_mul] at f1 v1
  obtain ⟨f2, v2⟩ := haKC_spec hs (h1.trans (by norm_num))
  unfold haP haK
  rw [hw]
  refine ⟨f1, ?_, f2, v2⟩
  rw [v1, show (((k + 127 : ℕ) : ℤ) - 150) = k + -23 by push_cast; ring, zpow_add₀ (by norm_num)]
  norm_num; ring

/-- The last FMA. -/
theorem haEnd_spec {c : Nat} {C : ℚ} (hc : decodes c C = true) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    {Q : Binary32 → Binary32} {k0 sL s : Binary32} {k : ℕ} (fk : Fin32 k0) (vk : val k0 = k) (hk : k ≤ 140)
    (fi : Fin32 (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL))
    (bi : |val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)| ≤ 1)
    (h0 : 1 / 2 ^ 60 ≤ |(k : ℝ) * C + val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)|) :
    Fin32 (haEnd c Q k0 sL s) ∧ Rel hU (val (haEnd c Q k0 sL s))
      ((k : ℝ) * C + val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)) := by
  obtain ⟨fc, vc⟩ := of_decodes hc
  have hC0' : (0 : ℝ) ≤ C := by exact_mod_cast hC0
  have hC1' : (C : ℝ) ≤ 1 := by exact_mod_cast hC1
  have hk' : (k : ℝ) ≤ 140 := by exact_mod_cast hk
  unfold haEnd
  set i := ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL
  have b : |val k0 * val (d32 c) + val i| ≤ 2 ^ 64 := by
    rw [vk, vc]
    have h1 := abs_add_le ((k : ℝ) * C) (val i)
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hC0')] at h1
    have h2 := mul_le_mul hk' hC1' hC0' (by norm_num)
    linarith only [h1, h2, bi]
  have f := fma_fin fk fc fi (big32 b)
  refine ⟨f, ?_⟩
  rw [fma_val f, vk, vc]
  exact rel_round (rel_of_small (n := 60) (by norm_num) (.inr h0))

end Mathri.Asinh.F32
