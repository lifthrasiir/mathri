/-
The half-angle kernel (`Mathri.Asinh.HalfReal`) in binary64: its last part, common to `asinh`, `acosh` and
`atanh`. No table, FMA.

    haEnd c Q k0 sL s:   t = s·s;  fma(k0, c, fma(sL·t, Q(t), sL))          sL = s, or s + s

`haP` and `haK` are `P = 2^k` and `k0 = k` from the word `kk = k + 1023`.
-/
module

public import Mathri.Asinh.HalfReal
public import Mathri.Asinh.F64.CR.AtanhFastXFn
public import Mathri.F64.Cvt
public import Mathri.F64.Word
public import Mathri.Log2.F64.Fn
import Mathri.Asinh.HalfSel
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.Log.F64.CR.FastDD
import Mathri.Log2.Red
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Relative rounding -/

/-- The relative error of an operation whose result is above `2^-900`, or `0`. -/
noncomputable def hU : ℝ := 1 / 2 ^ 53 + 1 / 2 ^ 100

theorem hU_pos : 0 ≤ hU := by unfold hU; positivity
theorem hU_le : hU ≤ 1 / 2 ^ 20 := by unfold hU; norm_num

theorem rel_round {x : ℝ} (h : x = 0 ∨ (2 : ℝ) ^ (-900 : ℤ) ≤ |x|) :
    Rel hU (Model.roundAt fmt x) x := by
  rcases h with h | h
  · rw [h, Rel, roundAt_of_onGrid onGrid_zero]; simp
  · refine (roundAt_err x).trans ?_
    have h1 : η = 2 ^ (-900 : ℤ) / 2 ^ 175 := by unfold η; norm_num
    rw [u_val, h1]
    unfold hU
    have := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2 ^ 175)
    have h2 : |x| / 2 ^ 175 ≤ |x| / 2 ^ 100 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
    linarith only [this, h2]

theorem rel_of_small {x : ℝ} {n : ℕ} (hn : n ≤ 900) (h : x = 0 ∨ 1 / 2 ^ n ≤ |x|) :
    x = 0 ∨ (2 : ℝ) ^ (-900 : ℤ) ≤ |x| := by
  refine h.imp_right fun h => le_trans ?_ h
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-! ## The last part -/

/-- `-1023`-biased exponents. -/
def haEnd (c : Nat) (Q : Binary64 → Binary64) (k0 sL s : Binary64) : Binary64 :=
  ExecFloat.Binary.fma k0 (d64 c) (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)

/-- A polynomial of the kernel: for `|s| ≤ 0.2735` and `t ≈ s²`, `Q(t)` is within `3u` of a `p` with
`s + s³·p` within `ε·|s|` of `artanh s`. -/
def HalfQ (Q : Binary64 → Binary64) (ε : ℝ) : Prop :=
  ∀ (s : ℝ) (t : Binary64), Fin64 t → |s| ≤ 2735 / 10000 → Rel hU (val t) (s * s) →
    Fin64 (Q t) ∧ |val (Q t)| ≤ 36 / 100 ∧
      ∃ p : ℝ, |val (Q t) - p| ≤ 3 * hU ∧ |s + s * (s * s) * p - Real.artanh s| ≤ ε * |s|

/-- The inner FMA, for `half_arg`. -/
theorem haInner {Q : Binary64 → Binary64} {ε L : ℝ} (hQ : HalfQ Q ε) (hL : 1 ≤ L) (hL2 : L ≤ 2)
    {sL s : Binary64} (fs : Fin64 s) (fL : Fin64 sL) (vL : val sL = L * val s)
    (h0 : val s = 0 ∨ 1 / 2 ^ 200 ≤ |val s|) (h26 : |val s| ≤ 2735 / 10000) :
    Fin64 (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL) ∧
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
    refine rel_round (rel_of_small (n := 400) (by norm_num) (h0.imp (fun h => by rw [h, zero_mul]) fun h => ?_))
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
    refine rel_round (rel_of_small (n := 700) (by norm_num) (h0.imp (fun h => by rw [h]; ring) fun h => ?_))
    have h1 : 1 / 2 ^ 401 ≤ |val (s * s)| := by
      have h2 := abs_sub_abs_le_abs_sub (val s * val s) (val (s * s))
      rw [abs_sub_comm] at h2
      have h3 : 1 / 2 ^ 400 ≤ |val s * val s| := by
        rw [abs_mul]; exact le_trans (by norm_num) (mul_le_mul h h (by norm_num) (abs_nonneg _))
      have h4 := mul_le_mul_of_nonneg_right hU1 (abs_nonneg (val s * val s))
      have h5 : (1 : ℝ) / 2 ^ 401 = 1 / 2 ^ 400 / 2 := by norm_num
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
  have fi := fma_fin fm fq fL (big64 (bi.trans (by norm_num)))
  have vi := fma_val fi
  have ri : Rel hU (val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL))
      (val (sL * (s * s)) * val (Q (s * s)) + L * val s) := by
    rw [vi, vL]
    refine rel_round (rel_of_small (n := 300) (by norm_num) (h0.imp (fun h => ?_) fun h => ?_))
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
      refine le_trans (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 * (1 * (1 / 2 ^ 200))) ?_
      linarith only [h1, h2, h3]
  refine ⟨fi, ?_, half_inner hU0 hU1 (by linarith only [hL]) h26 rt rm hp1 bq hp2 ri⟩
  have h1 := ri.abs_le
  rw [← vL] at h1
  have := mul_le_mul_of_nonneg_right (show 1 + hU ≤ 1001 / 1000 by linarith only [hU1])
    (abs_nonneg (val (sL * (s * s)) * val (Q (s * s)) + val sL))
  linarith only [h1, this, bi]

/-! ## The power of two -/

/-- `2^k`. -/
def haP (kk : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits (kk <<< 52).toNat

/-- `2^52 + 1023`. -/
def wMag : Nat := 0x43300000000003ff

/-- `k`: `2^52 + kk`, whose low bits are `kk`, minus `2^52 + 1023`. The conversion of a word takes nine instructions
in a vector with AVX2, and these are two on every target. -/
def haK (kk : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits (kk + 0x4330000000000000#64).toNat - d64 wMag

private theorem haK_spec {kk : BitVec 64} {k : ℕ} (hk : kk.toNat = k + 1023) (h1 : k ≤ 1000) :
    Fin64 (haK kk) ∧ val (haK kk) = k := by
  have hw : (kk + 0x4330000000000000#64).toNat = 0x43300000000003ff + k := by
    rw [BitVec.toNat_add, hk]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨fa, va⟩ := Mathri.Log.lf_word_fin (a := 0x43300000000003ff + k) (by omega) (by omega)
  have hv : wordAbs (0x43300000000003ff + k) = 2 ^ 52 + 1023 + (k : ℝ) := by
    unfold wordAbs
    rw [show (0x43300000000003ff + k) % 2 ^ 52 = 1023 + k by omega,
      show (0x43300000000003ff + k) / 2 ^ 52 = 1075 by omega]
    push_cast; norm_num; ring
  obtain ⟨fm, vm⟩ := of_decodes (w := wMag) (q := 2 ^ 52 + 1023) (by decide +kernel)
  push_cast at vm
  have e : val (ExecFloat.Binary.ofNatBits (0x43300000000003ff + k) : Binary64) - val (d64 wMag) = (k : ℤ) := by
    rw [va, hv, show val (d64 wMag) = _ from vm]; push_cast; ring
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast h1
  unfold haK
  rw [hw]
  have f := sub_fin fa fm (by
    refine (congrArg abs e).trans_le ?_
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg k)]; exact hk'.trans (by norm_num))
  refine ⟨f, (sub_exact f ?_).trans (e.trans (by push_cast; rfl))⟩
  rw [e]; exact onGrid_int k (by rw [Nat.abs_cast]; exact_mod_cast (by omega : k < 2 ^ 53))

/-- A positive normal binary64 in `[2^-1000, 2^1000]` as `2^e·(1 + f)`, and its word. -/
theorem word_split {x : Binary64} (hx : Fin64 x) (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val x) :
    ∃ (e : ℕ) (m : ℕ), ExecFloat.Binary.toNatBits x = e * 2 ^ 52 + m ∧ m < 2 ^ 52 ∧ 1 ≤ e ∧ e < 2047 ∧
      val x = 2 ^ ((e : ℤ) - 1023) * (1 + (m : ℝ) / 2 ^ 52) := by
  have hp : 0 < val x := (two_zpow_pos _).trans_le h0
  obtain ⟨-, w1⟩ := word_pos hx hp
  have hf := (fin_iff_word64 x).1 hx
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x := by
    by_contra hc
    have h1 := abs_val_lt_of_word (x := x) (by omega)
    rw [abs_of_pos hp] at h1
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, h0]
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt (by omega)
  have hv := val_word hx (by omega)
  rw [ite_eq_left (by omega), one_mul, hm] at hv
  refine ⟨ExecFloat.Binary.toNatBits x / 2 ^ 52, ExecFloat.Binary.toNatBits x % 2 ^ 52, by omega,
    by omega, by omega, by omega, ?_⟩
  rw [hv]
  unfold wordAbs
  rw [show (((ExecFloat.Binary.toNatBits x / 2 ^ 52 : ℕ) : ℤ) - 1075) =
    ((ExecFloat.Binary.toNatBits x / 2 ^ 52 : ℕ) : ℤ) - 1023 + -52 by ring, zpow_add₀ (by norm_num)]
  push_cast
  rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
  ring

set_option maxRecDepth 8000 in
/-- The word of `2^k` and `k`, for `0 ≤ k ≤ 1000`. -/
theorem haPK_spec {kk : BitVec 64} {k : ℕ} (hk : kk.toNat = k + 1023) (h1 : k ≤ 1000) :
    Fin64 (haP kk) ∧ val (haP kk) = 2 ^ (k : ℤ) ∧ Fin64 (haK kk) ∧ val (haK kk) = k := by
  have hw : (kk <<< 52).toNat = (k + 1023) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, hk, Nat.shiftLeft_eq]; omega
  obtain ⟨f1, v1⟩ := Mathri.Log.lf_word_fin (a := (k + 1023) * 2 ^ 52) (by omega) (by omega)
  obtain ⟨f2, v2⟩ := haK_spec hk h1
  rw [Mathri.Log.lf_wordAbs_exp, show (((k + 1023 : ℕ) : ℤ) - 1023) = k by push_cast; ring] at v1
  unfold haP
  rw [hw]
  exact ⟨f1, v1, f2, v2⟩

/-- The last FMA. -/
theorem haEnd_spec {c : Nat} {C : ℚ} (hc : decodes c C = true) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    {Q : Binary64 → Binary64} {k0 sL s : Binary64} {k : ℕ} (fk : Fin64 k0) (vk : val k0 = k) (hk : k ≤ 1000)
    (fi : Fin64 (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL))
    (bi : |val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)| ≤ 1)
    (h0 : 1 / 2 ^ 100 ≤ |(k : ℝ) * C + val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)|) :
    Fin64 (haEnd c Q k0 sL s) ∧ Rel hU (val (haEnd c Q k0 sL s))
      ((k : ℝ) * C + val (ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL)) := by
  obtain ⟨fc, vc⟩ := of_decodes hc
  have hC0' : (0 : ℝ) ≤ C := by exact_mod_cast hC0
  have hC1' : (C : ℝ) ≤ 1 := by exact_mod_cast hC1
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  unfold haEnd
  set i := ExecFloat.Binary.fma (sL * (s * s)) (Q (s * s)) sL
  have b : |val k0 * val (d64 c) + val i| ≤ 2 ^ 64 := by
    rw [vk, vc]
    have h1 := abs_add_le ((k : ℝ) * C) (val i)
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hC0')] at h1
    have h2 := mul_le_mul hk' hC1' hC0' (by norm_num)
    linarith only [h1, h2, bi]
  have f := fma_fin fk fc fi (big64 b)
  refine ⟨f, ?_⟩
  rw [fma_val f, vk, vc]
  exact rel_round (rel_of_small (n := 100) (by norm_num) (.inr h0))

end Mathri.Asinh
