/-
**The fallback of the binary32 `atan2pi` programs represents `v`** (`a2pFb_rep`): on `0 < a ≤ b`
(binary32 values) it is `v` itself (`a = b`: `1/4` or `3/4`), or a binary64 in the same open cell
of the 25-bit grid as `v = a2fG(a/b)/π`, under the table-maker's-dilemma bound `A2pFar` (the axiom
`Mathri.TMD.atan2pif_tmd` for `a` and, for `x > 0`, `|y| ≤ |x|`, every binary32 `a' < b`).
-/
module

public import Mathri.Atanpi.F32.CR.Atan2FbCase
public import Mathri.Atan2.F32.Kernel
import Mathri.Atan2.F32.Tiny
import Mathri.Atanpi.F32.Atan2Ends
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Interval
import Mathri.F32.Sign
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.F32 (g25 cellIdx)
open Mathri.Atan (ArcAccData ArcAccInst ArcLinOK)
open Mathri.Atan2 (a2fG a2fV A2Pre arcOut32 arcOut32T arcOut32_spec arcOut32T_spec quot_spec
  outRN outT a2fAccIRG)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- **`v` is far from `1/2` and `1`** away from `x > 0`, `|y| ≤ |x|` when `Q ≥ 2^-41`: with the
table-maker's-dilemma bound for the other points, `v` is far from the whole grid. -/
private theorem far_all {xpos inv : Bool} {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q ≤ 1)
    (hQ41 : ¬(xpos = true ∧ inv = false) → 1 / 2 ^ 41 ≤ Q)
    (hT : ∀ n, g25 n ≠ 1 / 2 → g25 n ≠ 1 →
      a2fG xpos inv Q * (1 / π) / 2 ^ 80 < |a2fG xpos inv Q * (1 / π) - g25 n|) (n : ℕ) :
    a2fG xpos inv Q * (1 / π) / 2 ^ 80 < |a2fG xpos inv Q * (1 / π) - g25 n| := by
  have hp := pi_gt_three
  have hp4 := pi_lt_four
  have hip : 1 / 4 < 1 / π := one_div_lt_one_div_of_lt (by positivity) hp4
  have hpp : π / 2 * (1 / π) = 1 / 2 := by field_simp
  have hp1 : π * (1 / π) = 1 := by field_simp
  have hφ1 : arctan Q ≤ π / 4 := Mathri.Real.arctan_le_pi_div_four hQ1
  have hφh := Mathri.Atan2.atan_half hQ0.le hQ1
  set d := arctan Q * (1 / π) with hdd
  have hd1 : d ≤ 1 / 4 := by
    rw [hdd]
    calc arctan Q * (1 / π) ≤ π / 4 * (1 / π) := mul_le_mul_of_nonneg_right hφ1 (by positivity)
      _ = 1 / 4 := by field_simp
  have hd0 : Q / 8 ≤ d := by
    rw [hdd]
    have : Q / 2 * (1 / 4) ≤ arctan Q * (1 / π) :=
      mul_le_mul hφh hip.le (by norm_num) (by linarith only [hφh, hQ0])
    linarith only [this]
  have hQd : 0 < d := by linarith only [hd0, hQ0]
  by_cases h1 : g25 n = 1 / 2
  · rw [h1]
    cases xpos <;> cases inv
    · have e : a2fG false false Q * (1 / π) = 1 - d := by
        simp only [a2fG, Bool.false_eq_true, ite_false]; rw [sub_mul, hp1, hdd]
      rw [e, abs_of_pos (by linarith only [hd1])]; linarith only [hd1, hQd]
    · have e : a2fG false true Q * (1 / π) = 1 / 2 + d := by
        simp only [a2fG, Bool.false_eq_true, ite_false, ite_true]; rw [add_mul, hpp]
      have := hQ41 (by simp)
      rw [e, show 1 / 2 + d - 1 / 2 = d by ring, abs_of_pos hQd]
      linarith only [hd1, hd0, this]
    · have e : a2fG true false Q * (1 / π) = d := by
        simp only [a2fG, ite_true, Bool.false_eq_true, ite_false]; rw [hdd]
      rw [e, abs_of_neg (by linarith only [hd1])]; linarith only [hd1, hQd]
    · have e : a2fG true true Q * (1 / π) = 1 / 2 - d := by
        simp only [a2fG, ite_true]; rw [sub_mul, hpp]
      have := hQ41 (by simp)
      rw [e, show 1 / 2 - d - 1 / 2 = -d by ring, abs_neg, abs_of_pos hQd]
      linarith only [hd1, hd0, this]
  by_cases h2 : g25 n = 1
  · rw [h2]
    cases xpos <;> cases inv
    · have e : a2fG false false Q * (1 / π) = 1 - d := by
        simp only [a2fG, Bool.false_eq_true, ite_false]; rw [sub_mul, hp1, hdd]
      have := hQ41 (by simp)
      rw [e, show 1 - d - 1 = -d by ring, abs_neg, abs_of_pos hQd]
      linarith only [hd1, hd0, this]
    · have e : a2fG false true Q * (1 / π) = 1 / 2 + d := by
        simp only [a2fG, Bool.false_eq_true, ite_false, ite_true]; rw [add_mul, hpp]
      rw [e, abs_of_neg (by linarith only [hd1])]; linarith only [hd1, hQd]
    · have e : a2fG true false Q * (1 / π) = d := by
        simp only [a2fG, ite_true, Bool.false_eq_true, ite_false]; rw [hdd]
      rw [e, abs_of_neg (by linarith only [hd1])]; linarith only [hd1, hQd]
    · have e : a2fG true true Q * (1 / π) = 1 / 2 - d := by
        simp only [a2fG, ite_true]; rw [sub_mul, hpp]
      rw [e, abs_of_neg (by linarith only [hd1, hQd])]; linarith only [hd1, hQd]
  exact hT n h1 h2

/-- The accurate branch of the fallback. -/
def a2pAccFB (pool : Nat → Binary32) (BT BR : Exp [.u64, .u64, .u64, .u64] .u32) (a b : Binary64)
    (xpos inv : Bool) : Binary64 :=
  let ks := a2pKs (a / b) xpos inv
  let wa := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) + ks
  let wb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)
  let T := BT.evalP pool (accEnvW wa wb xpos inv)
  let R := BR.evalP pool (accEnvW wa wb xpos inv)
  ExecFloat.Binary.ofNatBits ((((T.setWidth 64 + R.setWidth 64) <<< 28) + wRepC - ks).toNat)

theorem accEnvW_word (wa wb : BitVec 64) (xpos inv : Bool) :
    (accEnvW wa wb xpos inv).word 0 = wa ∧ (accEnvW wa wb xpos inv).word 1 = wb ∧
      (accEnvW wa wb xpos inv).word 2 = (if (!xpos) = true then 1 else 0) ∧
      (accEnvW wa wb xpos inv).word 3 = (if inv = true then 1 else 0) := by
  cases xpos <;> cases inv <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem onGrid_scale {x : ℝ} (h : F32.OnGrid x) (k : ℕ) : F32.OnGrid (x * 2 ^ k) := by
  obtain ⟨m, e, hx, hm, he⟩ := h
  refine ⟨m, e + k, ?_, hm, by omega⟩
  rw [hx, zpow_add₀ (by norm_num), zpow_natCast]; ring

/-- The shift `k` and the scaled quotient `Q·2^k`. -/
private theorem kQ_facts {E : ℕ} {q Q : ℝ} (hE1 : 745 ≤ E) (hE2 : E ≤ 1023)
    (b1 : (2 : ℝ) ^ ((E : ℤ) - 1023) ≤ q) (b2 : q < 2 ^ ((E : ℤ) - 1022))
    (h1 : q ≤ Q * (1 + 1 / 2 ^ 52)) (h2 : Q * (1 - 1 / 2 ^ 52) ≤ q) (hQ1 : Q < 1) (hQ0 : 0 < Q)
    {xpos inv : Bool} (hthr : ¬(xpos = true ∧ inv = false) → 1 / 2 ^ 40 ≤ q) {k : ℕ}
    (hk : k = if xpos = true ∧ inv = false ∧ E < 976 then 976 - E else 0) :
    k ≤ 231 ∧ Q * 2 ^ k < 1 ∧ 1 / 2 ^ 48 ≤ Q * 2 ^ k ∧
      (¬(xpos = true ∧ inv = false) → 1 / 2 ^ 41 ≤ Q * 2 ^ k) ∧
      (k ≠ 0 → xpos = true ∧ inv = false ∧ Q * 2 ^ k < 1 / 2 ^ 45) := by
  by_cases c : xpos = true ∧ inv = false ∧ E < 976
  · rw [ite_eq_left c] at hk
    obtain ⟨cx, ci, cE⟩ := c
    have e1 : (2 : ℝ) ^ ((E : ℤ) - 1023) * 2 ^ k = 1 / 2 ^ 47 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), hk]
      rw [show ((E : ℤ) - 1023 + ((976 - E : ℕ) : ℤ)) = -47 by omega]; norm_num
    have e2 : (2 : ℝ) ^ ((E : ℤ) - 1022) * 2 ^ k = 1 / 2 ^ 46 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), hk]
      rw [show ((E : ℤ) - 1022 + ((976 - E : ℕ) : ℤ)) = -46 by omega]; norm_num
    have hc : (0 : ℝ) < 2 ^ k := by positivity
    have l1 := mul_le_mul_of_nonneg_right (b1.trans h1) hc.le
    have l2 := mul_lt_mul_of_pos_right (lt_of_le_of_lt h2 b2) hc
    rw [e1] at l1; rw [e2] at l2
    have l1' : 1 / 2 ^ 47 ≤ Q * 2 ^ k * (1 + 1 / 2 ^ 52) := by linarith only [l1]
    have l2' : Q * 2 ^ k * (1 - 1 / 2 ^ 52) < 1 / 2 ^ 46 := by linarith only [l2]
    have hQk0 : 0 < Q * 2 ^ k := by positivity
    have u1 : Q * 2 ^ k < 1 / 2 ^ 45 := by nlinarith only [l2', hQk0]
    refine ⟨by omega, by linarith only [u1], by nlinarith only [l1', hQk0],
      fun h => absurd ⟨cx, ci⟩ h, fun _ => ⟨cx, ci, u1⟩⟩
  · rw [ite_eq_right c] at hk
    subst hk
    simp only [pow_zero, mul_one]
    refine ⟨by omega, hQ1, ?_, ?_, fun h => absurd rfl h⟩
    · by_cases cc : xpos = true ∧ inv = false
      · have hE : 976 ≤ E := by
          by_contra h; exact c ⟨cc.1, cc.2, by omega⟩
        have : (2 : ℝ) ^ (-47 : ℤ) ≤ 2 ^ ((E : ℤ) - 1023) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have l : (2 : ℝ) ^ (-47 : ℤ) ≤ Q * (1 + 1 / 2 ^ 52) := this.trans (b1.trans h1)
        norm_num at l
        nlinarith only [l, hQ0]
      · have l := (hthr cc).trans h1
        nlinarith only [l, hQ0]
    · intro cc
      have l := (hthr cc).trans h1
      nlinarith only [l, hQ0]

/-- **Scaling**: for `Q·2^k < 2^-45`, `atan(Q·2^k)/π` is within `2^-89` (relative) of `2^k·atan(Q)/π`. -/
private theorem scale_close {Q : ℝ} (hQ0 : 0 < Q) (k : ℕ) (hk : Q * 2 ^ k < 1 / 2 ^ 45) :
    |2 ^ k * (arctan Q * (1 / π)) - arctan (Q * 2 ^ k) * (1 / π)| ≤
      arctan (Q * 2 ^ k) * (1 / π) / 2 ^ 89 := by
  have hc : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h := atan_scale hQ0 hc
  rw [mul_comm (2 ^ k : ℝ) Q] at h
  set x := Q * 2 ^ k with hx
  have hx0 : 0 < x := by positivity
  have hh := Mathri.Atan2.atan_half hx0.le (by linarith only [hk])
  have hx2 : x ^ 2 ≤ 1 / 2 ^ 90 := by
    have : x ^ 2 < (1 / 2 ^ 45) ^ 2 := pow_lt_pow_left₀ hk hx0.le (by norm_num)
    linarith only [this, show ((1 : ℝ) / 2 ^ 45) ^ 2 = 1 / 2 ^ 90 by norm_num]
  have h3 : x ^ 3 ≤ arctan x / 2 ^ 89 := by
    have : x ^ 3 = x * x ^ 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hx2 hx0.le
    linarith only [this, hh]
  have e : 2 ^ k * (arctan Q * (1 / π)) - arctan x * (1 / π) = -(arctan x - 2 ^ k * arctan Q) * (1 / π) := by
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
  have := mul_le_mul_of_nonneg_right (h.trans h3) (by positivity : (0 : ℝ) ≤ 1 / π)
  linarith only [this]

/-- **The cell of the representative**: `(N + 1/2)·2^(K-k)` is in the cell of `v` when `v'` is
`2^-80` (relative) inside `(N·2^K, (N+1)·2^K)` and within `2^-89` of `2^k·v`. -/
private theorem cell_scale {N : ℕ} {K : ℤ} {k : ℕ} {v v' : ℝ} (hN : 2 ^ 24 ≤ N) (hv'0 : 0 < v')
    (hv'1 : v' ≤ 13 / 10) (c1 : (N : ℝ) * 2 ^ K + v' / 2 ^ 80 < v')
    (c2 : v' + v' / 2 ^ 80 < ((N : ℝ) + 1) * 2 ^ K) (hc : |2 ^ k * v - v'| ≤ v' / 2 ^ 89) :
    0 < ((N : ℝ) + 1 / 2) * 2 ^ (K - (k : ℤ)) ∧ ((N : ℝ) + 1 / 2) * 2 ^ (K - (k : ℤ)) ≤ 2 ∧
      SameCell v (((N : ℝ) + 1 / 2) * 2 ^ (K - (k : ℤ))) := by
  have hs : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have hc1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hc0 : (0 : ℝ) < 2 ^ k := by positivity
  have e : (2 : ℝ) ^ (K - (k : ℤ)) = 2 ^ K / 2 ^ k := by rw [zpow_sub₀ (by norm_num), zpow_natCast]
  set s : ℝ := 2 ^ K
  set c : ℝ := 2 ^ k
  rw [e]
  have hN' : (2 : ℝ) ^ 24 ≤ N := by exact_mod_cast hN
  have hc' := abs_le.1 hc
  have d1 : (N : ℝ) * s < c * v := by linarith only [c1, hc'.1, hv'0]
  have d2 : c * v < ((N : ℝ) + 1) * s := by linarith only [c2, hc'.2, hv'0]
  have hNs : (N : ℝ) * s < 13 / 10 := by linarith only [c1, hv'1, hv'0]
  have hs24 : 2 ^ 24 * s ≤ N * s := mul_le_mul_of_nonneg_right hN' hs.le
  have hN1 : ((N : ℝ) + 1) * s < 2 := by linarith only [hNs, hs24]
  have f1 : (N : ℝ) * (s / c) < v := by
    rw [← mul_div_assoc, div_lt_iff₀ hc0]; linarith only [d1]
  have f2 : v < ((N : ℝ) + 1) * (s / c) := by
    rw [← mul_div_assoc, lt_div_iff₀ hc0]; linarith only [d2]
  have hsc : s / c ≤ s := div_le_self hs.le hc1
  have hsc0 : 0 < s / c := div_pos hs hc0
  have g2 : ((N : ℝ) + 1) * (s / c) ≤ ((N : ℝ) + 1) * s :=
    mul_le_mul_of_nonneg_left hsc (by positivity)
  have z1 : (N : ℝ) * (s / c) < ((N : ℝ) + 1 / 2) * (s / c) := by nlinarith only [hsc0]
  have z2 : ((N : ℝ) + 1 / 2) * (s / c) < ((N : ℝ) + 1) * (s / c) := by nlinarith only [hsc0]
  have hz0 : 0 < ((N : ℝ) + 1 / 2) * (s / c) := by positivity
  refine ⟨hz0, by linarith only [z2, g2, hN1], ?_⟩
  have := sameCell_of_mult (K := K - k) (N := N) hN (v := v) (z := ((N : ℝ) + 1 / 2) * (s / c))
  rw [e] at this
  exact this f1 f2 (by linarith only [f2, g2, hN1]) z1 z2

/-- **The accurate branch**, on `a < b` with `q0 ≥ 2^-40` unless `x > 0`, `|y| ≤ |x|`. -/
theorem fb_acc (pool : ℕ → Binary32) {D : ArcAccData} (hD : ArcAccInst D) (hL : ArcLinOK D = true)
    {a b : Binary64} (haf : Fin64 a) (hbf : Fin64 b) (hag : F32.OnGrid (val a)) (ha0 : 0 < val a)
    (hb1 : val b < 2 ^ (128 : ℤ)) (hab : val a < val b) {xpos inv : Bool}
    (hthr : ¬(xpos = true ∧ inv = false) → 1 / 2 ^ 40 ≤ val (a / b))
    (far : A2pFar xpos inv (val a) (val b)) :
    Rep (a2fG xpos inv (val a / val b) * (1 / π)) (a2pAccFB pool (a2pBT D) (a2pBR D) a b xpos inv) := by
  have hb0 : 0 < val b := ha0.trans hab
  obtain ⟨hqf, -, hqe, hq1, hQlo, -⟩ := quot_spec haf hbf hag ha0 hb0 hb1 hab.le
  obtain ⟨hE1, hE2, b1, b2, h1, h2⟩ := q0_exp hqf hQlo hq1 hqe
  have hks := ks_val (a / b) xpos inv
  set Q := val a / val b with hQd
  set E := ExecFloat.Binary.toNatBits (a / b) / 2 ^ 52 with hEd
  obtain ⟨k, hkd⟩ : ∃ k : ℕ, k = if xpos = true ∧ inv = false ∧ E < 976 then 976 - E else 0 :=
    ⟨_, rfl⟩
  rw [← hkd] at hks
  have hQ0 : 0 < Q := div_pos ha0 hb0
  obtain ⟨hk, hQk1, hQk48, hQk41, hk0⟩ :=
    kQ_facts hE1 hE2 b1 b2 h1 h2 ((div_lt_one hb0).2 hab) hQ0 hthr hkd
  -- `a' = a·2^k`
  have ha149 : 1 / 2 ^ 149 ≤ val a := by
    have := pos_ge149 hag ha0; norm_num at this ⊢; exact this
  have hab128 : val a < 2 ^ 128 := by
    have : val b < 2 ^ 128 := by norm_num at hb1 ⊢; exact hb1
    linarith only [this, hab]
  obtain ⟨haf', hav', hab'⟩ := scale_a haf ha149 hab128 hk
  set a' : Binary64 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits a + k * 2 ^ 52)
  have ha63 := (Mathri.Atan2.word_pos haf (le_trans (by norm_num) ha149)).1
  have hwa : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) + a2pKs (a / b) xpos inv).toNat =
      ExecFloat.Binary.toNatBits a' := by
    rw [hab', BitVec.toNat_add, hks, BitVec.toNat_ofNat]; omega
  have hwb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)).toNat = ExecFloat.Binary.toNatBits b := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 b)
  have hQ' : val a' / val b = Q * 2 ^ k := by rw [hav', hQd]; ring
  have ha'b : val a' < val b := by
    have := mul_lt_mul_of_pos_right hQk1 hb0
    rw [← hQ', div_mul_cancel₀ _ hb0.ne'] at this; linarith only [this]
  have ha'0 : 0 < val a' := by rw [hav']; positivity
  have haa' : val a ≤ val a' := by
    rw [hav']; exact le_mul_of_one_le_right ha0.le (one_le_pow₀ (by norm_num))
  have ha1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a' := le_trans (by norm_num) (ha149.trans haa')
  obtain ⟨hPre, hG50, hG39, hV⟩ := a2pV_spec hD haf' hbf ha1022 ha'b.le
    (by rw [hQ']; linarith only [hQk48]) xpos inv (fun _ _ => by rw [hQ']; linarith only [hQk48])
  rw [hQ'] at hG50 hG39 hV
  -- the words of the accurate path
  obtain ⟨w0, w1, w2, w3⟩ := accEnvW_word (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) +
    a2pKs (a / b) xpos inv) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)) xpos inv
  rw [← hwa, ← hwb] at hPre
  have hP := a2pP_lt hD
  unfold a2pAccFB
  simp only
  rw [a2pAccT_eval pool hL hP _ w0 w1 w2 w3 hPre, a2pAccR_eval pool hL hP _ w0 w1 w2 w3 hPre]
  rw [hwa, hwb] at hPre ⊢
  set V := a2fV D (ExecFloat.Binary.toNatBits a') (ExecFloat.Binary.toNatBits b) (!xpos) inv
  set W := a2pW D V
  set G' := a2fG xpos inv (Q * 2 ^ k) with hG'd
  have hW := a2pW_spec hD hG50 hV
  have hWlo := a2pW_lo D V
  have hWhi := a2pW_hi hP hPre.2.2.2.2
  -- `f = W/2^190` and `v' = G'/π`
  have hpi := pi_gt_three
  have hpi4 := pi_lt_four
  have hip1 : 1 / π < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hpi
  have hip2 : 1 / 4 < 1 / π := one_div_lt_one_div_of_lt (by positivity) hpi4
  set v' := G' * (1 / π) with hv'd
  have hv'0 : 1 / 2 ^ 52 ≤ v' := by
    have := mul_le_mul hG50 hip2.le (by norm_num) (by linarith only [hG50])
    linarith only [this]
  have hv'1 : v' ≤ 13 / 10 := by
    have := mul_le_mul hG39 hip1.le (by positivity) (by norm_num)
    linarith only [this]
  have hfv : |(W : ℝ) / 2 ^ 190 - v'| ≤ v' / 2 ^ 127 := by
    have e : (W : ℝ) / 2 ^ 190 - v' = ((W : ℝ) - v' * 2 ^ 190) / 2 ^ 190 := by field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 190), div_le_iff₀ (by positivity)]
    have : v' * 2 ^ 190 / 2 ^ 128 ≤ v' / 2 ^ 127 * 2 ^ 190 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hv'0]
    linarith only [hW, this]
  have hf53 : 1 / 2 ^ 53 ≤ (W : ℝ) / 2 ^ 190 := by
    have := (abs_le.1 hfv).1
    nlinarith only [this, hv'0]
  obtain ⟨ht1, hr⟩ := tr_words hWlo hWhi hf53
  obtain ⟨-, -, -, l1, l2, ht2⟩ := arcOut32T_spec hWlo hWhi
  obtain ⟨-, hrv⟩ := arcOut32_spec hWlo hWhi false
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hrv
  -- far from the grid
  have far' : ∀ n, v' / 2 ^ 80 < |v' - g25 n| := by
    have hT := far (val a') (by rw [hav']; exact onGrid_scale hag k) ha'0 ha'b (by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · left; rw [hav', h0]; simp
      · right; exact ⟨(hk0 (by omega)).1, (hk0 (by omega)).2.1⟩)
    rw [hQ'] at hT
    exact far_all (by positivity) hQk1.le hQk41 hT
  obtain ⟨hrt, c1, c2⟩ := rep_cell ht1 ht2 l1 l2 hfv (by linarith only [hv'0]) far' hr hrv
  obtain ⟨zf, zv⟩ := rep_word ht1 ht2 hrt hk hks
  have hcl : |2 ^ k * (a2fG xpos inv Q * (1 / π)) - v'| ≤ v' / 2 ^ 89 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · have e : 2 ^ k * (a2fG xpos inv Q * (1 / π)) = v' := by
        rw [hv'd, hG'd, h0, pow_zero, mul_one, one_mul]
      rw [e, sub_self, abs_zero]
      exact div_nonneg (by linarith only [hv'0]) (by positivity)
    · obtain ⟨cx, ci, cQ⟩ := hk0 (by omega)
      subst cx ci
      have := scale_close hQ0 k cQ
      rw [hv'd, hG'd]
      simpa only [a2fG, ite_true, Bool.false_eq_true, ite_false] using this
  obtain ⟨z0, z2, zc⟩ := cell_scale (by omega) (by linarith only [hv'0]) hv'1 c1 c2 hcl
  refine ⟨zf, ?_, ?_, .inr ?_⟩
  · rw [zv]; exact z0
  · rw [zv]; exact z2
  · rw [zv]; exact zc

theorem thr_val (xpos inv : Bool) :
    Fin64 (a2pThr xpos inv) ∧
      val (a2pThr xpos inv) = if xpos = true ∧ inv = false then 0 else 1 / 2 ^ 40 := by
  obtain ⟨f0, v0⟩ := f64cst (w := 0) (q := 0) (by decide +kernel) (r := 0) (by norm_num)
  obtain ⟨f1, v1⟩ := f64cst (w := w2m40) (q := 1 / 2 ^ 40) (by decide +kernel) (r := 1 / 2 ^ 40)
    (by norm_num)
  cases xpos <;> cases inv
  · rw [show a2pThr false false = f64w w2m40 from rfl, ite_eq_right (by simp)]; exact ⟨f1, v1⟩
  · rw [show a2pThr false true = f64w w2m40 from rfl, ite_eq_right (by simp)]; exact ⟨f1, v1⟩
  · rw [show a2pThr true false = f64w 0 from rfl, ite_eq_left (by simp)]; exact ⟨f0, v0⟩
  · rw [show a2pThr true true = f64w w2m40 from rfl, ite_eq_right (by simp)]; exact ⟨f1, v1⟩

/-- **The fallback represents `v = a2fG(a/b)/π`** on `0 < a ≤ b`, binary32 values, under the
table-maker's-dilemma bound `A2pFar`. -/
theorem a2pFb_rep (pool : ℕ → Binary32) {D : ArcAccData} (hD : ArcAccInst D)
    (hL : ArcLinOK D = true) {a b : Binary64} (haf : Fin64 a) (hbf : Fin64 b)
    (hag : F32.OnGrid (val a)) (ha0 : 0 < val a) (hb1 : val b < 2 ^ (128 : ℤ))
    (hab : val a ≤ val b) {xpos inv : Bool} (far : A2pFar xpos inv (val a) (val b)) :
    Rep (a2fG xpos inv (val a / val b) * (1 / π)) (a2pFbFB pool (a2pBT D) (a2pBR D) a b xpos inv) := by
  have hb0 : 0 < val b := lt_of_lt_of_le ha0 hab
  unfold a2pFbFB
  by_cases heq : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b
  · rw [ite_eq_left (by rw [heq]; exact decide_eq_true rfl)]
    exact fb_exact heq hb0 xpos inv
  have hne : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) ≠
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 a),
      Nat.mod_eq_of_lt (toNatBits_lt64 b)] at this
    exact heq this
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hne)]
  have hlt : val a < val b := lt_of_le_of_ne hab (fun h => heq (word64_eq haf hbf ha0 hb0 h))
  obtain ⟨hqf, -, hqe, hq1, hQlo, -⟩ := quot_spec haf hbf hag ha0 hb0 hb1 hab
  obtain ⟨-, -, -, -, -, h2⟩ := q0_exp hqf hQlo hq1 hqe
  obtain ⟨tf, tv⟩ := thr_val xpos inv
  by_cases hn : val (a / b) < val (a2pThr xpos inv)
  · rw [ite_eq_left (decide_eq_true ((lt_iff hqf tf).2 hn))]
    have hxi : ¬(xpos = true ∧ inv = false) := by
      intro h
      rw [tv, ite_eq_left h] at hn
      have : 0 ≤ val (a / b) := by
        have := (div_pos ha0 hb0).le
        linarith only [h2, this, mul_nonneg this (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 52)]
      linarith only [this, hn]
    rw [tv, ite_eq_right hxi] at hn
    have hQ0 := div_pos ha0 hb0
    exact fb_near hQ0 (by nlinarith only [h2, hn, hQ0]) hxi
  · rw [ite_eq_right (fun h => hn ((lt_iff hqf tf).1 (of_decide_eq_true h)))]
    refine fb_acc pool hD hL haf hbf hag ha0 hb1 hlt (fun hxi => ?_) far
    rw [tv, ite_eq_right hxi] at hn
    exact not_lt.1 hn

end Mathri.Atanpi
