/-
The exact path of the correctly rounded binary64 `pow` takes every midpoint, word by word: from the
facts of `Mathri.Pow.px_mid_pos` and `px_mid_neg` on the stripped `mx`, `ex`, `my`, `ey`, its
checks pass, `pxOKA` where `mx = 1` (`px_midA`) and `pxOKB` elsewhere (`px_midB`, through
`px_midW`).
-/
module

import Mathri.Pow.F64.CR.ExactSound
public import Mathri.Pow.F64.CR.MidArith

@[expose] public section

namespace Mathri.Pow

open Mathri.IR.Lin (bv_shr)
set_option exponentiation.threshold 2000

/-- `2^k` divides `d` where it divides `d·N` with `N` odd or `k = 0`. -/
private theorem px_dvd_of_mul {k N : ℕ} {d e : ℤ} (hN : N % 2 = 1 ∨ k = 0) (h : d * N = e * 2 ^ k) :
    (2 ^ k : ℤ) ∣ d := by
  rcases hN with hN | rfl
  · have hc : Nat.Coprime (2 ^ k) N :=
      Nat.Coprime.pow_left k (Nat.coprime_two_left.2 (Nat.odd_iff.2 hN))
    refine Int.dvd_of_dvd_mul_right_of_gcd_one (b := (N : ℤ)) ⟨e, ?_⟩ ?_
    · rw [mul_comm, h, mul_comm]
    · have : Int.gcd ((2 ^ k : ℕ) : ℤ) (N : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hc
      exact_mod_cast this
  · simp

set_option maxRecDepth 100000 in
/-- **`mx = 1`**: `x = 2^(ex-1075)`, `y = ±N/2^k` with `(ex - 1075)·(±N) = -1075·2^k` pass `pxOKA`. -/
theorem px_midA {ex my ey sy : BitVec 64} {k N : ℕ} (hex1 : 1 ≤ ex.toNat) (hex : ex.toNat ≤ 2110)
    (hmy : my.toNat % 2 = 1)
    (hshape : (ey.toNat < 1075 ∧ k = 1075 - ey.toNat ∧ N = my.toNat) ∨
      (1075 ≤ ey.toNat ∧ k = 0 ∧ N = my.toNat * 2 ^ (ey.toNat - 1075)))
    (hsy : (sy = 0#64 ∧ ((ex.toNat : ℤ) - 1075) * N = -(1075 * 2 ^ k)) ∨
      (sy = 1#64 ∧ ((ex.toNat : ℤ) - 1075) * N = 1075 * 2 ^ k)) :
    pxOKA sy ey my ex = true := by
  have hdN : (((ex.toNat : ℤ) - 1075) * N).natAbs = 1075 * 2 ^ k := by
    rcases hsy with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · rw [Int.natAbs_neg]; norm_cast
    · norm_cast
  -- `D = |ex - 1075|`, `D·N = 1075·2^k`
  set D := (pxD ex).toNat with hDd
  have hDv : D = ((ex.toNat : ℤ) - 1075).natAbs := by
    rw [hDd]; unfold pxD
    by_cases h : ex.toNat < 1075
    · rw [ite_eq_left (by simpa using h), bv_rsub_small (by norm_num) h.le]; omega
    · rw [ite_eq_right (by simpa using h), bv_sub_small (by norm_num) (by omega)]; omega
  have hD : D * N = 1075 * 2 ^ k := by rw [hDv, ← Int.natAbs_natCast N, ← Int.natAbs_mul, hdN]
  have hD1074 : D ≤ 1074 := by rw [hDv]; omega
  -- `ey = 1075` where `y` is an integer
  have hey : ey.toNat ≤ 1075 := by
    by_contra h
    rcases hshape with ⟨h1, -, -⟩ | ⟨-, h2, h3⟩
    · omega
    · obtain ⟨j, hj⟩ : ∃ j, ey.toNat - 1075 = j + 1 := ⟨ey.toNat - 1075 - 1, by omega⟩
      rw [h3, hj, pow_succ, h2] at hD
      have : D * (my.toNat * 2 ^ j) * 2 % 2 = 1075 * 2 ^ 0 % 2 := by rw [← hD]; ring_nf
      rw [Nat.mul_mod_left] at this
      norm_num at this
  have hshape' : k = 1075 - ey.toNat ∧ N = my.toNat := by
    rcases hshape with ⟨-, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h2, h3⟩
    · have : ey.toNat = 1075 := by omega
      rw [this] at h3 ⊢; simp at h3; exact ⟨h2, h3⟩
  obtain ⟨hk, hN⟩ := hshape'
  rw [hN] at hD
  -- `2^k ∣ D`, `k ≤ 10`
  have hdvd : 2 ^ k ∣ D := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]; exact one_dvd _
    · have hc : Nat.Coprime (2 ^ k) my.toNat :=
        Nat.Coprime.pow_left k (Nat.coprime_two_left.2 (Nat.odd_iff.2 hmy))
      exact hc.dvd_of_dvd_mul_right ⟨1075, by rw [hD]; ring⟩
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · rw [h, zero_mul] at hD; have : 0 < 1075 * 2 ^ k := by positivity
      omega
    · exact h
  have hk10 : k ≤ 10 := by
    by_contra h
    have : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.le_of_dvd hD0 hdvd
    omega
  obtain ⟨D', hD'⟩ := hdvd
  have hq : D / 2 ^ k = D' := by rw [hD', Nat.mul_div_cancel_left _ (by positivity)]
  have hmyD : my.toNat * D' = 1075 := by
    rw [hD'] at hD
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k)
      (by rw [mul_comm (2 ^ k) 1075, ← hD]; ring)
  have hD'1 : 1 ≤ D' := by
    rcases Nat.eq_zero_or_pos D' with h | h
    · rw [h, mul_zero] at hmyD; omega
    · exact h
  have hmy1075 : my.toNat ≤ 1075 := by rw [← hmyD]; exact Nat.le_mul_of_pos_right _ hD'1
  have hD'le : D' ≤ 1074 := by
    have : D' ≤ 2 ^ k * D' := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hk' : (1075#64 - ey).toNat = k := by rw [bv_rsub_small (by norm_num) hey, hk]
  have hsh : (pxD ex >>> k).toNat = D' := by rw [bv_shr, ← hDd, hq]
  have h2k : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hk10
  unfold pxOKA
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hk', Nat.mod_eq_of_lt (by omega : k < 64)]
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have hpos : (0 : ℤ) < 1075 * 2 ^ k := by positivity
    rcases hsy with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have : ex.toNat < 1075 := by
        by_contra hc
        have : (0 : ℤ) ≤ ((ex.toNat : ℤ) - 1075) * N := mul_nonneg (by omega) (by positivity)
        linarith only [this, h, hpos]
      simp only [this, ite_true]; decide
    · have : ¬ ex.toNat < 1075 := by
        intro hc
        have : ((ex.toNat : ℤ) - 1075) * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
        linarith only [this, h, hpos]
      simp only [this, ite_false]; decide
  · apply BitVec.eq_of_toNat_eq
    rw [bv_shl_small (by rw [hsh]; exact lt_of_le_of_lt (Nat.mul_le_mul hD'le h2k) (by norm_num)), hsh,
      ← hDd, hD', mul_comm]
  · apply BitVec.eq_of_toNat_eq
    rw [bv_mul_small (by rw [hsh]; exact lt_of_le_of_lt (Nat.mul_le_mul hmy1075 hD'le) (by norm_num)),
      hsh, hmyD]; rfl

set_option maxRecDepth 100000 in
/-- **The general case up to its last checks**: `mx = r^(2^k) ≠ 1`, `y = N/2^k`, `r^N < 2^54` and
`(ex - 1075)·N = (eb - 1075)·2^k` pass `pxOKBW`, with `m = r^N` and `A - B = eb`. -/
theorem px_midW {mx ex my ey : BitVec 64} {r eb k N : ℕ} (hmx1 : mx.toNat ≠ 1)
    (hmxo : mx.toNat % 2 = 1) (hmx53 : mx.toNat ≤ 2 ^ 53) (hex : ex.toNat ≤ 2110)
    (hmy : my.toNat % 2 = 1)
    (hshape : (ey.toNat < 1075 ∧ k = 1075 - ey.toNat ∧ N = my.toNat) ∨
      (1075 ≤ ey.toNat ∧ k = 0 ∧ N = my.toNat * 2 ^ (ey.toNat - 1075)))
    (hr1 : mx.toNat = r ^ 2 ^ k) (hrN : r ^ N < 2 ^ 54)
    (hd : ((ex.toNat : ℤ) - 1075) * N = ((eb : ℤ) - 1075) * 2 ^ k) :
    (∀ fin : Bool, fin = true → pxOKBW 0#64 ey my (pxQ mx ex my ey) mx fin = true) ∧
      (pxQ mx ex my ey).m.toNat = r ^ N ∧
      ((pxQ mx ex my ey).A - (pxQ mx ex my ey).B).toNat = eb := by
  -- `r ≥ 3`, `k ≤ 5`, `1 ≤ N ≤ 34`
  have hr3 : 3 ≤ r := by
    have hr0 : r ≠ 0 := by rintro rfl; rw [zero_pow (by positivity)] at hr1; omega
    have hr1' : r ≠ 1 := by rintro rfl; rw [one_pow] at hr1; exact hmx1 hr1
    have hro : r % 2 = 1 := by
      by_contra h
      have h0 : r % 2 = 0 := by omega
      have : mx.toNat % 2 = 0 := by
        rw [hr1, Nat.pow_mod, h0, zero_pow (by positivity)]; rfl
      omega
    omega
  have hk5 : k ≤ 5 := by
    by_contra h
    have h1 : 3 ^ 2 ^ 6 ≤ r ^ 2 ^ k :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        (Nat.pow_le_pow_left hr3 _)
    rw [← hr1] at h1; norm_num at h1; omega
  have hN34 : N ≤ 34 := by
    by_contra h
    have h1 : 3 ^ 35 ≤ r ^ N :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_le_pow_left hr3 _)
    norm_num at h1; omega
  have hN1 : 1 ≤ N := by
    rcases hshape with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · omega
    · rw [h]; exact Nat.mul_pos (by omega) (by positivity)
  -- the quantities
  set Q := pxQ mx ex my ey with hQ
  have qn : Q.n = if decide (ey.toNat < 1075) then my else my <<< ((ey - 1075#64).toNat % 64) := rfl
  have qk : Q.kk = if decide (ey.toNat < 1075) then 1075#64 - ey else 0#64 := rfl
  have qt : Q.t = ex + 13#64 := rfl
  have qm : Q.m = pxMulW Q.n Q.r5 pxJs Q.r5 := rfl
  have qA : Q.A = (Q.t >>> (Q.kk.toNat % 64)) * Q.n + 1075#64 := rfl
  have qB : Q.B = (1088#64 >>> (Q.kk.toNat % 64)) * Q.n := rfl
  have qr5 : Q.r5 = pxRoot Q.kk 4 (pxRoot Q.kk 3 (pxRoot Q.kk 2 (pxRoot Q.kk 1 (pxRoot Q.kk 0 mx)))) :=
    rfl
  -- `kk = k`, `n = N`, and the check on `y`
  have hyc : (if decide (ey.toNat < 1075) then
      (decide ((1075#64 - ey).toNat < 6) && decide (my.toNat < 35))
    else (decide ((ey - 1075#64).toNat < 6) && (decide (my.toNat < 35) && decide (Q.n.toNat < 35))))
      = true ∧ Q.kk.toNat = k ∧ Q.n.toNat = N := by
    rcases hshape with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hk' : (1075#64 - ey).toNat = 1075 - ey.toNat := bv_rsub_small (by norm_num) h1.le
      simp only [h1, decide_true, ite_true] at qn qk ⊢
      rw [hk', qk, qn, hk']
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    · have hsh : (ey - 1075#64).toNat = ey.toNat - 1075 := bv_sub_small (by norm_num) h1
      have hj : 2 ^ (ey.toNat - 1075) ≤ N := by
        rw [h3]; exact Nat.le_mul_of_pos_left _ (by omega)
      have hj5 : ey.toNat - 1075 ≤ 5 := by
        by_contra h
        have : 2 ^ 6 ≤ 2 ^ (ey.toNat - 1075) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hmyN : my.toNat ≤ N := by rw [h3]; exact Nat.le_mul_of_pos_right _ (by positivity)
      have hn' : Q.n.toNat = N := by
        rw [qn, ite_eq_right (by simp; omega), hsh, Nat.mod_eq_of_lt (by omega : ey.toNat - 1075 < 64),
          bv_shl_small (by rw [← h3]; omega), h3]
      have hnlt : ¬ ey.toNat < 1075 := by omega
      simp only [hnlt, decide_false, Bool.false_eq_true, ite_false] at qk ⊢
      rw [hsh, hn', qk]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega, by omega⟩, by rw [h2]; rfl, trivial⟩
  obtain ⟨hyc, hkv, hnv⟩ := hyc
  have hkm : Q.kk.toNat % 64 = k := by rw [hkv]; exact Nat.mod_eq_of_lt (by omega)
  -- the roots
  obtain ⟨a0, a1, a2, a3, a4, hr5⟩ := pxRoots_pow (kk := Q.kk) (mx := mx) (r := r) (by omega)
    (by omega) (by rw [hkv, ← hr1]; omega) (by rw [hkv]; exact hr1)
  rw [← qr5] at hr5
  -- the exponent: `ex - 1075 = 2^k·(q - c)`
  have ht : Q.t.toNat = ex.toNat + 13 := by rw [qt]; exact bv_add_small (by simp; omega)
  have hdvd : (2 ^ k : ℤ) ∣ (ex.toNat : ℤ) - 1075 := px_dvd_of_mul
    (by rcases hshape with ⟨-, -, h⟩ | ⟨-, h, -⟩
        · left; rw [h]; exact hmy
        · right; exact h) hd
  have h1088 : (2 ^ k : ℤ) ∣ 1088 := by
    interval_cases k <;> norm_num
  have htk : Q.t.toNat % 2 ^ k = 0 := by
    rw [ht]; apply Nat.mod_eq_zero_of_dvd
    have : (2 ^ k : ℤ) ∣ ((ex.toNat + 13 : ℕ) : ℤ) := by
      have := dvd_add hdvd h1088; push_cast; convert this using 1; ring
    exact_mod_cast this
  obtain ⟨q, hq⟩ : 2 ^ k ∣ Q.t.toNat := Nat.dvd_of_mod_eq_zero htk
  obtain ⟨c, hc⟩ : 2 ^ k ∣ 1088 := by exact_mod_cast h1088
  have hqv : (Q.t >>> (Q.kk.toNat % 64)).toNat = q := by
    rw [bv_shr, hkm, hq, Nat.mul_div_cancel_left _ (by positivity)]
  have hcv : (1088#64 >>> (Q.kk.toNat % 64)).toNat = c := by
    rw [bv_shr, hkm, show (1088#64).toNat = 1088 from rfl, hc, Nat.mul_div_cancel_left _ (by positivity)]
  have hq2 : q ≤ 2123 := by
    have : q ≤ 2 ^ k * q := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hc2 : c ≤ 1088 := by
    have : c ≤ 2 ^ k * c := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hAv : Q.A.toNat = q * N + 1075 := by
    rw [qA, bv_add_small, bv_mul_small, hqv, hnv]
    · rfl
    · rw [hqv, hnv]; exact lt_of_le_of_lt (Nat.mul_le_mul hq2 hN34) (by norm_num)
    · rw [bv_mul_small, hqv, hnv]
      · exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul hq2 hN34) _) (by simp)
      · rw [hqv, hnv]; exact lt_of_le_of_lt (Nat.mul_le_mul hq2 hN34) (by norm_num)
  have hBv : Q.B.toNat = c * N := by
    rw [qB, bv_mul_small, hcv, hnv]
    rw [hcv, hnv]; exact lt_of_le_of_lt (Nat.mul_le_mul hc2 hN34) (by norm_num)
  -- `A - B = eb`
  have hebz : ((q * N + 1075 : ℕ) : ℤ) - (c * N : ℕ) = eb := by
    have h1 : ((ex.toNat : ℤ) + 13) = 2 ^ k * q := by
      have : ex.toNat + 13 = 2 ^ k * q := by rw [← ht, hq]
      exact_mod_cast this
    have h2 : (1088 : ℤ) = 2 ^ k * c := by exact_mod_cast hc
    have h3 : ((ex.toNat : ℤ) - 1075) = 2 ^ k * ((q : ℤ) - c) := by linarith only [h1, h2]
    rw [h3] at hd
    have h4 : (2 ^ k : ℤ) * (((q : ℤ) - c) * N - ((eb : ℤ) - 1075)) = 0 := by
      linear_combination hd
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h (by positivity)
    · push_cast; linarith only [h]
  have hBA : Q.B.toNat ≤ Q.A.toNat := by rw [hAv, hBv]; omega
  have hABv : (Q.A - Q.B).toNat = eb := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hBA), hAv, hBv]; omega
  -- `m = r^N`
  have hmv : Q.m.toNat = r ^ N := by
    rw [qm, pxMulW_spec (by omega) (by omega) (by rw [hnv, hr5]; exact hrN), hnv, hr5]
  have hidx : (Q.n.setWidth 32).toNat % 64 = N := by
    rw [BitVec.toNat_setWidth, hnv, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun fin hfin => ?_, hmv, hABv⟩
  unfold pxOKBW
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  simp only [decide_eq_true_eq] at hyc
  refine ⟨trivial, hyc, a0, a1, a2, a3, a4, ?_, ?_, ?_, hfin⟩
  · -- the low bits of `t`
    apply BitVec.eq_of_toNat_eq
    rw [bv_low Q.t (by omega), hkv, Nat.mod_eq_of_lt (by omega : k < 64), htk]; rfl
  · -- `r ≤ pxRT[N]`
    rw [hidx, hr5]
    intro hlt
    have := (pxRT_spec hN1 hN34).2
    have : 2 ^ 54 ≤ r ^ N := le_trans this (Nat.pow_le_pow_left hlt _)
    omega
  · rw [hAv, hBv]; omega

set_option maxRecDepth 100000 in
/-- **The general case**: `mx = r^(2^k) ≠ 1`, `y = N/2^k`, `2P + 1 = r^N` and
`(ex - 1075)·N = (eb - 1075)·2^k` pass `pxOKB`. -/
theorem px_midB {mx ex my ey : BitVec 64} {r P eb k N : ℕ} (hmx1 : mx.toNat ≠ 1)
    (hmxo : mx.toNat % 2 = 1) (hmx53 : mx.toNat ≤ 2 ^ 53) (hex : ex.toNat ≤ 2110)
    (hmy : my.toNat % 2 = 1)
    (hshape : (ey.toNat < 1075 ∧ k = 1075 - ey.toNat ∧ N = my.toNat) ∨
      (1075 ≤ ey.toNat ∧ k = 0 ∧ N = my.toNat * 2 ^ (ey.toNat - 1075)))
    (hr1 : mx.toNat = r ^ 2 ^ k) (hr2 : 2 * P + 1 = r ^ N)
    (hd : ((ex.toNat : ℤ) - 1075) * N = ((eb : ℤ) - 1075) * 2 ^ k)
    (hP : P < 2 ^ 53) (heb : eb ≤ 2045) (hn : 2 ^ 52 ≤ P ∨ eb = 0) :
    pxOKB 0#64 ey my (pxQ mx ex my ey) mx = true := by
  obtain ⟨hw, hmv, hABv⟩ :=
    px_midW hmx1 hmxo hmx53 hex hmy hshape hr1 (by rw [← hr2]; omega) hd
  rw [← hr2] at hmv
  unfold pxOKB
  refine hw _ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hmv, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    simp
  · rcases hn with h | h
    · right; rw [hmv, hABv]; exact ⟨by simp; omega, by omega⟩
    · left; apply BitVec.eq_of_toNat_eq; rw [hABv, h]; rfl

end Mathri.Pow
