/-
The output of the binary64 `atan2` accurate path: when `a2Out N e` is not `0` (the run does not
fail) and `N` is within `bErr` of `f·2^(254+e)`, it is the word of `RN(f)` (`a2Out_round`). This
needs no axiom: the test checks that `N` is more than `bErr` from a midpoint, so `N - bErr` and
`N + bErr` round alike (`b_round_core`, also across a float or a power of two), and so does
everything between.
-/
module

public import Mathri.Atan2.F64.CR.Acc
import Mathri.Sin.F64.CR.AccOut
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- `RN(M/2^(254+e))` for `M = t + 2^(L-52)·k` with leading bit `L` and `t` not a half. -/
private theorem b_round_val {M L k t e : ℕ} (hL : 200 ≤ L) (he : e ≤ 700) (hlog : M.log2 = L)
    (hM : M = t + 2 ^ (L - 52) * k) (ht : t < 2 ^ (L - 52)) (hne : t ≠ 2 ^ (L - 52 - 1)) :
    Model.roundAt fmt ((M : ℝ) / 2 ^ (254 + e)) =
      ((k + if 2 ^ (L - 52 - 1) < t then 1 else 0 : ℕ) : ℝ) * (2 : ℝ) ^ ((L : ℤ) - 306 - e) := by
  have h := Model.roundAt_dyadic_normal fmt
    (FloatLib.Numerics.Dyadic.mk false M (-((254 + e : ℕ) : ℤ))) (by
      change (-1022 : ℤ) ≤ _; simp only; rw [hlog]; omega)
  simp only [FloatLib.Numerics.Dyadic.toReal_mk_false, ite_false, Bool.false_eq_true,
    one_mul] at h
  rw [show (M : ℝ) / 2 ^ (254 + e) = (M : ℝ) * (2 : ℝ) ^ (-((254 + e : ℕ) : ℤ)) by
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv], h]
  congr 1
  · congr 1
    rw [show fmt.fracWidth = 52 from rfl]
    unfold Model.roundMantissaToLeadingBitEven
    rw [hlog, ite_eq_left (by omega), roundShiftRightEven_eq_roundQuotientEven]
    unfold roundQuotientEven
    have hq : M / 2 ^ (L - 52) = k := by
      rw [hM, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ht, zero_add]
    have hr : M % 2 ^ (L - 52) = t := by
      rw [hM, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    have hP : 2 ^ (L - 52) = 2 * 2 ^ (L - 52 - 1) := by
      rw [← pow_succ']; congr 1; omega
    simp only [hq, hr]
    rw [hP] at ht ⊢
    split_ifs <;> omega
  · change (2 : ℝ) ^ ((M.log2 : ℤ) + -((254 + e : ℕ) : ℤ) - 52) = _
    rw [hlog]; congr 1; push_cast; ring

/-- The pieces of `N` when the test passes: `N ± bErr` keep the quotient `k` and the leading bit. -/
private theorem b_split {N : ℕ} (h1 : 2 ^ 252 ≤ N) (h2 : N < 2 ^ 256) :
    252 ≤ N.log2 ∧ N.log2 ≤ 255 ∧ N = N % 2 ^ (N.log2 - 52) + 2 ^ (N.log2 - 52) * (N / 2 ^ (N.log2 - 52)) ∧
      2 ^ 52 ≤ N / 2 ^ (N.log2 - 52) ∧ N / 2 ^ (N.log2 - 52) < 2 ^ 53 ∧
      2 ^ N.log2 = 2 ^ 52 * 2 ^ (N.log2 - 52) ∧
      2 ^ (N.log2 + 1) = 2 ^ 53 * 2 ^ (N.log2 - 52) := by
  have hN0 : N ≠ 0 := by positivity
  have hL1 : 252 ≤ N.log2 := (Nat.le_log2 hN0).2 h1
  have hL2 : N.log2 < 256 := (Nat.log2_lt hN0).2 h2
  have e1 : 2 ^ N.log2 = 2 ^ 52 * 2 ^ (N.log2 - 52) := by rw [← pow_add]; congr 1; omega
  have e2 : 2 ^ (N.log2 + 1) = 2 ^ 53 * 2 ^ (N.log2 - 52) := by rw [← pow_add]; congr 1; omega
  have hlo := Nat.log2_self_le hN0
  have hhi := Nat.lt_log2_self (n := N)
  refine ⟨hL1, by omega, (Nat.mod_add_div N _).symm, ?_, ?_, e1, e2⟩
  · rw [Nat.le_div_iff_mul_le (by positivity), ← e1]; exact hlo
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← e2]; exact hhi

/-- `log2 M = L` for `2^52·P ≤ M < 2^53·P`, `2^L = 2^52·P`. -/
private theorem b_log2 {M L P : ℕ} (e1 : 2 ^ L = 2 ^ 52 * P) (e2 : 2 ^ (L + 1) = 2 ^ 53 * P)
    (h1 : 2 ^ 52 * P ≤ M) (h2 : M < 2 ^ 53 * P) : M.log2 = L := by
  have hM0 : M ≠ 0 := by
    have : 0 < 2 ^ 52 * P := by rw [← e1]; positivity
    omega
  rw [Nat.log2_eq_iff hM0, e1, e2]; exact ⟨h1, h2⟩

/-- `2^53` units of the binade below are `2^52` of this one. -/
private theorem b_val_down (L e : ℕ) (hL : 1 ≤ L) :
    (((2 ^ 53 - 1 + 1 : ℕ) : ℕ) : ℝ) * (2 : ℝ) ^ (((L - 1 : ℕ) : ℤ) - 306 - e) =
      ((2 ^ 52 + 0 : ℕ) : ℝ) * (2 : ℝ) ^ ((L : ℤ) - 306 - e) := by
  rw [show (((L - 1 : ℕ) : ℤ) - 306 - e) = ((L : ℤ) - 306 - e) - 1 by push_cast [hL]; ring,
    zpow_sub₀ (by norm_num)]
  push_cast
  field_simp
  norm_num

/-- `2^52` units of the binade above are `2^53` of this one. -/
private theorem b_val_up (L e k : ℕ) (hk : k + 1 = 2 ^ 53) :
    ((2 ^ 52 + 0 : ℕ) : ℝ) * (2 : ℝ) ^ (((L + 1 : ℕ) : ℤ) - 306 - e) =
      ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((L : ℤ) - 306 - e) := by
  rw [hk, show (((L + 1 : ℕ) : ℤ) - 306 - e) = ((L : ℤ) - 306 - e) + 1 by push_cast; ring,
    zpow_add₀ (by norm_num)]
  push_cast
  ring

/-- **The endpoints round alike**: `N`, `N - E` and `N + E` all round to `G = (k + b)·2^(L-306-e)`
when `t` is more than `E` from the half `H`. -/
private theorem b_round_core {N L P H k t e E : ℕ} (hL : 252 ≤ L) (he : e ≤ 700)
    (hlog : N.log2 = L) (hPd : 2 ^ (L - 52) = P) (hHd : 2 ^ (L - 52 - 1) = H) (hP : P = 2 * H)
    (hNe : N = t + P * k) (ht : t < P) (hk1 : 2 ^ 52 ≤ k) (hk2 : k < 2 ^ 53)
    (e1 : 2 ^ L = 2 ^ 52 * P) (e2 : 2 ^ (L + 1) = 2 ^ 53 * P)
    (hE : E = 2 ^ 24) (hmid : t + E < H ∨ H + E < t) :
    Model.roundAt fmt ((N : ℝ) / 2 ^ (254 + e)) =
        ((k + if H < t then 1 else 0 : ℕ) : ℝ) * (2 : ℝ) ^ ((L : ℤ) - 306 - e) ∧
      Model.roundAt fmt (((N - E : ℕ) : ℝ) / 2 ^ (254 + e)) =
        ((k + if H < t then 1 else 0 : ℕ) : ℝ) * (2 : ℝ) ^ ((L : ℤ) - 306 - e) ∧
      Model.roundAt fmt (((N + E : ℕ) : ℝ) / 2 ^ (254 + e)) =
        ((k + if H < t then 1 else 0 : ℕ) : ℝ) * (2 : ℝ) ^ ((L : ℤ) - 306 - e) := by
  have hH : 2 ^ 199 ≤ H := hHd ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPk : 2 ^ 52 * P ≤ P * k := by rw [mul_comm]; exact Nat.mul_le_mul_left P hk1
  have hPk2 : P * k + P ≤ 2 ^ 53 * P := by
    rw [mul_comm (2 ^ 53), ← Nat.mul_succ]; exact Nat.mul_le_mul_left P hk2
  -- the same binade, the same `k`
  have same : ∀ M t', M = t' + P * k → t' < P → (H < t' ↔ H < t) → t' ≠ H →
      Model.roundAt fmt ((M : ℝ) / 2 ^ (254 + e)) =
        ((k + if H < t then 1 else 0 : ℕ) : ℝ) * (2 : ℝ) ^ ((L : ℤ) - 306 - e) := by
    intro M t' hM ht' hiff hne
    have hlog' : M.log2 = L := b_log2 e1 e2 (by omega) (by omega)
    rw [b_round_val (by omega) he hlog' (by rw [hPd]; exact hM) (by rw [hPd]; exact ht')
      (by rw [hHd]; exact hne), hHd]
    simp only [hiff]
  refine ⟨same N t hNe ht Iff.rfl (by omega), ?_, ?_⟩
  · -- `N - E`
    by_cases htE : E ≤ t
    · exact same (N - E) (t - E) (by omega) (by omega) (by omega) (by omega)
    have hb : ¬ H < t := by omega
    simp only [hb, ite_false, Nat.add_zero]
    rcases Nat.lt_or_ge (2 ^ 52) k with hk | hk
    · have hPk' : P * k = P * (k - 1) + P := by
        rw [← Nat.mul_succ]; congr 1; omega
      have hPk1 : 2 ^ 52 * P ≤ P * (k - 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left P (by omega)
      have hlog' : (N - E).log2 = L := b_log2 e1 e2 (by omega) (by omega)
      rw [b_round_val (t := P - (E - t)) (k := k - 1) (by omega) he hlog' (by rw [hPd]; omega)
        (by rw [hPd]; omega) (by rw [hHd]; omega), hHd, ite_eq_left (by omega)]
      congr 2; omega
    · have hk' : k = 2 ^ 52 := by omega
      subst hk'
      have hL1 : 2 ^ (L - 1 - 52) = H := by rw [← hHd]; congr 1
      have hH2 : 2 ^ (L - 1 - 52 - 1) * 2 = H := by
        rw [← hL1, ← pow_succ]; congr 1; omega
      have e1' : 2 ^ (L - 1) = 2 ^ 52 * H := by
        rw [← hL1, ← pow_add]; congr 1; omega
      have e2' : 2 ^ (L - 1 + 1) = 2 ^ 53 * H := by
        rw [← hL1, ← pow_add]; congr 1; omega
      have hPH : P * 2 ^ 52 = H * (2 ^ 53 - 1) + H := by rw [hP]; ring_nf
      have hlog' : (N - E).log2 = L - 1 := b_log2 e1' e2' (by omega) (by omega)
      rw [b_round_val (t := H - (E - t)) (k := 2 ^ 53 - 1) (by omega) he hlog'
        (by rw [hL1]; omega) (by rw [hL1]; omega) (by omega), ite_eq_left (by omega)]
      exact b_val_down L e (by omega)
  · -- `N + E`
    by_cases htP : t + E < P
    · exact same (N + E) (t + E) (by omega) htP (by omega) (by omega)
    have hb : H < t := by omega
    simp only [hb, ite_true]
    rcases Nat.lt_or_ge (k + 1) (2 ^ 53) with hk | hk
    · have hPk' : P * (k + 1) = P * k + P := Nat.mul_succ P k
      have hPk1 : P * (k + 1) + P ≤ 2 ^ 53 * P := by
        rw [mul_comm (2 ^ 53), ← Nat.mul_succ]; exact Nat.mul_le_mul_left P hk
      have hlog' : (N + E).log2 = L := b_log2 e1 e2 (by omega) (by omega)
      rw [b_round_val (t := t + E - P) (k := k + 1) (by omega) he hlog' (by rw [hPd]; omega)
        (by rw [hPd]; omega) (by rw [hHd]; omega), hHd, ite_eq_right (by omega), Nat.add_zero]
    · have hk' : k + 1 = 2 ^ 53 := by omega
      have hL1 : 2 ^ (L + 1 - 52) = 2 * P := by
        rw [← hPd, ← pow_succ']; congr 1; omega
      have hH1 : 2 ^ (L + 1 - 52 - 1) = P := by rw [← hPd]; congr 1
      have e1' : 2 ^ (L + 1) = 2 ^ 52 * (2 * P) := by rw [e2]; ring
      have e2' : 2 ^ (L + 1 + 1) = 2 ^ 53 * (2 * P) := by rw [pow_succ, e2]; ring
      have hPk' : P * k + P = 2 * P * 2 ^ 52 := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, hk']; ring
      have hlog' : (N + E).log2 = L + 1 := b_log2 e1' e2' (by omega) (by omega)
      rw [b_round_val (t := t + E - P) (k := 2 ^ 52) (by omega) he hlog' (by rw [hL1]; omega)
        (by rw [hL1]; omega) (by rw [hH1]; omega), hH1, ite_eq_right (by omega)]
      exact b_val_up L e k hk'

/-- `a2K N = 255 - log₂ N`. -/
private theorem a2K_eq {N : ℕ} (h1 : 2 ^ 252 ≤ N) (h2 : N < 2 ^ 256) : a2K N = 255 - N.log2 := by
  have hN0 : N ≠ 0 := by positivity
  have hL1 : 252 ≤ N.log2 := (Nat.le_log2 hN0).2 h1
  have hL2 : N.log2 < 256 := (Nat.log2_lt hN0).2 h2
  unfold a2K
  simp only [← Nat.log2_lt hN0]
  split_ifs <;> omega

/-- **The output rounds right**: if the run does not fail and `N` is within `bErr` of
`f·2^(254+e)`, `2^252 ≤ N < 2^256` and `e ≤ 700`, then `a2Out N e` is the word of `RN(f)`. -/
theorem a2Out_round {N e : ℕ} {f : ℝ} (h1 : 2 ^ 252 ≤ N) (h2 : N < 2 ^ 256) (he : e ≤ 700)
    (hF : a2Out N e ≠ 0) (hf : |(N : ℝ) - f * 2 ^ (254 + e)| ≤ bErr) :
    Fin64 (ExecFloat.Binary.ofNatBits (a2Out N e) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (a2Out N e) : Binary64) = Model.roundAt fmt f := by
  obtain ⟨hL1, hL2, hNe, hk1, hk2, e1, e2⟩ := b_split h1 h2
  have hK := a2K_eq h1 h2
  have hlog := (rfl : N.log2 = N.log2)
  unfold a2Out at hF ⊢
  dsimp only at hF ⊢
  rw [hK] at hF ⊢
  generalize hLd : N.log2 = L at *
  generalize hPd : 2 ^ (L - 52) = P at *
  generalize hkd : N / P = k at *
  generalize htd : N % P = t at *
  have hP : P = 2 * 2 ^ (L - 52 - 1) := by rw [← hPd, ← pow_succ']; congr 1; omega
  generalize hHd : 2 ^ (L - 52 - 1) = H at *
  have ht : t < P := by rw [← htd]; exact Nat.mod_lt _ (by rw [← hPd]; positivity)
  -- the shift
  have hPQ : P * 2 ^ (255 - L) = 2 ^ 203 := by rw [← hPd, ← pow_add]; congr 1; omega
  have hHQ : H * 2 ^ (255 - L) = 2 ^ 202 := by
    have := hPQ; rw [hP, mul_assoc] at this; omega
  have hQ8 : 2 ^ (255 - L) ≤ 8 := by
    calc 2 ^ (255 - L) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 8 := by norm_num
  generalize hQd : 2 ^ (255 - L) = Q at *
  have hQ1 : 1 ≤ Q := by rw [← hQd]; exact Nat.one_le_two_pow
  have hN' : N * Q = t * Q + 2 ^ 203 * k := by
    rw [hNe, add_mul, mul_assoc, mul_comm k Q, ← mul_assoc, hPQ]
  have htQ : t * Q < 2 ^ 203 := by rw [← hPQ]; exact Nat.mul_lt_mul_of_pos_right ht (by omega)
  have hdiv : N * Q / 2 ^ 203 = k := by
    rw [hN', Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt htQ, zero_add]
  have hbit : N * Q / 2 ^ 202 % 2 = t * Q / 2 ^ 202 := by
    rw [hN', show 2 ^ 203 * k = 2 ^ 202 * (2 * k) by ring, Nat.add_mul_div_left _ _ (by norm_num),
      Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega)
  have hmod : (N * Q + 2 ^ 202 + 2 ^ 27) % 2 ^ 203 = (t * Q + 2 ^ 202 + 2 ^ 27) % 2 ^ 203 := by
    rw [hN', show t * Q + 2 ^ 203 * k + 2 ^ 202 + 2 ^ 27 = t * Q + 2 ^ 202 + 2 ^ 27 + 2 ^ 203 * k by
      ring, Nat.add_mul_mod_self_left]
  rw [hmod] at hF
  rw [hmod, hdiv, hbit] at *
  have hF' : ¬ (t * Q + 2 ^ 202 + 2 ^ 27) % 2 ^ 203 ≤ 2 ^ 28 := fun h => hF (ite_eq_left h)
  rw [ite_eq_right hF']
  -- not near the half
  have hfar : t * Q + 2 ^ 27 < 2 ^ 202 ∨ 2 ^ 202 + 2 ^ 27 < t * Q := by omega
  have hE : (bErr : ℕ) = 2 ^ 24 := rfl
  have hmid : t + bErr < H ∨ H + bErr < t := by
    rw [hE]
    rcases hfar with h | h
    · left
      have : (t + 2 ^ 24) * Q < H * Q := by
        rw [hHQ]; have := Nat.mul_le_mul_left (2 ^ 24) hQ8; nlinarith only [h, this]
      exact Nat.lt_of_mul_lt_mul_right this
    · right
      have : (H + 2 ^ 24) * Q < t * Q := by
        rw [add_mul, hHQ]; have := Nat.mul_le_mul_left (2 ^ 24) hQ8; nlinarith only [h, this]
      exact Nat.lt_of_mul_lt_mul_right this
  have hb : t * Q / 2 ^ 202 = if H < t then 1 else 0 := by
    split_ifs with h
    · have : 2 ^ 202 ≤ t * Q := by rw [← hHQ]; exact Nat.mul_le_mul_right Q h.le
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · have : t * Q < 2 ^ 202 := by
        rw [← hHQ]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      exact Nat.div_eq_of_lt this
  rw [hb]
  obtain ⟨rN, rlo, rhi⟩ := b_round_core (E := bErr) hL1 he hLd hPd hHd hP hNe ht hk1 hk2 e1 e2 hE hmid
  set b : ℕ := if H < t then 1 else 0 with hbd
  have hEN : bErr ≤ N := by rw [hE]; omega
  have hS : (0 : ℝ) < 2 ^ (254 + e) := by positivity
  have hval : Model.roundAt fmt f = ((k + b : ℕ) : ℝ) * (2 : ℝ) ^ ((L : ℤ) - 306 - e) := by
    rw [← rN]
    refine round_eq_of_tmd64 (B := (bErr : ℝ) / 2 ^ (254 + e)) (by positivity) ?_ ?_
    · rw [div_sub_div_same, ← add_div, ← Nat.cast_sub hEN, ← Nat.cast_add, rlo, rhi]
    · rw [show f - (N : ℝ) / 2 ^ (254 + e) = -((N - f * 2 ^ (254 + e)) / 2 ^ (254 + e)) by
        field_simp; ring, abs_neg, abs_div, abs_of_pos hS]
      exact div_le_div_of_nonneg_right hf hS.le
  rw [hval]
  -- the word
  have hb1 : b ≤ 1 := by rw [hbd]; split_ifs <;> omega
  have hkb : k + b ≤ 2 ^ 53 := by omega
  rcases Nat.lt_or_ge (k + b) (2 ^ 53) with hc | hc
  · obtain ⟨hfin, hv⟩ := val_ofNatBits_normal false (L + 769 - e) (k + b - 2 ^ 52) (by omega)
      (by omega) (by omega)
    have hw : (1023 - (255 - L) - e) * 2 ^ 52 + k + b =
        (if (false : Bool) then 2 ^ 63 else 0) + (L + 769 - e) * 2 ^ 52 + (k + b - 2 ^ 52) := by
      simp only [Bool.false_eq_true, ite_false]; omega
    rw [hw]
    refine ⟨hfin, ?_⟩
    rw [hv, show 2 ^ 52 + (k + b - 2 ^ 52) = k + b by omega]
    simp only [Bool.false_eq_true, ite_false, one_mul]
    rw [show ((L + 769 - e : ℕ) : ℤ) - 1075 = (L : ℤ) - 306 - e by omega]
  · have hkb' : k + b = 2 ^ 53 := le_antisymm hkb hc
    obtain ⟨hfin, hv⟩ := val_ofNatBits_normal false (L + 770 - e) 0 (by omega) (by omega)
      (by norm_num)
    have hw : (1023 - (255 - L) - e) * 2 ^ 52 + k + b =
        (if (false : Bool) then 2 ^ 63 else 0) + (L + 770 - e) * 2 ^ 52 + 0 := by
      simp only [Bool.false_eq_true, ite_false]; omega
    rw [hw]
    refine ⟨hfin, ?_⟩
    rw [hv, hkb']
    simp only [Bool.false_eq_true, ite_false, one_mul, add_zero]
    have he' : ((L + 770 - e : ℕ) : ℤ) - 1075 = ((L : ℤ) - 306 - e) + 1 := by omega
    rw [he', zpow_add₀ (by norm_num)]
    push_cast
    ring

/-- **A failure is near a midpoint**: if the run fails (`a2Out N e = 0`) and `N` is within `bErr`
of `f·2^(254+e)`, then `f - |f|/2^220` and `f + |f|/2^224` round apart. -/
theorem a2Out_tmd {N e : ℕ} {f : ℝ} (h1 : 2 ^ 252 ≤ N) (h2 : N < 2 ^ 256) (he : e ≤ 700)
    (hF : a2Out N e = 0) (hf : |(N : ℝ) - f * 2 ^ (254 + e)| ≤ bErr)
    (hT : Model.roundAt fmt (f - |f| / 2 ^ 224) = Model.roundAt fmt (f + |f| / 2 ^ 224)) : False := by
  obtain ⟨hL1, hL2, hNe, hk1, hk2, e1, e2⟩ := b_split h1 h2
  have hK := a2K_eq h1 h2
  unfold a2Out at hF
  dsimp only at hF
  rw [hK] at hF
  replace hF : (N * 2 ^ (255 - N.log2) + 2 ^ 202 + 2 ^ 27) % 2 ^ 203 ≤ 2 ^ 28 := by
    by_contra h; rw [ite_eq_right h] at hF; omega
  generalize hLd : N.log2 = L at *
  generalize hPd : 2 ^ (L - 52) = P at *
  generalize hkd : N / P = k at *
  generalize htd : N % P = t at *
  have hP : P = 2 * 2 ^ (L - 52 - 1) := by rw [← hPd, ← pow_succ']; congr 1; omega
  generalize hHd : 2 ^ (L - 52 - 1) = H at *
  have ht : t < P := by rw [← htd]; exact Nat.mod_lt _ (by rw [← hPd]; positivity)
  have hPQ : P * 2 ^ (255 - L) = 2 ^ 203 := by rw [← hPd, ← pow_add]; congr 1; omega
  have hHQ : H * 2 ^ (255 - L) = 2 ^ 202 := by
    have := hPQ; rw [hP, mul_assoc] at this; omega
  have hH : 2 ^ 199 ≤ H := by
    rw [← hHd]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize hQd : 2 ^ (255 - L) = Q at *
  have hQ1 : 1 ≤ Q := by rw [← hQd]; exact Nat.one_le_two_pow
  have hN' : N * Q = t * Q + 2 ^ 203 * k := by
    rw [hNe, add_mul, mul_assoc, mul_comm k Q, ← mul_assoc, hPQ]
  have htQ : t * Q < 2 ^ 203 := by rw [← hPQ]; exact Nat.mul_lt_mul_of_pos_right ht (by omega)
  have hmod : (N * Q + 2 ^ 202 + 2 ^ 27) % 2 ^ 203 = (t * Q + 2 ^ 202 + 2 ^ 27) % 2 ^ 203 := by
    rw [hN', show t * Q + 2 ^ 203 * k + 2 ^ 202 + 2 ^ 27 = t * Q + 2 ^ 202 + 2 ^ 27 + 2 ^ 203 * k by
      ring, Nat.add_mul_mod_self_left]
  rw [hmod] at hF
  -- `t` is within `2^27` of the half
  have hnear : t * Q ≤ 2 ^ 202 + 2 ^ 27 ∧ 2 ^ 202 ≤ t * Q + 2 ^ 27 := by omega
  have htH1 : t ≤ H + 2 ^ 27 := by
    by_contra h
    have : (H + 2 ^ 27 + 1) * Q ≤ t * Q := Nat.mul_le_mul_right Q (by omega)
    have : 2 ^ 27 + 1 ≤ (2 ^ 27 + 1) * Q := Nat.le_mul_of_pos_right _ hQ1
    nlinarith only [hnear.1, hHQ, this, ‹(H + 2 ^ 27 + 1) * Q ≤ t * Q›]
  have htH2 : H ≤ t + 2 ^ 27 := by
    by_contra h
    have : (t + 2 ^ 27 + 1) * Q ≤ H * Q := Nat.mul_le_mul_right Q (by omega)
    have : 2 ^ 27 + 1 ≤ (2 ^ 27 + 1) * Q := Nat.le_mul_of_pos_right _ hQ1
    nlinarith only [hnear.2, hHQ, this, ‹(t + 2 ^ 27 + 1) * Q ≤ H * Q›]
  -- the two sides of the midpoint
  have hPk1 : P * 2 ^ 52 ≤ P * k := Nat.mul_le_mul_left P hk1
  have hPk2 : P * (k + 1) ≤ P * 2 ^ 53 := Nat.mul_le_mul_left P hk2
  rw [Nat.mul_succ] at hPk2
  rw [mul_comm P (2 ^ 52)] at hPk1
  rw [mul_comm P (2 ^ 53)] at hPk2
  have hlo := b_round_val (M := (H - 2 ^ 25) + P * k) (t := H - 2 ^ 25) (k := k) (e := e)
    (by omega) he (b_log2 e1 e2 (by omega) (by omega))
    (by rw [hPd]) (by rw [hPd]; omega) (by rw [hHd]; omega)
  have hhi := b_round_val (M := (H + 2 ^ 25) + P * k) (t := H + 2 ^ 25) (k := k) (e := e)
    (by omega) he (b_log2 e1 e2 (by omega) (by omega))
    (by rw [hPd]) (by rw [hPd]; omega) (by rw [hHd]; omega)
  rw [hHd, ite_eq_right (by omega), add_zero] at hlo
  rw [hHd, ite_eq_left (by omega)] at hhi
  have hS : (0 : ℝ) < 2 ^ (254 + e) := by positivity
  generalize (2 : ℝ) ^ (254 + e) = S at hS hf hlo hhi hT
  -- `F = f·S` against the two
  have rN : (N : ℝ) = t + P * k := by rw [hNe]; push_cast; ring
  have rlo : (((H - 2 ^ 25 + P * k : ℕ) : ℝ)) = H - 2 ^ 25 + P * k := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  have rhi : (((H + 2 ^ 25 + P * k : ℕ) : ℝ)) = H + 2 ^ 25 + P * k := by push_cast; ring
  have rt1 : (t : ℝ) ≤ H + 2 ^ 27 := by exact_mod_cast htH1
  have rt2 : (H : ℝ) ≤ t + 2 ^ 27 := by exact_mod_cast htH2
  have rN1 : (2 : ℝ) ^ 252 ≤ N := by exact_mod_cast h1
  have hE : ((bErr : ℕ) : ℝ) = 2 ^ 24 := by norm_num [bErr]
  rw [hE, abs_le] at hf
  have hF0 : 0 < f * S := by linarith only [hf.2, rN1]
  have hf0 : 0 < f := by
    by_contra h; push Not at h; nlinarith only [h, hS, hF0]
  rw [abs_of_pos hf0] at hT
  have hd : (2 : ℝ) ^ 27 + 2 ^ 25 + 2 ^ 24 + 1 ≤ f * S / 2 ^ 224 := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hf.2, rN1]
  have h_lo : f - f / 2 ^ 224 ≤ ((H - 2 ^ 25 + P * k : ℕ) : ℝ) / S := by
    rw [le_div_iff₀ hS, rlo, sub_mul, div_mul_eq_mul_div]
    linarith only [hf.1, rN, rt1, hd]
  have h_hi : ((H + 2 ^ 25 + P * k : ℕ) : ℝ) / S ≤ f + f / 2 ^ 224 := by
    rw [div_le_iff₀ hS, rhi, add_mul, div_mul_eq_mul_div]
    linarith only [hf.2, rN, rt2, hd]
  have m1 := Model.roundAt_mono fmt h_lo
  have m2 := Model.roundAt_mono fmt h_hi
  rw [hlo] at m1
  rw [hhi, ← hT] at m2
  have := m2.trans m1
  have hu : (0 : ℝ) < 2 ^ ((L : ℤ) - 306 - e) := two_zpow_pos _
  push_cast at this
  nlinarith only [this, hu]

end Mathri.Atan2
