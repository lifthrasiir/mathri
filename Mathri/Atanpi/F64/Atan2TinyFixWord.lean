/-
The words of the fast tiny branch of the binary64 `atan2pi` (`Mathri.Atanpi.a2pFixW`), on a `U` of
`[2^61, 3·2^62)` and an exponent field `f ≤ 2043`:

* `fixW_spec`: `t = U >> n` with `n = C + 1 - f + K`, `K` is `0` or `t` has all its bits, and where the
  branch does not take `slow` the low `n` bits of `U` are not all zero;
* `fixW_btw`: a real within `1` of `U` lies then strictly between `t·2^n` and `(t + 1)·2^n`;
* `val_kt`: the word `K·2^52 + t` has the value `t·2^(K - 1074)`.
-/
module

public import Mathri.Atanpi.F64.Atan2TinyFix
import Mathri.Atan2.F64.Word
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem fixK_nat (U f : BitVec 64) (hU : U.toNat < 3 * 2 ^ 62) (hf : f.toNat ≤ 2043) :
    (a2pFixK U f).toNat = U.toNat / 2 ^ 62 + f.toNat - 1079 := by
  have h1 : ((U >>> 62) + f).toNat = U.toNat / 2 ^ 62 + f.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  unfold a2pFixK
  rw [h1]
  generalize U.toNat / 2 ^ 62 = c at *
  by_cases h : c + f.toNat < 1080
  · rw [ite_eq_left (decide_eq_true (by simpa using h))]
    simp only [BitVec.toNat_ofNat]; omega
  · rw [ite_eq_right (by simpa using h), BitVec.toNat_sub, h1, BitVec.toNat_ofNat]
    have := f.isLt
    omega

private theorem fixS_nat {C f K : BitVec 64} {n : ℕ} (h : f.toNat + n = C.toNat + K.toNat + 1)
    (hn : 1 ≤ n) (hb : C.toNat + K.toNat < 2 ^ 63) (hfC : f.toNat < 2 ^ 63) :
    (a2pFixS C f K).toNat = min (n - 1) 63 := by
  have h1 : (C - f + K).toNat = n - 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub]
    have := C.isLt
    omega
  unfold a2pFixS
  rw [h1]
  by_cases h2 : n - 1 < 63
  · rw [ite_eq_left (decide_eq_true (by simpa using h2)), h1]; omega
  · rw [ite_eq_right (by simpa using h2)]
    simp only [BitVec.toNat_ofNat]; omega

private theorem fixT_nat {U s : BitVec 64} {n : ℕ} (hn : 1 ≤ n) (hs : s.toNat = min (n - 1) 63) :
    (a2pFixT U s).toNat = U.toNat / 2 ^ n := by
  unfold a2pFixT
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, hs, Nat.mod_eq_of_lt (by omega), Nat.div_div_eq_div_mul, ← pow_add]
  by_cases h : n - 1 ≤ 63
  · rw [show 1 + min (n - 1) 63 = n by omega]
  · have hU := U.isLt
    rw [show 1 + min (n - 1) 63 = 64 by omega, Nat.div_eq_of_lt hU, Nat.div_eq_of_lt]
    exact hU.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem fixBad {U s : BitVec 64} {n : ℕ} (hn : 1 ≤ n) (hs : s.toNat = min (n - 1) 63)
    (hU0 : 0 < U.toNat) (h : decide (((a2pFixT U s) <<< (s.toNat % 64)) <<< 1 = U) = false) :
    U.toNat % 2 ^ n ≠ 0 := by
  intro hc
  refine (of_decide_eq_false h) (BitVec.eq_of_toNat_eq ?_)
  have hd := Nat.div_add_mod U.toNat (2 ^ n)
  rw [hc, add_zero] at hd
  have hU := U.isLt
  have hn2 : n - 1 ≤ 63 := by
    by_contra h2
    have h3 : 2 ^ 64 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.mod_eq_of_lt (hU.trans_le h3)] at hc
    omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, fixT_nat hn hs, hs, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : min (n - 1) 63 < 64), Nat.mod_mul_mod, mul_assoc,
    ← pow_add, show min (n - 1) 63 + 1 = n by omega, mul_comm, hd, Nat.mod_eq_of_lt hU]

/-- **The branch's words**: `d = 0` for a grid of an ulp, `d = 1` for one of half an ulp. -/
theorem fixW_spec {C U f : BitVec 64} {d : ℕ} (hd : d ≤ 1) (hC : C.toNat + d = 1087)
    (hU1 : 2 ^ 61 ≤ U.toNat) (hU2 : U.toNat < 3 * 2 ^ 62) (hf2 : f.toNat ≤ 2043) :
    ∃ n K t : ℕ, (a2pFixW C U f).K.toNat = K ∧ (a2pFixW C U f).t.toNat = t ∧
      n + f.toNat + d = 1088 + K ∧ t = U.toNat / 2 ^ n ∧ K ≤ 966 ∧ t < 2 ^ (53 + d) ∧
      (K = 0 ∨ 2 ^ (52 + d) ≤ t) ∧ ((a2pFixW C U f).bad = false → U.toNat % 2 ^ n ≠ 0) := by
  have hK := fixK_nat U f hU2 hf2
  obtain ⟨c, hc⟩ : ∃ c, c = U.toNat / 2 ^ 62 := ⟨_, rfl⟩
  rw [← hc] at hK
  have hc2 : c ≤ 2 := by omega
  obtain ⟨n, hn⟩ : ∃ n, n = 1088 + (c + f.toNat - 1079) - f.toNat - d := ⟨_, rfl⟩
  have hn9 : 9 + c ≤ n + d := by omega
  have hs : (a2pFixS C f (a2pFixK U f)).toNat = min (n - 1) 63 :=
    fixS_nat (by rw [hK]; omega) (by omega) (by rw [hK]; omega) (by omega)
  have ht := fixT_nat (U := U) (n := n) (by omega) hs
  refine ⟨n, _, _, hK, ht, by omega, rfl, by omega, ?_, ?_, fun h => fixBad (by omega) hs (by omega) h⟩
  · -- `U < 2^(62 + c)` and `n ≥ 9 + c - d`
    have h1 : U.toNat < 2 ^ (53 + d) * 2 ^ n := by
      have h2 : 2 ^ (62 + c) ≤ 2 ^ (53 + d) * 2 ^ n := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      refine lt_of_lt_of_le ?_ h2
      interval_cases c <;> norm_num at hc ⊢ <;> omega
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 h1
  · by_cases hk : c + f.toNat ≤ 1079
    · exact .inl (by omega)
    · right
      rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, show 52 + d + n = 61 + c by omega]
      interval_cases c <;> norm_num at hc ⊢ <;> omega

/-- **Between the grid points**: a real within `1` of a `U` whose low `n` bits are not all zero. -/
theorem fixW_btw {U n : ℕ} {Y : ℝ} (h : U % 2 ^ n ≠ 0) (hY : |(U : ℝ) - Y| < 1) :
    ((U / 2 ^ n : ℕ) : ℝ) * 2 ^ n < Y ∧ Y < ((U / 2 ^ n : ℕ) + 1 : ℝ) * 2 ^ n := by
  have hp : 0 < 2 ^ n := by positivity
  have hd := Nat.div_add_mod U (2 ^ n)
  have hm := Nat.mod_lt U hp
  have a1 : U / 2 ^ n * 2 ^ n + 1 ≤ U := by rw [mul_comm]; omega
  have a2 : U + 1 ≤ (U / 2 ^ n + 1) * 2 ^ n := by rw [add_mul, one_mul, mul_comm]; omega
  have b1 : ((U / 2 ^ n : ℕ) : ℝ) * 2 ^ n + 1 ≤ U := by exact_mod_cast a1
  have b2 : (U : ℝ) + 1 ≤ ((U / 2 ^ n : ℕ) + 1 : ℝ) * 2 ^ n := by exact_mod_cast a2
  have hy := abs_lt.1 hY
  constructor <;> linarith only [b1, b2, hy.1, hy.2]

set_option maxRecDepth 8000 in
/-- **The word `K·2^52 + t`**: finite, `t·2^(K - 1074)`. -/
theorem val_kt {K t : ℕ} (hK : K ≤ 1000) (ht : t ≤ 2 ^ 53) (h : K = 0 ∨ 2 ^ 52 ≤ t) :
    Fin64 (d64 (K * 2 ^ 52 + t)) ∧
      val (d64 (K * 2 ^ 52 + t)) = (t : ℝ) * 2 ^ ((K : ℤ) - 1074) := by
  by_cases h0 : t < 2 ^ 52
  · obtain rfl : K = 0 := by omega
    simpa using val_sub_word h0
  refine ⟨Mathri.Atan2.w64_fin_of (by omega), ?_⟩
  rw [Mathri.Atan2.w64_val_normal (by omega) (by omega)]
  unfold wordAbs
  by_cases h1 : t = 2 ^ 53
  · subst h1
    rw [show (K * 2 ^ 52 + 2 ^ 53) % 2 ^ 52 = 0 by omega,
      show (K * 2 ^ 52 + 2 ^ 53) / 2 ^ 52 = K + 2 by omega]
    push_cast
    rw [show (K : ℤ) - 1074 = ((K : ℤ) + 2 - 1075) + (-1) by ring, zpow_add₀ (by norm_num)]
    norm_num; ring
  · rw [show 2 ^ 52 + (K * 2 ^ 52 + t) % 2 ^ 52 = t by omega,
      show (K * 2 ^ 52 + t) / 2 ^ 52 = K + 1 by omega]
    congr 2; push_cast; ring

end Mathri.Atanpi
