/-
The integer steps of the exact path of the correctly rounded binary64 `pow`, as naturals:

* `pxStripW_spec`: stripping keeps `m·2^e` and adds at most `63` to `e`;
* `pxIsq_lt`: the integer square root is below `2^27`, so `r'·r' = r` holds as naturals;
* `pxRoots`: the checked roots give `mx = r5^(2^kk)`, `kk ≤ 5`;
* `pxMulW_spec`: `m = r^n` for `r ≤ pxRT[n]`, with `r^n < 2^54`.
-/
module

public import Mathri.Pow.F64.CR.Exact

@[expose] public section

namespace Mathri.Pow

theorem pxMask_toNat {s : ℕ} (hs : s < 64) (m : BitVec 64) :
    (m &&& pxMask s).toNat = m.toNat % 2 ^ s := by
  unfold pxMask
  rw [BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := Nat.pow_lt_pow_right (a := 2) (by norm_num) hs; omega),
    Nat.and_two_pow_sub_one_eq_mod]

/-- **Stripping** keeps `m·2^e`, for exponents that do not wrap. -/
theorem pxStripW_spec : ∀ (ss : List ℕ) (m e : BitVec 64), (∀ s ∈ ss, s < 64) →
    e.toNat + ss.sum < 2 ^ 64 →
    (pxStripW ss m e).1.toNat * 2 ^ (pxStripW ss m e).2.toNat = m.toNat * 2 ^ e.toNat ∧
      (pxStripW ss m e).2.toNat ≤ e.toNat + ss.sum ∧ (pxStripW ss m e).1.toNat ≤ m.toNat
  | [], m, e, _, _ => by simp [pxStripW]
  | s :: ss, m, e, hs, he => by
    have hs0 : s < 64 := hs s (List.mem_cons_self ..)
    have hss : ∀ s ∈ ss, s < 64 := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    simp only [List.sum_cons] at he
    unfold pxStripW
    by_cases hz : m &&& pxMask s = 0#64
    · simp only [hz, decide_true, ite_true]
      have hmod : m.toNat % 2 ^ s = 0 := by
        rw [← pxMask_toNat hs0, hz]; rfl
      have h1 : (m >>> s).toNat = m.toNat / 2 ^ s := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have h2 : (e + BitVec.ofNat 64 s).toNat = e.toNat + s := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨a, b, c⟩ := pxStripW_spec ss (m >>> s) (e + BitVec.ofNat 64 s) hss (by omega)
      rw [h1, h2] at a; rw [h2] at b; rw [h1] at c
      simp only [List.sum_cons]
      refine ⟨?_, by omega, c.trans (Nat.div_le_self _ _)⟩
      rw [a, pow_add, mul_comm (2 ^ e.toNat), ← mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]
    · simp only [hz, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨a, b, c⟩ := pxStripW_spec ss m e hss (by omega)
      simp only [List.sum_cons]
      exact ⟨a, by omega, c⟩

/-- The integer square root's steps add at most the sum of their bits. -/
private theorem pxIsqW_le (r : BitVec 64) : ∀ (bs : List ℕ) (s : BitVec 64),
    s.toNat + (bs.map (2 ^ ·)).sum < 2 ^ 64 →
    (pxIsqW r bs s).toNat ≤ s.toNat + (bs.map (2 ^ ·)).sum
  | [], s, _ => by simp [pxIsqW]
  | b :: bs, s, hsum => by
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    unfold pxIsqW
    have hb : 2 ^ b < 2 ^ 64 := by omega
    have hadd : (s + BitVec.ofNat 64 (2 ^ b)).toNat = s.toNat + 2 ^ b := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      exact Nat.mod_eq_of_lt (by omega)
    unfold pxIsqStep
    generalize 2 ^ b = c at *
    split_ifs
    · have := pxIsqW_le r bs s (by omega)
      omega
    · have := pxIsqW_le r bs (s + BitVec.ofNat 64 c) (by rw [hadd]; omega)
      rw [hadd] at this; omega

private theorem pxIsq_lt (r : BitVec 64) : (pxIsq r).toNat < 2 ^ 27 := by
  have hs : (pxBits.map (2 ^ ·)).sum = 2 ^ 27 - 1 := by decide
  have := pxIsqW_le r pxBits 0#64 (by rw [hs]; decide)
  unfold pxIsq; rw [hs] at this; simp at this; omega

/-- A square checked in words, below `2^27`, holds as naturals. -/
private theorem sq_word {r s : BitVec 64} (hs : s.toNat < 2 ^ 27) (h : s * s = r) :
    s.toNat * s.toNat = r.toNat := by
  rw [← h, BitVec.toNat_mul, Nat.mod_eq_of_lt]
  calc s.toNat * s.toNat < 2 ^ 27 * 2 ^ 27 := Nat.mul_lt_mul'' hs hs
    _ ≤ 2 ^ 64 := by norm_num

set_option maxRecDepth 10000 in
/-- One checked root step. -/
private theorem pxRoot_spec {kk r : BitVec 64} {i : ℕ} (hi : i < 64)
    (h : pxRootOK kk i r (pxRoot kk i r) = true) :
    (i < kk.toNat → (pxRoot kk i r).toNat ^ 2 = r.toNat) ∧
      (¬ i < kk.toNat → pxRoot kk i r = r) := by
  have hiv : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold pxRootOK at h
  unfold pxRoot at h ⊢
  rw [hiv] at h ⊢
  have hlt := pxIsq_lt r
  generalize pxIsq r = s at h hlt ⊢
  constructor
  · intro hk
    simp only [hk, decide_true, ite_true] at h ⊢
    rw [sq]; exact sq_word hlt (of_decide_eq_true h)
  · intro hk; simp only [hk, decide_false, Bool.false_eq_true, ite_false]

/-- **The roots**: `mx = r5^(2^kk)` for `kk ≤ 5`. -/
theorem pxRoots {kk mx : BitVec 64} (hk : kk.toNat ≤ 5)
    (h0 : pxRootOK kk 0 mx (pxRoot kk 0 mx) = true)
    (h1 : pxRootOK kk 1 (pxRoot kk 0 mx) (pxRoot kk 1 (pxRoot kk 0 mx)) = true)
    (h2 : pxRootOK kk 2 (pxRoot kk 1 (pxRoot kk 0 mx))
      (pxRoot kk 2 (pxRoot kk 1 (pxRoot kk 0 mx))) = true)
    (h3 : pxRootOK kk 3 (pxRoot kk 2 (pxRoot kk 1 (pxRoot kk 0 mx)))
      (pxRoot kk 3 (pxRoot kk 2 (pxRoot kk 1 (pxRoot kk 0 mx)))) = true)
    (h4 : pxRootOK kk 4 (pxRoot kk 3 (pxRoot kk 2 (pxRoot kk 1 (pxRoot kk 0 mx))))
      (pxRoot kk 4 (pxRoot kk 3 (pxRoot kk 2 (pxRoot kk 1 (pxRoot kk 0 mx))))) = true) :
    (pxRoot kk 4 (pxRoot kk 3 (pxRoot kk 2 (pxRoot kk 1 (pxRoot kk 0 mx))))).toNat ^ 2 ^ kk.toNat =
      mx.toNat := by
  obtain ⟨a0, b0⟩ := pxRoot_spec (by norm_num) h0
  obtain ⟨a1, b1⟩ := pxRoot_spec (by norm_num) h1
  obtain ⟨a2, b2⟩ := pxRoot_spec (by norm_num) h2
  obtain ⟨a3, b3⟩ := pxRoot_spec (by norm_num) h3
  obtain ⟨a4, b4⟩ := pxRoot_spec (by norm_num) h4
  generalize pxRoot kk 0 mx = r1 at *
  generalize pxRoot kk 1 r1 = r2 at *
  generalize pxRoot kk 2 r2 = r3 at *
  generalize pxRoot kk 3 r3 = r4 at *
  generalize pxRoot kk 4 r4 = r5 at *
  generalize kk.toNat = k at *
  interval_cases k
  · rw [b4 (by omega), b3 (by omega), b2 (by omega), b1 (by omega), b0 (by omega)]; simp
  · rw [b4 (by omega), b3 (by omega), b2 (by omega), b1 (by omega), ← a0 (by omega)]; simp
  · rw [b4 (by omega), b3 (by omega), b2 (by omega), ← a0 (by omega), ← a1 (by omega)]; ring
  · rw [b4 (by omega), b3 (by omega), ← a0 (by omega), ← a1 (by omega), ← a2 (by omega)]; ring
  · rw [b4 (by omega), ← a0 (by omega), ← a1 (by omega), ← a2 (by omega), ← a3 (by omega)]; ring
  · rw [← a0 (by omega), ← a1 (by omega), ← a2 (by omega), ← a3 (by omega), ← a4 (by omega)]; ring

/-- `r^n` below `2^54` from the table. -/
theorem pxRT_spec {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 34) :
    (pxRT.getD n 0).toNat ^ n < 2 ^ 54 ∧ 2 ^ 54 ≤ ((pxRT.getD n 0).toNat + 1) ^ n := by
  interval_cases n <;> decide

/-- **`r^n`**: the steps from `j` on hold `r^min(j, n)`, without wrapping when `r^n < 2^54`. -/
private theorem pxMulW_go {n r : BitVec 64} (hn : r.toNat ^ n.toNat < 2 ^ 54) :
    ∀ (k j : ℕ) (m : BitVec 64), j + k ≤ 34 → 1 ≤ j → m.toNat = r.toNat ^ min j n.toNat →
      (pxMulW n r (List.range' j k) m).toNat = r.toNat ^ min (j + k) n.toNat
  | 0, j, m, _, _, hm => by simpa [pxMulW] using hm
  | k + 1, j, m, hk, hj, hm => by
    rw [List.range'_succ]
    unfold pxMulW
    have hjv : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine (pxMulW_go hn k (j + 1) _ (by omega) (by omega) ?_).trans (by rw [show j + 1 + k = j + (k + 1) by ring])
    unfold pxMStep
    rw [hjv]
    by_cases hc : j < n.toNat
    · simp only [hc, decide_true, ite_true]
      rw [BitVec.toNat_mul, hm, min_eq_left hc.le, min_eq_left (by omega), ← pow_succ]
      apply Nat.mod_eq_of_lt
      rcases Nat.eq_zero_or_pos r.toNat with h0 | h0
      · rw [h0, zero_pow (by omega)]; norm_num
      · exact lt_of_le_of_lt (Nat.pow_le_pow_right h0 (by omega)) (hn.trans (by norm_num))
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
      rw [hm, min_eq_right (by omega), min_eq_right (by omega)]

theorem pxMulW_spec {n r : BitVec 64} (hn1 : 1 ≤ n.toNat) (hn34 : n.toNat ≤ 34)
    (hn : r.toNat ^ n.toNat < 2 ^ 54) :
    (pxMulW n r pxJs r).toNat = r.toNat ^ n.toNat := by
  have := pxMulW_go hn 33 1 r (by norm_num) le_rfl (by rw [min_eq_left hn1, pow_one])
  rw [min_eq_right (by omega)] at this
  exact this

end Mathri.Pow
