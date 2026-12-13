/-
The cover of a binade in the binary32 `tan` TMD proof: a passing bitmap lists every lane, as a lane
alone or a lane of a tile (`tfCover_lane`).
-/
module

public import Mathri.Tan.F32.CR.TMDGood
public import Mathlib.Combinatorics.Colex

@[expose] public section

namespace Mathri.F32

open Mathri.LaneGeo

/-- The bits of a sum of distinct powers of two. -/
private theorem testBit_sum_two_pow (S : Finset ℕ) (n : ℕ) :
    (∑ i ∈ S, 2 ^ i).testBit n = true ↔ n ∈ S := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  simp

private theorem onesW_eq {w n : ℕ} (h : 1 ≤ w ∨ n ≤ 1) :
    onesW w n = ∑ i ∈ Finset.range n, 2 ^ (w * i) := by
  unfold onesW
  split_ifs with hn
  · interval_cases n <;> simp
  · have hw : 1 ≤ w := h.resolve_right hn
    have h2 : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    have := Nat.geomSum_eq h2 n
    simp only [← pow_mul] at this
    rw [this]

/-- `a·w1 + b·w2` is one-to-one over `a < A`, `b < B` for coprime `w1`, `w2` with `A ≤ w2` or
`B ≤ w1`. -/
private theorem lin_inj {w1 w2 A B : ℕ} (hg : Nat.gcd w1 w2 = 1) (hAB : A ≤ w2 ∨ B ≤ w1)
    {a b a' b' : ℕ} (ha : a < A) (hb : b < B) (ha' : a' < A) (hb' : b' < B)
    (h : a * w1 + b * w2 = a' * w1 + b' * w2) : a = a' ∧ b = b' := by
  have hc : IsCoprime (w1 : ℤ) (w2 : ℤ) := Nat.isCoprime_iff_coprime.2 hg
  have e : ((a : ℤ) - a') * w1 = ((b' : ℤ) - b) * w2 := by
    have := congrArg (fun z : ℕ => (z : ℤ)) h
    push_cast at this; linarith only [this]
  rcases hAB with hA | hB
  · have hd : (w2 : ℤ) ∣ ((a : ℤ) - a') * w1 := ⟨(b' : ℤ) - b, by rw [e]; ring⟩
    have hd' := hc.symm.dvd_of_dvd_mul_right hd
    have h0 : (a : ℤ) - a' = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' (by omega)
    rw [h0, zero_mul] at e
    have hw : (w2 : ℤ) ≠ 0 := by omega
    have := (mul_eq_zero.1 e.symm).resolve_right hw
    omega
  · have hd : (w1 : ℤ) ∣ ((b' : ℤ) - b) * w2 := ⟨(a : ℤ) - a', by rw [← e]; ring⟩
    have hd' := hc.dvd_of_dvd_mul_right hd
    have h0 : (b' : ℤ) - b = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' (by omega)
    rw [h0, zero_mul] at e
    have hw : (w1 : ℤ) ≠ 0 := by omega
    have := (mul_eq_zero.1 e).resolve_right hw
    omega

/-- **The bits of `tfZ`** are the offsets `a·|m1| + b·|m2|` of a tile, from its lowest. -/
private theorem tfZ_bit {s : TfShape} (hA : 1 ≤ s.A) (hz : tfZOK s = true) {n : ℕ}
    (h : (tfZ s).testBit n = true) :
    ∃ a < s.A, ∃ b < 2 ^ s.LB, n = a * s.m1.natAbs + b * s.m2.natAbs := by
  unfold tfZOK at hz
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Nat.ble_eq] at hz
  obtain ⟨hg, hAB⟩ := hz
  set w1 := s.m1.natAbs
  set w2 := s.m2.natAbs
  set B := 2 ^ s.LB
  have hB : 1 ≤ B := Nat.one_le_two_pow
  have h1 : 1 ≤ w1 ∨ s.A ≤ 1 := by
    rcases Nat.eq_zero_or_pos w1 with h0 | h0
    · rw [h0, Nat.gcd_zero_left] at hg; omega
    · exact Or.inl h0
  have h2 : 1 ≤ w2 ∨ B ≤ 1 := by
    rcases Nat.eq_zero_or_pos w2 with h0 | h0
    · rw [h0, Nat.gcd_zero_right] at hg; omega
    · exact Or.inl h0
  have hZ : tfZ s = ∑ p ∈ Finset.range s.A ×ˢ Finset.range B, 2 ^ (p.1 * w1 + p.2 * w2) := by
    unfold tfZ
    rw [onesW_eq h1, onesW_eq h2, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← pow_add]; ring_nf
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * w1 + p.2 * w2)
      ↑(Finset.range s.A ×ˢ Finset.range B) := by
    rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hp hp'
    obtain ⟨r1, r2⟩ := lin_inj hg hAB hp.1 hp.2 hp'.1 hp'.2 he
    rw [r1, r2]
  rw [hZ, ← Finset.sum_image (f := fun e => 2 ^ e) hinj, testBit_sum_two_pow] at h
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 h
  simp only [Finset.mem_product, Finset.mem_range] at hp
  exact ⟨a, hp.1, b, hp.2, rfl⟩

/-- The bits of a placed bitmap. -/
private theorem tfPlace_bit {Z : ℕ} {pos : ℤ} {J : ℕ} (h : (tfPlace Z pos).testBit J = true) :
    ∃ n, Z.testBit n = true ∧ (J : ℤ) = pos + n := by
  unfold tfPlace at h
  split_ifs at h with hp
  · rw [Nat.testBit_shiftLeft] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨J - pos.toNat, h.2, by omega⟩
  · rw [Nat.testBit_shiftRight] at h
    exact ⟨(-pos).toNat + J, h, by omega⟩

/-- The bits of an or-fold. -/
private theorem foldl_or_bit {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (init J : ℕ), (l.foldl (fun acc x => acc ||| f x) init).testBit J = true →
      init.testBit J = true ∨ ∃ x ∈ l, (f x).testBit J = true
  | [], _, _, h => Or.inl h
  | x :: l, init, J, h => by
    rcases foldl_or_bit f l _ J h with h | ⟨y, hy, h⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_self, h⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- The offset `tfZBase + a·|m1| + b·|m2|` is the offset of a lane of the tile. -/
private theorem tfOff_of {s : TfShape} {a b : ℕ} (ha : a < s.A) (hb : b < 2 ^ s.LB) :
    ∃ j < s.m, tfOff s j = tfZBase s + a * s.m1.natAbs + b * s.m2.natAbs := by
  have side : ∀ (m : ℤ) (N x : ℕ), x < N → ∃ x' < N,
      (x' : ℤ) * m = min 0 (((N - 1 : ℕ) : ℤ) * m) + x * m.natAbs := by
    intro m N x hx
    rcases le_or_gt 0 m with hm | hm
    · refine ⟨x, hx, ?_⟩
      rw [Int.natCast_natAbs, abs_of_nonneg hm, min_eq_left (mul_nonneg (by positivity) hm)]
      ring
    · refine ⟨N - 1 - x, by omega, ?_⟩
      rw [Int.natCast_natAbs, abs_of_neg hm, min_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hm.le)]
      push_cast [show x ≤ N - 1 by omega, show 1 ≤ N by omega]
      ring
  obtain ⟨a', ha', e1⟩ := side s.m1 s.A a ha
  obtain ⟨b', hb', e2⟩ := side s.m2 (2 ^ s.LB) b hb
  have hA : 0 < s.A := by omega
  refine ⟨a' + b' * s.A, ?_, ?_⟩
  · unfold TfShape.m
    calc a' + b' * s.A < s.A + b' * s.A := by omega
      _ = (b' + 1) * s.A := by ring
      _ ≤ 2 ^ s.LB * s.A := Nat.mul_le_mul_right _ hb'
      _ = s.A * 2 ^ s.LB := by ring
  · unfold tfOff tfZBase
    have hm : (a' + b' * s.A) % s.A = a' := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha']
    have hd : (a' + b' * s.A) / s.A = b' := by
      rw [Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt ha', zero_add]
    rw [hm, hd, e1, e2]
    ring

/-- **The cover**: every lane of the binade is a lane alone or a lane of a tile. -/
theorem tfCover_lane {sts : List TfChunk} {lone : List ℕ} (h : tfCoverOK sts lone = true)
    (hA : ∀ c ∈ sts, 1 ≤ c.s.A) {J : ℕ} (hJ : J < 2 ^ 23) :
    J ∈ lone ∨ ∃ c ∈ sts, ∃ p ∈ c.ts, ∃ j < c.s.m, (J : ℤ) = p.1 - 2 ^ 23 + tfOff c.s j := by
  unfold tfCoverOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hz, h⟩ := h
  have hbit : (tfCover sts lone).testBit J = true := by
    have := congrArg (fun X => X.testBit J) h
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at this
    exact (by simpa using this : J < 8388608 → _) (by omega)
  unfold tfCover at hbit
  rw [Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with hb | hb
  · rcases foldl_or_bit _ sts 0 J hb with hb | ⟨c, hc, hb⟩
    · simp at hb
    · right
      refine ⟨c, hc, ?_⟩
      unfold tfCoverS at hb
      rcases foldl_or_bit _ c.ts 0 J hb with hb | ⟨p, hp, hb⟩
      · simp at hb
      · obtain ⟨n, hn, hJn⟩ := tfPlace_bit hb
        obtain ⟨a, ha, b, hb', rfl⟩ := tfZ_bit (hA c hc) (hz c hc) hn
        obtain ⟨j, hj, hoff⟩ := tfOff_of ha hb'
        refine ⟨p, hp, j, hj, ?_⟩
        rw [hJn, hoff]; push_cast; ring
  · rcases foldl_or_bit _ lone 0 J hb with hb | ⟨J', hJ', hb⟩
    · simp at hb
    · left
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
      rwa [← hb]

end Mathri.F32
