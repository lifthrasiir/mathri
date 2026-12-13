/-
The integer steps of the exact path of the correctly rounded binary64 `pow` on the inputs it must
take, for its completeness (`Mathri.Pow.px_mid`):

* `pxStripW_odd`: stripping leaves an odd significand;
* `pxIsq_sq`: the integer square root of `s^2` is `s`, for `s < 2^27`;
* `pxRoots_pow`: on `mx = r^(2^kk)`, `kk ≤ 5`, the root steps pass their checks and end on `r`.
-/
module

public import Mathri.Pow.F64.CR.ExactArith

@[expose] public section

namespace Mathri.Pow

/-- The shifts `ss` halve from `t` down to `1`: `t = 2·s₁`, `s₁ = 2·s₂`, …, last `1`. -/
def pxHalves : List ℕ → ℕ → Bool
  | [], t => t == 1
  | s :: ss, t => t == 2 * s && pxHalves ss s

/-- One stripping step: fewer than `2s` trailing zeros before, fewer than `s` after. -/
private theorem pxStrip_step {s : ℕ} (hs : s < 64) (m : BitVec 64) (h : ¬ 2 ^ (2 * s) ∣ m.toNat) :
    ¬ 2 ^ s ∣ (if decide (m &&& pxMask s = 0#64) then m >>> s else m).toNat := by
  by_cases hz : m &&& pxMask s = 0#64
  · simp only [hz, decide_true, ite_true]
    have hmod : m.toNat % 2 ^ s = 0 := by rw [← pxMask_toNat hs, hz]; rfl
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rintro ⟨c, hc⟩
    apply h
    refine ⟨c, ?_⟩
    rw [← Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod), hc, two_mul, pow_add]; ring
  · simp only [hz, decide_false, Bool.false_eq_true, ite_false]
    intro hd
    apply hz
    apply BitVec.eq_of_toNat_eq
    rw [pxMask_toNat hs]; exact Nat.mod_eq_zero_of_dvd hd

/-- **Stripping** leaves an odd significand. -/
private theorem pxStripW_odd : ∀ (ss : List ℕ) (m e : BitVec 64) (t : ℕ), (∀ s ∈ ss, s < 64) →
    pxHalves ss t = true → ¬ 2 ^ t ∣ m.toNat → (pxStripW ss m e).1.toNat % 2 = 1
  | [], m, e, t, _, hh, hd => by
    simp only [pxHalves, beq_iff_eq] at hh
    subst hh
    simp only [pxStripW]
    omega
  | s :: ss, m, e, t, hs, hh, hd => by
    simp only [pxHalves, Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨rfl, hh⟩ := hh
    unfold pxStripW
    exact pxStripW_odd ss _ _ s (fun t ht => hs t (List.mem_cons_of_mem _ ht)) hh
      (pxStrip_step (hs s (List.mem_cons_self ..)) m hd)

/-- Stripping a nonzero word by `pxShifts` leaves an odd significand. -/
theorem pxStrip_odd {m : BitVec 64} (e : BitVec 64) (h : m.toNat ≠ 0) :
    (pxStripW pxShifts m e).1.toNat % 2 = 1 :=
  pxStripW_odd pxShifts m e 64 (by decide) (by decide) fun hd =>
    h (Nat.eq_zero_of_dvd_of_lt hd m.isLt)

/-- The digit step of the square root: `s = ⌊s0/2^(b+1)⌋·2^(b+1)` and `C = 2^b` give
`⌊s0/2^b⌋·2^b` as `s` or `s + C`, whichever is not above `s0`. -/
private theorem pxIsq_digit {s0 s C : ℕ} (hC : 0 < C) (hs : s = s0 / (C * 2) * (C * 2)) :
    (if s0 < s + C then s else s + C) = s0 / C * C := by
  have h1 : s0 / (C * 2) = s0 / C / 2 := (Nat.div_div_eq_div_mul s0 C 2).symm
  have h2 := Nat.div_add_mod s0 C
  have h3 := Nat.mod_lt s0 hC
  have h4 := Nat.div_add_mod (s0 / C) 2
  rw [h1] at hs
  generalize s0 / C = q at *
  generalize s0 % C = u at *
  generalize q / 2 = a at *
  have hsa : s = a * 2 * C := by rw [hs]; ring
  subst hsa
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h] at h4
  · have : q = 2 * a := by omega
    subst this
    rw [ite_eq_left (by nlinarith)]; ring
  · have : q = 2 * a + 1 := by omega
    subst this
    rw [ite_eq_right (by nlinarith)]; ring

/-- **The integer square root's steps** on a square `s0^2`, from `⌊s0/2^b⌋·2^b`, end on `s0`. -/
private theorem pxIsqW_sq {r : BitVec 64} {s0 : ℕ} (hr : r.toNat = s0 ^ 2) (hs0 : s0 < 2 ^ 27) :
    ∀ b, b ≤ 27 → ∀ s : BitVec 64, s.toNat = s0 / 2 ^ b * 2 ^ b →
      (pxIsqW r (List.range b).reverse s).toNat = s0
  | 0, _, s, hs => by simpa [pxIsqW] using hs
  | b + 1, hb, s, hs => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    unfold pxIsqW
    apply pxIsqW_sq hr hs0 b (by omega)
    have hC : (BitVec.ofNat 64 (2 ^ b)).toNat = 2 ^ b := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hb27 : 2 ^ b ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsle : s.toNat ≤ s0 := by rw [hs]; exact Nat.div_mul_le_self _ _
    have hadd : (s + BitVec.ofNat 64 (2 ^ b)).toNat = s.toNat + 2 ^ b := by
      rw [BitVec.toNat_add, hC]; exact Nat.mod_eq_of_lt (by omega)
    have hsq : ((s + BitVec.ofNat 64 (2 ^ b)) * (s + BitVec.ofNat 64 (2 ^ b))).toNat =
        (s.toNat + 2 ^ b) ^ 2 := by
      rw [BitVec.toNat_mul, hadd, sq]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mul_lt_mul'' (by omega : s.toNat + 2 ^ b < 2 ^ 28)
        (by omega : s.toNat + 2 ^ b < 2 ^ 28)) (by norm_num))
    unfold pxIsqStep
    have hcmp : r.toNat < (s.toNat + 2 ^ b) ^ 2 ↔ s0 < s.toNat + 2 ^ b := by
      rw [hr]; exact Nat.pow_lt_pow_iff_left (by norm_num)
    rw [hsq]
    have := pxIsq_digit (s0 := s0) (s := s.toNat) (C := 2 ^ b) (by positivity)
      (by rw [hs, ← pow_succ])
    by_cases hlt : s0 < s.toNat + 2 ^ b
    · rw [ite_eq_left (by simpa using hcmp.2 hlt)]; rw [ite_eq_left hlt] at this; exact this
    · rw [ite_eq_right (by simpa using fun h => hlt (hcmp.1 h)), hadd]; rw [ite_eq_right hlt] at this; exact this

/-- **The integer square root** of `s^2` is `s`, for `s < 2^27`. -/
private theorem pxIsq_sq {r : BitVec 64} {s0 : ℕ} (hr : r.toNat = s0 ^ 2) (hs0 : s0 < 2 ^ 27) :
    (pxIsq r).toNat = s0 :=
  pxIsqW_sq hr hs0 27 le_rfl 0#64 (by rw [Nat.div_eq_of_lt hs0]; rfl)

/-- One root step on `r^(2^(kk-i))`: it passes its check and leaves `r^(2^(kk-(i+1)))`. -/
private theorem pxRoot_pow {kk w : BitVec 64} {i r : ℕ} (hi : i < 64) (hr : 1 ≤ r)
    (hlt : r ^ 2 ^ kk.toNat < 2 ^ 54) (hw : w.toNat = r ^ 2 ^ (kk.toNat - i)) :
    pxRootOK kk i w (pxRoot kk i w) = true ∧
      (pxRoot kk i w).toNat = r ^ 2 ^ (kk.toNat - (i + 1)) := by
  have hiv : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold pxRootOK pxRoot
  rw [hiv]
  by_cases hk : i < kk.toNat
  · simp only [hk, decide_true, ite_true]
    set s0 := r ^ 2 ^ (kk.toNat - (i + 1)) with hs0
    have hsq : w.toNat = s0 ^ 2 := by
      rw [hw, hs0, ← pow_mul, ← pow_succ, show kk.toNat - (i + 1) + 1 = kk.toNat - i by omega]
    have hw54 : w.toNat < 2 ^ 54 := by
      rw [hw]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hr
        (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))) hlt
    have hs27 : s0 < 2 ^ 27 := by
      by_contra h
      have : (2 ^ 27) ^ 2 ≤ s0 ^ 2 := Nat.pow_le_pow_left (not_lt.1 h) 2
      omega
    have hq := pxIsq_sq hsq hs27
    refine ⟨?_, hq⟩
    simp only [decide_eq_true_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hq, hsq, ← sq]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [hk, decide_false, Bool.false_eq_true, ite_false]
    rw [hw, show kk.toNat - i = kk.toNat - (i + 1) by omega]
    exact ⟨trivial, rfl⟩

/-- **The roots** of `mx = r^(2^kk)`, `kk ≤ 5`: the five steps pass their checks and end on `r`. -/
theorem pxRoots_pow {kk mx : BitVec 64} {r : ℕ} (hk : kk.toNat ≤ 5) (hr : 1 ≤ r)
    (hlt : r ^ 2 ^ kk.toNat < 2 ^ 54) (hmx : mx.toNat = r ^ 2 ^ kk.toNat) :
    pxRootOK kk 0 mx (pxRoot kk 0 mx) = true ∧
    pxRootOK kk 1 (pxRoot kk 0 mx) (pxRoot kk 1 (pxRoot kk 0 mx)) = true ∧
    pxRootOK kk 2 (pxRoot kk 1 (pxRoot kk 0 mx))
      (pxRoot kk 2 (pxRoot kk 1 (pxRoot kk 0 mx))) = true ∧
    pxRootOK kk 3 (pxRoot kk 2 (pxRoot kk 1 (pxRoot kk 0 mx)))
      (pxRoot kk 3 (pxRoot kk 2 (pxRoot kk 1 (pxRoot kk 0 mx)))) = true ∧
    pxRootOK kk 4 (pxRoot kk 3 (pxRoot kk 2 (pxRoot kk 1 (pxRoot kk 0 mx))))
      (pxRoot kk 4 (pxRoot kk 3 (pxRoot kk 2 (pxRoot kk 1 (pxRoot kk 0 mx))))) = true ∧
    (pxRoot kk 4 (pxRoot kk 3 (pxRoot kk 2 (pxRoot kk 1 (pxRoot kk 0 mx))))).toNat = r := by
  obtain ⟨a0, b0⟩ := pxRoot_pow (i := 0) (by norm_num) hr hlt (by rw [hmx]; rfl)
  obtain ⟨a1, b1⟩ := pxRoot_pow (i := 1) (by norm_num) hr hlt b0
  obtain ⟨a2, b2⟩ := pxRoot_pow (i := 2) (by norm_num) hr hlt b1
  obtain ⟨a3, b3⟩ := pxRoot_pow (i := 3) (by norm_num) hr hlt b2
  obtain ⟨a4, b4⟩ := pxRoot_pow (i := 4) (by norm_num) hr hlt b3
  refine ⟨a0, a1, a2, a3, a4, ?_⟩
  rw [b4, show kk.toNat - (4 + 1) = 0 by omega]; simp

end Mathri.Pow
