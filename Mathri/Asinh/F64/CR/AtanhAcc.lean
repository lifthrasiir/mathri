/-
The accurate path of the correctly rounded binary64 `atanh`, as a model on natural numbers.

On the word `w` of `x`, `a = |x| = M·2^(E - 1075) = M/2^s` with `2^-27 ≤ a < 1`, `s = 1075 - E`
(`53 ≤ s ≤ 79`). Then `1 - a = d/2^s` with the integer `d = 2^s - M ≥ 1`, and

    u = (1 + a)/(1 - a) = 1 + q,   q = 2M/d,

with no rounding: `q` carries the whole of `u - 1 = 2a/(1 - a)`, so its relative error is that of
`u - 1`, with no cancellation near `a = 0`. With `t = 189 - ⌊log2 d⌋`, `Dd = d·2^t ∈ [2^189, 2^190)`,
and `atan`'s reciprocal (`Mathri.Atan.arcRecStep`, four Newton steps from the seed `RD`) gives
`R ≈ 2^380/Dd` within `10^-43`. With `K = t - 138` (`0` up to `t = 138`), `q ∈ (2^(t-137), 2^(t-135))`
puts `v = u/2^K` in `[1 + 2^-26, 9)`, and `v = 1 + q` itself below `t = 138`:

    V = 2^(376 - K) + M·R·2^(min(t, 138) - 3)  ≈  (1 + q(1 + ε))·2^(376 - K) = u·2^(376 - K)

`log2 (V/2^376) + K` is `log2 u = 2·artanh a/log 2` within `2^-142·log2 u`. The rest is
`asinh_cr`'s: `S1 - S2` of `asLogV D K V`, `T' = (S1 - S2)·⌊log 2·2^256⌋/2^257 ≈ artanh a·2^256` (the
`2^257` halves), and `log2`'s output with the sign of `x`.
-/
module

public import Mathri.Asinh.F64.CR.Acc

@[expose] public section

namespace Mathri.Asinh

open Mathri.Atan Mathri.Log2

/-- `d = 2^s - M`, `s = 1075 - E`: `1 - a = d/2^s`. -/
def atCRd (w : ℕ) : ℕ := 2 ^ (1075 - arcE w) - arcM w

/-- `t = 189 - ⌊log2 d⌋`: `Dd = d·2^t ∈ [2^189, 2^190)`. -/
def atCRt (w : ℕ) : ℕ := 189 - Nat.log2 (atCRd w)

/-- `Dd = d·2^t`. -/
def atCRDd (w : ℕ) : ℕ := atCRd w * 2 ^ atCRt w

/-- `R ≈ 2^380/Dd`: atan's reciprocal. -/
def atCRR (DA : ArcAccData) (w : ℕ) : ℕ :=
  (arcRecStep (atCRDd w))^[4] (DA.RD.getD (atCRDd w / 2 ^ 180 % 1024) 0 * 2 ^ 178)

/-- `K = t - 138`, `0` up to `t = 138`. -/
def atCRK (w : ℕ) : ℕ := atCRt w - 138

/-- `V ≈ u·2^(376 - K)`. -/
def atCRV (DA : ArcAccData) (w : ℕ) : ℕ :=
  2 ^ (376 - atCRK w) + arcM w * atCRR DA w * 2 ^ (min (atCRt w) 138 - 3)

/-- `T' ≈ artanh a·2^256`. -/
def atCRTo (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ :=
  let S := asLogV D (atCRK w) (atCRV DA w)
  (S.1 - S.2) * Mathri.Real.ln2N256 / 2 ^ 257

/-- **The accurate path**: the word of `RN(atanh x)` from the word `w` of `x`. -/
def atCRAcc (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ := l64OutT (atCRTo DA D w) (arcS w)

/-- The integers of the model, for `996 ≤ E ≤ 1022`. -/
theorem atCR_d_facts {w : ℕ} (hE0 : 996 ≤ arcE w) (hE1 : arcE w ≤ 1022) :
    1 ≤ atCRd w ∧ atCRd w + arcM w = 2 ^ (1075 - arcE w) ∧
      2 ^ (1075 - arcE w) ≤ arcM w * 2 ^ 27 ∧
      2 ^ Nat.log2 (atCRd w) ≤ atCRd w ∧ atCRd w < 2 ^ (Nat.log2 (atCRd w) + 1) ∧
      Nat.log2 (atCRd w) ≤ 78 ∧ 111 ≤ atCRt w ∧ atCRt w ≤ 189 ∧
      Nat.log2 (atCRd w) + atCRt w = 189 ∧
      2 ^ 189 ≤ atCRDd w ∧ atCRDd w < 2 ^ 190 := by
  have hM1 : 2 ^ 52 ≤ arcM w := by unfold arcM; omega
  have hM2 : arcM w < 2 ^ 53 := by
    unfold arcM; have := Nat.mod_lt w (show 0 < 2 ^ 52 by norm_num); omega
  set s := 1075 - arcE w with hs
  have hs1 : 53 ≤ s := by omega
  have hs2 : s ≤ 79 := by omega
  have hp1 : 2 ^ 53 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs1
  have hp2 : 2 ^ s ≤ 2 ^ 79 := Nat.pow_le_pow_right (by norm_num) hs2
  have hd : atCRd w = 2 ^ s - arcM w := rfl
  have hd1 : 1 ≤ atCRd w := by omega
  have hd2 : atCRd w < 2 ^ 79 := by omega
  have hd0 : atCRd w ≠ 0 := by omega
  have hl1 : 2 ^ Nat.log2 (atCRd w) ≤ atCRd w := (Nat.le_log2 hd0).1 le_rfl
  have hl2 : atCRd w < 2 ^ (Nat.log2 (atCRd w) + 1) := (Nat.log2_lt hd0).1 (by omega)
  have hl3 : Nat.log2 (atCRd w) < 79 := (Nat.log2_lt hd0).2 hd2
  have ht : atCRt w = 189 - Nat.log2 (atCRd w) := rfl
  have hsM : 2 ^ s ≤ arcM w * 2 ^ 27 := by
    have e : 2 ^ s * 2 ^ (79 - s) = 2 ^ 52 * 2 ^ 27 := by rw [← pow_add, ← pow_add]; congr 1; omega
    have h1 : 1 ≤ 2 ^ (79 - s) := Nat.one_le_two_pow
    calc 2 ^ s ≤ 2 ^ s * 2 ^ (79 - s) := Nat.le_mul_of_pos_right _ h1
      _ = 2 ^ 52 * 2 ^ 27 := e
      _ ≤ arcM w * 2 ^ 27 := Nat.mul_le_mul_right _ hM1
  refine ⟨hd1, by omega, hsM, hl1, hl2, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · calc 2 ^ 189 = 2 ^ Nat.log2 (atCRd w) * 2 ^ atCRt w := by rw [← pow_add]; congr 1; omega
      _ ≤ atCRDd w := Nat.mul_le_mul_right _ hl1
  · calc atCRDd w < 2 ^ (Nat.log2 (atCRd w) + 1) * 2 ^ atCRt w :=
          Nat.mul_lt_mul_of_pos_right hl2 (by positivity)
      _ = 2 ^ 190 := by rw [← pow_add]; congr 1; omega

end Mathri.Asinh
