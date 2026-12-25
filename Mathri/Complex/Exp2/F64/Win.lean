/-
The integers of the reduction of `y·log B` for `cexp2` and `cexp10` (`B = 2` and `10`): binary64 `y`
from `1/4` up, by Payne and Hanek.

`g = 2·log B/π` turns `y` into quarter turns. For `|y| = M·2^(b-1075)`, `2^52 ≤ M < 2^53`, the window
`W = ⌊G / 2^(2046-b)⌋ mod 2^192`, `G = ⌊g·2^1161⌋`, holds `g·2^(b-1075)` modulo 4 in units of
`2^-190`. `win` cuts it from the 64-bit words of `G`, and `prod` gives the upper 128 bits of
`M·W mod 2^192`: `y·g` modulo 4 in units of `2^-126`, less than two units off (`win_red`).

The kernel checks, for each of the 1026 binades (`binOK`), the cut and two convergents of `W/2^190`,
which keep every `M·g·2^(b-1075)` at least `2^-63` away from the integers
(`Mathri.F32.gap_of_bounds`); `conv` computes the convergents in the kernel.
-/
module

public import Mathri.Complex.Exp2.F32.Red
import Mathri.F32.PiDist

@[expose] public section

namespace Mathri.Complex.Exp2

/-! ## The program -/

/-- The three words of the window, least significant first, `s = 2046 - b`. -/
def win (T : List (BitVec 64)) (s : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let q : BitVec 32 := (s >>> 6).setWidth 32
  let r := s &&& 63#64
  let r' := 63#64 - r
  let t0 := T.getD (q.toNat % T.length) 0
  let t1 := T.getD ((q + 1#32).toNat % T.length) 0
  let t2 := T.getD ((q + 2#32).toNat % T.length) 0
  let t3 := T.getD ((q + 3#32).toNat % T.length) 0
  (t0 >>> (r.toNat % 64) ||| (t1 <<< 1) <<< (r'.toNat % 64),
    t1 >>> (r.toNat % 64) ||| (t2 <<< 1) <<< (r'.toNat % 64),
    t2 >>> (r.toNat % 64) ||| (t3 <<< 1) <<< (r'.toNat % 64))

/-- The high word of a product. -/
def mulhi (a b : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)

/-- `⌊M·W / 2^64⌋ mod 2^128` as `(high, low)`. -/
def prod (M w0 w1 w2 : BitVec 64) : BitVec 64 × BitVec 64 :=
  let h0 := mulhi M w0
  let a := M * w1 + h0
  (M * w2 + mulhi M w1 + (if decide (a.toNat < h0.toNat) = true then 1#64 else 0#64), a)

/-! ## The product -/

private theorem carry_nat (h P Q : ℕ) (hh : h < 2 ^ 64) :
    ((Q % 2 ^ 64 + P / 2 ^ 64) % 2 ^ 64 + (if (P % 2 ^ 64 + h) % 2 ^ 64 < h then 1 else 0)) %
        2 ^ 64 * 2 ^ 64 + (P % 2 ^ 64 + h) % 2 ^ 64 = (h + (P + Q * 2 ^ 64)) % 2 ^ 128 := by
  split_ifs <;> omega

private theorem prod_nat (M w0 w1 w2 : ℕ) (hM : M < 2 ^ 53) (h0 : w0 < 2 ^ 64) :
    let h := M * w0 / 2 ^ 64
    let a := (M * w1 % 2 ^ 64 + h) % 2 ^ 64
    ((M * w2 % 2 ^ 64 + M * w1 / 2 ^ 64) % 2 ^ 64 + (if a < h then 1 else 0)) % 2 ^ 64 * 2 ^ 64 + a =
      M * (w0 + w1 * 2 ^ 64 + w2 * 2 ^ 128) / 2 ^ 64 % 2 ^ 128 := by
  intro h a
  have e : M * (w0 + w1 * 2 ^ 64 + w2 * 2 ^ 128) =
      M * w0 + (M * w1 + M * w2 * 2 ^ 64) * 2 ^ 64 := by ring
  rw [e, Nat.add_mul_div_right _ _ (by norm_num)]
  have hh : h < 2 ^ 64 := by
    refine Nat.div_lt_of_lt_mul ?_
    calc M * w0 ≤ 2 ^ 53 * 2 ^ 64 := Nat.mul_le_mul hM.le h0.le
      _ < _ := by norm_num
  exact carry_nat h (M * w1) (M * w2) hh

theorem prod_spec {M w0 w1 w2 : BitVec 64} (hM : M.toNat < 2 ^ 53) :
    (prod M w0 w1 w2).1.toNat * 2 ^ 64 + (prod M w0 w1 w2).2.toNat =
      M.toNat * (w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128) / 2 ^ 64 % 2 ^ 128 := by
  have hl : ∀ w : BitVec 64, M.toNat * w.toNat / 2 ^ 64 < 2 ^ 64 := fun w => by
    refine Nat.div_lt_of_lt_mul ?_
    calc M.toNat * w.toNat ≤ 2 ^ 53 * 2 ^ 64 := Nat.mul_le_mul hM.le w.isLt.le
      _ < _ := by norm_num
  have hh : ∀ w : BitVec 64, (mulhi M w).toNat = M.toNat * w.toNat / 2 ^ 64 := fun w => by
    unfold mulhi; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hl w)
  rw [← prod_nat M.toNat w0.toNat w1.toNat w2.toNat hM w0.isLt]
  have ha : (M * w1 + mulhi M w0).toNat =
      (M.toNat * w1.toNat % 2 ^ 64 + M.toNat * w0.toNat / 2 ^ 64) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hh]
  unfold prod
  simp only [ha, hh, decide_eq_true_eq]
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, hh]
  split_ifs <;> rfl

/-! ## The binades -/

/-- Convergents of `a/b` until the denominator reaches `2^53`. -/
def conv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _, _, p₁, q₁, p₂, q₂ => (p₁, q₁, p₂, q₂)
  | n + 1, a, b, p₁, q₁, p₂, q₂ =>
    bif Nat.ble (2 ^ 53) q₂ then (p₁, q₁, p₂, q₂)
    else conv n b (a % b) p₂ q₂ (a / b * p₂ + p₁) (a / b * q₂ + q₁)

/-- The convergents `(p₁, q₁, p₂, q₂)` keep `k·β`, `0 < k < 2^53`, at least `2^-63` away from the
integers, for every `β` with `W ≤ β·2^190 ≤ W + 1`. -/
def distOK (W : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (p₁, q₁, p₂, q₂) := r
  decide (0 < q₁) && decide (q₁ < q₂) && decide (2 ^ 53 ≤ q₂) &&
    (decide (p₁ * q₂ = p₂ * q₁ + 1) || decide (p₂ * q₁ = p₁ * q₂ + 1)) &&
    ((decide (q₁ * (W + 1) + 2 ^ 127 ≤ p₁ * 2 ^ 190) && decide (p₂ * 2 ^ 190 < q₂ * W)) ||
      (decide (p₁ * 2 ^ 190 + 2 ^ 127 ≤ q₁ * W) && decide (q₂ * (W + 1) < p₂ * 2 ^ 190)))

/-- One binade, `s = 2046 - b`: the cut and the distance. -/
def binOK (T : List (BitVec 64)) (G s : ℕ) : Bool :=
  let W := G / 2 ^ s % 2 ^ 192
  let w := win T (BitVec.ofNat 64 s)
  decide (w.1.toNat + w.2.1.toNat * 2 ^ 64 + w.2.2.toNat * 2 ^ 128 = W) &&
    distOK W (conv 100 W (2 ^ 190) 0 1 1 0)

private theorem dist_spec {W : ℕ} {r : ℕ × ℕ × ℕ × ℕ} (h : distOK W r = true) {β : ℝ}
    (h1 : (W : ℝ) ≤ β * 2 ^ 190) (h2 : β * 2 ^ 190 < W + 1) (k j : ℤ) (hk0 : 0 < k)
    (hk : k < 2 ^ 53) : 1 / 2 ^ 63 ≤ |(j : ℝ) - k * β| := by
  obtain ⟨p₁, q₁, p₂, q₂⟩ := r
  simp only [distOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨c1, c2, c3, c4, c5⟩ := h
  have hT : (0 : ℝ) < 2 ^ 190 := by positivity
  have hq1 : (0 : ℝ) < q₁ := by exact_mod_cast c1
  have hq2 : (0 : ℝ) < q₂ := by exact_mod_cast c1.trans c2
  have a1 := mul_le_mul_of_nonneg_left h1 hq1.le
  have a2 := mul_le_mul_of_nonneg_left h2.le hq1.le
  have b1 := mul_le_mul_of_nonneg_left h1 hq2.le
  have b2 := mul_le_mul_of_nonneg_left h2.le hq2.le
  have h127 : (1 : ℝ) / 2 ^ 63 * 2 ^ 190 = 2 ^ 127 := by norm_num
  have hdet : (p₁ : ℤ) * q₂ - p₂ * q₁ = 1 ∨ (p₁ : ℤ) * q₂ - p₂ * q₁ = -1 := by
    rcases c4 with h | h
    · left; have : (p₁ : ℤ) * q₂ = p₂ * q₁ + 1 := by exact_mod_cast h
      omega
    · right; have : (p₂ : ℤ) * q₁ = p₁ * q₂ + 1 := by exact_mod_cast h
      omega
  have key : 1 / 2 ^ 63 ≤ |(p₁ : ℝ) - q₁ * β| ∧ ((p₁ : ℝ) - q₁ * β) * (p₂ - q₂ * β) < 0 := by
    have hc : (0 : ℝ) < 1 / 2 ^ 63 := by positivity
    rcases c5 with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · have d1' : (q₁ : ℝ) * (W + 1) + 2 ^ 127 ≤ p₁ * 2 ^ 190 := by exact_mod_cast d1
      have d2' : (p₂ : ℝ) * 2 ^ 190 < q₂ * W := by exact_mod_cast d2
      have e1 : 1 / 2 ^ 63 ≤ (p₁ : ℝ) - q₁ * β := by
        refine le_of_mul_le_mul_right ?_ hT
        rw [h127]; linarith only [a2, d1']
      have e2 : (p₂ : ℝ) - q₂ * β < 0 := by
        refine lt_of_mul_lt_mul_right ?_ hT.le
        rw [zero_mul]; linarith only [b1, d2']
      exact ⟨e1.trans (le_abs_self _), mul_neg_of_pos_of_neg (hc.trans_le e1) e2⟩
    · have d1' : (p₁ : ℝ) * 2 ^ 190 + 2 ^ 127 ≤ q₁ * W := by exact_mod_cast d1
      have d2' : (q₂ : ℝ) * (W + 1) < p₂ * 2 ^ 190 := by exact_mod_cast d2
      have e1 : 1 / 2 ^ 63 ≤ -((p₁ : ℝ) - q₁ * β) := by
        refine le_of_mul_le_mul_right ?_ hT
        rw [h127]; linarith only [a1, d1']
      have e2 : 0 < (p₂ : ℝ) - q₂ * β := by
        refine lt_of_mul_lt_mul_right ?_ hT.le
        rw [zero_mul]; linarith only [b2, d2']
      exact ⟨e1.trans (neg_le_abs _), mul_neg_of_neg_of_pos (by linarith only [e1, hc]) e2⟩
  have := Mathri.F32.convergent_gap (β := β) (by exact_mod_cast c1 : (0 : ℤ) < q₁)
    (by exact_mod_cast c2 : (q₁ : ℤ) < q₂) hdet (by exact_mod_cast key.2) j k hk0
    (hk.trans_le (by exact_mod_cast c3))
  refine key.1.trans ?_
  exact_mod_cast this

/-! ## The reduction -/

private theorem split_nat {a l : ℕ} :
    let x := (a + 2 ^ 61) % 2 ^ 64
    ∃ e : ℕ, a * 2 ^ 64 + l + 2 ^ 125 = x / 2 ^ 62 * 2 ^ 126 + x % 2 ^ 62 * 2 ^ 64 + l + e * 2 ^ 128 := by
  intro x
  refine ⟨(a + 2 ^ 61) / 2 ^ 64, ?_⟩
  simp only [x]; omega

/-- **The integer part.** `M·β` for `β = g·2^(971-s)`: its nearest integer modulo 4 and the rest, in
units of `2^-126`. -/
theorem win_red {T : List (BitVec 64)} {G s : ℕ} (h : binOK T G s = true) {g : ℝ}
    (h1 : (G : ℝ) ≤ g * 2 ^ 1161) (h2 : g * 2 ^ 1161 < G + 1) {M : BitVec 64} (hM0 : 0 < M.toNat)
    (hM : M.toNat < 2 ^ 53) :
    let w := win T (BitVec.ofNat 64 s)
    let P := prod M w.1 w.2.1 w.2.2
    let X := P.1 + 0x2000000000000000#64
    ∃ j : ℤ, j % 4 = ((X >>> 62).toNat : ℤ) ∧
      1 / 2 ^ 63 ≤ |M.toNat * (g * 2 ^ (971 - (s : ℤ))) - j| ∧
      |M.toNat * (g * 2 ^ (971 - (s : ℤ))) - j -
        (((redR X).toInt * 2 ^ 64 + P.2.toNat : ℤ) : ℝ) / 2 ^ 126| ≤ 1 / 2 ^ 125 := by
  intro w P X
  simp only [binOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hw, hd⟩ := h
  have hP := prod_spec (w0 := w.1) (w1 := w.2.1) (w2 := w.2.2) hM
  rw [hw] at hP
  change P.1.toNat * 2 ^ 64 + P.2.toNat = _ at hP
  -- the window against `β`
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have hβ : g * 2 ^ (971 - (s : ℤ)) * 2 ^ 190 = g * 2 ^ 1161 / 2 ^ s := by
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) 190, ← zpow_add₀ (by norm_num), ← zpow_natCast (2 : ℝ) 1161,
      ← zpow_natCast (2 : ℝ) s, mul_div_assoc, ← zpow_sub₀ (by norm_num)]
    congr 2; push_cast; ring
  generalize g * 2 ^ (971 - (s : ℤ)) = β at hβ ⊢
  have c1 : ((G / 2 ^ s : ℕ) : ℝ) ≤ β * 2 ^ 190 := by
    rw [hβ, le_div_iff₀ hs]
    refine le_trans ?_ h1
    exact_mod_cast Nat.div_mul_le_self G (2 ^ s)
  have c2 : β * 2 ^ 190 < ((G / 2 ^ s : ℕ) : ℝ) + 1 := by
    rw [hβ, div_lt_iff₀ hs]
    refine h2.trans_le ?_
    have : G + 1 ≤ (G / 2 ^ s + 1) * 2 ^ s := by
      have := Nat.lt_div_mul_add (a := G) (b := 2 ^ s) (by positivity)
      rw [add_mul, one_mul]; exact this
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, G / 2 ^ s = G / 2 ^ s % 2 ^ 192 + 2 ^ 192 * n :=
    ⟨_, (Nat.mod_add_div _ _).symm⟩
  rw [hn] at c1 c2
  generalize G / 2 ^ s % 2 ^ 192 = W at hw hd hP c1 c2
  push_cast at c1 c2
  rw [show (6277101735386680763835789423207666416102355444464034512896 : ℝ) = 4 * 2 ^ 190 by norm_num]
    at c1 c2
  -- the distance, of `β - 4n`
  have hdist := fun j : ℤ => dist_spec hd (β := β - 4 * n) (by linarith only [c1])
    (by linarith only [c2]) M.toNat j (by exact_mod_cast hM0) (by exact_mod_cast hM)
  have hMR : (M.toNat : ℝ) < 2 ^ 53 := by exact_mod_cast hM
  generalize M.toNat = m at *
  obtain ⟨e, he⟩ := split_nat (a := P.1.toNat) (l := P.2.toNat)
  have hX : X.toNat = (P.1.toNat + 2 ^ 61) % 2 ^ 64 := by
    simp only [X]; rw [BitVec.toNat_add]; rfl
  rw [← hX] at he
  have hl := P.2.isLt
  rw [redK_toNat, redR_toInt]
  generalize P.2.toNat = l at *
  generalize P.1.toNat = a at *
  rw [show (X.toNat : ℤ) % 2 ^ 62 = ((X.toNat % 2 ^ 62 : ℕ) : ℤ) by push_cast; rfl]
  have hK : X.toNat / 2 ^ 62 < 4 := by have := X.isLt; omega
  generalize X.toNat / 2 ^ 62 = K at *
  generalize X.toNat % 2 ^ 62 = R at *
  have hF := Nat.mod_add_div (m * W / 2 ^ 64) (2 ^ 128)
  rw [← hP] at hF
  have hQ := Nat.mod_add_div (m * W) (2 ^ 64)
  have hr := Nat.mod_lt (m * W) (show 0 < 2 ^ 64 by norm_num)
  generalize m * W / 2 ^ 64 / 2 ^ 128 = t at hF
  generalize m * W / 2 ^ 64 = Q at hF hQ
  generalize m * W % 2 ^ 64 = r at hQ hr
  have hF' : ((a : ℝ) * 2 ^ 64 + l) + 2 ^ 128 * t = Q := by exact_mod_cast hF
  have hQ' : (r : ℝ) + 2 ^ 64 * Q = m * W := by exact_mod_cast hQ
  have he' : (a : ℝ) * 2 ^ 64 + l + 2 ^ 125 = K * 2 ^ 126 + R * 2 ^ 64 + l + e * 2 ^ 128 := by
    exact_mod_cast he
  have hr' : (r : ℝ) < 2 ^ 64 := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have g1 := mul_le_mul_of_nonneg_left c1 hm0
  have g2 := mul_le_mul_of_nonneg_left c2.le hm0
  refine ⟨4 * (m * n + t + e) + K, by clear * - hK; omega, ?_, ?_⟩
  · have := hdist (4 * (t + e) + K)
    rw [abs_sub_comm]
    convert this using 2
    push_cast; ring
  · push_cast
    have hpos : (0 : ℝ) < 2 ^ 190 := by positivity
    have key : (m * β - (4 * (m * n + t + e) + K) -
        ((R - 2305843009213693952) * 18446744073709551616 + l) / 2 ^ 126) * 2 ^ 190 =
        m * (β * 2 ^ 190) - m * (W + 4 * 2 ^ 190 * n) + r := by
      linear_combination -hQ' - (2 : ℝ) ^ 64 * hF' + (2 : ℝ) ^ 64 * he'
    have h125 : (1 / 2 ^ 125 : ℝ) * 2 ^ 190 = 2 ^ 65 := by norm_num
    have h65 : (2 : ℝ) ^ 53 + 2 ^ 64 ≤ 2 ^ 65 ∧ (0 : ℝ) ≤ 2 ^ 65 := by norm_num
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_right ?_ hpos
      rw [key, neg_mul, h125]; linarith only [g1, hr0, h65.2]
    · refine le_of_mul_le_mul_right ?_ hpos
      rw [key, h125]; linarith only [g2, hr', hMR, h65.1]

end Mathri.Complex.Exp2
