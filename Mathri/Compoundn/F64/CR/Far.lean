/-
`(1 + x)^n` for a binary64 `x` and the `n` of `CnFarN` is either a 54-bit number `G = Q·2^f`, or
`x^n = G` with `x > 0` (the side rule decides), or farther than `2^-248·(1 + x)^n` from every
one (`cn_far`). With `x = ±mx·2^(ex-52)`, `1 + x = A·2^(ex-52)` (`ex ≤ 52`) or an integer `s`:

    n = -1:  G·(1 + x) - 1 a multiple of 2^min(f + ex - 52, 0), Q·A < 2^167 (|x| < 2^53);
             Q·s < 2^205 (x ≤ 2^150); beyond, 1/x vs G (`x·G = 1`: the side rule) and
             |1/(1 + x) - 1/x| ≤ 2^-149/x
    n = 2:   |x| < 1: (1 + x)^2 - G a multiple of 2^min(2ex - 104, f), enough for ex ≥ -70; below,
             (1 + x)^2 ∈ 1 ± 2^-68 (2^-126 ≤ |x|: away from 1 by 2^-125, from midpoints by 2^-55);
             1 ≤ x < 2^53: 1 + x has ≤ 54 bits; 2^53 ≤ x < 2^109: integers; x ≥ 2^109: x^2 vs G
             (`x^2 = G`: the side rule) and (1 + x)^2 - x^2 = 2x + 1 ≤ 2^-107·x^2
    n = -2:  2^-43 ≤ |x|, x ≤ 2^96: Q·A^2 (Q·s^2) against a power of two, 2^(2ex - 157) ≥ 2^-243;
             x ≥ 2^165: x^-2 vs G (Q·mx^2 < 2^160, or the side rule) and |R - x^-2| ≤ 2^-163·R;
             |x| < 2^-58: R ∈ 1 ± 2^-56 (as n = 2)

Not covered (`compoundn_cr` may fail there): `n = -2` with `2^-58 ≤ |x| < 2^-43` or
`2^96 < x < 2^165`, and every `|n| ≥ 3` (but `n = 1`, the exact shortcut, and `|x| < 2^-126`).
-/
module

public import Mathri.Compoundn.Spec
public import Mathri.F64.Ops
import Mathlib.Data.Int.Log

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64

set_option exponentiation.threshold 2000

private theorem two_pos (z : ℤ) : (0 : ℝ) < 2 ^ z := zpow_pos (by norm_num) z

/-- `v/2 < G < 2v` for `G` within `v/2^248` of `v`. -/
private theorem cn_near2 {v G : ℝ} (hv : 0 < v) (h : |v - G| < v / 2 ^ 248) :
    v / 2 < G ∧ G < 2 * v := by
  have h1 : v / 2 ^ 248 ≤ v / 2 :=
    div_le_div_of_nonneg_left hv.le (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
  obtain ⟨h2, h3⟩ := abs_lt.1 (h.trans_le h1)
  constructor <;> linarith only [h2, h3, hv]

/-- The exponent of a 54-bit number at or above `2^(k - 1)`. -/
private theorem cn_exp {Q f k : ℤ} (hQ : |Q| < 2 ^ 54) (h : (2 : ℝ) ^ (k - 1) < Q * 2 ^ f) :
    k - 54 ≤ f := by
  have hQ' : (Q : ℝ) ≤ 2 ^ (54 : ℤ) := by
    have : Q ≤ 2 ^ 54 := (le_abs_self Q).trans hQ.le
    exact_mod_cast this
  have h1 := h.trans_le (mul_le_mul_of_nonneg_right hQ' (two_pos f).le)
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at h1
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  omega

/-- Two multiples of `2^p` closer than `2^p` are equal. -/
private theorem cn_mult {X Q p f : ℤ} (hpf : p ≤ f)
    (h : |(X : ℝ) * 2 ^ p - Q * 2 ^ f| < 2 ^ p) : (X : ℝ) * 2 ^ p = Q * 2 ^ f := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, f = p + j := ⟨(f - p).toNat, by omega⟩
  have hd : (X : ℝ) * 2 ^ p - Q * 2 ^ (p + (j : ℤ)) = ((X - Q * 2 ^ j : ℤ) : ℝ) * 2 ^ p := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; push_cast; ring
  by_cases hK : X - Q * 2 ^ j = 0
  · rw [hK, Int.cast_zero, zero_mul] at hd
    exact sub_eq_zero.1 hd
  exfalso
  have h1 : (1 : ℝ) ≤ |((X - Q * 2 ^ j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hK
  rw [hd, abs_mul, abs_of_pos (two_pos p)] at h
  exact absurd h (not_lt.2 (le_mul_of_one_le_left (two_pos p).le h1))

/-- **A number `N·2^a` below `2^(a + 248)`** is no closer than `2^-248` of itself to a 54-bit
number it is not. -/
private theorem cn_sep {v : ℝ} {N a Q f : ℤ} (hv : 0 < v) (he : v = N * 2 ^ a)
    (hN : v ≤ 2 ^ (a + 248)) (hQ : |Q| < 2 ^ 54) (h : |v - Q * 2 ^ f| < v / 2 ^ 248) :
    v = Q * 2 ^ f := by
  have e248 : (2 : ℝ) ^ (248 : ℤ) = 2 ^ 248 := by norm_num
  rcases le_or_gt a f with c | c
  · have h1 : v / 2 ^ 248 ≤ 2 ^ a := by
      rw [div_le_iff₀ (by positivity), ← e248, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact hN
    have h2 := h.trans_le h1
    rw [he] at h2 ⊢
    exact cn_mult c h2
  · obtain ⟨-, hG⟩ := cn_near2 hv h
    have hQ' : (Q : ℝ) ≤ 2 ^ 54 := by
      have : Q ≤ 2 ^ 54 := (le_abs_self Q).trans hQ.le
      exact_mod_cast this
    have h1 : v / 2 ^ 248 ≤ 2 ^ f := by
      rw [div_le_iff₀ (by positivity)]
      obtain ⟨h3, -⟩ := cn_near2 hv h
      have h4 : (Q : ℝ) * 2 ^ f ≤ 2 ^ 54 * 2 ^ f := mul_le_mul_of_nonneg_right hQ' (two_pos f).le
      have h5 : (2 : ℝ) * 2 ^ 54 ≤ 2 ^ 248 := by norm_num
      have h6 := mul_le_mul_of_nonneg_right h5 (two_pos f).le
      linarith only [h3, h4, h6]
    have h2 := h.trans_le h1
    rw [abs_sub_comm, he] at h2
    rw [he]
    exact (cn_mult c.le h2).symm

/-- `R·2^s` within `2^-k` of `1`, for `|R| < 2^m` and `m ≤ k`, is `1`. -/
private theorem cn_one {R s : ℤ} {m k : ℕ} (hR : |R| < 2 ^ m) (hmk : m ≤ k) (hk : 2 ≤ k)
    (h : |1 - (R : ℝ) * 2 ^ s| < 1 / 2 ^ k) : (R : ℝ) * 2 ^ s = 1 := by
  have hsmall : (1 : ℝ) / 2 ^ k ≤ 1 / 2 ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have h4 : |1 - (R : ℝ) * 2 ^ s| < 1 / 2 := lt_of_lt_of_le h (hsmall.trans (by norm_num))
  rcases le_or_gt 0 s with hs0 | hs0
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, s = j := ⟨s.toNat, by omega⟩
    have hc : (1 : ℝ) - (R : ℝ) * 2 ^ (j : ℤ) = ((1 - R * 2 ^ j : ℤ) : ℝ) := by
      rw [zpow_natCast]; push_cast; ring
    by_cases hK : 1 - R * 2 ^ j = 0
    · rw [hK, Int.cast_zero] at hc
      exact (sub_eq_zero.1 hc).symm
    exfalso
    have h1 : (1 : ℝ) ≤ |((1 - R * 2 ^ j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hK
    rw [hc] at h4
    linarith only [h1, h4]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, s = -j := ⟨(-s).toNat, by omega⟩
    have h2j : (2 : ℝ) ^ j * 2 ^ (-j : ℤ) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    have hc : (1 : ℝ) - (R : ℝ) * 2 ^ (-j : ℤ) = ((2 ^ j - R : ℤ) : ℝ) * 2 ^ (-j : ℤ) := by
      push_cast; rw [sub_mul, h2j]
    by_cases hK : 2 ^ j - R = 0
    · rw [hK, Int.cast_zero, zero_mul] at hc
      exact (sub_eq_zero.1 hc).symm
    exfalso
    have h1 : (1 : ℝ) ≤ |((2 ^ j - R : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hK
    have hlow : (2 : ℝ) ^ (-j : ℤ) ≤ |1 - (R : ℝ) * 2 ^ (-j : ℤ)| := by
      rw [hc, abs_mul, abs_of_pos (two_pos _)]
      exact le_mul_of_one_le_left (two_pos _).le h1
    have hj : j ≤ m := by
      have hup := (abs_lt.1 h4).2
      have hR' : (R : ℝ) ≤ 2 ^ m := by
        have : R ≤ 2 ^ m := (le_abs_self R).trans hR.le
        exact_mod_cast this
      have h5 : (1 : ℝ) / 2 < 2 ^ m * 2 ^ (-j : ℤ) :=
        lt_of_lt_of_le (by linarith only [hup]) (mul_le_mul_of_nonneg_right hR' (two_pos _).le)
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at h5
      have h6 : (2 : ℝ) ^ j < 2 ^ (m + 1) := by rw [pow_succ']; linarith only [h5]
      have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h6
      omega
    have hjk : (1 : ℝ) / 2 ^ k ≤ 2 ^ (-j : ℤ) := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hj.trans hmk))
    linarith only [hlow, h, hjk]

/-- **Near `1`** there is no 54-bit number but `1`: `v` with `2^-200 ≤ |v - 1| ≤ 2^-56` is not
within `v/2^248` of one. -/
private theorem cn_near_one {v : ℝ} {Q f : ℤ} (hQ : |Q| < 2 ^ 54) (h1 : 1 / 2 ^ 200 ≤ |v - 1|)
    (h2 : |v - 1| ≤ 1 / 2 ^ 56) (h : |v - Q * 2 ^ f| < v / 2 ^ 248) : False := by
  have h56 : (1 : ℝ) / 2 ^ 56 ≤ 1 / 4 := by norm_num
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  have hv : 0 < v := by linarith only [a1, h56]
  have hv2 : v ≤ 5 / 4 := by linarith only [a2, h56]
  obtain ⟨g1, g2⟩ := cn_near2 hv h
  have hd : v / 2 ^ 248 ≤ 2 / 2 ^ 248 :=
    div_le_div_of_nonneg_right (by linarith only [hv2]) (by positivity)
  have hf : -54 ≤ f := by
    have h0 : (2 : ℝ) ^ ((0 : ℤ) - 1) < Q * 2 ^ f := by
      have e : (2 : ℝ) ^ ((0 : ℤ) - 1) = 1 / 2 := by norm_num
      have e2 : (2 : ℝ) / 2 ^ 248 < 1 / 8 := by norm_num
      have h3 := (abs_lt.1 h).2
      rw [e]; linarith only [h3, hd, e2, a1, h56]
    have := cn_exp hQ h0
    omega
  by_cases hG : (Q : ℝ) * 2 ^ f = 1
  · rw [hG] at h
    have e : (2 : ℝ) / 2 ^ 248 < 1 / 2 ^ 200 := by norm_num
    linarith only [h, h1, hd, e]
  have hG1 : (1 : ℝ) / 2 ^ 54 ≤ |(Q : ℝ) * 2 ^ f - 1| := by
    by_contra hc
    have e54 : (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 := by norm_num
    rcases le_or_gt f 0 with c | c
    · have h3 : |((1 : ℤ) : ℝ) * 2 ^ (0 : ℤ) - Q * 2 ^ f| < 2 ^ (-54 : ℤ) := by
        rw [abs_sub_comm, e54]
        simpa using not_le.1 hc
      have hpw : (2 : ℝ) ^ (-54 : ℤ) ≤ 2 ^ f := zpow_le_zpow_right₀ (by norm_num) hf
      have h4 := cn_mult (X := Q) (Q := 1) (p := f) (f := 0) c (by
        have h5 := h3.trans_le hpw
        rw [abs_sub_comm] at h5
        simpa using h5)
      exact hG (by simpa using h4)
    · have h3 : |((1 : ℤ) : ℝ) * 2 ^ (0 : ℤ) - Q * 2 ^ f| < 2 ^ (0 : ℤ) := by
        rw [abs_sub_comm]
        have e : (1 : ℝ) / 2 ^ 54 ≤ 1 := by norm_num
        simpa using lt_of_lt_of_le (not_le.1 hc) e
      have h4 := cn_mult (X := 1) (Q := Q) (p := 0) (f := f) c.le h3
      exact hG (by simpa using h4.symm)
  have h3 : |(Q : ℝ) * 2 ^ f - 1| ≤ |v - Q * 2 ^ f| + |v - 1| := by
    have := abs_sub_le ((Q : ℝ) * 2 ^ f) v 1
    rwa [abs_sub_comm ((Q : ℝ) * 2 ^ f) v] at this
  have e : (2 : ℝ) / 2 ^ 248 + 1 / 2 ^ 56 < 1 / 2 ^ 54 := by norm_num
  linarith only [h, h2, h3, hd, hG1, e]

/-- `1 + x` as an integer times `2^p`, `p = min(ex - 52, 0)`, for `2^ex ≤ |x| < 2^(ex+1)`. -/
private theorem cn_one_add {x : ℝ} (hx : OnGrid x) (h1 : -1 < x) {ex : ℤ}
    (hlo : (2 : ℝ) ^ ex ≤ |x|) (hhi : |x| < 2 ^ (ex + 1)) :
    ∃ A : ℤ, 0 < A ∧ 1 + x = A * 2 ^ (min (ex - 52) 0) ∧
      (∀ n : ℕ, max ex (-1) + 2 ≤ n + min (ex - 52) 0 → A ≤ 2 ^ n) := by
  obtain ⟨X, hX⟩ := exists_int_of_le hx ex hlo
  set p := min (ex - 52) 0 with hp
  obtain ⟨i, hi⟩ : ∃ i : ℕ, ex - 52 = p + i := ⟨(ex - 52 - p).toNat, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 0 = p + j := ⟨(0 - p).toNat, by omega⟩
  have e : 1 + x = ((2 ^ j + X * 2 ^ i : ℤ) : ℝ) * 2 ^ p := by
    have e1 : (2 : ℝ) ^ j * 2 ^ p = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (j : ℤ) + p = 0 by omega, zpow_zero]
    have e2 : (2 : ℝ) ^ (ex - 52) = 2 ^ i * 2 ^ p := by
      rw [hi, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_comm]
    push_cast
    rw [add_mul, e1, mul_assoc, ← e2, ← hX]
  refine ⟨_, ?_, e, ?_⟩
  · have h0 : (0 : ℝ) < ((2 ^ j + X * 2 ^ i : ℤ) : ℝ) * 2 ^ p := by
      rw [← e]; linarith only [h1]
    exact_mod_cast pos_of_mul_pos_left h0 (two_pos p).le
  · intro n hn
    have hxu : 1 + x ≤ 2 ^ (max ex (-1) + 2) := by
      have h3 : |x| ≤ 2 ^ (max ex (-1) + 1) :=
        hhi.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have h4 : (1 : ℝ) ≤ 2 ^ (max ex (-1) + 1) := one_le_zpow₀ (by norm_num) (by omega)
      have h5 : (2 : ℝ) ^ (max ex (-1) + 2) = 2 ^ (max ex (-1) + 1) * 2 := by
        rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      linarith only [h3, h4, h5, le_abs_self x]
    have hb : ((2 ^ j + X * 2 ^ i : ℤ) : ℝ) * 2 ^ p ≤ 2 ^ (n : ℤ) * 2 ^ p := by
      rw [← e, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact hxu.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have h6 := le_of_mul_le_mul_right hb (two_pos p)
    rw [zpow_natCast] at h6
    exact_mod_cast h6

private theorem cn_log {x : ℝ} (h : x ≠ 0) :
    ∃ ex : ℤ, (2 : ℝ) ^ ex ≤ |x| ∧ |x| < 2 ^ (ex + 1) := by
  have hx : 0 < |x| := abs_pos.2 h
  refine ⟨Int.log 2 |x|, ?_, ?_⟩
  · simpa using Int.zpow_log_le_self (b := 2) (by norm_num) hx
  · simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|

private theorem cn_exp_le {x : ℝ} {a b : ℤ} (h1 : (2 : ℝ) ^ a ≤ |x|) (h2 : |x| < 2 ^ b) : a < b :=
  (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_lt h2)

/-- `n = -1`. -/
private theorem cn_far_m1 {x : ℝ} (hx : OnGrid x) (h1 : -1 < x) (h2 : 1 / 2 ^ 126 ≤ |x|)
    {Q f : ℤ} (hQ : |Q| < 2 ^ 54) (h : |(1 + x)⁻¹ - Q * 2 ^ f| < (1 + x)⁻¹ / 2 ^ 248) :
    (1 + x)⁻¹ = Q * 2 ^ f ∨ (0 < x ∧ x⁻¹ = Q * 2 ^ f) := by
  have hx1 : 0 < 1 + x := by linarith only [h1]
  have hx0 : x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) h2)
  obtain ⟨ex, hlo, hhi⟩ := cn_log hx0
  have hex : -126 ≤ ex := by
    have e : (1 : ℝ) / 2 ^ 126 = 2 ^ (-126 : ℤ) := by norm_num
    have := cn_exp_le (a := -126) (b := ex + 1) (x := x) (e ▸ h2) hhi
    omega
  set G : ℝ := Q * 2 ^ f with hG
  have hmul : |1 - G * (1 + x)| < 1 / 2 ^ 248 := by
    have h3 := mul_lt_mul_of_pos_right h hx1
    have hl : |(1 + x)⁻¹ - G| * (1 + x) = |1 - G * (1 + x)| := by
      conv_lhs => arg 2; rw [← abs_of_pos hx1]
      rw [← abs_mul, sub_mul, inv_mul_cancel₀ hx1.ne']
    have hr : (1 + x)⁻¹ / 2 ^ 248 * (1 + x) = 1 / 2 ^ 248 := by
      rw [div_mul_eq_mul_div, inv_mul_cancel₀ hx1.ne']
    rwa [hl, hr] at h3
  rcases lt_or_ge ex 150 with c | c
  · obtain ⟨A, hA0, hA, hAle⟩ := cn_one_add hx h1 hlo hhi
    have hAb : A ≤ 2 ^ 179 := hAle 179 (by omega)
    have hR : |Q * A| < 2 ^ 233 := by
      rw [abs_mul, abs_of_pos hA0]
      calc |Q| * A ≤ |Q| * 2 ^ 179 := mul_le_mul_of_nonneg_left hAb (abs_nonneg Q)
        _ < 2 ^ 54 * 2 ^ 179 := mul_lt_mul_of_pos_right hQ (by positivity)
        _ = 2 ^ 233 := by rw [← pow_add]
    have e : G * (1 + x) = ((Q * A : ℤ) : ℝ) * 2 ^ (f + min (ex - 52) 0) := by
      rw [hG, hA, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
    rw [e] at hmul
    have key := cn_one (k := 248) hR (by norm_num) (by norm_num) hmul
    rw [← e] at key
    exact Or.inl (inv_eq_of_mul_eq_one_left key)
  · have hbig : (2 : ℝ) ^ (150 : ℤ) ≤ |x| := (zpow_le_zpow_right₀ (by norm_num) c).trans hlo
    have hxpos : 0 < x := by
      rcases le_or_gt x 0 with c0 | c0
      · have h3 : |x| < 1 := by rw [abs_of_nonpos c0]; linarith only [h1]
        have h4 : (1 : ℝ) ≤ 2 ^ (150 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
        linarith only [h3, h4, hbig]
      · exact c0
    rw [abs_of_pos hxpos] at hbig hlo hhi
    have hG0 : 0 < G := lt_trans (half_pos (inv_pos.2 hx1)) (cn_near2 (inv_pos.2 hx1) h).1
    have hG2 : G ≤ 1 / 2 ^ 149 := by
      have h3 := (cn_near2 (inv_pos.2 hx1) h).2
      have e : (2 : ℝ) ^ (150 : ℤ) = 2 ^ 150 := by norm_num
      have h4 : (1 + x)⁻¹ ≤ (2 ^ 150 : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by rw [← e]; linarith only [hbig])
      have e2 : (2 : ℝ) * (2 ^ 150)⁻¹ = 1 / 2 ^ 149 := by norm_num
      linarith only [h3, h4, e2]
    have h4 : |1 - G * x| < 1 / 2 ^ 148 := by
      have e : 1 - G * x = (1 - G * (1 + x)) + G := by ring
      rw [e]
      have e2 : (1 : ℝ) / 2 ^ 248 + 1 / 2 ^ 149 < 1 / 2 ^ 148 := by norm_num
      have := abs_add_le (1 - G * (1 + x)) G
      rw [abs_of_pos hG0] at this
      linarith only [this, hmul, hG2, e2]
    obtain ⟨X, hX⟩ := exists_int_of_le hx ex (by rw [abs_of_pos hxpos]; exact hlo)
    have hXb : |X| < 2 ^ 53 := by
      have h5 : (X : ℝ) * 2 ^ (ex - 52) < 2 ^ (53 : ℤ) * 2 ^ (ex - 52) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← hX,
          show (53 : ℤ) + (ex - 52) = ex + 1 by ring]
        exact hhi
      have h6 : (X : ℝ) < ((2 ^ 53 : ℤ) : ℝ) := by
        have := lt_of_mul_lt_mul_right h5 (two_pos _).le
        exact this.trans_eq (by norm_num)
      have h7 : (0 : ℝ) < X := pos_of_mul_pos_left (hX ▸ hxpos) (two_pos _).le
      have h8 : 0 < X := by exact_mod_cast h7
      rw [abs_of_pos h8]; exact_mod_cast h6
    have hR : |Q * X| < 2 ^ 107 := by
      rw [abs_mul]
      calc |Q| * |X| ≤ |Q| * 2 ^ 53 := mul_le_mul_of_nonneg_left hXb.le (abs_nonneg Q)
        _ < 2 ^ 54 * 2 ^ 53 := mul_lt_mul_of_pos_right hQ (by positivity)
        _ = 2 ^ 107 := by rw [← pow_add]
    have e : G * x = ((Q * X : ℤ) : ℝ) * 2 ^ (f + (ex - 52)) := by
      rw [hG, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; conv_lhs => rw [hX]
      push_cast; ring
    rw [e] at h4
    have key := cn_one (k := 148) hR (by norm_num) (by norm_num) h4
    rw [← e] at key
    exact Or.inr ⟨hxpos, inv_eq_of_mul_eq_one_left key⟩

/-- `n = 2`. -/
private theorem cn_far_2 {x : ℝ} (hx : OnGrid x) (h1 : -1 < x) (h2 : 1 / 2 ^ 126 ≤ |x|)
    {Q f : ℤ} (hQ : |Q| < 2 ^ 54) (h : |(1 + x) ^ 2 - Q * 2 ^ f| < (1 + x) ^ 2 / 2 ^ 248) :
    (1 + x) ^ 2 = Q * 2 ^ f ∨ (0 < x ∧ x ^ 2 = Q * 2 ^ f) := by
  have hx1 : 0 < 1 + x := by linarith only [h1]
  have hx0 : x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) h2)
  have hv : (0 : ℝ) < (1 + x) ^ 2 := pow_pos hx1 2
  obtain ⟨ex, hlo, hhi⟩ := cn_log hx0
  have hex : -126 ≤ ex := by
    have e : (1 : ℝ) / 2 ^ 126 = 2 ^ (-126 : ℤ) := by norm_num
    have := cn_exp_le (a := -126) (b := ex + 1) (x := x) (e ▸ h2) hhi
    omega
  rcases lt_or_ge ex (-70) with c0 | c0
  · -- `x` tiny: `(1 + x)^2` is near `1`
    exfalso
    have hxs : |x| ≤ 1 / 2 ^ 70 := by
      have e : (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) := by norm_num
      rw [e]; exact hhi.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have e : (1 + x) ^ 2 - 1 = x * (2 + x) := by ring
    have h70 : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 := by norm_num
    obtain ⟨b1, b2⟩ := abs_le.1 (hxs.trans h70)
    have h3 : 1 ≤ |2 + x| := by rw [abs_of_pos (by linarith only [b1])]; linarith only [b1]
    have h4 : |2 + x| ≤ 3 := by rw [abs_of_pos (by linarith only [b1])]; linarith only [b2]
    refine cn_near_one hQ (v := (1 + x) ^ 2) ?_ ?_ h
    · rw [e, abs_mul]
      have h5 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 126 := by norm_num
      exact (h5.trans h2).trans (le_mul_of_one_le_right (abs_nonneg x) h3)
    · rw [e, abs_mul]
      have h5 := mul_le_mul hxs h4 (abs_nonneg _) (by positivity)
      have h6 : (1 : ℝ) / 2 ^ 70 * 3 ≤ 1 / 2 ^ 56 := by norm_num
      exact h5.trans h6
  rcases lt_or_ge ex 109 with c1 | c1
  · obtain ⟨A, hA0, hA, hAle⟩ := cn_one_add hx h1 hlo hhi
    set p := min (ex - 52) 0 with hp
    have hAb : (A : ℝ) ≤ 2 ^ (123 : ℤ) := by
      have h3 : A ≤ 2 ^ 123 := hAle 123 (by omega)
      rw [show (123 : ℤ) = ((123 : ℕ) : ℤ) by rfl, zpow_natCast]
      exact_mod_cast h3
    have e : (1 + x) ^ 2 = ((A ^ 2 : ℤ) : ℝ) * 2 ^ (p + p) := by
      rw [hA, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
    refine Or.inl (cn_sep hv e ?_ hQ h)
    have hA2 : (A : ℝ) ^ 2 ≤ 2 ^ (248 : ℤ) := by
      have h3 := pow_le_pow_left₀ (show (0 : ℝ) ≤ A by exact_mod_cast hA0.le) hAb 2
      have h4 : ((2 : ℝ) ^ (123 : ℤ)) ^ 2 ≤ 2 ^ (248 : ℤ) := by norm_num
      exact h3.trans h4
    rw [e, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (p + p), Int.cast_pow,
      mul_comm ((2 : ℝ) ^ (p + p))]
    exact mul_le_mul_of_nonneg_right hA2 (two_pos _).le
  · -- `x ≥ 2^109`: `(1 + x)^2` against `x^2`
    have hbig : (2 : ℝ) ^ (109 : ℤ) ≤ |x| := (zpow_le_zpow_right₀ (by norm_num) c1).trans hlo
    have hxpos : 0 < x := by
      rcases le_or_gt x 0 with c2 | c2
      · have h3 : |x| < 1 := by rw [abs_of_nonpos c2]; linarith only [h1]
        have h4 : (1 : ℝ) ≤ 2 ^ (109 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
        linarith only [h3, h4, hbig]
      · exact c2
    rw [abs_of_pos hxpos] at hlo hhi
    obtain ⟨X, hX⟩ := exists_int_of_le hx ex (by rw [abs_of_pos hxpos]; exact hlo)
    set p := ex - 52 with hp
    have hex2 : (2 : ℝ) ^ (ex + ex) ≤ x ^ 2 := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sq]
      exact mul_le_mul hlo hlo (two_pos _).le hxpos.le
    have hx2v : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hxpos.le (by linarith only) 2
    have hf : ex + ex - 54 ≤ f := by
      refine cn_exp hQ (k := ex + ex) ?_
      have h3 := (cn_near2 hv h).1
      have h4 : (2 : ℝ) ^ (ex + ex - 1) = 2 ^ (ex + ex) / 2 := by
        rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      rw [h4]; linarith only [h3, hex2, hx2v]
    have e : x ^ 2 = ((X ^ 2 : ℤ) : ℝ) * 2 ^ (p + p) := by
      conv_lhs => rw [hX]
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
    have hx1' : (1 : ℝ) ≤ x := by
      have : (1 : ℝ) ≤ 2 ^ (109 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      rw [abs_of_pos hxpos] at hbig
      linarith only [this, hbig]
    have hxu : x < 2 ^ (ex + 1) := hhi
    have hdiff : |x ^ 2 - Q * 2 ^ f| < 2 ^ (p + p) := by
      have hv4 : (1 + x) ^ 2 ≤ 2 ^ (ex + ex + 4) := by
        have h3 : 1 + x ≤ 2 ^ (ex + 2) := by
          have e2 : (2 : ℝ) ^ (ex + 2) = 2 ^ (ex + 1) * 2 := by
            rw [show ex + 2 = ex + 1 + 1 by ring, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
          linarith only [e2, hxu, hx1']
        have h4 := pow_le_pow_left₀ hx1.le h3 2
        rwa [sq ((2 : ℝ) ^ (ex + 2)), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show ex + 2 + (ex + 2) = ex + ex + 4 by ring] at h4
      have h5 : (1 + x) ^ 2 / 2 ^ 248 ≤ 2 ^ (ex + ex - 244) := by
        rw [div_le_iff₀ (by positivity)]
        have e2 : (2 : ℝ) ^ (ex + ex - 244) * 2 ^ 248 = 2 ^ (ex + ex + 4) := by
          rw [show (2 : ℝ) ^ 248 = 2 ^ (248 : ℤ) by norm_num,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        rw [e2]; exact hv4
      have h6 : 2 * x + 1 ≤ 2 ^ (ex + 3) := by
        have e2 : (2 : ℝ) ^ (ex + 3) = 2 ^ (ex + 1) * 4 := by
          rw [show ex + 3 = ex + 1 + 1 + 1 by ring, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
            zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) (ex + 1)]
          ring
        linarith only [e2, hxu, hx1']
      have h7 : (2 : ℝ) ^ (ex + ex - 244) ≤ 2 ^ (p + p - 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h8 : (2 : ℝ) ^ (ex + 3) ≤ 2 ^ (p + p - 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h9 : (2 : ℝ) ^ (p + p - 1) * 2 = 2 ^ (p + p) := by
        rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      have e3 : x ^ 2 - Q * 2 ^ f = ((1 + x) ^ 2 - Q * 2 ^ f) - (2 * x + 1) := by ring
      have h10 := abs_sub ((1 + x) ^ 2 - Q * 2 ^ f) (2 * x + 1)
      rw [abs_of_pos (show 0 < 2 * x + 1 by linarith only [hxpos])] at h10
      rw [e3]
      linarith only [h, h5, h6, h7, h8, h9, h10]
    refine Or.inr ⟨hxpos, ?_⟩
    rw [e] at hdiff ⊢
    exact cn_mult (by omega) hdiff

/-- `n = -2`. -/
private theorem cn_far_m2 {x : ℝ} (hx : OnGrid x) (h1 : -1 < x) (h2 : 1 / 2 ^ 126 ≤ |x|)
    (hr : (1 / 2 ^ 43 ≤ |x| ∧ x ≤ 2 ^ 96) ∨ 2 ^ 165 ≤ x ∨ |x| < 1 / 2 ^ 58)
    {Q f : ℤ} (hQ : |Q| < 2 ^ 54)
    (h : |((1 + x) ^ 2)⁻¹ - (Q : ℝ) * (2 : ℝ) ^ f| < ((1 + x) ^ 2)⁻¹ / 2 ^ 248) :
    ((1 + x) ^ 2)⁻¹ = (Q : ℝ) * (2 : ℝ) ^ f ∨ (0 < x ∧ (x ^ 2)⁻¹ = (Q : ℝ) * (2 : ℝ) ^ f) := by
  have hx1 : 0 < 1 + x := by linarith only [h1]
  have hx0 : x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) h2)
  have hw : (0 : ℝ) < (1 + x) ^ 2 := pow_pos hx1 2
  set G : ℝ := Q * 2 ^ f with hG
  have hmul : |1 - G * (1 + x) ^ 2| < 1 / 2 ^ 248 := by
    have h3 := mul_lt_mul_of_pos_right h hw
    have hl : |((1 + x) ^ 2)⁻¹ - G| * (1 + x) ^ 2 = |1 - G * (1 + x) ^ 2| := by
      conv_lhs => arg 2; rw [← abs_of_pos hw]
      rw [← abs_mul, sub_mul, inv_mul_cancel₀ hw.ne']
    have hr : ((1 + x) ^ 2)⁻¹ / 2 ^ 248 * (1 + x) ^ 2 = 1 / 2 ^ 248 := by
      rw [div_mul_eq_mul_div, inv_mul_cancel₀ hw.ne']
    rwa [hl, hr] at h3
  rcases hr with ⟨h43, h96⟩ | h165 | h58
  · obtain ⟨ex, hlo, hhi⟩ := cn_log hx0
    have hex : -43 ≤ ex := by
      have e : (1 : ℝ) / 2 ^ 43 = 2 ^ (-43 : ℤ) := by norm_num
      have := cn_exp_le (a := -43) (b := ex + 1) (x := x) (e ▸ h43) hhi
      omega
    obtain ⟨A, hA0, hA, hAle⟩ := cn_one_add hx h1 hlo hhi
    set p := min (ex - 52) 0 with hp
    have hAb : A ≤ 2 ^ 96 + 1 := by
      rcases lt_or_ge ex 53 with c | c
      · exact (hAle 96 (by omega)).trans (by norm_num)
      · have hp0 : p = 0 := by omega
        rw [hp0, zpow_zero, mul_one] at hA
        have hxpos : 0 < x := by
          rcases le_or_gt x 0 with c2 | c2
          · have h3 : |x| < 1 := by rw [abs_of_nonpos c2]; linarith only [h1]
            have h4 : (1 : ℝ) ≤ 2 ^ ex := one_le_zpow₀ (by norm_num) (by omega)
            linarith only [h3, h4, hlo]
          · exact c2
        have hAr : (A : ℝ) ≤ 2 ^ 96 + 1 := by linarith only [hA, h96]
        exact_mod_cast hAr
    have hR : |Q * A ^ 2| < 2 ^ 248 := by
      rw [abs_mul, abs_of_pos (pow_pos hA0 2)]
      calc |Q| * A ^ 2 ≤ |Q| * (2 ^ 96 + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0.le hAb 2) (abs_nonneg Q)
        _ < 2 ^ 54 * (2 ^ 96 + 1) ^ 2 := mul_lt_mul_of_pos_right hQ (by positivity)
        _ ≤ 2 ^ 248 := by norm_num
    have e : G * (1 + x) ^ 2 = ((Q * A ^ 2 : ℤ) : ℝ) * 2 ^ (f + p + p) := by
      rw [hG, hA, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
    rw [e] at hmul
    have key := cn_one (k := 248) hR le_rfl (by norm_num) hmul
    rw [← e] at key
    exact Or.inl (inv_eq_of_mul_eq_one_left key)
  · have hxpos : 0 < x := lt_of_lt_of_le (by positivity) h165
    have hax : |x| = x := abs_of_pos hxpos
    obtain ⟨ex, hlo, hhi⟩ := cn_log hx0
    rw [hax] at hlo hhi
    have hex : 165 ≤ ex := by
      have e : (2 : ℝ) ^ 165 = 2 ^ (165 : ℤ) := by norm_num
      have h3 : (2 : ℝ) ^ (165 : ℤ) ≤ |x| := by rw [hax, ← e]; exact h165
      have := cn_exp_le (a := 165) (b := ex + 1) (x := x) h3 (by rw [hax]; exact hhi)
      omega
    have hG0 : 0 < G := lt_trans (half_pos (inv_pos.2 hw)) (cn_near2 (inv_pos.2 hw) h).1
    have hGx : G * (2 * x + 1) ≤ 1 / 2 ^ 162 := by
      have h3 := (cn_near2 (inv_pos.2 hw) h).2
      have hx1' : (1 : ℝ) ≤ x := le_trans (one_le_pow₀ (by norm_num)) h165
      have h4 : ((1 + x) ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hxpos 2) (pow_le_pow_left₀ hxpos.le (by linarith only) 2)
      have h5 : G ≤ 2 * (x ^ 2)⁻¹ := by linarith only [h3, h4]
      have h6 := mul_le_mul h5 (show 2 * x + 1 ≤ 3 * x by linarith only [hx1'])
        (by linarith only [hxpos]) (by positivity)
      have e : 2 * (x ^ 2)⁻¹ * (3 * x) = 6 * x⁻¹ := by field_simp; ring
      have h7 : x⁻¹ ≤ ((2 : ℝ) ^ 165)⁻¹ := inv_anti₀ (by positivity) h165
      have e2 : (6 : ℝ) * (2 ^ 165)⁻¹ ≤ 1 / 2 ^ 162 := by norm_num
      linarith only [h6, e, h7, e2]
    have h4 : |1 - G * x ^ 2| < 1 / 2 ^ 161 := by
      have e : 1 - G * x ^ 2 = (1 - G * (1 + x) ^ 2) + G * (2 * x + 1) := by ring
      rw [e]
      have e2 : (1 : ℝ) / 2 ^ 248 + 1 / 2 ^ 162 < 1 / 2 ^ 161 := by norm_num
      have := abs_add_le (1 - G * (1 + x) ^ 2) (G * (2 * x + 1))
      rw [abs_of_pos (mul_pos hG0 (show 0 < 2 * x + 1 by linarith only [hxpos]))] at this
      linarith only [this, hmul, hGx, e2]
    obtain ⟨X, hX⟩ := exists_int_of_le hx ex (by rw [hax]; exact hlo)
    have h7 : (0 : ℝ) < X := pos_of_mul_pos_left (hX ▸ hxpos) (two_pos _).le
    have h8 : 0 < X := by exact_mod_cast h7
    have hXb : X < 2 ^ 53 := by
      have h5 : (X : ℝ) * 2 ^ (ex - 52) < 2 ^ (53 : ℤ) * 2 ^ (ex - 52) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← hX,
          show (53 : ℤ) + (ex - 52) = ex + 1 by ring]
        exact hhi
      have h6 : (X : ℝ) < ((2 ^ 53 : ℤ) : ℝ) :=
        (lt_of_mul_lt_mul_right h5 (two_pos _).le).trans_eq (by norm_num)
      exact_mod_cast h6
    have hR : |Q * X ^ 2| < 2 ^ 160 := by
      rw [abs_mul, abs_of_pos (pow_pos h8 2)]
      calc |Q| * X ^ 2 ≤ |Q| * (2 ^ 53) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h8.le hXb.le 2) (abs_nonneg Q)
        _ < 2 ^ 54 * (2 ^ 53) ^ 2 := mul_lt_mul_of_pos_right hQ (by positivity)
        _ = 2 ^ 160 := by rw [← pow_mul, ← pow_add]
    have e : G * x ^ 2 = ((Q * X ^ 2 : ℤ) : ℝ) * 2 ^ (f + (ex - 52) + (ex - 52)) := by
      rw [hG, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      conv_lhs => rw [hX]
      push_cast; ring
    rw [e] at h4
    have key := cn_one (k := 161) hR (by norm_num) (by norm_num) h4
    rw [← e] at key
    exact Or.inr ⟨hxpos, inv_eq_of_mul_eq_one_left key⟩
  · exfalso
    have h58' : (1 : ℝ) / 2 ^ 58 ≤ 1 / 100 := by norm_num
    obtain ⟨b1, b2⟩ := abs_le.1 (h58.le.trans h58')
    have e : ((1 + x) ^ 2)⁻¹ - 1 = -(x * ((2 + x) * ((1 + x) ^ 2)⁻¹)) := by
      have := mul_inv_cancel₀ hw.ne'
      linear_combination this
    have hlo : 9 / 10 ≤ ((1 + x) ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hw]
      have := pow_le_pow_left₀ hx1.le (show 1 + x ≤ 101 / 100 by linarith only [b2]) 2
      exact this.trans (by norm_num)
    have hhi : ((1 + x) ^ 2)⁻¹ ≤ 11 / 10 := by
      rw [inv_le_comm₀ hw (by norm_num)]
      have := pow_le_pow_left₀ (by norm_num) (show 99 / 100 ≤ 1 + x by linarith only [b1]) 2
      exact le_trans (by norm_num) this
    have hy : 1 ≤ (2 + x) * ((1 + x) ^ 2)⁻¹ ∧ (2 + x) * ((1 + x) ^ 2)⁻¹ ≤ 3 := by
      have m1 := mul_le_mul (show 199 / 100 ≤ 2 + x by linarith only [b1]) hlo (by norm_num)
        (by linarith only [b1])
      have m2 := mul_le_mul (show 2 + x ≤ 201 / 100 by linarith only [b2]) hhi
        (le_of_lt (inv_pos.2 hw)) (by norm_num)
      exact ⟨le_trans (by norm_num) m1, m2.trans (by norm_num)⟩
    have hy0 : (0 : ℝ) ≤ (2 + x) * ((1 + x) ^ 2)⁻¹ := le_trans zero_le_one hy.1
    refine cn_near_one hQ (v := ((1 + x) ^ 2)⁻¹) ?_ ?_ h
    · rw [e, abs_neg, abs_mul, abs_of_nonneg hy0]
      have h5 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 126 := by norm_num
      exact (h5.trans h2).trans (le_mul_of_one_le_right (abs_nonneg x) hy.1)
    · rw [e, abs_neg, abs_mul, abs_of_nonneg hy0]
      have h5 := mul_le_mul h58.le hy.2 hy0 (by positivity)
      have h6 : (1 : ℝ) / 2 ^ 58 * 3 ≤ 1 / 2 ^ 56 := by norm_num
      exact h5.trans h6

/-- **`(1 + x)^n` is never within `2^-248·(1 + x)^n` of a 54-bit number** it is not, unless
`x > 0` and `x^n` is that number. -/
theorem cn_far {x : ℝ} (hx : OnGrid x) (h1 : -1 < x) (h2 : 1 / 2 ^ 126 ≤ |x|) {n : ℤ}
    (hn : CnFarN x n) {Q f : ℤ} (hQ : |Q| < 2 ^ 54)
    (h : |(1 + x) ^ n - Q * 2 ^ f| < (1 + x) ^ n / 2 ^ 248) :
    (1 + x) ^ n = Q * 2 ^ f ∨ (0 < x ∧ x ^ n = Q * 2 ^ f) := by
  have e2 : ∀ y : ℝ, y ^ (-2 : ℤ) = (y ^ 2)⁻¹ := fun y => by
    rw [zpow_neg]; norm_cast
  rcases hn with rfl | rfl | ⟨rfl, hr⟩
  · rw [zpow_neg_one] at h ⊢
    rw [zpow_neg_one]
    exact cn_far_m1 hx h1 h2 hQ h
  · rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast] at h ⊢
    rw [zpow_natCast]
    exact cn_far_2 hx h1 h2 hQ h
  · rw [e2] at h ⊢
    rw [e2]
    exact cn_far_m2 hx h1 h2 hr hQ h

end Mathri.Compoundn
