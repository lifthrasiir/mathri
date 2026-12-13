/-
The number theory behind the completeness of the exact path of the correctly rounded binary64
`pow` (`Mathri.Pow.px_mid`): where `x = mx·2^d` and `y = ±N/2^k` (`mx` odd, `N` prime to `2^k`)
give `x^y = M·2^f` with `M` odd,

* for `y > 0`, `mx = r^(2^k)`, `M = r^N` and `d·N = f·2^k` (`px_mid_pos`);
* for `y < 0`, `mx = M = 1` and `d·N = -f·2^k` (`px_mid_neg`).
-/
module

public import Mathri.Pow.Spec

@[expose] public section

namespace Mathri.Pow

private theorem odd_zpow_inj_le {a b : ℕ} (ha : a % 2 = 1) {z w : ℤ} (hzw : z ≤ w)
    (h : (a : ℝ) * 2 ^ z = b * 2 ^ w) : a = b ∧ z = w := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w = z + n := ⟨(w - z).toNat, by omega⟩
  subst hn
  have h' : (a : ℝ) = b * 2 ^ n := by
    rw [zpow_add₀ (by norm_num), zpow_natCast] at h
    have h2 : (0 : ℝ) < 2 ^ z := by positivity
    nlinarith [h, h2]
  have h'' : a = b * 2 ^ n := by exact_mod_cast h'
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp at h''; exact ⟨h'', by simp⟩
  · exfalso
    rw [h'', ← Nat.succ_pred_eq_of_pos h0, pow_succ] at ha
    rw [← mul_assoc, Nat.mul_mod_left] at ha
    exact absurd ha (by norm_num)

/-- **Odd parts and exponents**: `a·2^z = b·2^w` with `a`, `b` odd gives `a = b`, `z = w`. -/
private theorem odd_zpow_inj {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) {z w : ℤ}
    (h : (a : ℝ) * 2 ^ z = b * 2 ^ w) : a = b ∧ z = w := by
  rcases le_total z w with hzw | hwz
  · exact odd_zpow_inj_le ha hzw h
  · obtain ⟨h1, h2⟩ := odd_zpow_inj_le hb hwz h.symm
    exact ⟨h1.symm, h2.symm⟩

private theorem odd_pow' {a n : ℕ} (ha : a % 2 = 1) : a ^ n % 2 = 1 := by
  rw [Nat.pow_mod, ha, one_pow]; rfl

/-- `(x^(N/2^k))^(2^k) = x^N`. -/
private theorem rpow_root {x : ℝ} (hx : 0 ≤ x) (N k : ℕ) :
    (x ^ ((N : ℝ) / 2 ^ k)) ^ (2 ^ k : ℕ) = x ^ N := by
  rw [← Real.rpow_natCast _ (2 ^ k), ← Real.rpow_mul hx,
    show (N : ℝ) / 2 ^ k * ((2 ^ k : ℕ) : ℝ) = N by push_cast; field_simp, Real.rpow_natCast]

/-- `(m·2^d)^n = m^n·2^(d·n)`. -/
private theorem mul_zpow_pow (m n : ℕ) (d : ℤ) :
    ((m : ℝ) * 2 ^ d) ^ n = ((m ^ n : ℕ) : ℝ) * 2 ^ (d * n) := by
  rw [mul_pow, ← zpow_natCast (2 ^ d), ← zpow_mul]; push_cast; ring

/-- **`y > 0`**: `x = mx·2^d`, `y = N/2^k` and `x^y = M·2^f` give `mx = r^(2^k)`, `M = r^N` and
`d·N = f·2^k`. -/
theorem px_mid_pos {x y : ℝ} {mx N k M : ℕ} {d f : ℤ} (hx : x = (mx : ℝ) * 2 ^ d)
    (hy : y = (N : ℝ) / 2 ^ k) (hmx : mx % 2 = 1) (hM : M % 2 = 1) (hcop : N.Coprime (2 ^ k))
    (hxy : x ^ y = (M : ℝ) * 2 ^ f) :
    ∃ r, mx = r ^ 2 ^ k ∧ M = r ^ N ∧ d * N = f * 2 ^ k := by
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h1 := rpow_root hx0 N k
  rw [← hy, hxy, hx, mul_zpow_pow, mul_zpow_pow] at h1
  obtain ⟨e1, e2⟩ := odd_zpow_inj (odd_pow' hM) (odd_pow' hmx) h1
  obtain ⟨r, hr1, hr2⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow hcop e1.symm
  refine ⟨r, hr1, hr2, ?_⟩
  push_cast at e2; rw [← e2]

/-- **`y < 0`**: `x = mx·2^d`, `y = -N/2^k` (`N ≥ 1`) and `x^y = M·2^f` give `mx = M = 1` and
`d·N = -f·2^k`. -/
theorem px_mid_neg {x y : ℝ} {mx N k M : ℕ} {d f : ℤ} (hx : x = (mx : ℝ) * 2 ^ d)
    (hy : y = -((N : ℝ) / 2 ^ k)) (hN : 1 ≤ N) (hmx : mx % 2 = 1) (hM : M % 2 = 1)
    (hxy : x ^ y = (M : ℝ) * 2 ^ f) :
    mx = 1 ∧ M = 1 ∧ d * N = -(f * 2 ^ k) := by
  have hx0 : 0 < x := by
    rw [hx]; have : (0 : ℝ) < mx := by exact_mod_cast (show 0 < mx by omega)
    positivity
  have h1 := rpow_root hx0.le N k
  have h2 : (x ^ y) ^ (2 ^ k : ℕ) * x ^ N = 1 := by
    rw [hy, Real.rpow_neg hx0.le, inv_pow, h1, inv_mul_cancel₀ (by positivity)]
  rw [hxy, hx, mul_zpow_pow, mul_zpow_pow, mul_mul_mul_comm, ← zpow_add₀ (by norm_num),
    ← Nat.cast_mul] at h2
  have h3 : ((M ^ 2 ^ k * mx ^ N : ℕ) : ℝ) * 2 ^ (f * ((2 ^ k : ℕ) : ℤ) + d * N) =
      ((1 : ℕ) : ℝ) * 2 ^ (0 : ℤ) := by rw [h2]; simp
  obtain ⟨e1, e2⟩ := odd_zpow_inj (by rw [Nat.mul_mod, odd_pow' hM, odd_pow' hmx]) rfl h3
  rw [mul_eq_one] at e1
  obtain ⟨e3, e4⟩ := e1
  refine ⟨(pow_eq_one_iff.1 e4).resolve_right (by omega),
    (pow_eq_one_iff.1 e3).resolve_right (by positivity), ?_⟩
  push_cast at e2; linarith only [e2]

end Mathri.Pow
