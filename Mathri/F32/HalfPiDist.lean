/-
How near a binary32 below `2^7` comes to a multiple of `π/2`, relative to itself:
`|X| ≤ 1.25e9·|X/π - m/2|` (`half_pi_dist`), with `X = 0x1.2d97c8p+2` next to `3π/2` the nearest. It
bounds what a reduction with a rounded `1/π` costs, `|X|·|C - 1/π|`, against the result.

In each binade `X = n·2^(E-23)`, and for each `m` only the two `n` around `m·π/2` are to be checked:
in integers, by the kernel (`chk_ok`).
-/
module

public import Mathri.F32.Grid
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.F32

/-- `1/π` in units of `2^-90`, rounded down. -/
private def ipN : ℕ := 394048553007286747913539247

/-- `2^90/1.25e9`, rounded up. -/
private def cN : ℕ := 990352031428304220

/-- With `n·2^-23·2^E = X` for `2^23 ≤ n ≤ 2^24` and `t = m·2^(89+23)/2^E`, whose quotient by `1/π`
is where `X/π = m/2`: nothing in the binade comes near, or its neighbours keep their distance. -/
private def chk (E m : ℕ) : Bool :=
  let t := m * 2 ^ (112 - E)
  let n := t / ipN
  decide (2 ^ 24 * (ipN + 1 + cN) ≤ t) || decide (t ≤ 2 ^ 23 * (ipN - cN)) ||
    (decide (n * (ipN + 1 + cN) ≤ t) && decide (t ≤ (n + 1) * (ipN - cN)))

set_option maxRecDepth 100000 in
private theorem chk_ok : ∀ E < 7, ∀ m < 100, chk E m = true := by decide +kernel

private theorem ip_mem : (ipN : ℝ) / 2 ^ 90 ≤ 1 / Real.pi ∧ 1 / Real.pi ≤ (ipN + 1 : ℝ) / 2 ^ 90 := by
  have h0 := Real.pi_pos
  obtain ⟨h1, h2⟩ := Mathri.Real.pi_mem96
  rw [le_div_iff₀ h0, div_le_iff₀ h0]
  unfold ipN
  constructor
  · push_cast; linarith only [h2]
  · push_cast; linarith only [h1]

private theorem chk_spec {E m n : ℕ} (h : chk E m = true) (h1 : 2 ^ 23 ≤ n)
    (h2 : n ≤ 2 ^ 24) : n * (ipN + 1 + cN) ≤ m * 2 ^ (112 - E) ∨ m * 2 ^ (112 - E) ≤ n * (ipN - cN) := by
  simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | ⟨h, h'⟩
  · exact .inl ((Nat.mul_le_mul_right _ h2).trans h)
  · exact .inr (h.trans (Nat.mul_le_mul_right _ h1))
  · rcases Nat.lt_or_ge (m * 2 ^ (112 - E) / ipN) n with g | g
    · exact .inr (h'.trans (Nat.mul_le_mul_right _ g))
    · exact .inl ((Nat.mul_le_mul_right _ g).trans h)

private theorem dist_pos {X : ℝ} (hX : OnGrid X) (h1 : 1 ≤ X) (h2 : X < 128) {m : ℕ} (hm : m < 100) :
    X ≤ 1.25e9 * |X / Real.pi - m / 2| := by
  obtain ⟨E, hE, e1, e2⟩ : ∃ E : ℕ, E < 7 ∧ (2 : ℝ) ^ E ≤ X ∧ X < 2 ^ (E + 1) := by
    by_cases a1 : X < 2
    · exact ⟨0, by norm_num, by norm_num; exact h1, by norm_num; exact a1⟩
    by_cases a2 : X < 4
    · exact ⟨1, by norm_num, by linarith only [a1], by norm_num; exact a2⟩
    by_cases a3 : X < 8
    · exact ⟨2, by norm_num, by linarith only [a2], by norm_num; exact a3⟩
    by_cases a4 : X < 16
    · exact ⟨3, by norm_num, by linarith only [a3], by norm_num; exact a4⟩
    by_cases a5 : X < 32
    · exact ⟨4, by norm_num, by linarith only [a4], by norm_num; exact a5⟩
    by_cases a6 : X < 64
    · exact ⟨5, by norm_num, by linarith only [a5], by norm_num; exact a6⟩
    · exact ⟨6, by norm_num, by linarith only [a6], by norm_num; exact h2⟩
  have hX0 : 0 < X := by linarith only [h1]
  obtain ⟨z, hz⟩ := exists_int_of_le hX E (by rw [abs_of_pos hX0, zpow_natCast]; exact e1)
  have hs : (2 : ℝ) ^ ((E : ℤ) - 23) = 2 ^ E / 2 ^ 23 := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  rw [hs] at hz
  have hE0 : (0 : ℝ) < 2 ^ E := by positivity
  have z1 : ((2 ^ 23 : ℤ) : ℝ) ≤ z := by
    push_cast
    rw [hz, ← mul_div_assoc, le_div_iff₀ (by positivity)] at e1
    exact le_of_mul_le_mul_right (by linarith only [e1]) hE0
  have z2 : (z : ℝ) ≤ ((2 ^ 24 : ℤ) : ℝ) := by
    push_cast
    rw [hz, ← mul_div_assoc, div_lt_iff₀ (by positivity), pow_succ] at e2
    exact (lt_of_mul_lt_mul_right (by linarith only [e2]) hE0.le).le
  have z1' : (2 ^ 23 : ℤ) ≤ z := by exact_mod_cast z1
  have z2' : z ≤ (2 ^ 24 : ℤ) := by exact_mod_cast z2
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
  have hc := chk_spec (chk_ok E hE m hm) (n := n) (by omega) (by omega)
  obtain ⟨p1, p2⟩ := ip_mem
  have hpw : (2 : ℝ) ^ (112 - E) * 2 ^ E = 2 ^ 112 := by rw [← pow_add]; congr 1; omega
  have hcle : cN ≤ ipN := by decide +kernel
  have hcv : (1 : ℝ) ≤ 1.25e9 * (cN / 2 ^ 90) := by unfold cN; norm_num
  have hcX : X ≤ 1.25e9 * (X * (cN / 2 ^ 90)) := by
    have := mul_le_mul_of_nonneg_left hcv hX0.le; linarith only [this]
  have hXn : X * 2 ^ 23 = n * 2 ^ E := by rw [hz]; push_cast; field_simp
  refine hcX.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rcases hc with hc | hc
  · have hc' := (Nat.cast_le (α := ℝ)).2 hc
    push_cast at hc'
    have q := mul_le_mul_of_nonneg_right hc' hE0.le
    rw [mul_assoc (m : ℝ), hpw, mul_right_comm, ← hXn] at q
    have a := mul_le_mul_of_nonneg_left p2 hX0.le
    have b := neg_abs_le (X / Real.pi - m / 2)
    rw [show X / Real.pi = X * (1 / Real.pi) by ring] at b ⊢
    linarith only [q, a, b]
  · have hc' := (Nat.cast_le (α := ℝ)).2 hc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hcle] at hc'
    push_cast at hc'
    have q := mul_le_mul_of_nonneg_right hc' hE0.le
    rw [mul_assoc (m : ℝ), hpw, mul_right_comm, ← hXn] at q
    have a := mul_le_mul_of_nonneg_left p1 hX0.le
    have b := le_abs_self (X / Real.pi - m / 2)
    rw [show X / Real.pi = X * (1 / Real.pi) by ring] at b ⊢
    linarith only [q, a, b]

private theorem dist_nonneg {X : ℝ} (hX : OnGrid X) (h0 : 0 ≤ X) (h2 : X < 128) (m : ℤ) :
    X ≤ 1.25e9 * |X / Real.pi - m / 2| := by
  have hp := Real.pi_gt_d2; have hp' := Real.pi_lt_d2
  have hq : X / 4 ≤ X / Real.pi := div_le_div_of_nonneg_left h0 (by linarith only [hp]) (by linarith only [hp'])
  have hq' : X / Real.pi ≤ X / 3 := div_le_div_of_nonneg_left h0 (by norm_num) (by linarith only [hp])
  have b := le_abs_self (X / Real.pi - m / 2)
  have b' := neg_abs_le (X / Real.pi - m / 2)
  rcases le_or_gt m 0 with hm | hm
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    linarith only [this, b, hq, h0]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases lt_or_ge X 1 with h1 | h1
  · linarith only [h1, b', hq', hm1]
  rcases lt_or_ge m 100 with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    have := dist_pos hX h1 h2 (m := n) (by omega)
    rwa [Int.cast_natCast]
  · have : (100 : ℝ) ≤ m := by exact_mod_cast h
    linarith only [this, b', hq', h2]

/-- **The distance** of a binary32 below `2^7` from the multiples of `π/2`. -/
theorem half_pi_dist {X : ℝ} (hX : OnGrid X) (h2 : |X| < 128) (m : ℤ) :
    |X| ≤ 1.25e9 * |X / Real.pi - m / 2| := by
  rcases le_or_gt 0 X with h | h
  · rw [abs_of_nonneg h] at h2 ⊢; exact dist_nonneg hX h h2 m
  · rw [abs_of_neg h] at h2 ⊢
    have hn : OnGrid (-X) := by
      obtain ⟨a, e, rfl, b, c⟩ := hX
      exact ⟨-a, e, by push_cast; ring, by rwa [abs_neg], c⟩
    have := dist_nonneg hn (by linarith only [h]) h2 (-m)
    rwa [show -X / Real.pi - ((-m : ℤ) : ℝ) / 2 = -(X / Real.pi - m / 2) by push_cast; ring,
      abs_neg] at this

end Mathri.F32
