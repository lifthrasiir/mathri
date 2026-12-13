/-
Exact steps and faithful rounding on the binary32 grid.

* `round_near`: in the binade `[2^E, 2^(E+1))` rounding moves a real by at most `2^(E-24)` onto
  a multiple of `2^(E-23)`.
* `sub_round_onGrid`: when `a` sits on a grid at least as coarse as `b`'s, `a - RN(a - b)` is a
  binary32 value, so the second step of Fast2Sum is exact.
* `round_err_onGrid`: the error of rounding a 48-bit multiple of `2^e` is a binary32 value (the
  TwoProd step of an FMA), and `add_err_onGrid` the same for a sum of two binary32 values.
* `faithful`: a real within half an ulp of `s` rounds to within one ulp of `s`.
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

/-- Rounding to nearest is no farther than any grid point. -/
theorem round_nearest {g : ℝ} (hg : OnGrid g) (z : ℝ) :
    |Model.roundAt fmt z - z| ≤ |g - z| :=
  Model.abs_roundAt_sub_le_abs_sub fmt ((onGrid_iff _).2 hg) z

theorem onGrid_roundAt (z : ℝ) : OnGrid (Model.roundAt fmt z) :=
  (onGrid_iff _).1 (Model.genericFormat_roundAt fmt z)

/-- An integer multiple of `2^e` of at most `2^24` units is a grid point. -/
theorem onGrid_of_int_le (n e : ℤ) (hn : |n| ≤ 2 ^ 24) (he : -149 ≤ e) :
    OnGrid ((n : ℝ) * 2 ^ e) := by
  rcases lt_or_eq_of_le hn with h | h
  · exact onGrid_of_int n e h (by omega)
  · -- `n = ±2^24 = ±2^23 · 2`
    obtain ⟨m, hm, hm'⟩ : ∃ m : ℤ, n = 2 * m ∧ |m| < 2 ^ 24 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2 ^ 24) |>.1 h with h | h
      · exact ⟨2 ^ 23, by rw [h]; norm_num, by norm_num⟩
      · exact ⟨-2 ^ 23, by rw [h]; norm_num, by norm_num⟩
    have := onGrid_of_int m (e + 1) hm' (by omega)
    rw [hm]; push_cast
    rwa [show (2 * m : ℝ) * 2 ^ e = m * 2 ^ (e + 1) by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring]

theorem onGrid_neg {v : ℝ} (h : OnGrid v) : OnGrid (-v) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  exact ⟨-m, e, by push_cast; ring, by rwa [abs_neg], he⟩

theorem onGrid_zero : OnGrid 0 := ⟨0, 0, by simp, by norm_num, by norm_num⟩

theorem round_err (z : ℝ) : |Model.roundAt fmt z - z| ≤ u * |z| + η :=
  (Model.abs_roundAt_sub_le fmt z).trans (halfUlp_le z)

theorem two_zpow_pos (e : ℤ) : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e

/-- Rounding in the binade `[2^E, 2^(E+1))`. -/
theorem round_near (v : ℝ) (E : ℤ) (hE : -125 ≤ E) (h1 : (2 : ℝ) ^ E ≤ |v|)
    (h2 : |v| < 2 ^ (E + 1)) :
    |Model.roundAt fmt v - v| ≤ 2 ^ (E - 24) ∧
      ∃ n : ℤ, Model.roundAt fmt v = n * 2 ^ (E - 23) := by
  have hg := two_zpow_pos (E - 23)
  set g : ℝ := 2 ^ (E - 23) with hgdef
  have h24 : (2 : ℝ) ^ (E + 1) = 2 ^ 24 * g := by
    rw [hgdef, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hvg : |v / g| < 2 ^ 24 := by
    rw [abs_div, abs_of_pos hg, div_lt_iff₀ hg, ← h24]; exact h2
  have hvg' := abs_lt.1 hvg
  set n0 := ⌊v / g⌋ with hn0
  have hf0 : (n0 : ℝ) ≤ v / g := Int.floor_le _
  have hf1 : v / g < n0 + 1 := Int.lt_floor_add_one _
  have hb0 : |n0| ≤ 2 ^ 24 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 24 : ℝ) < n0 + 1 := by linarith
      have : (-2 ^ 24 : ℤ) < n0 + 1 := by exact_mod_cast this
      omega
    · have : (n0 : ℝ) < 2 ^ 24 := by linarith
      have : n0 < (2 ^ 24 : ℤ) := by exact_mod_cast this
      omega
  have hb1 : |n0 + 1| ≤ 2 ^ 24 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 24 : ℝ) < n0 + 1 := by linarith
      have : (-2 ^ 24 : ℤ) < n0 + 1 := by exact_mod_cast this
      omega
    · have : (n0 : ℝ) < 2 ^ 24 := by linarith
      have : n0 < (2 ^ 24 : ℤ) := by exact_mod_cast this
      omega
  have g0 := onGrid_of_int_le n0 (E - 23) hb0 (by omega)
  have g1 := onGrid_of_int_le (n0 + 1) (E - 23) hb1 (by omega)
  have d0 := round_nearest g0 v
  have d1 := round_nearest g1 v
  have e0 : v - n0 * g ≤ g := by
    have := (mul_le_mul_of_nonneg_right hf1.le hg.le); rw [div_mul_cancel₀ _ hg.ne'] at this
    linarith
  have e0' : 0 ≤ v - n0 * g := by
    have := (mul_le_mul_of_nonneg_right hf0 hg.le); rw [div_mul_cancel₀ _ hg.ne'] at this
    linarith
  rw [abs_of_nonpos (show (n0 : ℝ) * g - v ≤ 0 by linarith)] at d0
  push_cast at d1
  rw [add_mul, one_mul, abs_of_nonneg (show 0 ≤ (n0 : ℝ) * g + g - v by linarith)] at d1
  refine ⟨?_, ?_⟩
  · have : (2 : ℝ) ^ (E - 24) = g / 2 := by
      rw [hgdef, show E - 24 = (E - 23) + (-1) by ring, zpow_add₀ (by norm_num)]; norm_num; ring
    rw [this]
    linarith
  · -- the rounded value is at least `2^E` in magnitude
    have gE : OnGrid (2 ^ E) := by
      have := onGrid_of_int (2 ^ 23) (E - 23) (by norm_num) (by omega)
      rwa [show ((2 ^ 23 : ℤ) : ℝ) * 2 ^ (E - 23) = 2 ^ E by
        rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega] at this
    have gE' : OnGrid (-2 ^ E) := by
      obtain ⟨m, e, h, hm, he⟩ := gE
      exact ⟨-m, e, by rw [h]; push_cast; ring, by rwa [abs_neg], he⟩
    have hs : (2 : ℝ) ^ E ≤ |Model.roundAt fmt v| := by
      rcases le_or_gt 0 v with hv | hv
      · rw [abs_of_nonneg hv] at h1
        have d := round_nearest gE v
        rw [abs_of_nonpos (show (2 : ℝ) ^ E - v ≤ 0 by linarith)] at d
        have := neg_abs_le (Model.roundAt fmt v - v)
        exact le_trans (by linarith) (le_abs_self _)
      · rw [abs_of_neg hv] at h1
        have d := round_nearest gE' v
        rw [abs_of_nonneg (show 0 ≤ -(2 : ℝ) ^ E - v by linarith)] at d
        have := le_abs_self (Model.roundAt fmt v - v)
        exact le_trans (by linarith) (neg_le_abs _)
    exact exists_int_of_le (onGrid_roundAt v) E hs

/-- Every nonzero real has a binade. -/
theorem exists_binade {v : ℝ} (hv : v ≠ 0) :
    ∃ E : ℤ, (2 : ℝ) ^ E ≤ |v| ∧ |v| < 2 ^ (E + 1) :=
  ⟨Int.log 2 |v|, Int.zpow_log_le_self (by norm_num) (abs_pos.2 hv),
    Int.lt_zpow_succ_log_self (by norm_num) _⟩

/-- A 48-bit multiple of `2^e` (an exact product of two binary32 values) rounds with an error
that is itself a binary32 value. -/
theorem round_err_onGrid (N e : ℤ) (hN : |N| < 2 ^ 48) (he : -149 ≤ e) :
    OnGrid (Model.roundAt fmt ((N : ℝ) * 2 ^ e) - N * 2 ^ e) := by
  by_cases hs : |N| < 2 ^ 24
  · rw [roundAt_int_mul N e hs he, sub_self]
    exact ⟨0, 0, by simp, by norm_num, by norm_num⟩
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hs
  have hv0 : (N : ℝ) * 2 ^ e ≠ 0 := mul_ne_zero (by exact_mod_cast hN0) (two_zpow_pos e).ne'
  obtain ⟨E, h1, h2⟩ := exists_binade hv0
  have hav : |(N : ℝ) * 2 ^ e| = |(N : ℝ)| * 2 ^ e := by
    rw [abs_mul, abs_of_pos (two_zpow_pos e)]
  have e24 : ∀ k : ℕ, (2 : ℝ) ^ (e + k) = (2 : ℝ) ^ k * 2 ^ e := fun k => by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_comm]
  have hEl : e + 24 ≤ E := by
    have : (2 : ℝ) ^ (e + 24) ≤ |(N : ℝ) * 2 ^ e| := by
      rw [hav, show e + 24 = e + ((24 : ℕ) : ℤ) by rfl, e24]
      apply mul_le_mul_of_nonneg_right _ (two_zpow_pos e).le
      rw [← Int.cast_abs]; exact_mod_cast not_lt.1 hs
    by_contra hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (e + 24) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hEu : E < e + 48 := by
    have : (2 : ℝ) ^ E < 2 ^ (e + 48) := by
      refine lt_of_le_of_lt h1 ?_
      rw [hav, show e + 48 = e + ((48 : ℕ) : ℤ) by rfl, e24]
      apply mul_lt_mul_of_pos_right _ (two_zpow_pos e)
      rw [← Int.cast_abs]; exact_mod_cast hN
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  obtain ⟨hd, n, hn⟩ := round_near _ E (by omega) h1 h2
  -- both values are multiples of `2^e`
  have hk : ∃ k : ℤ, Model.roundAt fmt ((N : ℝ) * 2 ^ e) - N * 2 ^ e = k * 2 ^ e := by
    refine ⟨n * 2 ^ (E - 23 - e).toNat - N, ?_⟩
    rw [hn]; push_cast
    rw [sub_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 3; omega
  obtain ⟨k, hk⟩ := hk
  rw [hk]
  apply onGrid_of_int k e _ he
  have : |(k : ℝ)| * 2 ^ e ≤ 2 ^ (E - 24) := by
    rw [← abs_of_pos (two_zpow_pos e), ← abs_mul, ← hk]; exact hd
  have h3 : (2 : ℝ) ^ (E - 24) < 2 ^ 24 * 2 ^ e := by
    rw [← e24 24]
    exact zpow_lt_zpow_right₀ (by norm_num) (by push_cast; omega)
  have : |(k : ℝ)| < 2 ^ 24 := lt_of_mul_lt_mul_right (this.trans_lt h3) (two_zpow_pos e).le
  rw [← Int.cast_abs] at this; exact_mod_cast this

/-- The error of rounding the sum of two binary32 values is a binary32 value. -/
theorem add_err_onGrid {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) :
    OnGrid (a + b - Model.roundAt fmt (a + b)) := by
  have h := FloatLib.Floats.Formats.Flocq.add_round_error_generic (β := binaryRadix)
    (fexp := Model.fexpOf fmt) (rnd := nearestEven) ((onGrid_iff _).2 ha) ((onGrid_iff _).2 hb)
  have h' := (onGrid_iff _).1 h
  obtain ⟨m, e, hm, hm', he⟩ := h'
  refine ⟨-m, e, ?_, by rwa [abs_neg], he⟩
  have : Model.roundAt fmt (a + b) = round (β := binaryRadix) (fexp := Model.fexpOf fmt)
      nearestEven (a + b) := rfl
  rw [this]; push_cast; linarith

/-- The second step of Fast2Sum: `a` on a grid `2^K` at least as coarse as that of `b`'s binade,
and `a - b` below `2^(K+24)`. Then `a - RN(a - b)` is a binary32 value. -/
theorem sub_round_onGrid {a b : ℝ} (K E : ℤ) (ha : ∃ n : ℤ, a = n * 2 ^ K) (hb : OnGrid b)
    (hbE : (2 : ℝ) ^ E ≤ |b|) (hbE' : |b| < 2 ^ (E + 1)) (hKE : E - 23 ≤ K)
    (hab : |a - b| < 2 ^ (K + 24)) (hE : -126 ≤ E) :
    OnGrid (a - Model.roundAt fmt (a - b)) := by
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨nb, hnb⟩ := exists_int_of_le hb E hbE
  -- `v = a - b` is a multiple of `2^(E-23)`
  have hv : (n : ℝ) * 2 ^ K - b = ((n * 2 ^ (K - (E - 23)).toNat - nb : ℤ) : ℝ) * 2 ^ (E - 23) := by
    rw [hnb]; push_cast
    rw [sub_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 3; omega
  set w : ℤ := n * 2 ^ (K - (E - 23)).toNat - nb
  by_cases hsm : |(n : ℝ) * 2 ^ K - b| < 2 ^ (E + 1)
  · -- exact: the result is `b`
    have hw : |w| < 2 ^ 24 := by
      have : |(w : ℝ)| * 2 ^ (E - 23) < 2 ^ 24 * 2 ^ (E - 23) := by
        rw [← abs_of_pos (two_zpow_pos (E - 23)), ← abs_mul, ← hv,
          abs_of_pos (two_zpow_pos (E - 23)), ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        convert hsm using 2; push_cast; ring
      have := lt_of_mul_lt_mul_right this (two_zpow_pos _).le
      rw [← Int.cast_abs] at this; exact_mod_cast this
    rw [hv, roundAt_int_mul w (E - 23) hw (by omega), ← hv]
    simpa using hb
  replace hsm := not_lt.1 hsm
  have hv0 : (n : ℝ) * 2 ^ K - b ≠ 0 := by
    intro h; rw [h, abs_zero] at hsm; linarith [two_zpow_pos (E + 1)]
  obtain ⟨E', h1, h2⟩ := exists_binade hv0
  have hE'l : E + 1 ≤ E' := by
    by_contra hc
    have : (2 : ℝ) ^ (E' + 1) ≤ 2 ^ (E + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hE'u : E' ≤ K + 23 := by
    have : (2 : ℝ) ^ E' < 2 ^ (K + 24) := h1.trans_lt hab
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  obtain ⟨hd, ns, hns⟩ := round_near _ E' (by omega) h1 h2
  have hk : (n : ℝ) * 2 ^ K - Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) =
      ((n * 2 ^ (K - (E' - 23)).toNat - ns : ℤ) : ℝ) * 2 ^ (E' - 23) := by
    rw [hns]; push_cast
    rw [sub_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 3; omega
  rw [hk]
  apply onGrid_of_int _ _ _ (by omega)
  -- `|a - RN(a - b)| ≤ |b| + 2^(E'-24) < 2^E' + 2^(E'-24)`
  have hb2 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ E' := zpow_le_zpow_right₀ (by norm_num) hE'l
  have hlt : |(n : ℝ) * 2 ^ K - Model.roundAt fmt ((n : ℝ) * 2 ^ K - b)| <
      2 ^ E' + 2 ^ (E' - 24) := by
    have e : (n : ℝ) * 2 ^ K - Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) =
        b - (Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) - ((n : ℝ) * 2 ^ K - b)) := by ring
    rw [e]
    refine (abs_sub _ _).trans_lt ?_
    linarith
  rw [hk, abs_mul, abs_of_pos (two_zpow_pos _)] at hlt
  have e2 : (2 : ℝ) ^ E' + 2 ^ (E' - 24) = (2 ^ 23 + 1 / 2) * 2 ^ (E' - 23) := by
    rw [add_mul, show E' = 23 + (E' - 23) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [show 23 + (E' - 23) - 24 = (E' - 23) + (-1) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  rw [e2] at hlt
  have := lt_of_mul_lt_mul_right hlt (two_zpow_pos _).le
  have : |((n * 2 ^ (K - (E' - 23)).toNat - ns : ℤ) : ℝ)| < 2 ^ 24 := by linarith
  rw [← Int.cast_abs] at this; exact_mod_cast this

theorem bpow_two (e : ℤ) : bpow binaryRadix e = (2 : ℝ) ^ e := by
  simp [bpow, binaryRadix, Radix.toReal]

/-- The ulp of a real is a power of two `2^c`, `c ≥ -149`, with the real below `2^(c+24)` and
`c ≥ E - 23` for every binade bound `2^E ≤ |v|`. -/
theorem ulp_spec (v : ℝ) : ∃ c : ℤ, -149 ≤ c ∧ ulp v = 2 ^ c ∧ |v| < 2 ^ (c + 24) ∧
    ∀ E : ℤ, (2 : ℝ) ^ E ≤ |v| → E - 23 ≤ c := by
  by_cases hv : v = 0
  · subst hv
    obtain ⟨e, he, h⟩ := Model.exists_ulpAt_eq_bpow fmt (0 : ℝ)
    rw [fmt_minSub] at he
    refine ⟨e, he, by unfold ulp; rw [h]; simp [bpow, binaryRadix, Radix.toReal], ?_, ?_⟩
    · simp only [abs_zero]; exact two_zpow_pos _
    · intro E hE; simp only [abs_zero] at hE; linarith [two_zpow_pos E]
  · set M := magnitude binaryRadix v
    refine ⟨max (M - 24) (-149), le_max_right _ _, ?_, ?_, ?_⟩
    · unfold ulp Model.ulpAt
      rw [ulp.of_ne_zero _ _ _ hv]
      unfold cexp Model.fexpOf fltExp
      simp only [bpow, binaryRadix, Radix.toReal, fmt_frac, fmt_minSub]
      push_cast; rfl
    · have hm := abs_lt_bpow_magnitude binaryRadix v
      rw [bpow_two] at hm
      have := le_max_left (M - 24) (-149)
      exact hm.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
    · intro E hE
      have hm := abs_lt_bpow_magnitude binaryRadix v
      rw [bpow_two] at hm
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hE.trans_lt hm)
      have := le_max_left (M - 24) (-149)
      omega

/-- `2^E ≤ |v|` gives `2^(E-23) ≤ ulp v`. -/
theorem ulp_ge_pow {v : ℝ} {E : ℤ} (h : (2 : ℝ) ^ E ≤ |v|) : (2 : ℝ) ^ (E - 23) ≤ ulp v := by
  obtain ⟨c, -, hc, -, hE⟩ := ulp_spec v
  rw [hc]; exact zpow_le_zpow_right₀ (by norm_num) (hE E h)

/-- **Faithful rounding.** A real within half an ulp of `s` rounds to within one ulp of `s`: by
any `w` at least as close to it as rounding to nearest (`faithful` for rounding to nearest). -/
theorem faithful_of_le {z s w : ℝ} (hw : |w - z| ≤ |Model.roundAt fmt z - z|)
    (h : |z - s| ≤ ulp s / 2) : |w - s| ≤ ulp s := by
  obtain ⟨c, hc, hu, hs, -⟩ := ulp_spec s
  rw [hu] at h ⊢
  have hg := two_zpow_pos c
  set g : ℝ := 2 ^ c with hgdef
  -- the grid points `a ≤ s ≤ a + g` around `s`
  set n0 := ⌊s / g⌋
  have hf0 : (n0 : ℝ) ≤ s / g := Int.floor_le _
  have hf1 : s / g < n0 + 1 := Int.lt_floor_add_one _
  have hsg : |s / g| < 2 ^ 24 := by
    rw [abs_div, abs_of_pos hg, div_lt_iff₀ hg]
    rw [hgdef, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    convert hs using 2; push_cast; ring
  have hsg' := abs_lt.1 hsg
  have hb0 : |n0| ≤ 2 ^ 24 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 24 : ℝ) < n0 + 1 := by linarith
      have : (-2 ^ 24 : ℤ) < n0 + 1 := by exact_mod_cast this
      omega
    · have : (n0 : ℝ) < 2 ^ 24 := by linarith
      have : n0 < (2 ^ 24 : ℤ) := by exact_mod_cast this
      omega
  have hb1 : |n0 + 1| ≤ 2 ^ 24 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 24 : ℝ) < n0 + 1 := by linarith
      have : (-2 ^ 24 : ℤ) < n0 + 1 := by exact_mod_cast this
      omega
    · have : (n0 : ℝ) < 2 ^ 24 := by linarith
      have : n0 < (2 ^ 24 : ℤ) := by exact_mod_cast this
      omega
  have ga := onGrid_of_int_le n0 c hb0 (by omega)
  have gb := onGrid_of_int_le (n0 + 1) c hb1 (by omega)
  set a : ℝ := n0 * g
  have ha : a ≤ s := by
    have := mul_le_mul_of_nonneg_right hf0 hg.le; rwa [div_mul_cancel₀ _ hg.ne'] at this
  have hb : s ≤ a + g := by
    have := mul_le_mul_of_nonneg_right hf1.le hg.le
    rw [div_mul_cancel₀ _ hg.ne'] at this; linarith
  have da := hw.trans (round_nearest ga z)
  have db := hw.trans (round_nearest gb z)
  push_cast at db
  rw [add_mul, one_mul] at db
  have h' := abs_le.1 h
  rw [abs_le]
  rcases le_or_gt z a with hz | hz
  · -- below `a`: `w ∈ [2z - a, a]`
    rw [abs_of_nonneg (by linarith : 0 ≤ a - z)] at da
    have := abs_le.1 (le_refl |w - z|)
    constructor <;> nlinarith [abs_le.1 (show |w - z| ≤ a - z from da)]
  rcases le_or_gt z (a + g) with hz' | hz'
  · -- between: `w ∈ [a, a + g]`
    rw [abs_of_neg (by linarith : a - z < 0)] at da
    rw [abs_of_nonneg (by linarith : 0 ≤ a + g - z)] at db
    have e1 := abs_le.1 (show |w - z| ≤ -(a - z) from da)
    have e2 := abs_le.1 (show |w - z| ≤ a + g - z from db)
    constructor <;> linarith
  · -- above `a + g`: `w ∈ [a + g, 2z - a - g]`
    rw [abs_of_neg (by linarith : a + g - z < 0)] at db
    have e2 := abs_le.1 (show |w - z| ≤ -(a + g - z) from db)
    constructor <;> linarith

/-- **Faithful rounding.** A real within half an ulp of `s` rounds to within one ulp of `s`. -/
theorem faithful {z s : ℝ} (h : |z - s| ≤ ulp s / 2) : |Model.roundAt fmt z - s| ≤ ulp s :=
  faithful_of_le le_rfl h

/-- Two grid points at or above `2^E`, closer than `2^(E-23)`, are equal. -/
theorem grid_eq_of_close {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (E : ℤ)
    (hEa : (2 : ℝ) ^ E ≤ |a|) (hEb : (2 : ℝ) ^ E ≤ |b|) (hab : |a - b| < 2 ^ (E - 23)) : a = b := by
  obtain ⟨n, rfl⟩ := exists_int_of_le ha E hEa
  obtain ⟨m, rfl⟩ := exists_int_of_le hb E hEb
  have hg := two_zpow_pos (E - 23)
  rw [← sub_mul, abs_mul, abs_of_pos hg] at hab
  have h1 : |((n - m : ℤ) : ℝ)| < 1 := by
    push_cast; exact (mul_lt_iff_lt_one_left hg).1 hab
  have h2 : |n - m| < 1 := by exact_mod_cast h1
  have : n = m := by rw [abs_lt] at h2; omega
  rw [this]

end Mathri.F32
