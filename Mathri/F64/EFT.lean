/-
Exact steps and faithful rounding on the binary64 grid: `Mathri.F32.EFT` (and the ulp part of
`Mathri.F32.Grid`) at precision 53 and minimal exponent -1074.

* `round_near`: in the binade `[2^E, 2^(E+1))` rounding moves a real by at most `2^(E-53)` onto
  a multiple of `2^(E-52)`.
* `sub_round_onGrid`: when `a` sits on a grid at least as coarse as `b`'s, `a - RN(a - b)` is a
  binary64 value, so the second step of Fast2Sum is exact.
* `round_err_onGrid`: the error of rounding a 106-bit multiple of `2^e` is a binary64 value (the
  TwoProd step of an FMA), and `add_err_onGrid` the same for a sum of two binary64 values.
* `faithful`: a real within half an ulp of `s` rounds to within one ulp of `s`.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

/-- Rounding is exact on an integer multiple of `2^e` with at most 53 bits. -/
theorem roundAt_int_mul (n e : ℤ) (hn : |n| < 2 ^ 53) (he : -1074 ≤ e) :
    Model.roundAt fmt ((n : ℝ) * 2 ^ e) = n * 2 ^ e :=
  roundAt_of_onGrid (onGrid_of_int n e hn he)

/-! ## The unit in the last place -/

/-- `ulp` of a binary64 result: the spacing of the grid at that real. -/
noncomputable abbrev ulp (v : ℝ) : ℝ := Model.ulpAt fmt v

theorem ulp_ge (v : ℝ) : 2 ^ (-53 : ℤ) * |v| ≤ ulp v := by
  by_cases hv : v = 0
  · subst hv
    simp only [abs_zero, mul_zero]
    obtain ⟨e, -, h⟩ := Model.exists_ulpAt_eq_bpow fmt (0 : ℝ)
    unfold ulp; rw [h]; exact (bpow.pos _ _).le
  · unfold ulp Model.ulpAt
    rw [ulp.of_ne_zero _ _ _ hv]
    unfold cexp Model.fexpOf fltExp
    have hm := abs_lt_bpow_magnitude binaryRadix v
    set M := magnitude binaryRadix v
    have h2 : bpow binaryRadix (M - (fmt.fracWidth + 1 : ℕ)) ≤
        bpow binaryRadix (max (M - (fmt.fracWidth + 1 : ℕ)) fmt.minSubnormalExponent) :=
      (bpow_le_bpow_iff _ _ _).2 (le_max_left _ _)
    refine le_trans ?_ h2
    simp only [bpow, binaryRadix, Radix.toReal, fmt_frac] at hm ⊢
    push_cast at hm ⊢
    rw [show M - 53 = -53 + M by ring, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left hm.le (by positivity)


/-- An integer multiple of `2^e` of at most `2^53` units is a grid point. -/
theorem onGrid_of_int_le (n e : ℤ) (hn : |n| ≤ 2 ^ 53) (he : -1074 ≤ e) :
    OnGrid ((n : ℝ) * 2 ^ e) := by
  rcases lt_or_eq_of_le hn with h | h
  · exact onGrid_of_int n e h (by omega)
  · -- `n = ±2^53 = ±2^52 · 2`
    obtain ⟨m, hm, hm'⟩ : ∃ m : ℤ, n = 2 * m ∧ |m| < 2 ^ 53 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2 ^ 53) |>.1 h with h | h
      · exact ⟨2 ^ 52, by rw [h]; norm_num, by norm_num⟩
      · exact ⟨-2 ^ 52, by rw [h]; norm_num, by norm_num⟩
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
theorem round_near (v : ℝ) (E : ℤ) (hE : -1021 ≤ E) (h1 : (2 : ℝ) ^ E ≤ |v|)
    (h2 : |v| < 2 ^ (E + 1)) :
    |Model.roundAt fmt v - v| ≤ 2 ^ (E - 53) ∧
      ∃ n : ℤ, Model.roundAt fmt v = n * 2 ^ (E - 52) := by
  have hg := two_zpow_pos (E - 52)
  set g : ℝ := 2 ^ (E - 52) with hgdef
  have h24 : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * g := by
    rw [hgdef, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hvg : |v / g| < 2 ^ 53 := by
    rw [abs_div, abs_of_pos hg, div_lt_iff₀ hg, ← h24]; exact h2
  have hvg' := abs_lt.1 hvg
  set n0 := ⌊v / g⌋ with hn0
  have hf0 : (n0 : ℝ) ≤ v / g := Int.floor_le _
  have hf1 : v / g < n0 + 1 := Int.lt_floor_add_one _
  have hb0 : |n0| ≤ 2 ^ 53 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 53 : ℝ) < n0 + 1 := by linarith
      have : (-2 ^ 53 : ℤ) < n0 + 1 := by exact_mod_cast this
      omega
    · have : (n0 : ℝ) < 2 ^ 53 := by linarith
      have : n0 < (2 ^ 53 : ℤ) := by exact_mod_cast this
      omega
  have hb1 : |n0 + 1| ≤ 2 ^ 53 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 53 : ℝ) < n0 + 1 := by linarith
      have : (-2 ^ 53 : ℤ) < n0 + 1 := by exact_mod_cast this
      omega
    · have : (n0 : ℝ) < 2 ^ 53 := by linarith
      have : n0 < (2 ^ 53 : ℤ) := by exact_mod_cast this
      omega
  have g0 := onGrid_of_int_le n0 (E - 52) hb0 (by omega)
  have g1 := onGrid_of_int_le (n0 + 1) (E - 52) hb1 (by omega)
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
  · have : (2 : ℝ) ^ (E - 53) = g / 2 := by
      rw [hgdef, show E - 53 = (E - 52) + (-1) by ring, zpow_add₀ (by norm_num)]; norm_num; ring
    rw [this]
    linarith
  · -- the rounded value is at least `2^E` in magnitude
    have gE : OnGrid (2 ^ E) := by
      have := onGrid_of_int (2 ^ 52) (E - 52) (by norm_num) (by omega)
      rwa [show ((2 ^ 52 : ℤ) : ℝ) * 2 ^ (E - 52) = 2 ^ E by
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

set_option maxRecDepth 20000 in
/-- A 106-bit multiple of `2^e` (an exact product of two binary64 values) rounds with an error
that is itself a binary64 value. -/
private theorem round_err_onGrid (N e : ℤ) (hN : |N| < 2 ^ 106) (he : -1074 ≤ e) :
    OnGrid (Model.roundAt fmt ((N : ℝ) * 2 ^ e) - N * 2 ^ e) := by
  by_cases hs : |N| < 2 ^ 53
  · rw [roundAt_int_mul N e hs he, sub_self]
    exact ⟨0, 0, by simp, by norm_num, by norm_num⟩
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hs
  have hv0 : (N : ℝ) * 2 ^ e ≠ 0 := mul_ne_zero (by exact_mod_cast hN0) (two_zpow_pos e).ne'
  obtain ⟨E, h1, h2⟩ := exists_binade hv0
  have hav : |(N : ℝ) * 2 ^ e| = |(N : ℝ)| * 2 ^ e := by
    rw [abs_mul, abs_of_pos (two_zpow_pos e)]
  have e24 : ∀ k : ℕ, (2 : ℝ) ^ (e + k) = (2 : ℝ) ^ k * 2 ^ e := fun k => by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_comm]
  have hEl : e + 53 ≤ E := by
    have : (2 : ℝ) ^ (e + 53) ≤ |(N : ℝ) * 2 ^ e| := by
      rw [hav, show e + 53 = e + ((53 : ℕ) : ℤ) by rfl, e24]
      apply mul_le_mul_of_nonneg_right _ (two_zpow_pos e).le
      rw [← Int.cast_abs]; exact_mod_cast not_lt.1 hs
    by_contra hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (e + 53) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hEu : E < e + 106 := by
    have : (2 : ℝ) ^ E < 2 ^ (e + 106) := by
      refine lt_of_le_of_lt h1 ?_
      rw [hav, show e + 106 = e + ((106 : ℕ) : ℤ) by rfl, e24]
      apply mul_lt_mul_of_pos_right _ (two_zpow_pos e)
      rw [← Int.cast_abs]; exact_mod_cast hN
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  obtain ⟨hd, n, hn⟩ := round_near _ E (by omega) h1 h2
  -- both values are multiples of `2^e`
  have hk : ∃ k : ℤ, Model.roundAt fmt ((N : ℝ) * 2 ^ e) - N * 2 ^ e = k * 2 ^ e := by
    refine ⟨n * 2 ^ (E - 52 - e).toNat - N, ?_⟩
    rw [hn]; push_cast
    rw [sub_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 3; omega
  obtain ⟨k, hk⟩ := hk
  rw [hk]
  apply onGrid_of_int k e _ he
  have : |(k : ℝ)| * 2 ^ e ≤ 2 ^ (E - 53) := by
    rw [← abs_of_pos (two_zpow_pos e), ← abs_mul, ← hk]; exact hd
  have h3 : (2 : ℝ) ^ (E - 53) < 2 ^ 53 * 2 ^ e := by
    rw [← e24 53]
    exact zpow_lt_zpow_right₀ (by norm_num) (by push_cast; omega)
  have : |(k : ℝ)| < 2 ^ 53 := lt_of_mul_lt_mul_right (this.trans_lt h3) (two_zpow_pos e).le
  rw [← Int.cast_abs] at this; exact_mod_cast this

/-- The error of rounding the sum of two binary64 values is a binary64 value. -/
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
and `a - b` below `2^(K+53)`. Then `a - RN(a - b)` is a binary64 value. -/
theorem sub_round_onGrid {a b : ℝ} (K E : ℤ) (ha : ∃ n : ℤ, a = n * 2 ^ K) (hb : OnGrid b)
    (hbE : (2 : ℝ) ^ E ≤ |b|) (hbE' : |b| < 2 ^ (E + 1)) (hKE : E - 52 ≤ K)
    (hab : |a - b| < 2 ^ (K + 53)) (hE : -1022 ≤ E) :
    OnGrid (a - Model.roundAt fmt (a - b)) := by
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨nb, hnb⟩ := exists_int_of_le hb E hbE
  -- `v = a - b` is a multiple of `2^(E-52)`
  have hv : (n : ℝ) * 2 ^ K - b = ((n * 2 ^ (K - (E - 52)).toNat - nb : ℤ) : ℝ) * 2 ^ (E - 52) := by
    rw [hnb]; push_cast
    rw [sub_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 3; omega
  set w : ℤ := n * 2 ^ (K - (E - 52)).toNat - nb
  by_cases hsm : |(n : ℝ) * 2 ^ K - b| < 2 ^ (E + 1)
  · -- exact: the result is `b`
    have hw : |w| < 2 ^ 53 := by
      have : |(w : ℝ)| * 2 ^ (E - 52) < 2 ^ 53 * 2 ^ (E - 52) := by
        rw [← abs_of_pos (two_zpow_pos (E - 52)), ← abs_mul, ← hv,
          abs_of_pos (two_zpow_pos (E - 52)), ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        convert hsm using 2; push_cast; ring
      have := lt_of_mul_lt_mul_right this (two_zpow_pos _).le
      rw [← Int.cast_abs] at this; exact_mod_cast this
    rw [hv, roundAt_int_mul w (E - 52) hw (by omega), ← hv]
    simpa using hb
  replace hsm := not_lt.1 hsm
  have hv0 : (n : ℝ) * 2 ^ K - b ≠ 0 := by
    intro h; rw [h, abs_zero] at hsm; linarith [two_zpow_pos (E + 1)]
  obtain ⟨E', h1, h2⟩ := exists_binade hv0
  have hE'l : E + 1 ≤ E' := by
    by_contra hc
    have : (2 : ℝ) ^ (E' + 1) ≤ 2 ^ (E + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hE'u : E' ≤ K + 52 := by
    have : (2 : ℝ) ^ E' < 2 ^ (K + 53) := h1.trans_lt hab
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  obtain ⟨hd, ns, hns⟩ := round_near _ E' (by omega) h1 h2
  have hk : (n : ℝ) * 2 ^ K - Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) =
      ((n * 2 ^ (K - (E' - 52)).toNat - ns : ℤ) : ℝ) * 2 ^ (E' - 52) := by
    rw [hns]; push_cast
    rw [sub_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 3; omega
  rw [hk]
  apply onGrid_of_int _ _ _ (by omega)
  -- `|a - RN(a - b)| ≤ |b| + 2^(E'-53) < 2^E' + 2^(E'-53)`
  have hb2 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ E' := zpow_le_zpow_right₀ (by norm_num) hE'l
  have hlt : |(n : ℝ) * 2 ^ K - Model.roundAt fmt ((n : ℝ) * 2 ^ K - b)| <
      2 ^ E' + 2 ^ (E' - 53) := by
    have e : (n : ℝ) * 2 ^ K - Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) =
        b - (Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) - ((n : ℝ) * 2 ^ K - b)) := by ring
    rw [e]
    refine (abs_sub _ _).trans_lt ?_
    linarith
  rw [hk, abs_mul, abs_of_pos (two_zpow_pos _)] at hlt
  have e2 : (2 : ℝ) ^ E' + 2 ^ (E' - 53) = (2 ^ 52 + 1 / 2) * 2 ^ (E' - 52) := by
    rw [add_mul, show E' = 52 + (E' - 52) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [show 52 + (E' - 52) - 53 = (E' - 52) + (-1) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  rw [e2] at hlt
  have := lt_of_mul_lt_mul_right hlt (two_zpow_pos _).le
  have : |((n * 2 ^ (K - (E' - 52)).toNat - ns : ℤ) : ℝ)| < 2 ^ 53 := by linarith
  rw [← Int.cast_abs] at this; exact_mod_cast this

theorem bpow_two (e : ℤ) : bpow binaryRadix e = (2 : ℝ) ^ e := by
  simp [bpow, binaryRadix, Radix.toReal]

/-- The ulp of a real is a power of two `2^c`, `c ≥ -1074`, with the real below `2^(c+53)` and
`c ≥ E - 52` for every binade bound `2^E ≤ |v|`. -/
theorem ulp_spec (v : ℝ) : ∃ c : ℤ, -1074 ≤ c ∧ ulp v = 2 ^ c ∧ |v| < 2 ^ (c + 53) ∧
    ∀ E : ℤ, (2 : ℝ) ^ E ≤ |v| → E - 52 ≤ c := by
  by_cases hv : v = 0
  · subst hv
    obtain ⟨e, he, h⟩ := Model.exists_ulpAt_eq_bpow fmt (0 : ℝ)
    rw [fmt_minSub] at he
    refine ⟨e, he, by unfold ulp; rw [h]; simp [bpow, binaryRadix, Radix.toReal], ?_, ?_⟩
    · simp only [abs_zero]; exact two_zpow_pos _
    · intro E hE; simp only [abs_zero] at hE; linarith [two_zpow_pos E]
  · set M := magnitude binaryRadix v
    refine ⟨max (M - 53) (-1074), le_max_right _ _, ?_, ?_, ?_⟩
    · unfold ulp Model.ulpAt
      rw [ulp.of_ne_zero _ _ _ hv]
      unfold cexp Model.fexpOf fltExp
      simp only [bpow, binaryRadix, Radix.toReal, fmt_frac, fmt_minSub]
      push_cast; rfl
    · have hm := abs_lt_bpow_magnitude binaryRadix v
      rw [bpow_two] at hm
      have := le_max_left (M - 53) (-1074)
      exact hm.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
    · intro E hE
      have hm := abs_lt_bpow_magnitude binaryRadix v
      rw [bpow_two] at hm
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hE.trans_lt hm)
      have := le_max_left (M - 53) (-1074)
      omega

/-- `2^E ≤ |v|` gives `2^(E-52) ≤ ulp v`. -/
theorem ulp_ge_pow {v : ℝ} {E : ℤ} (h : (2 : ℝ) ^ E ≤ |v|) : (2 : ℝ) ^ (E - 52) ≤ ulp v := by
  obtain ⟨c, -, hc, -, hE⟩ := ulp_spec v
  rw [hc]; exact zpow_le_zpow_right₀ (by norm_num) (hE E h)

/-- `ulp v ≤ 2^(E-53)` for a nonzero `v` below `2^E`, `E ≥ -1021`. -/
theorem ulp_le_of_lt {v : ℝ} {E : ℤ} (hv : v ≠ 0) (hE : -1021 ≤ E) (h : |v| < 2 ^ E) : ulp v ≤ 2 ^ (E - 53) := by
  set M := magnitude binaryRadix v
  have hME : M ≤ E := magnitude_le_of_abs_lt_bpow binaryRadix v E hv (by rw [bpow_two]; exact h)
  have : ulp v = 2 ^ (max (M - 53) (-1074)) := by
    unfold ulp Model.ulpAt
    rw [ulp.of_ne_zero _ _ _ hv]
    unfold cexp Model.fexpOf fltExp
    simp only [bpow, binaryRadix, Radix.toReal, fmt_frac, fmt_minSub]
    push_cast; rfl
  rw [this]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **Faithful rounding.** A real within half an ulp of `s` rounds to within one ulp of `s`. -/
theorem faithful {z s : ℝ} (h : |z - s| ≤ ulp s / 2) : |Model.roundAt fmt z - s| ≤ ulp s := by
  obtain ⟨c, hc, hu, hs, -⟩ := ulp_spec s
  rw [hu] at h ⊢
  have hg := two_zpow_pos c
  set g : ℝ := 2 ^ c with hgdef
  -- the grid points `a ≤ s ≤ a + g` around `s`
  set n0 := ⌊s / g⌋
  have hf0 : (n0 : ℝ) ≤ s / g := Int.floor_le _
  have hf1 : s / g < n0 + 1 := Int.lt_floor_add_one _
  have hsg : |s / g| < 2 ^ 53 := by
    rw [abs_div, abs_of_pos hg, div_lt_iff₀ hg]
    rw [hgdef, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    convert hs using 2; push_cast; ring
  have hsg' := abs_lt.1 hsg
  have hb0 : |n0| ≤ 2 ^ 53 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 53 : ℝ) < n0 + 1 := by linarith
      have : (-2 ^ 53 : ℤ) < n0 + 1 := by exact_mod_cast this
      omega
    · have : (n0 : ℝ) < 2 ^ 53 := by linarith
      have : n0 < (2 ^ 53 : ℤ) := by exact_mod_cast this
      omega
  have hb1 : |n0 + 1| ≤ 2 ^ 53 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 53 : ℝ) < n0 + 1 := by linarith
      have : (-2 ^ 53 : ℤ) < n0 + 1 := by exact_mod_cast this
      omega
    · have : (n0 : ℝ) < 2 ^ 53 := by linarith
      have : n0 < (2 ^ 53 : ℤ) := by exact_mod_cast this
      omega
  have ga := onGrid_of_int_le n0 c hb0 (by omega)
  have gb := onGrid_of_int_le (n0 + 1) c hb1 (by omega)
  set a : ℝ := n0 * g
  have ha : a ≤ s := by
    have := mul_le_mul_of_nonneg_right hf0 hg.le; rwa [div_mul_cancel₀ _ hg.ne'] at this
  have hb : s ≤ a + g := by
    have := mul_le_mul_of_nonneg_right hf1.le hg.le
    rw [div_mul_cancel₀ _ hg.ne'] at this; linarith
  have da := round_nearest ga z
  have db := round_nearest gb z
  push_cast at db
  rw [add_mul, one_mul] at db
  set w := Model.roundAt fmt z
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

end Mathri.F64

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `sub_round_onGrid` one binade further: `a - b` may reach `2^(K+54)`, as in Fast2Sum when the
sum carries into the next binade. There the rounding error is at most `2^K`, so `a - RN(a - b)`
is a multiple of `2^K` of magnitude at most `2^(K+53)`. -/
theorem sub_round_onGrid2 {a b : ℝ} (K E : ℤ) (ha : ∃ n : ℤ, a = n * 2 ^ K) (hb : OnGrid b)
    (hbE : (2 : ℝ) ^ E ≤ |b|) (hbE' : |b| < 2 ^ (E + 1)) (hKE : E - 52 ≤ K)
    (hab : |a - b| < 2 ^ (K + 54)) (hE : -1022 ≤ E) :
    OnGrid (a - Model.roundAt fmt (a - b)) := by
  by_cases hs : |a - b| < 2 ^ (K + 53)
  · exact sub_round_onGrid K E ha hb hbE hbE' hKE hs hE
  replace hs := le_of_not_gt hs
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨hd, ns, hns⟩ := round_near _ (K + 53) (by omega) hs (by rwa [show K + 53 + 1 = K + 54 by ring])
  rw [show K + 53 - 53 = K by ring] at hd
  rw [show K + 53 - 52 = K + 1 by ring] at hns
  have hk : (n : ℝ) * 2 ^ K - Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) = ((n - 2 * ns : ℤ) : ℝ) * 2 ^ K := by
    rw [hns, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; push_cast; ring
  rw [hk]
  apply onGrid_of_int_le _ _ _ (by omega)
  have hlt : |(n : ℝ) * 2 ^ K - Model.roundAt fmt ((n : ℝ) * 2 ^ K - b)| ≤ |b| + 2 ^ K := by
    have e : (n : ℝ) * 2 ^ K - Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) =
        b - (Model.roundAt fmt ((n : ℝ) * 2 ^ K - b) - ((n : ℝ) * 2 ^ K - b)) := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  have hbK : |b| < 2 ^ 53 * 2 ^ K := by
    refine hbE'.trans_le ?_
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  rw [hk, abs_mul, abs_of_pos (two_zpow_pos K)] at hlt
  have : |((n - 2 * ns : ℤ) : ℝ)| * 2 ^ K < (2 ^ 53 + 1) * 2 ^ K := by linarith
  have := lt_of_mul_lt_mul_right this (two_zpow_pos K).le
  rw [← Int.cast_abs] at this
  have : |n - 2 * ns| < 2 ^ 53 + 1 := by exact_mod_cast this
  omega

set_option maxRecDepth 20000 in
/-- The error of a rounded product of two grid points is a grid point (the TwoProd step of an
FMA) when the factors are not too small: `2^Ea ≤ |a|`, `2^Eb ≤ |b|`, `Ea + Eb ≥ -968`. -/
theorem mul_err_onGrid {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) {Ea Eb : ℤ}
    (hEa : (2 : ℝ) ^ Ea ≤ |a|) (hEb : (2 : ℝ) ^ Eb ≤ |b|) (hE : -968 ≤ Ea + Eb) :
    OnGrid (Model.roundAt fmt (a * b) - a * b) := by
  have ha0 : a ≠ 0 := by intro h; rw [h, abs_zero] at hEa; linarith [two_zpow_pos Ea]
  have hb0 : b ≠ 0 := by intro h; rw [h, abs_zero] at hEb; linarith [two_zpow_pos Eb]
  obtain ⟨A, hA1, hA2⟩ := exists_binade ha0
  obtain ⟨B, hB1, hB2⟩ := exists_binade hb0
  have hAa : Ea ≤ A := by
    by_contra h
    have : (2 : ℝ) ^ (A + 1) ≤ 2 ^ Ea := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hBb : Eb ≤ B := by
    by_contra h
    have : (2 : ℝ) ^ (B + 1) ≤ 2 ^ Eb := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨na, hna⟩ := exists_int_of_le ha A hA1
  obtain ⟨nb, hnb⟩ := exists_int_of_le hb B hB1
  have hbound : ∀ {v : ℝ} {n : ℤ} {E : ℤ}, v = n * 2 ^ (E - 52) → |v| < 2 ^ (E + 1) → |n| < 2 ^ 53 := by
    intro v n E hv h2
    rw [hv, abs_mul, abs_of_pos (two_zpow_pos _)] at h2
    have : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * 2 ^ (E - 52) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
    rw [this] at h2
    have := lt_of_mul_lt_mul_right h2 (two_zpow_pos _).le
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have hna' := hbound hna hA2
  have hnb' := hbound hnb hB2
  have hN : |na * nb| < 2 ^ 106 := by
    rw [abs_mul]
    calc |na| * |nb| < 2 ^ 53 * 2 ^ 53 := by
          apply mul_lt_mul'' hna' hnb' (abs_nonneg _) (abs_nonneg _)
      _ = 2 ^ 106 := by norm_num
  have hprod : a * b = ((na * nb : ℤ) : ℝ) * 2 ^ (A - 52 + (B - 52)) := by
    rw [hna, hnb, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
  rw [hprod]
  exact round_err_onGrid _ _ hN (by omega)

end Mathri.F64
