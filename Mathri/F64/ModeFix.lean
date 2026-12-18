/-
The last rounding of a binary64 result in a directed mode, made faithful again.

In round-to-nearest a real `V` within `2^-54·|v|` of `v` rounds to within one ulp of `v`
(`Mathri.F64.faithful`). In a directed mode it does not: `V` just below a binary64 value `a` with
`v` just above it rounds down to the value below `a`, one ulp and a bit from `v`. Three more
roundings in the same mode, each exact or of a small residual, repair it (`fixR`):

    y  = round(V)               (the program's last rounding: fma(t, q, t), hi + lo, …)
    r  = round(V - y)           (the residual: fma(t, q, t - y) with t - y exact, …)
    y' = round(y + 2·r)

In round-down (and toward zero on positive reals) `y` is the grid point below `V` and `y + 2r`
reaches the grid point above it exactly when `V` is past the middle: `y'` is the nearest grid point
of `V`, up to the rounding of `r`. Round-up mirrors it, except that below a power of two the grid
is twice as fine: there `y'` may land one half-step below the power, at most `3/4` of the upper
spacing from `V`, which `v` then sits close enough to the power to absorb. `fixR_faithful`: in
round-down, round-up and toward zero, `|V - v| ≤ (2^-54 - 2^-64)·|v|` with `v` normal gives `y'`
within one ulp of `v`. (In round-to-nearest `fixR` is not faithful: there `y` already is.)
-/
module

public import Mathri.F64.EFT
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The residual correction of the last rounding in the mode `m`: `round(y + 2·round(V - y))`
with `y = round(V)`. -/
noncomputable def fixR (m : Mode) (V : ℝ) : ℝ :=
  Model.roundAt fmt (Model.roundAt fmt V m + 2 * Model.roundAt fmt (V - Model.roundAt fmt V m) m) m

/-! ## Directed roundings as extremal grid points -/

private theorem rd_grid (z : ℝ) : OnGrid (Model.roundAt fmt z .down) :=
  (onGrid_iff _).1 (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1

private theorem rd_le (z : ℝ) : Model.roundAt fmt z .down ≤ z :=
  (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1

private theorem le_rd {z G : ℝ} (hG : OnGrid G) (h : G ≤ z) : G ≤ Model.roundAt fmt z .down :=
  (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.2 G ((onGrid_iff _).2 hG) h

private theorem ru_grid (z : ℝ) : OnGrid (Model.roundAt fmt z .up) :=
  (onGrid_iff _).1 (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1

private theorem le_ru (z : ℝ) : z ≤ Model.roundAt fmt z .up :=
  (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1

private theorem ru_le {z G : ℝ} (hG : OnGrid G) (h : z ≤ G) : Model.roundAt fmt z .up ≤ G :=
  (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.2 G ((onGrid_iff _).2 hG) h

/-- Toward zero is down on the nonnegative reals. -/
private theorem rz_eq_rd {z : ℝ} (hz : 0 ≤ z) :
    Model.roundAt fmt z .towardZero = Model.roundAt fmt z .down := by
  have h1 := (round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1 hz
  rw [show Model.roundAt fmt z .towardZero =
    round (β := binaryRadix) (fexp := Model.fexpOf fmt) truncRound z from rfl]
  exact le_antisymm (le_rd ((onGrid_iff _).1 h1.1) h1.2.1)
    (h1.2.2 _ ((onGrid_iff _).2 (rd_grid z)) (rd_le z))

/-- Rounding down a real in `[a, b)`, `a` on the grid and no grid point strictly between, gives
`a`. -/
private theorem rd_eq {a b z : ℝ} (ga : OnGrid a) (free : ∀ x, OnGrid x → a < x → x < b → False)
    (h0 : a ≤ z) (h1 : z < b) : Model.roundAt fmt z .down = a := by
  have l := le_rd ga h0
  rcases lt_or_eq_of_le l with h | h
  · exact (free _ (rd_grid z) h ((rd_le z).trans_lt h1)).elim
  · exact h.symm

/-- Rounding up a real in `(a, b]`, `b` on the grid and no grid point strictly between, gives
`b`. -/
private theorem ru_eq {a b z : ℝ} (gb : OnGrid b) (free : ∀ x, OnGrid x → a < x → x < b → False)
    (h0 : a < z) (h1 : z ≤ b) : Model.roundAt fmt z .up = b := by
  have l := ru_le gb h1
  rcases lt_or_eq_of_le l with h | h
  · exact (free _ (ru_grid z) (h0.trans_le (le_ru z)) h).elim
  · exact h

private theorem err_le (m : Mode) {z s : ℝ} (hz : |z| ≤ s) :
    |Model.roundAt fmt z m - z| ≤ 2 * u * s + 2 * η :=
  (roundAtM_err m z).trans (by
    have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2 * u)
    linarith only [this])

/-- On the grid, the correction changes nothing. -/
theorem fixR_onGrid (m : Mode) {V : ℝ} (h : OnGrid V) : fixR m V = V := by
  unfold fixR
  rw [roundAtM_of_onGrid m h, sub_self, Model.roundAt_zero fmt m, mul_zero, add_zero,
    roundAtM_of_onGrid m h]

/-! ## One grid step in each direction -/

/-- **Round-down.** `V` in `[a, a + s)` between two grid points with no grid point between them,
nor in the next step above: the correction ends on `a` when `V` is at most half a step (and the
rounding of the residual) above it, else on `a + s` when `V` is at least half a step below it. -/
private theorem fix_down {a s V : ℝ} (hη : 2 * u * s + 2 * η ≤ s / 2 ^ 19) (ga : OnGrid a) (gb : OnGrid (a + s))
    (free1 : ∀ x, OnGrid x → a < x → x < a + s → False)
    (free2 : ∀ x, OnGrid x → a + s < x → x < a + 2 * s → False) (h0 : a ≤ V) (h1 : V < a + s) :
    (fixR .down V = a ∧ 2 * (V - a) ≤ s + s / 2 ^ 18) ∨
      (fixR .down V = a + s ∧ 2 * (a + s - V) ≤ s) := by
  unfold fixR
  rw [rd_eq ga free1 h0 h1]
  set ρ := V - a
  have hρ0 : 0 ≤ ρ := by linarith only [h0]
  set r := Model.roundAt fmt ρ .down
  have hr0 : 0 ≤ r := by
    have := Model.roundAt_mono fmt hρ0 .down; rwa [Model.roundAt_zero fmt .down] at this
  have hrρ : r ≤ ρ := rd_le ρ
  have he : |r - ρ| ≤ 2 * u * s + 2 * η :=
    err_le .down (by rw [abs_of_nonneg hρ0]; linarith only [h1])
  have he' := (abs_le.1 (he.trans hη)).1
  rcases lt_or_ge (a + 2 * r) (a + s) with hw | hw
  · left
    refine ⟨rd_eq ga free1 (by linarith only [hr0]) hw, ?_⟩
    linarith only [hw, he']
  · right
    refine ⟨rd_eq (b := a + 2 * s) gb (fun x gx h0 h1 => free2 x gx h0 h1) hw
      (by linarith only [hrρ, h1]), ?_⟩
    linarith only [hw, hrρ]

/-- **Round-up.** `V` in `(a, a + s]` with no grid point between `a` and `a + s`: the correction
ends on `a + s` when `V` is less than half a step (and the rounding of the residual) below it,
else on a grid point at most `a`, at least `2V - (a + s)`, with `V` at most half a step above
`a`. -/
private theorem fix_up {a s V : ℝ} (hη : 2 * u * s + 2 * η ≤ s / 2 ^ 19) (ga : OnGrid a) (gb : OnGrid (a + s))
    (free1 : ∀ x, OnGrid x → a < x → x < a + s → False) (h0 : a < V) (h1 : V ≤ a + s) :
    (fixR .up V = a + s ∧ 2 * (a + s - V) ≤ s + s / 2 ^ 18) ∨
      (OnGrid (fixR .up V) ∧ fixR .up V ≤ a ∧ 2 * V - (a + s) ≤ fixR .up V ∧ 2 * (V - a) ≤ s) := by
  unfold fixR
  rw [ru_eq gb free1 h0 h1]
  set ρ := V - (a + s)
  have hρ0 : ρ ≤ 0 := by linarith only [h1]
  set r := Model.roundAt fmt ρ .up
  have hr0 : r ≤ 0 := by
    have := Model.roundAt_mono fmt hρ0 .up; rwa [Model.roundAt_zero fmt .up] at this
  have hrρ : ρ ≤ r := le_ru ρ
  have he : |r - ρ| ≤ 2 * u * s + 2 * η :=
    err_le .up (by rw [abs_of_nonpos hρ0]; linarith only [h0])
  have he' := (abs_le.1 (he.trans hη)).2
  rcases lt_or_ge a (a + s + 2 * r) with hw | hw
  · left
    refine ⟨ru_eq gb free1 hw (by linarith only [hr0]), ?_⟩
    linarith only [hw, he']
  · right
    refine ⟨ru_grid _, ru_le ga hw, ?_, ?_⟩
    · exact le_trans (by linarith only [hrρ]) (le_ru _)
    · linarith only [hw, hrρ]

/-! ## The grid around a normal value -/

/-- A grid point of magnitude at least `2^K` is a multiple of `2^(K-52)`. -/
private theorem grid_mul {x : ℝ} {K : ℤ} (hx : OnGrid x) (hK : (2 : ℝ) ^ K ≤ |x|) :
    ∃ n : ℤ, x = n * 2 ^ (K - 52) := by
  obtain ⟨m, e, rfl, hm, -⟩ := hx
  have hmR : |(m : ℝ)| < 2 ^ 53 := by
    rw [← Int.cast_abs]; exact_mod_cast hm
  have h1 : (2 : ℝ) ^ K < 2 ^ (53 + e) := by
    calc (2 : ℝ) ^ K ≤ |(m : ℝ) * 2 ^ e| := hK
      _ = |(m : ℝ)| * 2 ^ e := by rw [abs_mul, abs_of_pos (two_zpow_pos e)]
      _ < 2 ^ 53 * 2 ^ e := mul_lt_mul_of_pos_right hmR (two_zpow_pos e)
      _ = 2 ^ (53 + e) := by rw [zpow_add₀ two_ne_zero]; norm_num
  have hKe : K < 53 + e := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  refine ⟨m * 2 ^ (e - (K - 52)).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
  congr 2
  omega

/-- No grid point of magnitude at least `2^K` lies strictly between two consecutive multiples of
`2^(K-52)`. -/
private theorem free_of {x : ℝ} {K n : ℤ} (hx : OnGrid x) (hK : (2 : ℝ) ^ K ≤ |x|)
    (h0 : n * (2 : ℝ) ^ (K - 52) < x) (h1 : x < (n + 1) * (2 : ℝ) ^ (K - 52)) : False := by
  obtain ⟨k, rfl⟩ := grid_mul hx hK
  have hp := two_zpow_pos (K - 52)
  have a : (n : ℝ) < k := lt_of_mul_lt_mul_right h0 hp.le
  have b : (k : ℝ) < n + 1 := lt_of_mul_lt_mul_right h1 hp.le
  have a' : n < k := by exact_mod_cast a
  have b' : k < n + 1 := by exact_mod_cast b
  omega

private theorem ulp_neg' (v : ℝ) : ulp (-v) = ulp v :=
  le_antisymm (Model.ulpAt_mono fmt (by rw [abs_neg])) (Model.ulpAt_mono fmt (by rw [abs_neg]))

private theorem fixR_neg (m : Mode) (V : ℝ) : fixR m (-V) = -fixR m.negate V := by
  unfold fixR
  set y := Model.roundAt fmt V m.negate
  set r := Model.roundAt fmt (V - y) m.negate
  have e1 : Model.roundAt fmt (-V) m = -y := Model.roundAt_neg fmt V m
  have e2 : Model.roundAt fmt (-V - -y) m = -r := by
    rw [show -V - -y = -(V - y) by ring]; exact Model.roundAt_neg fmt _ m
  have e3 : Model.roundAt fmt (-y + 2 * -r) m = -Model.roundAt fmt (y + 2 * r) m.negate := by
    rw [show -y + 2 * -r = -(y + 2 * r) by ring]; exact Model.roundAt_neg fmt _ m
  rw [e1, e2, e3]

/-- Toward zero is round-down for the correction of a positive real. -/
private theorem fixR_tz {V : ℝ} (hV : 0 ≤ V) : fixR .towardZero V = fixR .down V := by
  unfold fixR
  have h0 : 0 ≤ Model.roundAt fmt V .down := by
    have := Model.roundAt_mono fmt hV .down; rwa [Model.roundAt_zero fmt .down] at this
  have h1 : 0 ≤ V - Model.roundAt fmt V .down := by linarith only [rd_le V]
  have h2 : 0 ≤ Model.roundAt fmt (V - Model.roundAt fmt V .down) .down := by
    have := Model.roundAt_mono fmt h1 .down; rwa [Model.roundAt_zero fmt .down] at this
  rw [rz_eq_rd hV, rz_eq_rd h1, rz_eq_rd (by linarith only [h0, h2])]

set_option maxHeartbeats 1000000 in
/-- The positive case of `fixR_faithful`, in round-down and round-up. -/
private theorem fixR_pos {m : Mode} (hm : m = .down ∨ m = .up) {V v : ℝ}
    (hv : (2 : ℝ) ^ (-1000 : ℤ) ≤ v) (hV : |V - v| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * v) :
    |fixR m V - v| ≤ ulp v := by
  have hv0 : 0 < v := lt_of_lt_of_le (two_zpow_pos _) hv
  -- the binade `[2^E, 2^(E+1))` of `v`, its spacing `g = ulp v`
  set E := Int.log 2 v
  have hE0 : (2 : ℝ) ^ E ≤ v := by
    have := Int.zpow_log_le_self (b := 2) (by norm_num) hv0; exact_mod_cast this
  have hE1 : v < (2 : ℝ) ^ (E + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) v; exact_mod_cast this
  have hEm : -1000 ≤ E := by
    have : (2 : ℝ) ^ (-1000 : ℤ) < 2 ^ (E + 1) := lt_of_le_of_lt hv hE1
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  set g : ℝ := 2 ^ (E - 52) with hgd
  have hg0 : 0 < g := two_zpow_pos _
  have hT : (2 : ℝ) ^ E = 2 ^ 52 * g := by
    rw [hgd, show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; congr 1; ring
  have hT1 : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * g := by
    rw [hgd, show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; congr 1; ring
  have hulp : ulp v = g := by
    refine le_antisymm ?_ ?_
    · have := ulp_le_of_lt (E := E + 1) hv0.ne' (by omega) (by rw [abs_of_pos hv0]; exact hE1)
      rwa [show E + 1 - 53 = E - 52 by ring] at this
    · exact ulp_ge_pow (by rw [abs_of_pos hv0]; exact hE0)
  rw [hulp]
  rw [hT] at hE0
  rw [hT1] at hE1
  -- `g ≥ 2^-1052`: the absolute error term is negligible
  have hgη : 2 * η ≤ g / 2 ^ 22 := by
    have : (2 : ℝ) ^ (-1052 : ℤ) ≤ g := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : 2 * η = (2 : ℝ) ^ (-1052 : ℤ) / 2 ^ 22 := by rw [η]; norm_num
    rw [e]; exact div_le_div_of_nonneg_right this (by norm_num)
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u]; norm_num
  set D := |V - v|
  have hD : D ≤ g / 2 - g / 128 := by
    have := mul_le_mul_of_nonneg_left hE1.le (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60)
    linarith only [hV, this]
  have hD' := abs_le.1 (le_refl D)
  have hVv := abs_le.1 (show |V - v| ≤ D from le_refl _)
  -- grid points
  have gE : ∀ n : ℤ, |n| ≤ 2 ^ 53 → ∀ k : ℤ, -1 ≤ k → OnGrid ((n : ℝ) * 2 ^ (E - 52 + k)) :=
    fun n hn k hk => onGrid_of_int_le n _ hn (by omega)
  have p1 : (2 : ℝ) ^ (E - 52 + -1) = g / 2 := by
    rw [zpow_add₀ two_ne_zero]; norm_num; ring
  have p0 : (2 : ℝ) ^ (E - 52 + 0) = g := by rw [add_zero]
  have p2 : (2 : ℝ) ^ (E - 52 + 1) = 2 * g := by
    rw [zpow_add₀ two_ne_zero]; norm_num; ring
  have k1 : (2 : ℝ) ^ (E - 1 - 52) = g / 2 := by rw [show E - 1 - 52 = E - 52 + -1 by ring, p1]
  have k2 : (2 : ℝ) ^ (E + 1 - 52) = 2 * g := by rw [show E + 1 - 52 = E - 52 + 1 by ring, p2]
  have kE1 : (2 : ℝ) ^ (E - 1) = 2 ^ 51 * g := by
    rw [show E - 1 = E - 52 + 51 by ring, zpow_add₀ two_ne_zero]; norm_num; ring
  have kE2 : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * g := by
    rw [show E + 1 = E - 52 + 53 by ring, zpow_add₀ two_ne_zero]; norm_num; ring
  have kE : (2 : ℝ) ^ E = 2 ^ 52 * g := by
    rw [show E = E - 52 + 52 by ring, zpow_add₀ two_ne_zero]; norm_num; ring
  -- free intervals: at scale `g/2` above `2^(E-1)`, `g` above `2^E`, `2g` above `2^(E+1)`
  have free_h : ∀ n : ℤ, ∀ x, OnGrid x → 2 ^ 51 * g ≤ x → n * (g / 2) < x → x < (n + 1) * (g / 2) →
      False := fun n x gx hx h0 h1 =>
    free_of (K := E - 1) (n := n) gx (by rw [kE1, abs_of_pos (lt_of_lt_of_le (mul_pos (by norm_num) hg0) hx)]; exact hx)
      (by rw [k1]; exact h0) (by rw [k1]; exact h1)
  have free_g : ∀ n : ℤ, ∀ x, OnGrid x → 2 ^ 52 * g ≤ x → n * g < x → x < (n + 1) * g → False :=
    fun n x gx hx h0 h1 =>
    free_of (K := E) (n := n) gx (by rw [kE, abs_of_pos (lt_of_lt_of_le (mul_pos (by norm_num) hg0) hx)]; exact hx)
      (by rw [← hgd]; exact h0) (by rw [← hgd]; exact h1)
  have free_2g : ∀ n : ℤ, ∀ x, OnGrid x → 2 ^ 53 * g ≤ x → n * (2 * g) < x →
      x < (n + 1) * (2 * g) → False := fun n x gx hx h0 h1 =>
    free_of (K := E + 1) (n := n) gx (by rw [kE2, abs_of_pos (lt_of_lt_of_le (mul_pos (by norm_num) hg0) hx)]; exact hx)
      (by rw [k2]; exact h0) (by rw [k2]; exact h1)
  have tri : ∀ y : ℝ, |y - v| ≤ |y - V| + D := fun y => by
    have := abs_sub_le y V v; linarith only [this]
  rcases lt_or_ge V (2 ^ 52 * g) with hI | hI
  · -- below `2^E`: `V` in `(2^E - g/2, 2^E)`, spacing `g/2`
    set a : ℝ := 2 ^ 52 * g - g / 2 with had
    have ga : OnGrid a := by
      have := gE (2 ^ 53 - 1) (by norm_num) (-1) le_rfl; rw [p1] at this
      convert this using 1; push_cast; ring
    have gb : OnGrid (a + g / 2) := by
      have := gE (2 ^ 53) (by norm_num) (-1) le_rfl; rw [p1] at this
      convert this using 1; push_cast; ring
    have hn : ((2 ^ 53 - 1 : ℤ) : ℝ) * (g / 2) = a := by push_cast; ring
    have free1 : ∀ x, OnGrid x → a < x → x < a + g / 2 → False := fun x gx h0 h1 =>
      free_h (2 ^ 53 - 1) x gx (by linarith only [had, hg0, h0, hg0]) (by rw [hn]; exact h0)
        (by push_cast; linarith only [had, hg0, h1])
    have hs : 2 * u * (g / 2) + 2 * η ≤ (g / 2) / 2 ^ 19 := by
      rw [hu]; linarith only [had, hg0, hgη, hg0]
    have hVa : a < V := by linarith only [had, hg0, hVv.1, hE0, hD]
    rcases hm with rfl | rfl
    · have free2 : ∀ x, OnGrid x → a + g / 2 < x → x < a + 2 * (g / 2) → False := fun x gx h0 h1 =>
        free_g (2 ^ 52) x gx (by linarith only [had, hg0, h0]) (by push_cast; linarith only [had, hg0, h0])
          (by push_cast; linarith only [had, hg0, h1, hg0])
      rcases fix_down hs ga gb free1 free2 hVa.le (by linarith only [had, hI]) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;>
        refine (tri _).trans ?_
      · rw [abs_of_nonpos (by linarith only [had, hg0, hVa])]; linarith only [had, hg0, h', hs, hD, hg0]
      · rw [abs_of_nonneg (by linarith only [had, hg0, hI])]; linarith only [had, hg0, h', hD, hg0]
    · rcases fix_up hs ga gb free1 hVa (by linarith only [had, hI]) with ⟨h, h'⟩ | ⟨gy, h1, h2, h'⟩
      · rw [h]; refine (tri _).trans ?_
        rw [abs_of_nonneg (by linarith only [had, hg0, hI])]; linarith only [had, hg0, h', hs, hD, hg0]
      · have hy : fixR .up V = a := by
          by_contra hne
          have hlt : fixR .up V < a := lt_of_le_of_ne h1 hne
          have hn2 : ((2 ^ 53 - 2 : ℤ) : ℝ) * (g / 2) < fixR .up V := by
            push_cast; linarith only [had, hg0, h2, hVa]
          exact free_h (2 ^ 53 - 2) _ gy (by linarith only [had, hg0, hn2, hg0]) hn2
            (by push_cast; linarith only [had, hg0, hlt])
        rw [hy]; refine (tri _).trans ?_
        rw [abs_of_nonpos (by linarith only [had, hg0, hVa])]; linarith only [had, hg0, h', hD, hg0]
  rcases lt_or_ge V (2 ^ 53 * g) with hII | hII
  · -- in `[2^E, 2^(E+1))`: spacing `g`
    set n := ⌊V / g⌋
    have hn0 : (n : ℝ) ≤ V / g := Int.floor_le _
    have hn1 : V / g < n + 1 := Int.lt_floor_add_one _
    have ha0 : (n : ℝ) * g ≤ V := by rwa [le_div_iff₀ hg0] at hn0
    have ha1 : V < (n + 1) * g := by rwa [div_lt_iff₀ hg0] at hn1
    have hnl : (2 : ℝ) ^ 52 ≤ n := by
      have : (2 : ℝ) ^ 52 < n + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt hI ha1) hg0.le
      have : (2 ^ 52 : ℤ) < n + 1 := by exact_mod_cast this
      exact_mod_cast (show (2 ^ 52 : ℤ) ≤ n by omega)
    have hnu : (n : ℝ) + 1 ≤ 2 ^ 53 := by
      have : (n : ℝ) < 2 ^ 53 := lt_of_mul_lt_mul_right (lt_of_le_of_lt ha0 hII) hg0.le
      have : n < (2 ^ 53 : ℤ) := by exact_mod_cast this
      exact_mod_cast (show n + 1 ≤ (2 ^ 53 : ℤ) by omega)
    have hnZ : |n| ≤ 2 ^ 53 := by
      have : (n : ℝ) ≤ 2 ^ 53 := by linarith only [hg0, hnu]
      have : n ≤ (2 ^ 53 : ℤ) := by exact_mod_cast this
      have : (2 ^ 52 : ℤ) ≤ n := by exact_mod_cast hnl
      rw [abs_le]; constructor <;> omega
    have hn1Z : |n + 1| ≤ 2 ^ 53 := by
      have : n + 1 ≤ (2 ^ 53 : ℤ) := by exact_mod_cast hnu
      have : (2 ^ 52 : ℤ) ≤ n := by exact_mod_cast hnl
      rw [abs_le]; constructor <;> omega
    set a : ℝ := n * g with had
    have ga : OnGrid a := by have := gE n hnZ 0 (by norm_num); rwa [p0] at this
    have gb : OnGrid (a + g) := by
      have := gE (n + 1) hn1Z 0 (by norm_num); rw [p0] at this
      convert this using 1; push_cast; ring
    have haT : 2 ^ 52 * g ≤ a := mul_le_mul_of_nonneg_right hnl hg0.le
    have free1 : ∀ x, OnGrid x → a < x → x < a + g → False := fun x gx h0 h1 =>
      free_g n x gx (by linarith only [had, hg0, h0, haT]) h0 (by linarith only [had, hg0, h1])
    have hs : 2 * u * g + 2 * η ≤ g / 2 ^ 19 := by
      rw [hu]; linarith only [had, hg0, hgη, hg0]
    rcases hm with rfl | rfl
    · have free2 : ∀ x, OnGrid x → a + g < x → x < a + 2 * g → False := fun x gx h0 h1 =>
        free_g (n + 1) x gx (by linarith only [had, hg0, h0, haT, hg0]) (by push_cast; linarith only [had, hg0, h0])
          (by push_cast; linarith only [had, hg0, h1])
      rcases fix_down hs ga gb free1 free2 ha0 (by linarith only [had, ha1]) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;>
        refine (tri _).trans ?_
      · rw [abs_of_nonpos (by linarith only [had, hg0, ha0])]; linarith only [had, hg0, h', hs, hD, hg0]
      · rw [abs_of_nonneg (by linarith only [had, hg0, ha1])]; linarith only [had, hg0, h', hD, hg0]
    · rcases eq_or_lt_of_le ha0 with hVa | hVa
      · rw [fixR_onGrid _ (hVa ▸ ga)]; exact le_trans hD (by linarith only [hg0])
      rcases fix_up hs ga gb free1 hVa (by linarith only [had, ha1]) with ⟨h, h'⟩ | ⟨gy, h1, h2, h'⟩
      · rw [h]; refine (tri _).trans ?_
        rw [abs_of_nonneg (by linarith only [had, hg0, ha1])]; linarith only [had, hg0, h', hs, hD, hg0]
      · rcases eq_or_lt_of_le h1 with hy | hlt
        · rw [hy]; refine (tri _).trans ?_
          rw [abs_of_nonpos (by linarith only [had, hg0, hVa])]; linarith only [had, hg0, h', hD, hg0]
        · -- below `a`: only at `a = 2^E`, one half-step below it
          rcases eq_or_lt_of_le haT with haT' | haT'
          · have hy : fixR .up V = a - g / 2 := by
              have l1 : ((2 ^ 53 - 2 : ℤ) : ℝ) * (g / 2) < fixR .up V := by
                push_cast; linarith only [had, hg0, h2, hVa, ha1, haT']
              rcases lt_trichotomy (fixR .up V) (a - g / 2) with c | c | c
              · exact (free_h (2 ^ 53 - 2) _ gy (by linarith only [had, hg0, l1, hg0]) l1
                  (by push_cast; linarith only [had, hg0, c, haT'])).elim
              · exact c
              · exact (free_h (2 ^ 53 - 1) _ gy (by linarith only [had, hg0, c, haT', hg0])
                  (by push_cast; linarith only [had, hg0, c, haT']) (by push_cast; linarith only [had, hg0, hlt, haT'])).elim
            rw [hy]
            have hVq : V ≤ a + g / 4 := by linarith only [had, hg0, h2, hy]
            -- `v` is within `g/4` of `2^E`
            have hDq : D ≤ g / 4 - g / 2 ^ 9 := by
              have hvq : v ≤ a + g / 4 + D := by linarith only [had, hg0, hVv.1, hVq]
              have := mul_le_mul_of_nonneg_left hvq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60)
              rw [← haT'] at this
              nlinarith only [had, hg0, hV, this, hD, hg0]
            rw [abs_of_neg (by linarith only [had, hg0, hE0, haT', hg0])]
            linarith only [had, hg0, hVv, hVq, hDq, hg0]
          · have hn2 : (2 ^ 52 : ℤ) < n := by
              have : (2 : ℝ) ^ 52 < n := lt_of_mul_lt_mul_right (by rw [← had]; exact haT') hg0.le
              exact_mod_cast this
            have hn2' : (2 : ℝ) ^ 52 + 1 ≤ n := by
              have : (2 ^ 52 + 1 : ℤ) ≤ n := by omega
              exact_mod_cast this
            have haT2 : 2 ^ 52 * g + g ≤ a := by
              rw [had]; nlinarith only [hn2', hg0]
            exact (free_g (n - 1) _ gy (by linarith only [had, hg0, h2, hVa, haT2])
              (by push_cast; linarith only [had, hg0, h2, hVa, ha1]) (by push_cast; linarith only [had, hg0, hlt])).elim
  · -- at or above `2^(E+1)`: `V < 2^(E+1) + g/2`, spacing `2g`
    set a : ℝ := 2 ^ 53 * g with had
    have ga : OnGrid a := by
      have := gE (2 ^ 52) (by norm_num) 1 (by norm_num); rw [p2] at this
      convert this using 1; push_cast; ring
    have gb : OnGrid (a + 2 * g) := by
      have := gE (2 ^ 52 + 1) (by norm_num) 1 (by norm_num); rw [p2] at this
      convert this using 1; push_cast; ring
    have hVb : V < a + g / 2 := by linarith only [had, hg0, hVv.2, hE1, hD]
    have free1 : ∀ x, OnGrid x → a < x → x < a + 2 * g → False := fun x gx h0 h1 =>
      free_2g (2 ^ 52) x gx (by linarith only [had, hg0, h0]) (by push_cast; linarith only [had, hg0, h0])
        (by push_cast; linarith only [had, hg0, h1])
    have hs : 2 * u * (2 * g) + 2 * η ≤ (2 * g) / 2 ^ 19 := by
      rw [hu]; linarith only [had, hg0, hgη, hg0]
    rcases hm with rfl | rfl
    · have free2 : ∀ x, OnGrid x → a + 2 * g < x → x < a + 2 * (2 * g) → False := fun x gx h0 h1 =>
        free_2g (2 ^ 52 + 1) x gx (by linarith only [had, hg0, h0, hg0]) (by push_cast; linarith only [had, hg0, h0])
          (by push_cast; linarith only [had, hg0, h1])
      rcases fix_down hs ga gb free1 free2 hII (by linarith only [had, hg0, hVb, hg0]) with ⟨h, -⟩ | ⟨-, h'⟩
      · rw [h, abs_of_nonneg (by linarith only [had, hg0, hE1])]; linarith only [had, hg0, hVv, hII, hD, hg0]
      · linarith only [had, hg0, h', hVb, hg0]
    · rcases eq_or_lt_of_le hII with hVa | hVa
      · rw [fixR_onGrid _ (hVa ▸ ga)]; exact le_trans hD (by linarith only [hg0])
      rcases fix_up hs ga gb free1 hVa (by linarith only [had, hg0, hVb, hg0]) with ⟨-, h'⟩ | ⟨gy, h1, h2, -⟩
      · linarith only [had, hg0, h', hVb, hs, hg0]
      · have l1 : ((2 ^ 53 - 1 : ℤ) : ℝ) * g ≤ fixR .up V := by
          by_contra c
          push Not at c
          exact free_g (2 ^ 53 - 2) _ gy (by linarith only [had, hg0, h2, hVa, hVb, hg0])
            (by push_cast; linarith only [had, hg0, h2, hVa, hVb]) (by push_cast at c ⊢; linarith only [had, hg0, c])
        push_cast at l1
        rw [abs_le]; constructor <;> linarith only [had, hg0, l1, h1, hE1, hVv, hII, hD, hg0]

/-- **The correction is faithful.** In round-down, round-up and toward zero, a real `V` within
`(2^-54 - 2^-60)·|v|` of `v`, `|v| ≥ 2^-1000`, gives `fixR m V` within one ulp of `v`. -/
theorem fixR_faithful {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {V v : ℝ}
    (hv : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v|) (hV : |V - v| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |v|) :
    |fixR m V - v| ≤ ulp v := by
  have hp : (0 : ℝ) < 2 ^ (-1000 : ℤ) := two_zpow_pos _
  rcases lt_or_gt_of_ne (show v ≠ 0 by rintro rfl; simp at hv; linarith) with hn | hpos
  · -- mirror: `-V` and `-v`, the mode with up and down exchanged
    rw [abs_of_neg hn] at hv hV
    have hV' : |-V - -v| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * -v := by
      rw [show -V - -v = -(V - v) by ring, abs_neg]; exact hV
    have hVn : 0 ≤ -V := by
      have := (abs_le.1 hV).2; nlinarith only [this, hn]
    have key : |fixR m.negate (-V) - -v| ≤ ulp (-v) := by
      rcases hm with rfl | rfl | rfl
      · exact fixR_pos (.inr rfl) hv hV'
      · exact fixR_pos (.inl rfl) hv hV'
      · show |fixR .towardZero (-V) - -v| ≤ _
        rw [fixR_tz hVn]; exact fixR_pos (.inl rfl) hv hV'
    rw [fixR_neg, ulp_neg', show -fixR m.negate.negate V - -v = -(fixR m.negate.negate V - v) by ring,
      abs_neg] at key
    have : m.negate.negate = m := by rcases hm with rfl | rfl | rfl <;> rfl
    rwa [this] at key
  · rw [abs_of_pos hpos] at hv hV
    have hVn : 0 ≤ V := by
      have := (abs_le.1 hV).1; nlinarith only [this, hpos]
    rcases hm with rfl | rfl | rfl
    · exact fixR_pos (.inl rfl) hv hV
    · exact fixR_pos (.inr rfl) hv hV
    · rw [fixR_tz hVn]; exact fixR_pos (.inl rfl) hv hV

end Mathri.F64
