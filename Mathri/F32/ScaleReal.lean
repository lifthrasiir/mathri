/-
What a passing `Mathri.LaneGeo.checkS` says about real numbers and binary32 rounding.

* `chainS_enc`, `lane_enc`: block `b`'s scalars and lanes enclose `2^P·A·ρ^J·2^E0 / 2^E_b`.
* `good_of_near`: if `V - b` and `V + b` are both within half an ulp of one multiple of the ulp of
  `V`'s binade, they round alike (also when they straddle a power of two).
* `good_of_lane`, `round_of_lane`: the same from a checked lane, with or without a margin.
* `scaled_good`, `scaled_round`: for a lane of a passing check or `hardS`, from enclosures of the
  constants.
-/
module

public import Mathri.F32.GeoReal
public import Mathri.F32.LaneScale

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics.Packed
open Mathri.LaneGeo

/-! ## Rounding in a binade -/

/-- The ulp of the binade `2^KB`, as an exponent. -/
def ulpE (KB : ℤ) : ℤ := max (KB - 23) (-149)

theorem roundAt_mul_ulp {z : ℝ} {KB : ℤ} (h2 : z < 2 ^ (KB + 2)) (h1 : (2 : ℝ) ^ KB ≤ z ∨ KB ≤ -126) :
    ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ ulpE KB := by
  unfold ulpE
  rcases le_or_gt KB (-126) with hK | hK
  · exact roundAt_mul_of_le z (by omega)
  · have h1 : (2 : ℝ) ^ KB ≤ z := h1.resolve_right (by omega)
    rw [max_eq_left (by omega)]
    exact roundAt_mul_of_binade (by omega) (by rwa [show KB - 23 + 23 = KB by ring])
      (by rwa [show KB - 23 + 25 = KB + 2 by ring])

theorem two_zpow_pos' (K : ℤ) : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K

/-- **Both ends round alike**: `V` in the binade `2^KB`, `b ≤ V/2^27`, and `V ± b` within less
than half of one ulp of one multiple `N` of it. -/
theorem good_of_near27 {V b : ℝ} {KB : ℤ} (hKB : -151 ≤ KB) (h1 : (2 : ℝ) ^ KB ≤ V)
    (h2 : V < 2 ^ (KB + 1)) (hb0 : 0 ≤ b) (hb : b ≤ V / 2 ^ 27) {N : ℕ}
    (hn : ∀ z, (z = V - b ∨ z = V + b) → |z - N * 2 ^ ulpE KB| < 2 ^ ulpE KB / 2) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := by
  have hV : 0 < V := lt_of_lt_of_le (two_zpow_pos' KB) h1
  have hp1 : (2 : ℝ) ^ (KB + 1) = 2 * 2 ^ KB := by rw [zpow_add_one₀ (by norm_num)]; ring
  have hp2 : (2 : ℝ) ^ (KB + 2) = 4 * 2 ^ KB := by
    rw [show KB + 2 = KB + 1 + 1 by ring, zpow_add_one₀ (by norm_num), hp1]; ring
  have hKp := two_zpow_pos' KB
  -- `b` is far below an ulp
  have hbu : 4 * b < 2 ^ (KB - 24) := by
    have e : (2 : ℝ) ^ (KB - 24) = 2 ^ KB / 2 ^ 24 := by
      rw [zpow_sub₀ (by norm_num)]; norm_num
    rw [e]
    have : b < 2 * 2 ^ KB / 2 ^ 27 := lt_of_le_of_lt hb (by rw [← hp1]; gcongr)
    have h27 : (2 : ℝ) ^ 27 = 2 ^ 24 * 8 := by norm_num
    rw [h27] at this
    have : b * (2 ^ 24 * 8) < 2 * 2 ^ KB := by rwa [lt_div_iff₀ (by positivity)] at this
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hulp : (2 : ℝ) ^ (KB - 24) ≤ 2 ^ ulpE KB := by
    apply zpow_le_zpow_right₀ (by norm_num); unfold ulpE; omega
  have h24 : (2 : ℝ) ^ (KB - 24) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hlow : (2 : ℝ) ^ (KB - 24) ≤ 2 ^ ulpE (KB - 1) := by
    apply zpow_le_zpow_right₀ (by norm_num); unfold ulpE; omega
  by_cases hsub : KB ≤ -126
  · -- one grid `2^-149` around `V`
    have hm : ∀ z, ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ ulpE KB := fun z => by
      unfold ulpE; exact roundAt_mul_of_le z (by omega)
    have hg : OnGrid (((N : ℤ) : ℝ) * 2 ^ ulpE KB) := by
      apply onGrid_of_int_le _ _ _ (by unfold ulpE; omega)
      have hz := (abs_lt.1 (hn _ (Or.inr rfl))).1
      set U := ulpE KB with hU
      have hpos : (0 : ℝ) < 2 ^ U := two_zpow_pos' _
      have hV2 : V < 2 ^ 24 * 2 ^ U := by
        have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (((24 : ℕ) : ℤ) + U) :=
          zpow_le_zpow_right₀ (by norm_num) (by rw [hU]; unfold ulpE; omega)
        rw [zpow_add₀ two_ne_zero ((24 : ℕ) : ℤ) U, zpow_natCast] at this
        exact lt_of_lt_of_le h2 this
      have hbs : 4 * b < 2 ^ U := by
        have : (2 : ℝ) ^ (KB - 24) ≤ 2 ^ U :=
          zpow_le_zpow_right₀ (by norm_num) (by rw [hU]; unfold ulpE; omega)
        linarith only [hbu, this, hb0]
      have : (N : ℝ) * 2 ^ U < (2 ^ 24 + 1) * 2 ^ U := by
        linarith only [hz, hV2, hbs, hpos]
      have h3 : (N : ℝ) < 2 ^ 24 + 1 := lt_of_mul_lt_mul_right this hpos.le
      have h4 : N < 2 ^ 24 + 1 := by exact_mod_cast h3
      rw [Int.abs_natCast]; omega
    rw [roundAt_eq_of_near (hm _) hg (by push_cast; exact hn _ (Or.inl rfl)),
      roundAt_eq_of_near (hm _) hg (by push_cast; exact hn _ (Or.inr rfl))]
  have hK : -125 ≤ KB := by omega
  by_cases hl : V - b < 2 ^ KB
  · -- both ends round to `2^KB`
    have e1 : Model.roundAt fmt (V - b) = 2 ^ KB := by
      apply roundAt_eq_pow (K := ulpE (KB - 1)) (by unfold ulpE; omega)
        (by unfold ulpE; omega)
      · apply roundAt_mul_ulp (by rw [show KB - 1 + 2 = KB + 1 by ring]; linarith only [h2, hb0])
        left
        have : (2 : ℝ) ^ (KB - 1) = 2 ^ KB / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
        rw [this]
        have : (2 : ℝ) ^ (KB - 24) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith only [h1, hbu, hb0, this]
      · rw [abs_lt]; constructor <;> linarith only [h1, hl, hbu, hlow, hb0]
    have e2 : Model.roundAt fmt (V + b) = 2 ^ KB := by
      apply roundAt_eq_pow (K := ulpE KB) (by unfold ulpE; omega) (by unfold ulpE; omega)
      · exact roundAt_mul_ulp (by linarith only [h2, hp1, hp2, hbu, hKp, hb0, h24])
          (Or.inl (by linarith only [h1, hb0]))
      · rw [abs_lt]; constructor <;> linarith only [h1, hl, hbu, hulp, hb0]
    rw [e1, e2]
  by_cases hu : 2 ^ (KB + 1) ≤ V + b
  · -- both ends round to `2^(KB+1)`
    have e1 : Model.roundAt fmt (V - b) = 2 ^ (KB + 1) := by
      apply roundAt_eq_pow (K := ulpE KB) (by unfold ulpE; omega) (by unfold ulpE; omega)
      · exact roundAt_mul_ulp (by linarith only [h2, hp1, hp2, hKp, hb0]) (Or.inl (not_lt.1 hl))
      · rw [abs_lt]; constructor <;> linarith only [h2, hu, hbu, hulp, hb0]
    have e2 : Model.roundAt fmt (V + b) = 2 ^ (KB + 1) := by
      apply roundAt_eq_pow (K := ulpE KB) (by unfold ulpE; omega) (by unfold ulpE; omega)
      · exact roundAt_mul_ulp (by linarith only [h2, hp1, hp2, hKp, hbu, h24, hb0])
          (Or.inl (by linarith only [h1, hb0]))
      · rw [abs_lt]; constructor <;> linarith only [h2, hu, hbu, hulp, hb0]
    rw [e1, e2]
  -- both ends in the binade
  have hm : ∀ z, (z = V - b ∨ z = V + b) → ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ ulpE KB := by
    intro z hz
    apply roundAt_mul_ulp
    · rcases hz with rfl | rfl <;> linarith only [hu, hp1, hp2, hKp, hb0]
    · left; rcases hz with rfl | rfl <;> linarith only [hl, hb0]
  have hg : OnGrid (((N : ℤ) : ℝ) * 2 ^ ulpE KB) := by
    apply onGrid_of_int_le _ _ _ (by unfold ulpE; omega)
    have hz := (abs_lt.1 (hn _ (Or.inr rfl))).1
    have hu' : ulpE KB = KB - 23 := by unfold ulpE; omega
    rw [hu'] at hz
    have e : (2 : ℝ) ^ (KB + 1) = 2 ^ 24 * 2 ^ (KB - 23) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    have hpos := two_zpow_pos' (KB - 23)
    have : (N : ℝ) * 2 ^ (KB - 23) < (2 ^ 24 + 1) * 2 ^ (KB - 23) := by
      rw [e] at hu; linarith only [hz, not_le.1 hu, hpos]
    have h3 : (N : ℝ) < 2 ^ 24 + 1 := lt_of_mul_lt_mul_right this hpos.le
    have h4 : N < 2 ^ 24 + 1 := by exact_mod_cast h3
    rw [Int.abs_natCast]; omega
  rw [roundAt_eq_of_near (hm _ (Or.inl rfl)) hg (by push_cast; exact hn _ (Or.inl rfl)),
    roundAt_eq_of_near (hm _ (Or.inr rfl)) hg (by push_cast; exact hn _ (Or.inr rfl))]

/-- **Both ends round alike**: `V` in the binade `2^KB`, `b ≤ V/2^30`, and `V ± b` within less
than half of one ulp of one multiple `N` of it. -/
theorem good_of_near {V b : ℝ} {KB : ℤ} (hKB : -151 ≤ KB) (h1 : (2 : ℝ) ^ KB ≤ V)
    (h2 : V < 2 ^ (KB + 1)) (hb0 : 0 ≤ b) (hb : b ≤ V / 2 ^ 30) {N : ℕ}
    (hn : ∀ z, (z = V - b ∨ z = V + b) → |z - N * 2 ^ ulpE KB| < 2 ^ ulpE KB / 2) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) :=
  good_of_near27 hKB h1 h2 hb0 (hb.trans (div_le_div_of_nonneg_left
    (le_trans (two_zpow_pos' KB).le h1) (by positivity) (by norm_num))) hn

/-! ## From a lane to the reals -/

theorem gridS_eq {P E dd : ℕ} (hP : 26 ≤ P) :
    ((gridS P E dd : ℕ) : ℤ) - P + E - 150 = ulpE ((E : ℤ) - 151 + dd) := by
  unfold gridS ulpE; omega

/-- The scaled form of `sep_near`: `V ± b` within half an ulp of one multiple of the ulp of
binade `E - 151 + dd`. -/
theorem near_of_sep {P E dd lo hi mg : ℕ} (hP : 26 ≤ P) (hdd : 1 ≤ gridS P E dd)
    (h : Sep (gridS P E dd) lo hi mg) {V b : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)))
    (hhi : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) ≤ hi)
    (hb0 : 0 ≤ b) (hbm : 2 ^ P * (b / 2 ^ ((E : ℤ) - 150)) ≤ mg) :
    ∀ z, (z = V - b ∨ z = V + b) →
      |z - sepN (gridS P E dd) hi mg * 2 ^ ulpE ((E : ℤ) - 151 + dd)| <
        2 ^ ulpE ((E : ℤ) - 151 + dd) / 2 := by
  intro z hz
  set D : ℝ := 2 ^ ((E : ℤ) - 150) with hD
  have hD0 : 0 < D := two_zpow_pos' _
  have := sep_near h hdd (y := V / D) (b := b / D) hlo hhi (div_nonneg hb0 hD0.le) hbm
    (z := z / D) (by rcases hz with rfl | rfl <;> [left; right] <;> ring)
  set S : ℤ := (gridS P E dd : ℤ) - P
  have hU : ulpE ((E : ℤ) - 151 + dd) = S + (E - 150) := by rw [← gridS_eq hP]; ring
  rw [hU, zpow_add₀ (by norm_num), ← hD]
  have e : z - (sepN (gridS P E dd) hi mg : ℝ) * (2 ^ S * D) =
      (z / D - sepN (gridS P E dd) hi mg * 2 ^ S) * D := by
    field_simp
  rw [e, abs_mul, abs_of_pos hD0]
  calc _ < 2 ^ S / 2 * D := by gcongr
    _ = _ := by ring

theorem gridS_pos {P E dd : ℕ} (hP : 26 ≤ P) : 1 ≤ gridS P E dd := by unfold gridS; omega

theorem binade_of {P E : ℕ} {V : ℝ} (dd : ℕ)
    (h1 : (2 : ℝ) ^ (P + dd - 1) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)))
    (h2 : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) < 2 ^ (P + dd)) (hP1 : 1 ≤ P) :
    (2 : ℝ) ^ ((E : ℤ) - 151 + dd) ≤ V ∧ V < 2 ^ ((E : ℤ) - 151 + dd + 1) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have e1 : (2 : ℝ) ^ (P + dd - 1) = 2 ^ P * 2 ^ ((dd : ℤ) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  have e2 : (2 : ℝ) ^ (P + dd) = 2 ^ P * 2 ^ (dd : ℤ) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1
  rw [e1] at h1; rw [e2] at h2
  have h1' := le_of_mul_le_mul_left h1 hP
  have h2' := lt_of_mul_lt_mul_left h2 hP.le
  have hE := two_zpow_pos' ((E : ℤ) - 150)
  rw [le_div_iff₀ hE, ← zpow_add₀ (by norm_num)] at h1'
  rw [div_lt_iff₀ hE, ← zpow_add₀ (by norm_num)] at h2'
  constructor
  · calc _ = (2 : ℝ) ^ ((dd : ℤ) - 1 + ((E : ℤ) - 150)) := by congr 1; ring
      _ ≤ V := h1'
  · calc V < _ := h2'
      _ = _ := by congr 1; ring

/-- **A checked lane decides its input**: `V` with a margin `b`. -/
theorem good_of_lane27 {P E lo hi mg : ℕ} (hok : LaneOK false P E lo hi mg) (hP : 26 ≤ P) {V b : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)))
    (hhi : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) ≤ hi)
    (hb0 : 0 ≤ b) (hbm : 2 ^ P * (b / 2 ^ ((E : ℤ) - 150)) ≤ mg) (hbV : b ≤ V / 2 ^ 27) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := by
  have hlo1 : (2 : ℝ) ^ (P - 1) ≤ lo := by exact_mod_cast hok.lo_ge
  have hhi1 : (hi : ℝ) < 2 ^ (P + 2) := by exact_mod_cast hok.hi_lt
  set y := 2 ^ P * (V / 2 ^ ((E : ℤ) - 150))
  have go : ∀ dd : ℕ, (2 : ℝ) ^ (P + dd - 1) ≤ y → y < 2 ^ (P + dd) →
      Sep (gridS P E dd) lo hi mg →
      Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := fun dd h1 h2 hs => by
    obtain ⟨b1, b2⟩ := binade_of dd h1 h2 (by omega)
    exact good_of_near27 (by omega) b1 b2 hb0 hbV
      (near_of_sep hP (gridS_pos hP) hs hlo hhi hb0 hbm)
  have hly : (2 : ℝ) ^ (P - 1) ≤ y := hlo1.trans hlo
  have hyh : y < 2 ^ (P + 2) := lt_of_le_of_lt hhi hhi1
  rcases lt_or_ge y (2 ^ P) with h | h
  · refine go 0 (by simpa using hly) (by simpa using h) (hok.sep0 ?_)
    have : (lo : ℝ) < 2 ^ P := lt_of_le_of_lt hlo h
    exact_mod_cast this
  rcases lt_or_ge y (2 ^ (P + 1)) with h' | h'
  · refine go 1 (by simpa using h) h' (hok.sep1 ?_)
    have : (lo : ℝ) < 2 ^ (P + 1) := lt_of_le_of_lt hlo h'
    exact_mod_cast this
  · refine go 2 (by rwa [show P + 2 - 1 = P + 1 by omega]) hyh (hok.sep2 ?_)
    have : (2 : ℝ) ^ (P + 1) ≤ hi := h'.trans hhi
    exact_mod_cast this

/-- **A checked lane decides its input**: `V` with a margin `b`. -/
theorem good_of_lane {P E lo hi mg : ℕ} (hok : LaneOK false P E lo hi mg) (hP : 26 ≤ P) {V b : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)))
    (hhi : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) ≤ hi)
    (hb0 : 0 ≤ b) (hbm : 2 ^ P * (b / 2 ^ ((E : ℤ) - 150)) ≤ mg) (hbV : b ≤ V / 2 ^ 30) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := by
  refine good_of_lane27 hok hP hlo hhi hb0 hbm (hbV.trans ?_)
  have hV : 0 ≤ V := by
    by_contra hc
    have : V / 2 ^ 30 < 0 := div_neg_of_neg_of_pos (not_le.1 hc) (by positivity)
    linarith only [this, hb0, hbV]
  exact div_le_div_of_nonneg_left hV (by positivity) (by norm_num)

/-! ## Enclosures of the scalars and lanes -/

/-- The block scalars enclose `2^P·T·R^b / 2^(E_b - 150)`. -/
private theorem chainS_enc {P rLo rHi : ℕ} {R : ℝ} (hR : 0 ≤ R) (hrl : (rLo : ℝ) ≤ 2 ^ P * R)
    (hrh : 2 ^ P * R ≤ (rHi : ℝ)) :
    ∀ (b : ℕ) (st : ℕ × ℕ × ℕ) (T : ℝ), 0 ≤ T →
      (st.1 : ℝ) ≤ 2 ^ P * (T / 2 ^ ((st.2.2 : ℤ) - 150)) →
      2 ^ P * (T / 2 ^ ((st.2.2 : ℤ) - 150)) ≤ (st.2.1 : ℝ) →
      ((chainS P rLo rHi b st).1 : ℝ) ≤
          2 ^ P * (T * R ^ b / 2 ^ (((chainS P rLo rHi b st).2.2 : ℤ) - 150)) ∧
        2 ^ P * (T * R ^ b / 2 ^ (((chainS P rLo rHi b st).2.2 : ℤ) - 150)) ≤
          ((chainS P rLo rHi b st).2.1 : ℝ)
  | 0, st, T, _, h1, h2 => by simpa [chainS] using ⟨h1, h2⟩
  | b + 1, st, T, hT, h1, h2 => by
    rw [chainS_succ]
    have hD := two_zpow_pos' ((st.2.2 : ℤ) - 150)
    have hX : 0 ≤ T / 2 ^ ((st.2.2 : ℤ) - 150) := div_nonneg hT hD.le
    have l := fl_le_mul hX h1 hrl
    have u := mul_le_cl hR h2 hrh
    have e : T / 2 ^ ((st.2.2 : ℤ) - 150) * R = T * R / 2 ^ ((st.2.2 : ℤ) - 150) := by ring
    rw [e] at l u
    have IH := chainS_enc hR hrl hrh b (stepS P rLo rHi st) (T * R) (mul_nonneg hT hR)
    rw [show T * R ^ (b + 1) = T * R * R ^ b by ring]
    apply IH
    · unfold stepS; split
      · simp only
        have e2 : (2 : ℝ) ^ (((st.2.2 + 1 : ℕ) : ℤ) - 150) = 2 * 2 ^ ((st.2.2 : ℤ) - 150) := by
          rw [show ((st.2.2 + 1 : ℕ) : ℤ) - 150 = (st.2.2 : ℤ) - 150 + 1 by push_cast; ring,
            zpow_add_one₀ (by norm_num)]; ring
        rw [e2]
        have : ((fl P st.1 rLo / 2 : ℕ) : ℝ) ≤ (fl P st.1 rLo : ℝ) / 2 := Nat.cast_div_le
        calc _ ≤ (fl P st.1 rLo : ℝ) / 2 := this
          _ ≤ 2 ^ P * (T * R / 2 ^ ((st.2.2 : ℤ) - 150)) / 2 := by gcongr
          _ = _ := by field_simp
      · exact l
    · unfold stepS; split
      · simp only
        have e2 : (2 : ℝ) ^ (((st.2.2 + 1 : ℕ) : ℤ) - 150) = 2 * 2 ^ ((st.2.2 : ℤ) - 150) := by
          rw [show ((st.2.2 + 1 : ℕ) : ℤ) - 150 = (st.2.2 : ℤ) - 150 + 1 by push_cast; ring,
            zpow_add_one₀ (by norm_num)]; ring
        rw [e2]
        have : (cl P st.2.1 rHi : ℝ) / 2 ≤ (((cl P st.2.1 rHi + 1) / 2 : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by norm_num)]
          have : cl P st.2.1 rHi ≤ (cl P st.2.1 rHi + 1) / 2 * 2 := by omega
          exact_mod_cast this
        calc 2 ^ P * (T * R / (2 * 2 ^ ((st.2.2 : ℤ) - 150)))
            = 2 ^ P * (T * R / 2 ^ ((st.2.2 : ℤ) - 150)) / 2 := by field_simp
          _ ≤ (cl P st.2.1 rHi : ℝ) / 2 := by gcongr
          _ ≤ _ := this
      · exact u

/-- What a region's constants must enclose. -/
structure ConstEnc (P : ℕ) (cLo cHi : List ℕ) (aLo aHi rLo rHi : ℕ) (A ρ : ℝ) : Prop where
  ρ0 : 0 ≤ ρ
  A0 : 0 ≤ A
  cl : ∀ i (h : i < cLo.length), (cLo[i] : ℝ) ≤ 2 ^ P * ρ ^ 2 ^ i
  ch : ∀ i (h : i < cHi.length), 2 ^ P * ρ ^ 2 ^ i ≤ (cHi[i] : ℝ)
  al : (aLo : ℝ) ≤ 2 ^ P * A
  ah : 2 ^ P * A ≤ (aHi : ℝ)
  rl : (rLo : ℝ) ≤ 2 ^ P * ρ ^ 2 ^ cLo.length
  rh : 2 ^ P * ρ ^ 2 ^ cLo.length ≤ (rHi : ℝ)

/-- The lanes of block `b` enclose `2^P·V / 2^(E_b - 150)`, `V = A·ρ^(b·2^L + j)·2^(E0-150)`. -/
theorem lane_enc {P : ℕ} {cLo cHi : List ℕ} {aLo aHi rLo rHi E0 : ℕ} {A ρ : ℝ}
    (hc : ConstEnc P cLo cHi aLo aHi rLo rHi A ρ) (hlen : cLo.length = cHi.length) (b : ℕ)
    {j : ℕ} (hj : j < 2 ^ cLo.length) :
    (laneLo P cLo (chainS P rLo rHi b (aLo, aHi, E0)) j : ℝ) ≤
        2 ^ P * (A * ρ ^ (b * 2 ^ cLo.length + j) * 2 ^ ((E0 : ℤ) - 150) /
          2 ^ (((chainS P rLo rHi b (aLo, aHi, E0)).2.2 : ℤ) - 150)) ∧
      2 ^ P * (A * ρ ^ (b * 2 ^ cLo.length + j) * 2 ^ ((E0 : ℤ) - 150) /
          2 ^ (((chainS P rLo rHi b (aLo, aHi, E0)).2.2 : ℤ) - 150)) ≤
        (laneHi P cHi (chainS P rLo rHi b (aLo, aHi, E0)) j : ℝ) := by
  have hD0 := two_zpow_pos' ((E0 : ℤ) - 150)
  have hT : 0 ≤ A * 2 ^ ((E0 : ℤ) - 150) := mul_nonneg hc.A0 hD0.le
  have hR : 0 ≤ ρ ^ 2 ^ cLo.length := pow_nonneg hc.ρ0 _
  have e0 : A * 2 ^ ((E0 : ℤ) - 150) / 2 ^ (((aLo, aHi, E0).2.2 : ℕ) - 150 : ℤ) = A := by
    simp only; field_simp
  obtain ⟨c1, c2⟩ := chainS_enc hR hc.rl hc.rh b (aLo, aHi, E0) _ hT
    (by rw [e0]; exact hc.al) (by rw [e0]; exact hc.ah)
  set st := chainS P rLo rHi b (aLo, aHi, E0)
  have hD := two_zpow_pos' ((st.2.2 : ℤ) - 150)
  set Y := A * 2 ^ ((E0 : ℤ) - 150) * (ρ ^ 2 ^ cLo.length) ^ b / 2 ^ ((st.2.2 : ℤ) - 150)
  have hY : 0 ≤ Y := by positivity
  have hP : (2 : ℝ) ^ P = ((pow2 P : ℕ) : ℝ) := by rw [pow2_eq]; push_cast; ring
  have e : A * ρ ^ (b * 2 ^ cLo.length + j) * 2 ^ ((E0 : ℤ) - 150) /
      2 ^ ((st.2.2 : ℤ) - 150) = 1 * ρ ^ j * Y := by
    simp only [Y]; rw [pow_add, Nat.mul_comm b, pow_mul]; ring
  rw [e]
  constructor
  · have g := geo_le P cLo ρ 1 (pow2 P) j hc.ρ0 zero_le_one (by rw [hP, mul_one]) hc.cl hj
    exact fl_le_mul (by simpa using pow_nonneg hc.ρ0 j) g c1
  · have g := le_geo P cHi ρ 1 (pow2 P) j hc.ρ0 zero_le_one (by rw [hP, mul_one]) hc.ch
      (hlen ▸ hj)
    exact mul_le_cl hY g c2

theorem checkS_facts {C : SCfg} {cLo cHi : List ℕ} {aLo aHi E0 rLo rHi : ℕ}
    {exc : List (ℕ × ℕ)} {b0 nb : ℕ} (h : checkS C cLo cHi aLo aHi E0 rLo rHi exc b0 nb = true) :
    26 ≤ C.P ∧ cLo.length = cHi.length := by
  simp only [checkS, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hlen⟩, -⟩, hP⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨hP, Nat.eq_of_beq_eq_true hlen⟩

/-- **A lane of a passing check decides its input** `V = A·ρ^((b0+i)·2^L + j)·2^(E0-150)`, for
any margin `b ≤ K/2^M·V` with `b ≤ V/2^30`. -/
private theorem scaled_good {C : SCfg} {cLo cHi : List ℕ} {aLo aHi E0 rLo rHi : ℕ}
    {exc : List (ℕ × ℕ)} {b0 nb : ℕ} (hchk : checkS C cLo cHi aLo aHi E0 rLo rHi exc b0 nb = true)
    (hpt : C.pt = false) {A ρ : ℝ} (hc : ConstEnc C.P cLo cHi aLo aHi rLo rHi A ρ) {i j : ℕ}
    (hi : i < nb) (hj : j < 2 ^ cLo.length) (hexc : j ∉ excAt exc (b0 + i)) {V b : ℝ}
    (hV : V = A * ρ ^ ((b0 + i) * 2 ^ cLo.length + j) * 2 ^ ((E0 : ℤ) - 150)) (hb0 : 0 ≤ b)
    (hbK : b ≤ C.K / 2 ^ C.M * V) (hbV : b ≤ V / 2 ^ 30) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := by
  obtain ⟨hP, hlen⟩ := checkS_facts hchk
  have hok := checkS_sound hchk i hi j hj hexc
  rw [hpt] at hok
  obtain ⟨e1, e2⟩ := lane_enc hc hlen (b0 + i) hj (E0 := E0)
  rw [← hV] at e1 e2
  set st := chainS C.P rLo rHi (b0 + i) (aLo, aHi, E0)
  refine good_of_lane hok hP e1 e2 hb0 ?_ hbV
  have hD := two_zpow_pos' ((st.2.2 : ℤ) - 150)
  have hM : (0 : ℝ) < 2 ^ C.M := by positivity
  calc 2 ^ C.P * (b / 2 ^ ((st.2.2 : ℤ) - 150))
      ≤ 2 ^ C.P * (C.K / 2 ^ C.M * V / 2 ^ ((st.2.2 : ℤ) - 150)) := by gcongr
    _ = (2 ^ C.P * (V / 2 ^ ((st.2.2 : ℤ) - 150))) * C.K / 2 ^ C.M := by ring
    _ ≤ (laneHi C.P cHi st j : ℝ) * C.K / 2 ^ C.M := by gcongr
    _ ≤ _ := le_cl _ _ _

/-- **A hard case**, from its lane checked with no margin: `RN(V) = N·2^ulp`. -/
private theorem scaled_round {P L : ℕ} {cLo cHi : List ℕ} {aLo aHi E0 rLo rHi J dd N E : ℕ}
    (hh : hardS P L cLo cHi aLo aHi E0 rLo rHi J dd N E = true) (hP : 26 ≤ P)
    (hL : L = cLo.length) (hlen : cLo.length = cHi.length) {A ρ : ℝ}
    (hc : ConstEnc P cLo cHi aLo aHi rLo rHi A ρ) {V : ℝ}
    (hV : V = A * ρ ^ J * 2 ^ ((E0 : ℤ) - 150)) :
    Model.roundAt fmt V = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) := by
  subst hL
  simp only [hardS, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq, beq_iff_eq,
    Nat.beq_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨hE, hd1⟩, hd2⟩, hlo⟩, hhi⟩, hsep⟩, hN⟩ := hh
  have hj : J % 2 ^ cLo.length < 2 ^ cLo.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := lane_enc hc hlen (J / 2 ^ cLo.length) hj (E0 := E0)
  rw [Nat.div_add_mod', ← hV, hE] at e1 e2
  set lo := laneLo P cLo (chainS P rLo rHi (J / 2 ^ cLo.length) (aLo, aHi, E0)) (J % 2 ^ cLo.length)
  set hi := laneHi P cHi (chainS P rLo rHi (J / 2 ^ cLo.length) (aLo, aHi, E0)) (J % 2 ^ cLo.length)
  rw [pow2_eq] at hlo hhi
  have h1 : (2 : ℝ) ^ (P + dd - 1) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) :=
    le_trans (by exact_mod_cast hlo) e1
  have h2 : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) < 2 ^ (P + dd) :=
    lt_of_le_of_lt e2 (by exact_mod_cast hhi)
  obtain ⟨b1, b2⟩ := binade_of dd h1 h2 (by omega)
  have hn := near_of_sep hP (gridS_pos hP) hsep e1 e2 le_rfl (by simp) V (Or.inl (by ring))
  rw [hN] at hn
  set KB : ℤ := (E : ℤ) - 151 + dd
  set U := ulpE KB with hU
  have hmul := roundAt_mul_ulp (z := V) (KB := KB)
    (by have := two_zpow_pos' KB
        have e1 : (2 : ℝ) ^ (KB + 1) = 2 * 2 ^ KB := by rw [zpow_add_one₀ (by norm_num)]; ring
        have e2 : (2 : ℝ) ^ (KB + 2) = 4 * 2 ^ KB := by
          rw [show KB + 2 = KB + 1 + 1 by ring, zpow_add_one₀ (by norm_num), e1]; ring
        rw [e2]; rw [e1] at b2; linarith only [b2, this])
    (Or.inl b1)
  have hpos := two_zpow_pos' U
  have hg : OnGrid (((N : ℤ) : ℝ) * 2 ^ U) := by
    apply onGrid_of_int_le _ _ _ (by rw [hU]; unfold ulpE; omega)
    have hz := (abs_lt.1 hn).1
    have hV2 : V < 2 ^ 24 * 2 ^ U := by
      have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (((24 : ℕ) : ℤ) + U) :=
        zpow_le_zpow_right₀ (by norm_num) (by rw [hU]; unfold ulpE; omega)
      rw [zpow_add₀ two_ne_zero ((24 : ℕ) : ℤ) U, zpow_natCast] at this
      exact lt_of_lt_of_le b2 this
    have : (N : ℝ) * 2 ^ U < (2 ^ 24 + 1) * 2 ^ U := by linarith only [hz, hV2, hpos]
    have h3 : (N : ℝ) < 2 ^ 24 + 1 := lt_of_mul_lt_mul_right this hpos.le
    have h4 : N < 2 ^ 24 + 1 := by exact_mod_cast h3
    rw [Int.abs_natCast]; omega
  have := roundAt_eq_of_near hmul hg (by push_cast; simpa using hn)
  simpa using this

/-- **A lane of a region decides its input** `V = A·ρ^J·2^(E0-150)`. -/
theorem RegionS.good {R : RegionS} (h : R.OK) (hpt : R.C.pt = false) {A ρ : ℝ}
    (hc : ConstEnc R.C.P R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi A ρ) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.cLo.length)
    (hexc : (J / 2 ^ R.cLo.length, J % 2 ^ R.cLo.length) ∉ R.exc) {V b : ℝ}
    (hV : V = A * ρ ^ J * 2 ^ ((R.E0 : ℤ) - 150)) (hb0 : 0 ≤ b)
    (hbK : b ≤ R.C.K / 2 ^ R.C.M * V) (hbV : b ≤ V / 2 ^ 30) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := by
  set L := R.cLo.length
  have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hcov := h.cover
  unfold RegionS.covers at hcov
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq] at hcov
  obtain ⟨p, hp, hp1, hp2⟩ := hcov _ hblk
  refine scaled_good (h.parts p hp) hpt hc (i := J / 2 ^ L - p.1) (j := J % 2 ^ L) (by omega)
    (Nat.mod_lt _ (Nat.two_pow_pos _))
    (by rw [Nat.add_sub_cancel' hp1, mem_excAt]; exact hexc) ?_ hb0 hbK hbV
  rw [Nat.add_sub_cancel' hp1, Nat.div_add_mod']; exact hV

/-- **A hard case of a region**, from its lane checked with no margin. -/
theorem RegionS.round {R : RegionS} (h : R.OK) (hp : R.parts ≠ []) {A ρ : ℝ}
    (hc : ConstEnc R.C.P R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi A ρ) {J dd N E : ℕ}
    (hh : R.hardOK J dd N E = true) {V : ℝ} (hV : V = A * ρ ^ J * 2 ^ ((R.E0 : ℤ) - 150)) :
    Model.roundAt fmt V = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) := by
  obtain ⟨p, hpm⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨hP, hlen⟩ := checkS_facts (h.parts p hpm)
  exact scaled_round hh hP rfl hlen hc hV

end Mathri.F32
