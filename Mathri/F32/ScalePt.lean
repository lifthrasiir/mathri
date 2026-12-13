/-
What a passing `Mathri.LaneGeo.checkS` of points (`SCfg.pt`) says about real numbers: a checked lane
`V` has no binary32 number `x = n·2^e` within its margin (`far_of_lane`, `RegionS.far`), and an
excepted lane checked by `nearS` has exactly one, `N·2^(KB-23)` (`RegionS.near`).
-/
module

public import Mathri.F32.ScaleReal

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics.Packed
open Mathri.LaneGeo

/-- `SepPt`: no multiple of `2^s` in `[lo - mg, hi + mg]`. -/
private theorem sepPt_no_mult {s lo hi mg : ℕ} (h : SepPt s lo hi mg) {k : ℕ} (h1 : lo ≤ k * 2 ^ s + mg)
    (h2 : k * 2 ^ s ≤ hi + mg) : False := by
  obtain ⟨hm, he⟩ := h
  have hp := Nat.two_pow_pos s
  have a : k + 1 ≤ (hi + mg + 2 ^ s) / 2 ^ s := (Nat.le_div_iff_mul_le hp).2 (by rw [Nat.add_mul]; omega)
  have b : (lo + (2 ^ s - 1) - mg) / 2 ^ s < k + 1 :=
    (Nat.div_lt_iff_lt_mul hp).2 (by rw [Nat.add_mul]; omega)
  omega

/-- Lane units and real numbers: `2^s = 2^P·2^U / 2^(E-150)` for the grid `2^s` of binade `dd`. -/
private theorem gridS_scale {P E dd : ℕ} (hP : 26 ≤ P) :
    ((2 ^ gridS P E dd : ℕ) : ℝ) =
      2 ^ P * (2 ^ ulpE ((E : ℤ) - 151 + dd) / 2 ^ ((E : ℤ) - 150)) := by
  rw [← gridS_eq hP]
  push_cast
  rw [← zpow_natCast, ← zpow_natCast, mul_div_assoc', ← zpow_add₀ (by norm_num),
    ← zpow_sub₀ (by norm_num)]
  congr 1; ring

/-- A real multiple of the ulp, in lane units. -/
theorem lane_of_mult {P E dd k : ℕ} (hP : 26 ≤ P) {lo hi mg : ℕ} {V m : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)))
    (hhi : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) ≤ hi)
    (hmg : 2 ^ P * (m / 2 ^ ((E : ℤ) - 150)) ≤ mg)
    (hx : |(k : ℝ) * 2 ^ ulpE ((E : ℤ) - 151 + dd) - V| ≤ m) :
    lo ≤ k * 2 ^ gridS P E dd + mg ∧ k * 2 ^ gridS P E dd ≤ hi + mg := by
  have hD := two_zpow_pos' ((E : ℤ) - 150)
  have e : ((k * 2 ^ gridS P E dd : ℕ) : ℝ) =
      2 ^ P * ((k : ℝ) * 2 ^ ulpE ((E : ℤ) - 151 + dd) / 2 ^ ((E : ℤ) - 150)) := by
    rw [Nat.cast_mul, gridS_scale hP]; ring
  have hx' := abs_le.1 hx
  set z := (k : ℝ) * 2 ^ ulpE ((E : ℤ) - 151 + dd)
  have l : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) ≤ 2 ^ P * (z / 2 ^ ((E : ℤ) - 150)) +
      2 ^ P * (m / 2 ^ ((E : ℤ) - 150)) := by
    rw [← mul_add, ← add_div]; gcongr; linarith only [hx'.1]
  have u : 2 ^ P * (z / 2 ^ ((E : ℤ) - 150)) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) +
      2 ^ P * (m / 2 ^ ((E : ℤ) - 150)) := by
    rw [← mul_add, ← add_div]; gcongr; linarith only [hx'.2]
  constructor
  · have : (lo : ℝ) ≤ ((k * 2 ^ gridS P E dd + mg : ℕ) : ℝ) := by
      rw [Nat.cast_add, e]; linarith only [hlo, l, hmg]
    exact_mod_cast this
  · have : ((k * 2 ^ gridS P E dd : ℕ) : ℝ) ≤ ((hi + mg : ℕ) : ℝ) := by
      rw [Nat.cast_add, e]; linarith only [hhi, u, hmg]
    exact_mod_cast this

/-- `n·2^e ≥ 2^KB` with `n < 2^24` and `e ≥ -149` is a multiple of the ulp of the binade `2^KB`. -/
theorem mult_of_ge {n : ℕ} {e KB : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (h : (2 : ℝ) ^ KB ≤ n * 2 ^ e) :
    ∃ k : ℕ, (n : ℝ) * 2 ^ e = k * 2 ^ ulpE KB := by
  have hU : ulpE KB ≤ e := by
    unfold ulpE
    by_contra hc
    have hc' : e + 24 ≤ KB := by omega
    have : (n : ℝ) * 2 ^ e < 2 ^ KB := by
      calc (n : ℝ) * 2 ^ e < 2 ^ 24 * 2 ^ e := by
            gcongr; exact_mod_cast hn
        _ = 2 ^ (e + 24) := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
        _ ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) hc'
    linarith only [this, h]
  refine ⟨n * 2 ^ (e - ulpE KB).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

/-- **A checked lane of points has no binary32 number within its margin.** -/
theorem far_of_lane {P E lo hi mg : ℕ} (hok : LaneOK true P E lo hi mg) (hP : 26 ≤ P) {V m : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)))
    (hhi : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) ≤ hi)
    (hmg : 2 ^ P * (m / 2 ^ ((E : ℤ) - 150)) ≤ mg)
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24) (hx : |(n : ℝ) * 2 ^ e - V| ≤ m) : False := by
  have hlo1 : (2 : ℝ) ^ (P - 1) ≤ lo := by exact_mod_cast hok.lo_ge
  have hhi1 : (hi : ℝ) < 2 ^ (P + 2) := by exact_mod_cast hok.hi_lt
  set y := 2 ^ P * (V / 2 ^ ((E : ℤ) - 150))
  have go : ∀ dd : ℕ, (2 : ℝ) ^ (P + dd - 1) ≤ y → y < 2 ^ (P + dd) →
      SepPt (gridS P E dd) lo hi mg → False := fun dd h1 h2 hs => by
    obtain ⟨b1, b2⟩ := binade_of dd h1 h2 (by omega)
    set KB : ℤ := (E : ℤ) - 151 + dd
    have hx' := abs_le.1 hx
    have hm0 : 0 ≤ m := le_trans (abs_nonneg _) hx
    by_cases hge : (2 : ℝ) ^ KB ≤ n * 2 ^ e
    · obtain ⟨k, hk⟩ := mult_of_ge he hn hge
      rw [hk] at hx
      obtain ⟨l1, l2⟩ := lane_of_mult hP hlo hhi hmg hx
      exact sepPt_no_mult hs l1 l2
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · have : |((0 : ℕ) : ℝ) * 2 ^ ulpE KB - V| ≤ m := by simpa using hx
        obtain ⟨l1, l2⟩ := lane_of_mult hP hlo hhi hmg this
        exact sepPt_no_mult hs l1 l2
      -- `2^KB` lies between `x` and `V`
      have hKU : ulpE KB ≤ KB := by
        have h1 : (2 : ℝ) ^ e ≤ n * 2 ^ e := by
          calc (2 : ℝ) ^ e = 1 * 2 ^ e := (one_mul _).symm
            _ ≤ n * 2 ^ e := by gcongr; exact_mod_cast hn0
        have : (2 : ℝ) ^ e < 2 ^ KB := lt_of_le_of_lt h1 (not_le.1 hge)
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
        unfold ulpE; omega
      have e2 : (2 : ℝ) ^ KB = ((2 ^ (KB - ulpE KB).toNat : ℕ) : ℝ) * 2 ^ ulpE KB := by
        push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
      have : |((2 ^ (KB - ulpE KB).toNat : ℕ) : ℝ) * 2 ^ ulpE KB - V| ≤ m := by
        rw [← e2, abs_le]; constructor <;> linarith only [b1, hx'.1, not_le.1 hge, hm0]
      obtain ⟨l1, l2⟩ := lane_of_mult hP hlo hhi hmg this
      exact sepPt_no_mult hs l1 l2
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

/-- The real margin `m ≤ K/2^M·V` in lane units. -/
theorem margin_le {P M K E : ℕ} {hi : ℕ} {V m : ℝ} (hm : m ≤ K / 2 ^ M * V)
    (hhi : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) ≤ hi) :
    2 ^ P * (m / 2 ^ ((E : ℤ) - 150)) ≤ cl M hi K := by
  have hD := two_zpow_pos' ((E : ℤ) - 150)
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  calc 2 ^ P * (m / 2 ^ ((E : ℤ) - 150))
      ≤ 2 ^ P * (K / 2 ^ M * V / 2 ^ ((E : ℤ) - 150)) := by gcongr
    _ = (2 ^ P * (V / 2 ^ ((E : ℤ) - 150))) * K / 2 ^ M := by ring
    _ ≤ (hi : ℝ) * K / 2 ^ M := by gcongr
    _ ≤ _ := le_cl _ _ _

/-- **A lane of a passing check of points** `V = A·ρ^((b0+i)·2^L + j)·2^(E0-150)` has no binary32
number within `m ≤ K/2^M·V`. -/
private theorem scaled_far {C : SCfg} {cLo cHi : List ℕ} {aLo aHi E0 rLo rHi : ℕ}
    {exc : List (ℕ × ℕ)} {b0 nb : ℕ} (hchk : checkS C cLo cHi aLo aHi E0 rLo rHi exc b0 nb = true)
    (hpt : C.pt = true) {A ρ : ℝ} (hc : ConstEnc C.P cLo cHi aLo aHi rLo rHi A ρ) {i j : ℕ}
    (hi : i < nb) (hj : j < 2 ^ cLo.length) (hexc : j ∉ excAt exc (b0 + i)) {V m : ℝ}
    (hV : V = A * ρ ^ ((b0 + i) * 2 ^ cLo.length + j) * 2 ^ ((E0 : ℤ) - 150))
    (hm : m ≤ C.K / 2 ^ C.M * V)
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24) (hx : |(n : ℝ) * 2 ^ e - V| ≤ m) : False := by
  obtain ⟨hP, hlen⟩ := checkS_facts hchk
  have hok := checkS_sound hchk i hi j hj hexc
  rw [hpt] at hok
  obtain ⟨e1, e2⟩ := lane_enc hc hlen (b0 + i) hj (E0 := E0)
  rw [← hV] at e1 e2
  exact far_of_lane hok hP e1 e2 (margin_le hm e2) he hn hx

/-- **A lane of a region of points** has no binary32 number within its margin. -/
theorem RegionS.far {R : RegionS} (h : R.OK) (hpt : R.C.pt = true) {A ρ : ℝ}
    (hc : ConstEnc R.C.P R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi A ρ) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.cLo.length)
    (hexc : (J / 2 ^ R.cLo.length, J % 2 ^ R.cLo.length) ∉ R.exc) {V m : ℝ}
    (hV : V = A * ρ ^ J * 2 ^ ((R.E0 : ℤ) - 150)) (hm : m ≤ R.C.K / 2 ^ R.C.M * V)
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24) (hx : |(n : ℝ) * 2 ^ e - V| ≤ m) : False := by
  set L := R.cLo.length
  have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hcov := h.cover
  unfold RegionS.covers at hcov
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq] at hcov
  obtain ⟨p, hp, hp1, hp2⟩ := hcov _ hblk
  refine scaled_far (h.parts p hp) hpt hc (i := J / 2 ^ L - p.1) (j := J % 2 ^ L) (by omega)
    (Nat.mod_lt _ (Nat.two_pow_pos _))
    (by rw [Nat.add_sub_cancel' hp1, mem_excAt]; exact hexc) ?_ hm he hn hx
  rw [Nat.add_sub_cancel' hp1, Nat.div_add_mod']; exact hV

/-- **An excepted lane of a region of points**, checked by `nearS`: the only binary32 number
within its margin is `N·2^ulpE(KB)`, `KB = E - 151 + dd`, normal unless `E + dd < 25`, and then
`nearHit` holds. -/
theorem RegionS.near {R : RegionS} (hp : R.parts ≠ []) (h : R.OK) {A ρ : ℝ}
    (hc : ConstEnc R.C.P R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi A ρ) {J dd N E : ℕ}
    (hh : R.nearOK J dd N E = true) {V m : ℝ} (hV : V = A * ρ ^ J * 2 ^ ((R.E0 : ℤ) - 150))
    (hm : m ≤ R.C.K / 2 ^ R.C.M * V)
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24) (hx : |(n : ℝ) * 2 ^ e - V| ≤ m) :
    (n : ℝ) * 2 ^ e = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) ∧ N < 2 ^ 24 ∧
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) ∧ R.nearHit J dd N E = true := by
  obtain ⟨p, hpm⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨-, hlen⟩ := checkS_facts (h.parts p hpm)
  have hit : R.nearHit J dd N E = true ↔ _ := Iff.rfl
  unfold RegionS.nearHit Mathri.LaneGeo.nearHit at hit
  unfold RegionS.nearOK nearS at hh
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, pow2_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hE, hd2⟩, hP⟩, hlo⟩, hhi⟩, hN1⟩, hN2⟩, hk1⟩, hk2⟩ := hh
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hN1
  set L := R.cLo.length
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := lane_enc hc hlen (J / 2 ^ L) hj (E0 := R.E0)
  rw [Nat.div_add_mod', ← hV, hE] at e1 e2
  set lo := laneLo R.C.P R.cLo (chainS R.C.P R.rLo R.rHi (J / 2 ^ L) (R.aLo, R.aHi, R.E0)) (J % 2 ^ L)
  set hi := laneHi R.C.P R.cHi (chainS R.C.P R.rLo R.rHi (J / 2 ^ L) (R.aLo, R.aHi, R.E0)) (J % 2 ^ L)
  set mg := cl R.C.M hi R.C.K
  have hmg := margin_le (P := R.C.P) (E := E) hm e2
  set KB : ℤ := (E : ℤ) - 151 + dd
  set D : ℝ := 2 ^ ((E : ℤ) - 150)
  have hD : 0 < D := two_zpow_pos' _
  have hx' := abs_le.1 hx
  -- the binade of `x`
  have hb1 : (2 : ℝ) ^ KB ≤ n * 2 ^ e := by
    have l : (2 : ℝ) ^ (R.C.P + dd - 1) ≤ 2 ^ R.C.P * ((n * 2 ^ e) / D) := by
      have : ((2 ^ (R.C.P + dd - 1) + mg : ℕ) : ℝ) ≤ lo := by exact_mod_cast hlo
      push_cast at this
      have : 2 ^ R.C.P * (V / D) ≤ 2 ^ R.C.P * ((n * 2 ^ e) / D) + 2 ^ R.C.P * (m / D) := by
        rw [← mul_add, ← add_div]; gcongr; linarith only [hx'.1]
      linarith
    have hp1 : (2 : ℝ) ^ R.C.P * ((n * 2 ^ e) / D) < 2 ^ (R.C.P + dd) := by
      have : ((hi + mg : ℕ) : ℝ) < 2 ^ (R.C.P + dd) := by exact_mod_cast hhi
      push_cast at this
      have : 2 ^ R.C.P * ((n * 2 ^ e) / D) ≤ 2 ^ R.C.P * (V / D) + 2 ^ R.C.P * (m / D) := by
        rw [← mul_add, ← add_div]; gcongr; linarith only [hx'.2]
      linarith
    exact (binade_of dd l hp1 (by omega)).1
  obtain ⟨k, hk⟩ := mult_of_ge he hn hb1
  rw [hk] at hx ⊢
  obtain ⟨l1, l2⟩ := lane_of_mult hP e1 e2 hmg hx
  have hk' : k = N := by
    have a : (N - 1) * 2 ^ gridS R.C.P E dd < k * 2 ^ gridS R.C.P E dd := by omega
    have b : k * 2 ^ gridS R.C.P E dd < (N + 1) * 2 ^ gridS R.C.P E dd := by omega
    have a' := Nat.lt_of_mul_lt_mul_right a
    have b' := Nat.lt_of_mul_lt_mul_right b
    omega
  refine ⟨by rw [hk'], hN2, hN1, hit.2 ?_⟩
  simp only [Bool.and_eq_true, Nat.ble_eq, pow2_eq]
  rw [← hk']; exact ⟨l1, l2⟩
