/-
What a passing `Mathri.LaneGeo.bandsOK` says about each lane: it lies in a band `2^q ≤ |v| < 2^q'`
(as the enclosure `[lo, hi]` of `K0 + v` shows) and is separated from every multiple of
`2^(q-25)`, or it is listed.
-/
module

public import Mathri.F32.LaneSin

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

section Band

variable {W : Nat}

private theorem lane_mask_one (hW : 1 ≤ W) {n k : Nat} :
    lane W k (mask W n 1) = if k < n then 1 else 0 := by
  rw [lane_mask hW hW]; rfl

private theorem lane_geB_le (hW : 1 ≤ W) {G n row c : Nat} (k : Nat) : lane W k (geB W G n row c) ≤ 1 := by
  unfold geB
  rw [lane_land, lane_mask_one hW]
  split
  · exact Nat.and_le_right
  · simp

/-- A lane of `geB`: whether the lane reaches `c`. -/
private theorem lane_geB (hW : 1 ≤ W) {G n row c : Nat} {f : Nat → Nat} (hGW : G + 2 ≤ W)
    (hr : Row W n f row) (hf : ∀ k < n, f k < 2 ^ G) (hc : c ≤ 2 ^ G) {k : Nat} (hk : k < n) :
    lane W k (geB W G n row c) = if c ≤ f k then 1 else 0 := by
  have hG : 2 ^ G * 4 ≤ 2 ^ W := by
    rw [show 4 = 2 ^ 2 by rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hG0 := Nat.two_pow_pos G
  have hf' : ∀ j < n, f j + (2 ^ G - c) < 2 ^ W := fun j hj => by have := hf j hj; omega
  unfold geB
  rw [pow2_eq, lane_land, lane_mask_one hW, ite_pos' hk, Nat.and_one_is_mod]
  have hd : 2 ∣ 2 ^ (W - G) := by
    rw [show W - G = (W - G - 1) + 1 by omega, pow_succ]; exact Dvd.intro_left _ rfl
  rw [← Nat.mod_mod_of_dvd _ hd, lane_shiftRight_mod (by omega),
    lane_add_const (h := 2 ^ G - c) hW hr hf' (by omega) hk, Nat.shiftRight_eq_div_pow]
  have := hf k hk
  split
  · rename_i h
    have e : (f k + (2 ^ G - c)) / 2 ^ G = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [show 1 + 1 = 2 by rfl]; omega)
    rw [e]
  · rename_i h
    rw [Nat.div_eq_of_lt (by omega)]

/-- The band of a lane, by the enclosure `[lo, hi]` of `K0 + v`: `2^q ≤ |v| < 2^q'`. -/
def BandP (K0 q q' lo hi : Nat) : Prop :=
  (K0 + 2 ^ q ≤ lo ∧ hi < K0 + 2 ^ q') ∨ (hi < K0 + 1 - 2 ^ q ∧ K0 + 1 - 2 ^ q' ≤ lo)

instance (K0 q q' lo hi : Nat) : Decidable (BandP K0 q q' lo hi) := by
  unfold BandP; infer_instance

private theorem bit_lemma {a b c d : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) :
    (a &&& (1 ^^^ b)) ||| ((1 ^^^ c) &&& d) =
      if (a = 1 ∧ b = 0) ∨ (c = 0 ∧ d = 1) then 1 else 0 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> decide

private theorem bit_le {a b c d m : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (hm : m ≤ 1) :
    (a &&& (m ^^^ b)) ||| ((m ^^^ c) &&& d) ≤ 1 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    interval_cases m <;> decide

private theorem lane_bandB_le (hW : 1 ≤ W) {G n K0 lo hi q q' : Nat} (k : Nat) :
    lane W k (bandB W G n K0 lo hi q q') ≤ 1 := by
  unfold bandB
  rw [lane_lor, lane_land, lane_land, lane_xor, lane_xor, lane_mask_one hW]
  have h1 := lane_geB_le hW (G := G) (n := n) (row := lo) (c := K0 + pow2 q) k
  have h2 := lane_geB_le hW (G := G) (n := n) (row := hi) (c := K0 + pow2 q') k
  have h3 := lane_geB_le hW (G := G) (n := n) (row := hi) (c := K0 + 1 - pow2 q) k
  have h4 := lane_geB_le hW (G := G) (n := n) (row := lo) (c := K0 + 1 - pow2 q') k
  exact bit_le h1 h2 h3 h4 (by split <;> omega)

/-- A lane of `bandB`: whether the lane is in the band. -/
private theorem lane_bandB (hW : 1 ≤ W) {G n K0 lo hi q q' : Nat} {f g : Nat → Nat} (hGW : G + 2 ≤ W)
    (hlo : Row W n f lo) (hhi : Row W n g hi) (hf : ∀ k < n, f k < 2 ^ G)
    (hg : ∀ k < n, g k < 2 ^ G) (hq : q ≤ q') (hq' : K0 + 2 ^ q' ≤ 2 ^ G) {k : Nat} (hk : k < n) :
    lane W k (bandB W G n K0 lo hi q q') = if BandP K0 q q' (f k) (g k) then 1 else 0 := by
  have hqq : 2 ^ q ≤ 2 ^ q' := Nat.pow_le_pow_right (by decide) hq
  have hq0 := Nat.two_pow_pos q
  unfold bandB
  rw [lane_lor, lane_land, lane_land, lane_xor, lane_xor, lane_mask_one hW, ite_pos' hk, pow2_eq,
    pow2_eq, lane_geB hW hGW hlo hf (by omega) hk, lane_geB hW hGW hhi hg (by omega) hk,
    lane_geB hW hGW hhi hg (by omega) hk, lane_geB hW hGW hlo hf (by omega) hk]
  rw [bit_lemma (by split <;> omega) (by split <;> omega) (by split <;> omega) (by split <;> omega)]
  unfold BandP
  by_cases a : K0 + 2 ^ q ≤ f k <;> by_cases b : K0 + 2 ^ q' ≤ g k <;>
    by_cases c : K0 + 1 - 2 ^ q ≤ g k <;> by_cases d : K0 + 1 - 2 ^ q' ≤ f k <;>
    simp [a, b, c, d]

private theorem lane_wide (_hW : 1 ≤ W) {bb : Nat} (h : ∀ j, lane W j bb ≤ 1) (k : Nat) :
    lane W k (wide W bb) = lane W k bb * (2 ^ W - 1) := by
  unfold wide
  rw [pow2_eq]
  refine lane_mul _ (fun j => ?_) k
  have := h j
  have hp := Nat.one_le_two_pow (n := W)
  interval_cases (lane W j bb) <;> omega

/-- A lane of `flagsC` that is zero compares alike. -/
private theorem flagsC_lane (hW : 1 ≤ W) {s n lo hi mg c₁ c₂ : Nat} {f g m : Nat → Nat}
    (hs : s ≤ W) (hlo : Row W n f lo) (hhi : Row W n g hi) (hmg : Row W n m mg)
    (hc₁ : c₁ < 2 ^ W) (hc₂ : c₂ < 2 ^ W) (hm : ∀ k < n, m k ≤ c₁)
    (hf : ∀ k < n, f k + c₁ < 2 ^ W) (hg : ∀ k < n, g k + m k + c₂ < 2 ^ W) {k : Nat} (hk : k < n)
    (h0 : lane W k (flagsC W s n lo hi mg c₁ c₂) = 0) :
    (f k + c₁ - m k) / 2 ^ s = (g k + m k + c₂) / 2 ^ s := by
  have l1 : ∀ j, lane W j (lo + ones W n * c₁) = if j < n then f j + c₁ else 0 := by
    have := lane_add (w := W) (u := lo) (v := ones W n * c₁) (fun j => by
      rw [lane_row' hlo, lane_const hW hc₁]
      split
      · exact hf j ‹_›
      · simp only [Nat.zero_add]; omega)
    intro j; rw [this, lane_row' hlo, lane_const hW hc₁]; split <;> simp
  have l2 : ∀ j, lane W j (lo + ones W n * c₁ - mg) = if j < n then f j + c₁ - m j else 0 := by
    have := lane_sub (w := W) hW (u := lo + ones W n * c₁) (v := mg) (fun j => by
      rw [l1, lane_row' hmg]
      split
      · have := hm j ‹_›; omega
      · exact le_rfl)
    intro j; rw [this, l1, lane_row' hmg]; split <;> simp
  have l3 : ∀ j, lane W j (hi + mg) = if j < n then g j + m j else 0 := by
    have := lane_add (w := W) (u := hi) (v := mg) (fun j => by
      rw [lane_row' hhi, lane_row' hmg]
      split
      · have := hg j ‹_›; omega
      · simp)
    intro j; rw [this, lane_row' hhi, lane_row' hmg]; split <;> simp
  have l4 : ∀ j, lane W j (hi + mg + ones W n * c₂) = if j < n then g j + m j + c₂ else 0 := by
    have := lane_add (w := W) (u := hi + mg) (v := ones W n * c₂) (fun j => by
      rw [l3, lane_const hW hc₂]
      split
      · exact hg j ‹_›
      · simp)
    intro j; rw [this, l3, lane_const hW hc₂]; split <;> simp
  unfold flagsC at h0
  rw [lane_xor, lane_shr_mask hW hs, lane_shr_mask hW hs, ite_pos' hk, ite_pos' hk, l2, l4,
    ite_pos' hk, ite_pos' hk] at h0
  have := eq_of_xor_eq_zero h0
  simpa [Nat.shiftRight_eq_div_pow] using this

/-- What a lane in a band of `bandsOK` satisfies. -/
def BandOK (M K0 H q q' lo hi : Nat) : Prop :=
  26 ≤ q ∧ q < q' ∧ bandMg M H q' < 2 ^ (q - 25 - 1) ∧ BandP K0 q q' lo hi ∧
    (lo + (2 ^ (q - 25) - 1) - bandMg M H q') / 2 ^ (q - 25) =
      (hi + bandMg M H q' + 2 ^ (q - 25)) / 2 ^ (q - 25)

/-- **A passing `bandsOK`**: each lane `k < n` not listed lies in a band, separated. -/
theorem bandsOK_sound (hW : 1 ≤ W) {G K0 M H n lo hi : Nat} {f g : Nat → Nat} {ks : List Nat}
    (hGW : G + 2 ≤ W) (hlo : Row W n f lo) (hhi : Row W n g hi) (hf : ∀ k < n, f k < 2 ^ G)
    (hg : ∀ k < n, g k < 2 ^ G) (hK : ∀ q' : Nat, q' ≤ G - 3 → K0 + 2 ^ q' ≤ 2 ^ G)
    (hGW' : G + 4 ≤ W) :
    ∀ (qs : List Nat) (q' cov : Nat), q' ≤ G - 3 → (∀ j, lane W j cov ≤ 1) →
      (∀ k < n, k ∉ ks → lane W k cov = 1 → ∃ q q', q' ≤ G - 3 ∧ BandOK M K0 H q q' (f k) (g k)) →
      bandsOK W G K0 M H n lo hi ks q' cov qs = true →
      ∀ k < n, k ∉ ks → ∃ q q', q' ≤ G - 3 ∧ BandOK M K0 H q q' (f k) (g k)
  | [], q', cov, _, hc1, hcov, h, k, hk, hks => by
    simp only [bandsOK, Nat.beq_eq] at h
    have h0 := congrArg (lane W k) h
    rw [lane_land, lane_allow hW ks hk hks, lane_zero',
      lane_wide hW (fun j => by
        rw [lane_xor, lane_mask_one hW]
        have := hc1 j
        split <;> interval_cases (lane W j cov) <;> decide),
      lane_xor, lane_mask_one hW, ite_pos' hk] at h0
    refine hcov k hk hks ?_
    have := hc1 k
    have hp : 2 ≤ 2 ^ W := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW
    interval_cases hl : (lane W k cov)
    · rw [show (1 ^^^ 0 : Nat) = 1 from rfl, Nat.one_mul, Nat.and_self] at h0; omega
    · rfl
  | q :: qs, q', cov, hq', hc1, hcov, h, k, hk, hks => by
    simp only [bandsOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨hqq, h26⟩, hmg⟩, hfl⟩, hrest⟩ := h
    rw [pow2_eq] at hmg
    set s := q - 25
    set mg := bandMg M H q'
    refine bandsOK_sound hW hGW hlo hhi hf hg hK hGW' qs q (cov ||| bandB W G n K0 lo hi q q')
      (by omega) (fun j => ?_) (fun k hk hks h1 => ?_) hrest k hk hks
    · rw [lane_lor]
      have := hc1 j; have := lane_bandB_le hW (G := G) (n := n) (K0 := K0) (lo := lo) (hi := hi)
        (q := q) (q' := q') j
      interval_cases (lane W j cov) <;>
        interval_cases (lane W j (bandB W G n K0 lo hi q q')) <;> decide
    · rw [lane_lor] at h1
      have hb := lane_bandB hW hGW hlo hhi hf hg (le_of_lt hqq) (hK q' hq') hk
      by_cases hc : lane W k cov = 1
      · exact hcov k hk hks hc
      · have := hc1 k
        have hc0 : lane W k cov = 0 := by omega
        rw [hc0, Nat.zero_or] at h1
        rw [h1] at hb
        have hin : BandP K0 q q' (f k) (g k) := by
          by_contra hn; rw [ite_eq_right_iff.mpr (fun h => absurd h hn)] at hb; exact absurd hb (by decide)
        refine ⟨q, q', hq', h26, hqq, hmg, hin, ?_⟩
        -- the flags of the band vanish at lane `k`
        have h0 := congrArg (lane W k) hfl
        have hsW : s ≤ W := by omega
        have hp1 : 2 ^ s ≤ 2 ^ G := Nat.pow_le_pow_right (by decide) (by omega)
        have hG4 : 2 ^ G * 16 ≤ 2 ^ W := by
          rw [show 16 = 2 ^ 4 by rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hGW'
        have hs1 : 2 ^ (s - 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
        have hmgr : Row W n (fun _ => mg) (ones W n * mg) := row_const hW (by omega) n
        rw [lane_land, lane_land, lane_allow hW ks hk hks, lane_zero',
          lane_wide hW (fun j => lane_bandB_le hW j), h1, Nat.one_mul] at h0
        simp only [Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (lane_lt W k _), pow2_eq] at h0
        have := flagsC_lane hW hsW hlo hhi hmgr (c₁ := 2 ^ s - 1) (c₂ := 2 ^ s) (by omega) (by omega)
          (fun _ _ => by omega) (fun j hj => by have := hf j hj; omega)
          (fun j hj => by have := hg j hj; omega) hk h0
        exact this

end Band

end Mathri.LaneGeo
