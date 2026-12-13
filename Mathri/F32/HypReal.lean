/-
What a passing `Mathri.LaneGeo.checkH` says about real numbers and binary32 rounding.

* `chainH_enc`, `laneH_enc`: block `b`'s scalars and lanes enclose `2^P·V / 2^(E_b - 150)`, with
  `V = (A·ρ^n ± B·τ^n)·2^(E0-150)`.
* `RegionH.good`: a lane of a region decides its input, with a margin below the check's.
-/
module

public import Mathri.F32.ScaleReal
public import Mathri.F32.LaneHyp

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics.Packed
open Mathri.LaneGeo

/-- `A·ρ^n + B·τ^n` (`sg`) or `A·ρ^n - B·τ^n`. -/
def hval (sg : Bool) (A B ρ τ : ℝ) (n : ℕ) : ℝ :=
  if sg then A * ρ ^ n + B * τ ^ n else A * ρ ^ n - B * τ ^ n

/-- `lo, hi` enclose `2^P·T / 2^(E-150)`. -/
def Enc (P : ℕ) (lo hi E : ℕ) (T : ℝ) : Prop :=
  (lo : ℝ) ≤ 2 ^ P * (T / 2 ^ ((E : ℤ) - 150)) ∧ 2 ^ P * (T / 2 ^ ((E : ℤ) - 150)) ≤ (hi : ℝ)

theorem enc_mul {P lo hi E rLo rHi : ℕ} {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (h : Enc P lo hi E T) (hr : (rLo : ℝ) ≤ 2 ^ P * R ∧ 2 ^ P * R ≤ (rHi : ℝ)) :
    Enc P (fl P lo rLo) (cl P hi rHi) E (T * R) := by
  have hD := two_zpow_pos' ((E : ℤ) - 150)
  have hX : 0 ≤ T / 2 ^ ((E : ℤ) - 150) := div_nonneg hT hD.le
  have l := fl_le_mul hX h.1 hr.1
  have u := mul_le_cl hR h.2 hr.2
  have e : T / 2 ^ ((E : ℤ) - 150) * R = T * R / 2 ^ ((E : ℤ) - 150) := by ring
  rw [e] at l u
  exact ⟨l, u⟩

theorem enc_half {P lo hi E : ℕ} {T : ℝ} (h : Enc P lo hi E T) :
    Enc P (lo / 2) ((hi + 1) / 2) (E + 1) T := by
  have e2 : (2 : ℝ) ^ (((E + 1 : ℕ) : ℤ) - 150) = 2 * 2 ^ ((E : ℤ) - 150) := by
    rw [show ((E + 1 : ℕ) : ℤ) - 150 = (E : ℤ) - 150 + 1 by push_cast; ring,
      zpow_add_one₀ (by norm_num)]; ring
  have hD := two_zpow_pos' ((E : ℤ) - 150)
  unfold Enc; rw [e2]
  constructor
  · have : ((lo / 2 : ℕ) : ℝ) ≤ (lo : ℝ) / 2 := Nat.cast_div_le
    calc _ ≤ (lo : ℝ) / 2 := this
      _ ≤ 2 ^ P * (T / 2 ^ ((E : ℤ) - 150)) / 2 := by gcongr; exact h.1
      _ = _ := by field_simp
  · have : (hi : ℝ) / 2 ≤ (((hi + 1) / 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have : hi ≤ (hi + 1) / 2 * 2 := by omega
      exact_mod_cast this
    calc 2 ^ P * (T / (2 * 2 ^ ((E : ℤ) - 150)))
        = 2 ^ P * (T / 2 ^ ((E : ℤ) - 150)) / 2 := by field_simp
      _ ≤ (hi : ℝ) / 2 := by gcongr; exact h.2
      _ ≤ _ := this

/-- The block scalars enclose `2^P·TA·R^b / 2^(E_b - 150)` and `2^P·TB·S^b / 2^(E_b - 150)`. -/
private theorem chainH_enc {P : ℕ} {sg : Bool} {rLo rHi sLo sHi : ℕ} {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hr : (rLo : ℝ) ≤ 2 ^ P * R ∧ 2 ^ P * R ≤ (rHi : ℝ))
    (hs : (sLo : ℝ) ≤ 2 ^ P * S ∧ 2 ^ P * S ≤ (sHi : ℝ)) :
    ∀ (b : ℕ) (st : HSt) (TA TB : ℝ), 0 ≤ TA → 0 ≤ TB →
      Enc P st.aLo st.aHi st.E TA → Enc P st.bLo st.bHi st.E TB →
      Enc P (chainH P sg rLo rHi sLo sHi b st).aLo (chainH P sg rLo rHi sLo sHi b st).aHi
          (chainH P sg rLo rHi sLo sHi b st).E (TA * R ^ b) ∧
        Enc P (chainH P sg rLo rHi sLo sHi b st).bLo (chainH P sg rLo rHi sLo sHi b st).bHi
          (chainH P sg rLo rHi sLo sHi b st).E (TB * S ^ b)
  | 0, st, TA, TB, _, _, ha, hb => by simpa [chainH] using ⟨ha, hb⟩
  | b + 1, st, TA, TB, hA, hB, ha, hb => by
    rw [chainH_succ, show TA * R ^ (b + 1) = TA * R * R ^ b by ring,
      show TB * S ^ (b + 1) = TB * S * S ^ b by ring]
    have ha' := enc_mul hA hR ha hr
    have hb' := enc_mul hB hS hb hs
    apply chainH_enc hR hS hr hs b _ _ _ (mul_nonneg hA hR) (mul_nonneg hB hS)
    · unfold stepH; dsimp only; split
      · exact enc_half ha'
      · exact ha'
    · unfold stepH; dsimp only; split
      · exact enc_half hb'
      · exact hb'

/-- What a region's constants must enclose. -/
structure ConstEncH (P : ℕ) (cLo cHi dLo dHi : List ℕ) (st0 : HSt) (rLo rHi sLo sHi : ℕ)
    (A B ρ τ : ℝ) : Prop where
  ρ0 : 0 ≤ ρ
  τ0 : 0 ≤ τ
  A0 : 0 ≤ A
  B0 : 0 ≤ B
  cl : ∀ i (h : i < cLo.length), (cLo[i] : ℝ) ≤ 2 ^ P * ρ ^ 2 ^ i
  ch : ∀ i (h : i < cHi.length), 2 ^ P * ρ ^ 2 ^ i ≤ (cHi[i] : ℝ)
  dl : ∀ i (h : i < dLo.length), (dLo[i] : ℝ) ≤ 2 ^ P * τ ^ 2 ^ i
  dh : ∀ i (h : i < dHi.length), 2 ^ P * τ ^ 2 ^ i ≤ (dHi[i] : ℝ)
  al : (st0.aLo : ℝ) ≤ 2 ^ P * A
  ah : 2 ^ P * A ≤ (st0.aHi : ℝ)
  bl : (st0.bLo : ℝ) ≤ 2 ^ P * B
  bh : 2 ^ P * B ≤ (st0.bHi : ℝ)
  rl : (rLo : ℝ) ≤ 2 ^ P * ρ ^ 2 ^ cLo.length
  rh : 2 ^ P * ρ ^ 2 ^ cLo.length ≤ (rHi : ℝ)
  sl : (sLo : ℝ) ≤ 2 ^ P * τ ^ 2 ^ cLo.length
  sh : 2 ^ P * τ ^ 2 ^ cLo.length ≤ (sHi : ℝ)

theorem cast_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with hle | hle
  · rw [Nat.cast_sub hle]
  · rw [Nat.sub_eq_zero_of_le hle]
    have : (a : ℝ) ≤ b := by exact_mod_cast hle
    push_cast; linarith only [this]

/-- The lanes of block `b` enclose `2^P·V / 2^(E_b - 150)`, `V = hval·2^(E0-150)` at
`n = b·2^L + j`: below, when the lane's lower scalar is positive. -/
theorem laneH_enc {P : ℕ} {sg : Bool} {cLo cHi dLo dHi : List ℕ} {st0 : HSt} {rLo rHi sLo sHi : ℕ}
    {A B ρ τ : ℝ} (hc : ConstEncH P cLo cHi dLo dHi st0 rLo rHi sLo sHi A B ρ τ)
    (hl1 : cLo.length = cHi.length) (hl2 : cLo.length = dLo.length)
    (hl3 : cLo.length = dHi.length) (b : ℕ) {j : ℕ} (hj : j < 2 ^ cLo.length) :
    (0 < lnLo P sg cLo dLo dHi (chainH P sg rLo rHi sLo sHi b st0) j →
      (lnLo P sg cLo dLo dHi (chainH P sg rLo rHi sLo sHi b st0) j : ℝ) ≤
        2 ^ P * (hval sg A B ρ τ (b * 2 ^ cLo.length + j) * 2 ^ ((st0.E : ℤ) - 150) /
          2 ^ (((chainH P sg rLo rHi sLo sHi b st0).E : ℤ) - 150))) ∧
      2 ^ P * (hval sg A B ρ τ (b * 2 ^ cLo.length + j) * 2 ^ ((st0.E : ℤ) - 150) /
          2 ^ (((chainH P sg rLo rHi sLo sHi b st0).E : ℤ) - 150)) ≤
        (lnHi P sg cHi dLo dHi (chainH P sg rLo rHi sLo sHi b st0) j : ℝ) := by
  have hD0 := two_zpow_pos' ((st0.E : ℤ) - 150)
  have hTA : 0 ≤ A * 2 ^ ((st0.E : ℤ) - 150) := mul_nonneg hc.A0 hD0.le
  have hTB : 0 ≤ B * 2 ^ ((st0.E : ℤ) - 150) := mul_nonneg hc.B0 hD0.le
  have hR : 0 ≤ ρ ^ 2 ^ cLo.length := pow_nonneg hc.ρ0 _
  have hS : 0 ≤ τ ^ 2 ^ cLo.length := pow_nonneg hc.τ0 _
  have e0 : ∀ X : ℝ, X * 2 ^ ((st0.E : ℤ) - 150) / 2 ^ ((st0.E : ℤ) - 150) = X := fun X => by
    field_simp
  obtain ⟨ca, cb⟩ := chainH_enc (sg := sg) hR hS ⟨hc.rl, hc.rh⟩ ⟨hc.sl, hc.sh⟩ b st0 _ _ hTA hTB
    ⟨by rw [e0]; exact hc.al, by rw [e0]; exact hc.ah⟩
    ⟨by rw [e0]; exact hc.bl, by rw [e0]; exact hc.bh⟩
  set st := chainH P sg rLo rHi sLo sHi b st0
  have hD := two_zpow_pos' ((st.E : ℤ) - 150)
  set YA := A * 2 ^ ((st0.E : ℤ) - 150) * (ρ ^ 2 ^ cLo.length) ^ b / 2 ^ ((st.E : ℤ) - 150)
  set YB := B * 2 ^ ((st0.E : ℤ) - 150) * (τ ^ 2 ^ cLo.length) ^ b / 2 ^ ((st.E : ℤ) - 150)
  have hYA : 0 ≤ YA := by positivity
  have hYB : 0 ≤ YB := by positivity
  have hP : (2 : ℝ) ^ P = ((pow2 P : ℕ) : ℝ) := by rw [pow2_eq]; push_cast; ring
  have eA : A * ρ ^ (b * 2 ^ cLo.length + j) * 2 ^ ((st0.E : ℤ) - 150) /
      2 ^ ((st.E : ℤ) - 150) = 1 * ρ ^ j * YA := by
    simp only [YA]; rw [pow_add, Nat.mul_comm b, pow_mul]; ring
  have eB : B * τ ^ (b * 2 ^ cLo.length + j) * 2 ^ ((st0.E : ℤ) - 150) /
      2 ^ ((st.E : ℤ) - 150) = 1 * τ ^ j * YB := by
    simp only [YB]; rw [pow_add, Nat.mul_comm b, pow_mul]; ring
  have hρj : 0 ≤ 1 * ρ ^ j := by simpa using pow_nonneg hc.ρ0 j
  have hτj : 0 ≤ 1 * τ ^ j := by simpa using pow_nonneg hc.τ0 j
  -- the four products
  have aL : (fl P (geo (fl P) (pow2 P) cLo j) st.aLo : ℝ) ≤ 2 ^ P * (1 * ρ ^ j * YA) :=
    fl_le_mul hρj (geo_le P cLo ρ 1 (pow2 P) j hc.ρ0 zero_le_one (by rw [hP, mul_one]) hc.cl hj)
      ca.1
  have aH : 2 ^ P * (1 * ρ ^ j * YA) ≤ (cl P (geo (cl P) (pow2 P) cHi j) st.aHi : ℝ) :=
    mul_le_cl hYA (le_geo P cHi ρ 1 (pow2 P) j hc.ρ0 zero_le_one (by rw [hP, mul_one]) hc.ch
      (hl1 ▸ hj)) ca.2
  have bL : (fl P (geo (fl P) (pow2 P) dLo j) st.bLo : ℝ) ≤ 2 ^ P * (1 * τ ^ j * YB) :=
    fl_le_mul hτj (geo_le P dLo τ 1 (pow2 P) j hc.τ0 zero_le_one (by rw [hP, mul_one]) hc.dl
      (hl2 ▸ hj)) cb.1
  have bH : 2 ^ P * (1 * τ ^ j * YB) ≤ (cl P (geo (cl P) (pow2 P) dHi j) st.bHi : ℝ) :=
    mul_le_cl hYB (le_geo P dHi τ 1 (pow2 P) j hc.τ0 zero_le_one (by rw [hP, mul_one]) hc.dh
      (hl3 ▸ hj)) cb.2
  have ev : ∀ sg' : Bool, 2 ^ P * (hval sg' A B ρ τ (b * 2 ^ cLo.length + j) *
      2 ^ ((st0.E : ℤ) - 150) / 2 ^ ((st.E : ℤ) - 150)) =
      if sg' then 2 ^ P * (1 * ρ ^ j * YA) + 2 ^ P * (1 * τ ^ j * YB)
      else 2 ^ P * (1 * ρ ^ j * YA) - 2 ^ P * (1 * τ ^ j * YB) := fun sg' => by
    rw [← eA, ← eB]; unfold hval; split <;> ring
  rw [ev]
  unfold lnLo lnHi hLo hHi
  cases sg with
  | true =>
    simp only [↓reduceIte]; push_cast
    exact ⟨fun _ => add_le_add aL bL, add_le_add aH bH⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hpos
      have hle : cl P (geo (cl P) (pow2 P) dHi j) st.bHi ≤ fl P (geo (fl P) (pow2 P) cLo j) st.aLo :=
        by omega
      rw [Nat.cast_sub hle]
      linarith only [aL, bH]
    · have : ((cl P (geo (cl P) (pow2 P) cHi j) st.aHi : ℕ) : ℝ) -
          (fl P (geo (fl P) (pow2 P) dLo j) st.bLo : ℕ) ≤
          ((cl P (geo (cl P) (pow2 P) cHi j) st.aHi - fl P (geo (fl P) (pow2 P) dLo j) st.bLo : ℕ) :
            ℝ) := by
        exact cast_sub_ge _ _
      linarith only [aH, bL, this]

theorem checkH_facts {C : HCfg} {cLo cHi dLo dHi : List ℕ} {st0 : HSt} {rLo rHi sLo sHi : ℕ}
    {exc : List (ℕ × ℕ)} {b0 nb : ℕ}
    (h : checkH C cLo cHi dLo dHi st0 rLo rHi sLo sHi exc b0 nb = true) :
    26 ≤ C.P ∧ cLo.length = cHi.length ∧ cLo.length = dLo.length ∧ cLo.length = dHi.length := by
  simp only [checkH, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hl1⟩, hl2⟩, hl3⟩, -⟩, -⟩, hP⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨hP, Nat.eq_of_beq_eq_true hl1, Nat.eq_of_beq_eq_true hl2, Nat.eq_of_beq_eq_true hl3⟩

/-- A checked lane, with its enclosure, decides its input. -/
theorem good_of_laneH {P E lo hi : ℕ} {K M : ℕ} (hok : LaneOK false P E lo hi (cl M hi K))
    (hP : 26 ≤ P) {V b : ℝ} (hlo : 0 < lo → (lo : ℝ) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)))
    (hhi : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) ≤ hi) (hb0 : 0 ≤ b) (hbK : b ≤ K / 2 ^ M * V)
    (hbV : b ≤ V / 2 ^ 30) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := by
  have hl : 0 < lo := lt_of_lt_of_le (Nat.two_pow_pos _) hok.lo_ge
  refine good_of_lane hok hP (hlo hl) hhi hb0 ?_ hbV
  have hD := two_zpow_pos' ((E : ℤ) - 150)
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  calc 2 ^ P * (b / 2 ^ ((E : ℤ) - 150))
      ≤ 2 ^ P * (K / 2 ^ M * V / 2 ^ ((E : ℤ) - 150)) := by gcongr
    _ = (2 ^ P * (V / 2 ^ ((E : ℤ) - 150))) * K / 2 ^ M := by ring
    _ ≤ (hi : ℝ) * K / 2 ^ M := by gcongr
    _ ≤ _ := le_cl _ _ _

/-- **A lane of a region decides its input** `V = hval(J)·2^(E0-150)`, for a margin below both
the check's and the excepted lanes'. -/
theorem RegionH.good {R : RegionH} (h : R.OK) (hpt : R.C.pt = false) (hp : R.parts ≠ []) {A B ρ τ : ℝ}
    (hc : ConstEncH R.C.P R.cLo R.cHi R.dLo R.dHi R.st0 R.rLo R.rHi R.sLo R.sHi A B ρ τ) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.cLo.length) (hJh : J ∉ R.hard) {V b : ℝ}
    (hV : V = hval R.C.sg A B ρ τ J * 2 ^ ((R.st0.E : ℤ) - 150)) (hb0 : 0 ≤ b)
    (hbK : b ≤ R.C.K / 2 ^ R.C.M * V) (hbKx : b ≤ R.Kx / 2 ^ R.Mx * V) (hbV : b ≤ V / 2 ^ 30) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := by
  set L := R.cLo.length
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨hP, hl1, hl2, hl3⟩ := checkH_facts (h.parts p0 hp0)
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := laneH_enc (sg := R.C.sg) hc hl1 hl2 hl3 (J / 2 ^ L) hj
  rw [Nat.div_add_mod', ← hV] at e1 e2
  by_cases hexc : (J / 2 ^ L, J % 2 ^ L) ∈ R.exc
  · have hx := List.all_eq_true.1 h.exc _ hexc
    rw [show J / 2 ^ L * 2 ^ R.cLo.length + J % 2 ^ L = J from Nat.div_add_mod' J _] at hx
    simp only [Bool.or_eq_true, List.contains_iff_mem, hJh, false_or] at hx
    have hok := laneH_sound hx
    rw [hpt] at hok
    exact good_of_laneH hok hP e1 e2 hb0 hbKx hbV
  · have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hcov := h.cover
    unfold RegionH.covers at hcov
    simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
      Nat.blt_eq] at hcov
    obtain ⟨p, hp, hp1, hp2⟩ := hcov _ hblk
    have hok := checkH_sound (h.parts p hp) (J / 2 ^ L - p.1) (by omega) (J % 2 ^ L) hj
      (by rw [Nat.add_sub_cancel' hp1, mem_excAt]; exact hexc)
    rw [Nat.add_sub_cancel' hp1, hpt] at hok
    exact good_of_laneH hok hP e1 e2 hb0 hbK hbV

/-- **A hard case of a region**, from its lane checked with no margin: `RN(V) = N·2^ulp`. -/
theorem RegionH.round {R : RegionH} (h : R.OK) (hp : R.parts ≠ []) {A B ρ τ : ℝ}
    (hc : ConstEncH R.C.P R.cLo R.cHi R.dLo R.dHi R.st0 R.rLo R.rHi R.sLo R.sHi A B ρ τ)
    {J dd N E : ℕ} (hh : R.hardOK J dd N E = true) {V : ℝ}
    (hV : V = hval R.C.sg A B ρ τ J * 2 ^ ((R.st0.E : ℤ) - 150)) :
    Model.roundAt fmt V = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) := by
  set L := R.cLo.length
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨hP, hl1, hl2, hl3⟩ := checkH_facts (h.parts p0 hp0)
  simp only [RegionH.hardOK, hardH, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq,
    beq_iff_eq, Nat.beq_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨hE, hd1⟩, hd2⟩, hlo⟩, hhi⟩, hsep⟩, hN⟩ := hh
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := laneH_enc (sg := R.C.sg) hc hl1 hl2 hl3 (J / 2 ^ L) hj
  rw [Nat.div_add_mod', ← hV, hE] at e1 e2
  rw [pow2_eq] at hlo hhi
  have e1 := e1 (lt_of_lt_of_le (Nat.two_pow_pos _) hlo)
  have h1 : (2 : ℝ) ^ (R.C.P + dd - 1) ≤ 2 ^ R.C.P * (V / 2 ^ ((E : ℤ) - 150)) :=
    le_trans (by exact_mod_cast hlo) e1
  have h2 : 2 ^ R.C.P * (V / 2 ^ ((E : ℤ) - 150)) < 2 ^ (R.C.P + dd) :=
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

end Mathri.F32
