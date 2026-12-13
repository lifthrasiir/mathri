/-
What a passing `Mathri.LaneGeo.checkR` says about real numbers.

* `rgeo_enc`: the base enclosures at `j·d`, from those at `2^i·d`.
* `chainR_enc`, `laneR_enc`: block `b`'s scalars enclose `sin μ_b` and `cos μ_b`, and its lanes
  `2^P·V / 2^(E_b - 150)`, `V = A·sin(μ0 + J·d)·2^(E0-150)`, while `μ0 + J·d ≤ π/2`.
* `RegionR.far`, `RegionR.near`: as `RegionH.far` and `RegionH.near`.
* `RegionR.good`, `RegionR.goodAlone`: as `RegionH.good`, for a check of midpoints.
-/
module

public import Mathri.F32.HypPt
public import Mathri.F32.LaneRot
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathri.F32.ScalePt

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics.Packed
open Mathri.LaneGeo Real

/-- `q` encloses `2^P·cos t` and `2^P·sin t`. -/
def RotEnc (P : ℕ) (q : RQ) (t : ℝ) : Prop :=
  (q.cLo : ℝ) ≤ 2 ^ P * cos t ∧ 2 ^ P * cos t ≤ q.cHi ∧
    (q.sLo : ℝ) ≤ 2 ^ P * sin t ∧ 2 ^ P * sin t ≤ q.sHi

private theorem cos_nonneg_of {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : 0 ≤ cos t :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1

private theorem sin_nonneg_of {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : 0 ≤ sin t :=
  sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])

private theorem rotQ_enc {P : ℕ} {x c : RQ} {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t + u ≤ π / 2)
    (hx : RotEnc P x t) (hc : RotEnc P c u) : RotEnc P (rotQ P x c) (t + u) := by
  have hct := cos_nonneg_of ht (by linarith)
  have hst := sin_nonneg_of ht (by linarith)
  have hcu := cos_nonneg_of hu (by linarith)
  have hsu := sin_nonneg_of hu (by linarith)
  have hctu := cos_nonneg_of (add_nonneg ht hu) htu
  rw [cos_add] at hctu
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have a1 := fl_le_mul hct x1 c1
  have a2 := mul_le_cl hsu x4 c4
  have a3 := mul_le_cl hcu x2 c2
  have a4 := fl_le_mul hst x3 c3
  have a5 := fl_le_mul hst x3 c1
  have a6 := fl_le_mul hct x1 c3
  have a7 := mul_le_cl hcu x4 c2
  have a8 := mul_le_cl hsu x2 c4
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hd : 0 ≤ 2 ^ P * (cos t * cos u) - 2 ^ P * (sin t * sin u) := by
    rw [← mul_sub]; exact mul_nonneg hP.le (by linarith only [hctu])
  unfold RotEnc rotQ
  dsimp only
  rw [cos_add, sin_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases le_total (cl P x.sHi c.sHi) (fl P x.cLo c.cLo) with hle | hle
    · rw [Nat.cast_sub hle, mul_sub]; linarith only [a1, a2]
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, mul_sub]; exact hd
  · have := cast_sub_ge (cl P x.cHi c.cHi) (fl P x.sLo c.sLo)
    rw [mul_sub]; linarith only [a3, a4, this]
  · push_cast; rw [mul_add]; linarith only [a5, a6]
  · push_cast; rw [mul_add]; linarith only [a7, a8]

/-- **The base enclosures**: `rgeo` from `x` at `t` encloses `t + j·d`. -/
private theorem rgeo_enc {P : ℕ} : ∀ (cs : List RQ) (x : RQ) (t d : ℝ) (j : ℕ), 0 ≤ t → 0 ≤ d →
    j < 2 ^ cs.length → t + j * d ≤ π / 2 → RotEnc P x t →
    (∀ i (h : i < cs.length), RotEnc P cs[i] (2 ^ i * d)) → RotEnc P (rgeo P x cs j) (t + j * d)
  | [], x, t, d, j, _, _, hj, _, hx, _ => by
    simp only [List.length_nil, pow_zero, Nat.lt_one_iff] at hj
    subst hj; simpa [rgeo] using hx
  | c :: cs, x, t, d, j, ht, hd, hj, hle, hx, hc => by
    rw [rgeo]
    have hc0 : RotEnc P c d := by
      have := hc 0 (by simp); rwa [List.getElem_cons_zero, pow_zero, one_mul] at this
    have htl : ∀ i (h : i < cs.length), RotEnc P cs[i] (2 ^ i * (2 * d)) := fun i h => by
      have := hc (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [show (2 : ℝ) ^ i * (2 * d) = 2 ^ (i + 1) * d by ring]; exact this
    have hj2 : j / 2 < 2 ^ cs.length := by
      simp only [List.length_cons, pow_succ] at hj; omega
    have hjr : (j : ℝ) = ((j % 2 : ℕ) : ℝ) + 2 * ((j / 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div j 2).symm
    have e : t + j * d = (t + ((j % 2 : ℕ) : ℝ) * d) + ((j / 2 : ℕ) : ℝ) * (2 * d) := by
      rw [hjr]; ring
    have hj0 : (0 : ℝ) ≤ ((j / 2 : ℕ) : ℝ) * (2 * d) := by positivity
    rw [e]
    refine rgeo_enc cs _ _ (2 * d) (j / 2) (by positivity) (by positivity) hj2
      (by rw [← e]; exact hle) ?_ htl
    split
    · rename_i h1
      rw [h1, Nat.cast_one, one_mul]
      refine rotQ_enc ht hd ?_ hx hc0
      have : t + j * d ≤ π / 2 := hle
      rw [e, h1, Nat.cast_one, one_mul] at this
      linarith only [this, hj0]
    · rename_i h1
      rw [show j % 2 = 0 by omega, Nat.cast_zero, zero_mul, add_zero]; exact hx

private theorem enc_add {P l1 h1 l2 h2 E : ℕ} {X Y : ℝ} (a : Enc P l1 h1 E X) (b : Enc P l2 h2 E Y) :
    Enc P (l1 + l2) (h1 + h2) E (X + Y) := by
  unfold Enc at *
  push_cast; rw [add_div, mul_add]
  exact ⟨by linarith only [a.1, b.1], by linarith only [a.2, b.2]⟩

private theorem enc_sub {P l1 h1 l2 h2 E : ℕ} {X Y : ℝ} (a : Enc P l1 h1 E X) (b : Enc P l2 h2 E Y)
    (hXY : Y ≤ X) : Enc P (l1 - h2) (h1 - l2) E (X - Y) := by
  unfold Enc at *
  rw [sub_div, mul_sub]
  have hD := two_zpow_pos' ((E : ℤ) - 150)
  have h0 : 0 ≤ 2 ^ P * (X / 2 ^ ((E : ℤ) - 150)) - 2 ^ P * (Y / 2 ^ ((E : ℤ) - 150)) :=
    sub_nonneg.2 (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hXY hD.le) (by positivity))
  constructor
  · rcases le_total h2 l1 with hle | hle
    · rw [Nat.cast_sub hle]; linarith only [a.1, b.2]
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; exact h0
  · have := cast_sub_ge h1 l2
    linarith only [a.2, b.1, this]

/-- **The block scalars** enclose `T·sin(μ + b·D)` and `T·cos(μ + b·D)`, while `μ + b·D ≤ π/2`. -/
private theorem chainR_enc {P : ℕ} {c : RQ} {D : ℝ} (hD0 : 0 ≤ D) (hc : RotEnc P c D) (T : ℝ)
    (hT : 0 ≤ T) : ∀ (b : ℕ) (st : HSt) (μ : ℝ), 0 ≤ μ → μ + b * D ≤ π / 2 →
      Enc P st.aLo st.aHi st.E (T * sin μ) → Enc P st.bLo st.bHi st.E (T * cos μ) →
      Enc P (chainR P c b st).aLo (chainR P c b st).aHi (chainR P c b st).E (T * sin (μ + b * D)) ∧
        Enc P (chainR P c b st).bLo (chainR P c b st).bHi (chainR P c b st).E (T * cos (μ + b * D))
  | 0, st, μ, _, _, ha, hb => by simpa [chainR] using ⟨ha, hb⟩
  | b + 1, st, μ, hμ, hle, ha, hb => by
    have e : μ + ((b + 1 : ℕ) : ℝ) * D = (μ + D) + (b : ℝ) * D := by push_cast; ring
    rw [chainR_succ, e]
    rw [e] at hle
    have hbD : 0 ≤ (b : ℝ) * D := by positivity
    have hμD : μ + D ≤ π / 2 := by linarith only [hle, hbD]
    have hs := sin_nonneg_of hμ (by linarith only [hμD, hD0])
    have hcμ := cos_nonneg_of hμ (by linarith only [hμD, hD0])
    have hsD := sin_nonneg_of hD0 (by linarith only [hμD, hμ])
    have hcD := cos_nonneg_of hD0 (by linarith only [hμD, hμ])
    have hc2 := cos_nonneg_of (add_nonneg hμ hD0) hμD
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have m1 := enc_mul (mul_nonneg hT hs) hcD ha ⟨c1, c2⟩
    have m2 := enc_mul (mul_nonneg hT hcμ) hsD hb ⟨c3, c4⟩
    have m3 := enc_mul (mul_nonneg hT hcμ) hcD hb ⟨c1, c2⟩
    have m4 := enc_mul (mul_nonneg hT hs) hsD ha ⟨c3, c4⟩
    have na := enc_add m1 m2
    have es : T * sin μ * cos D + T * cos μ * sin D = T * sin (μ + D) := by rw [sin_add]; ring
    have ec : T * cos μ * cos D - T * sin μ * sin D = T * cos (μ + D) := by rw [cos_add]; ring
    have hle' : T * sin μ * sin D ≤ T * cos μ * cos D := by
      have := mul_nonneg hT hc2; rw [← ec] at this; linarith only [this]
    have nb := enc_sub m3 m4 hle'
    rw [es] at na
    rw [ec] at nb
    refine chainR_enc hD0 ⟨c1, c2, c3, c4⟩ T hT b _ _ (by linarith only [hμ, hD0]) hle ?_ ?_
    · unfold stepR; dsimp only; split
      · exact enc_half na
      · exact na
    · unfold stepR; dsimp only; split
      · exact enc_half nb
      · exact nb

/-- What a region's constants must enclose: the steps `2^i·d` and `2^L·d`, and `A·sin μ0`,
`A·cos μ0`. -/
structure ConstEncR (P : ℕ) (cs : List RQ) (st0 : HSt) (c : RQ) (A μ0 d : ℝ) : Prop where
  A_nn : 0 ≤ A
  μ_nn : 0 ≤ μ0
  d_nn : 0 ≤ d
  steps : ∀ i (h : i < cs.length), RotEnc P cs[i] (2 ^ i * d)
  step : RotEnc P c (2 ^ cs.length * d)
  al : (st0.aLo : ℝ) ≤ 2 ^ P * (A * sin μ0)
  ah : 2 ^ P * (A * sin μ0) ≤ (st0.aHi : ℝ)
  bl : (st0.bLo : ℝ) ≤ 2 ^ P * (A * cos μ0)
  bh : 2 ^ P * (A * cos μ0) ≤ (st0.bHi : ℝ)

/-- **The lanes of block `b`** enclose `2^P·V / 2^(E_b - 150)`, `V = A·sin(μ0 + J·d)·2^(E0-150)` at
`J = b·2^L + j`, while `μ0 + J·d ≤ π/2`. -/
private theorem laneR_enc {P : ℕ} {cs : List RQ} {st0 : HSt} {c : RQ} {A μ0 d : ℝ}
    (hc : ConstEncR P cs st0 c A μ0 d) (b : ℕ) {j : ℕ} (hj : j < 2 ^ cs.length)
    (hle : μ0 + ((b * 2 ^ cs.length + j : ℕ) : ℝ) * d ≤ π / 2) :
    (lnLoR P cs (chainR P c b st0) j : ℝ) ≤
        2 ^ P * (A * sin (μ0 + ((b * 2 ^ cs.length + j : ℕ) : ℝ) * d) * 2 ^ ((st0.E : ℤ) - 150) /
          2 ^ (((chainR P c b st0).E : ℤ) - 150)) ∧
      2 ^ P * (A * sin (μ0 + ((b * 2 ^ cs.length + j : ℕ) : ℝ) * d) * 2 ^ ((st0.E : ℤ) - 150) /
          2 ^ (((chainR P c b st0).E : ℤ) - 150)) ≤ (lnHiR P cs (chainR P c b st0) j : ℝ) := by
  have hD0 := two_zpow_pos' ((st0.E : ℤ) - 150)
  set TA := A * 2 ^ ((st0.E : ℤ) - 150)
  have hTA : 0 ≤ TA := mul_nonneg hc.A_nn hD0.le
  set D := (2 : ℝ) ^ cs.length * d
  have hD : 0 ≤ D := mul_nonneg (by positivity) hc.d_nn
  have hjd : 0 ≤ (j : ℝ) * d := mul_nonneg (by positivity) hc.d_nn
  have eJ : μ0 + ((b * 2 ^ cs.length + j : ℕ) : ℝ) * d = (μ0 + b * D) + j * d := by
    simp only [D]; push_cast; ring
  rw [eJ] at hle ⊢
  have hbD : μ0 + b * D ≤ π / 2 := by linarith only [hle, hjd]
  have e0 : ∀ X : ℝ, TA * X / 2 ^ ((st0.E : ℤ) - 150) = A * X := fun X => by
    simp only [TA]; field_simp
  obtain ⟨ca, cb⟩ := chainR_enc hD hc.step TA hTA b st0 μ0 hc.μ_nn hbD
    ⟨by rw [e0]; exact hc.al, by rw [e0]; exact hc.ah⟩ ⟨by rw [e0]; exact hc.bl, by rw [e0]; exact hc.bh⟩
  set st := chainR P c b st0
  set μ := μ0 + b * D
  have hμ0 : 0 ≤ μ := add_nonneg hc.μ_nn (mul_nonneg (by positivity) hD)
  have hDe := two_zpow_pos' ((st.E : ℤ) - 150)
  set YA := TA * sin μ / 2 ^ ((st.E : ℤ) - 150)
  set YB := TA * cos μ / 2 ^ ((st.E : ℤ) - 150)
  have hYA : 0 ≤ YA := div_nonneg (mul_nonneg hTA (sin_nonneg_of hμ0 hbD)) hDe.le
  have hYB : 0 ≤ YB := div_nonneg (mul_nonneg hTA (cos_nonneg_of hμ0 hbD)) hDe.le
  have hr := rgeo_enc (P := P) cs (RQ.one P) 0 d j le_rfl hc.d_nn hj (by linarith only [hle, hμ0])
    (by unfold RotEnc RQ.one; simp [pow2_eq]) hc.steps
  rw [zero_add] at hr
  obtain ⟨r1, r2, r3, r4⟩ := hr
  have hcj := cos_nonneg_of hjd (by linarith only [hle, hμ0])
  have hsj := sin_nonneg_of hjd (by linarith only [hle, hμ0])
  have ev : 2 ^ P * (A * sin (μ + j * d) * 2 ^ ((st0.E : ℤ) - 150) / 2 ^ ((st.E : ℤ) - 150)) =
      2 ^ P * (cos (j * d) * YA) + 2 ^ P * (sin (j * d) * YB) := by
    simp only [YA, YB, TA]; rw [sin_add]; ring
  rw [ev]
  unfold lnLoR lnHiR hLo hHi
  simp only [↓reduceIte]
  push_cast
  exact ⟨add_le_add (fl_le_mul hcj r1 ca.1) (fl_le_mul hsj r3 cb.1),
    add_le_add (mul_le_cl hYA r2 ca.2) (mul_le_cl hYB r4 cb.2)⟩

/-- **A lane of a region of rotations** outside its skipped lanes has no binary32 number within
`m ≤ min(K/2^M, Kx/2^Mx)·V`, `V = A·sin(μ0 + J·d)·2^(E0-150)`. -/
theorem RegionR.far {R : RegionR} (h : R.OK) (hpt : R.C.pt = true) (hp : R.parts ≠ [])
    {A μ0 d : ℝ} (hc : ConstEncR R.C.P R.cs R.st0 R.c A μ0 d) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.cs.length) (hJh : J ∉ R.hard) (hμ : μ0 + J * d ≤ π / 2) {V m : ℝ}
    (hV : V = A * sin (μ0 + J * d) * 2 ^ ((R.st0.E : ℤ) - 150))
    (hm : m ≤ R.C.K / 2 ^ R.C.M * V) (hmx : m ≤ R.Kx / 2 ^ R.Mx * V)
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24) (hx : |(n : ℝ) * 2 ^ e - V| ≤ m) : False := by
  set L := R.cs.length
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨hP, -⟩ := checkR_facts (h.parts p0 hp0)
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := laneR_enc hc (J / 2 ^ L) hj (by rw [Nat.div_add_mod']; exact hμ)
  rw [Nat.div_add_mod', ← hV] at e1 e2
  have go : ∀ {K M : ℕ}, LaneOK true R.C.P (chainR R.C.P R.c (J / 2 ^ L) R.st0).E
      (lnLoR R.C.P R.cs (chainR R.C.P R.c (J / 2 ^ L) R.st0) (J % 2 ^ L))
      (lnHiR R.C.P R.cs (chainR R.C.P R.c (J / 2 ^ L) R.st0) (J % 2 ^ L))
      (cl M (lnHiR R.C.P R.cs (chainR R.C.P R.c (J / 2 ^ L) R.st0) (J % 2 ^ L)) K) →
      m ≤ K / 2 ^ M * V → False := fun hok hm' =>
    far_of_lane hok hP e1 e2 (margin_le hm' e2) he hn hx
  by_cases hexc : (J / 2 ^ L, J % 2 ^ L) ∈ R.exc
  · have hx := List.all_eq_true.1 h.exc _ hexc
    rw [show J / 2 ^ L * 2 ^ R.cs.length + J % 2 ^ L = J from Nat.div_add_mod' J _] at hx
    simp only [Bool.or_eq_true, List.contains_iff_mem, hJh, false_or] at hx
    have hok := laneR_sound hx
    rw [hpt] at hok
    exact go hok hmx
  · have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hcov := h.cover
    unfold RegionR.covers at hcov
    simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
      Nat.blt_eq] at hcov
    obtain ⟨p, hp, hp1, hp2⟩ := hcov _ hblk
    have hok := checkR_sound (h.parts p hp) (J / 2 ^ L - p.1) (by omega) (J % 2 ^ L) hj
      (by rw [Nat.add_sub_cancel' hp1, mem_excAt]; exact hexc)
    rw [Nat.add_sub_cancel' hp1, hpt] at hok
    exact go hok hm

/-- **A lane of a region of rotations decides its input** (a check of midpoints): `V ± b` round
alike, `V = A·sin(μ0 + J·d)·2^(E0-150)`, for a margin below both the check's and the excepted
lanes'. -/
theorem RegionR.good {R : RegionR} (h : R.OK) (hpt : R.C.pt = false) (hp : R.parts ≠ [])
    {A μ0 d : ℝ} (hc : ConstEncR R.C.P R.cs R.st0 R.c A μ0 d) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.cs.length) (hJh : J ∉ R.hard) (hμ : μ0 + J * d ≤ π / 2) {V b : ℝ}
    (hV : V = A * sin (μ0 + J * d) * 2 ^ ((R.st0.E : ℤ) - 150)) (hb0 : 0 ≤ b)
    (hbK : b ≤ R.C.K / 2 ^ R.C.M * V) (hbKx : b ≤ R.Kx / 2 ^ R.Mx * V) (hbV : b ≤ V / 2 ^ 30) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := by
  set L := R.cs.length
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨hP, -⟩ := checkR_facts (h.parts p0 hp0)
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := laneR_enc hc (J / 2 ^ L) hj (by rw [Nat.div_add_mod']; exact hμ)
  rw [Nat.div_add_mod', ← hV] at e1 e2
  by_cases hexc : (J / 2 ^ L, J % 2 ^ L) ∈ R.exc
  · have hx := List.all_eq_true.1 h.exc _ hexc
    rw [show J / 2 ^ L * 2 ^ R.cs.length + J % 2 ^ L = J from Nat.div_add_mod' J _] at hx
    simp only [Bool.or_eq_true, List.contains_iff_mem, hJh, false_or] at hx
    have hok := laneR_sound hx
    rw [hpt] at hok
    exact good_of_laneH hok hP (fun _ => e1) e2 hb0 hbKx hbV
  · have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hcov := h.cover
    unfold RegionR.covers at hcov
    simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
      Nat.blt_eq] at hcov
    obtain ⟨p, hp, hp1, hp2⟩ := hcov _ hblk
    have hok := checkR_sound (h.parts p hp) (J / 2 ^ L - p.1) (by omega) (J % 2 ^ L) hj
      (by rw [Nat.add_sub_cancel' hp1, mem_excAt]; exact hexc)
    rw [Nat.add_sub_cancel' hp1, hpt] at hok
    exact good_of_laneH hok hP (fun _ => e1) e2 hb0 hbK hbV

/-- A lane of a region of rotations checked alone (`laneR`, a check of midpoints) with a margin
of its own `K/2^M`: `V ± b` round alike. -/
private theorem RegionR.goodAlone {R : RegionR} (h : R.OK) (hpt : R.C.pt = false) (hp : R.parts ≠ [])
    {A μ0 d : ℝ} (hc : ConstEncR R.C.P R.cs R.st0 R.c A μ0 d) {J : ℕ} (hμ : μ0 + J * d ≤ π / 2)
    {K M : ℕ} (hl : laneR R.C K M R.cs R.st0 R.c J = true) {V b : ℝ}
    (hV : V = A * sin (μ0 + J * d) * 2 ^ ((R.st0.E : ℤ) - 150)) (hb0 : 0 ≤ b)
    (hbK : b ≤ K / 2 ^ M * V) (hbV : b ≤ V / 2 ^ 30) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := by
  set L := R.cs.length
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨hP, -⟩ := checkR_facts (h.parts p0 hp0)
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := laneR_enc hc (J / 2 ^ L) hj (by rw [Nat.div_add_mod']; exact hμ)
  rw [Nat.div_add_mod', ← hV] at e1 e2
  have hok := laneR_sound hl
  rw [hpt] at hok
  exact good_of_laneH hok hP (fun _ => e1) e2 hb0 hbK hbV

/-- **A lane of a region of rotations checked alone** (`laneR`) with a margin of its own `K/2^M`:
no binary32 number within `m ≤ K/2^M·V`; and its lower scalar is below `2^P·V/2^(E_b - 150)`. -/
theorem RegionR.alone {R : RegionR} (h : R.OK) (hpt : R.C.pt = true) (hp : R.parts ≠ [])
    {A μ0 d : ℝ} (hc : ConstEncR R.C.P R.cs R.st0 R.c A μ0 d) {J : ℕ} (hμ : μ0 + J * d ≤ π / 2)
    {V : ℝ} (hV : V = A * sin (μ0 + J * d) * 2 ^ ((R.st0.E : ℤ) - 150)) :
    (lnLoR R.C.P R.cs (chainR R.C.P R.c (J / 2 ^ R.cs.length) R.st0) (J % 2 ^ R.cs.length) : ℝ) ≤
        2 ^ R.C.P * (V / 2 ^ (((chainR R.C.P R.c (J / 2 ^ R.cs.length) R.st0).E : ℤ) - 150)) ∧
      ∀ {K M : ℕ}, laneR R.C K M R.cs R.st0 R.c J = true → ∀ {m : ℝ}, m ≤ K / 2 ^ M * V →
        ∀ {n : ℕ} {e : ℤ}, -149 ≤ e → n < 2 ^ 24 → |(n : ℝ) * 2 ^ e - V| ≤ m → False := by
  set L := R.cs.length
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨hP, -⟩ := checkR_facts (h.parts p0 hp0)
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := laneR_enc hc (J / 2 ^ L) hj (by rw [Nat.div_add_mod']; exact hμ)
  rw [Nat.div_add_mod', ← hV] at e1 e2
  refine ⟨e1, fun {K M} hl {m} hm {n e} he hn hx => ?_⟩
  have hok := laneR_sound hl
  rw [hpt] at hok
  exact far_of_lane hok hP e1 e2 (margin_le hm e2) he hn hx

/-- **An excepted lane of a region of rotations**, checked by `nearR`: the only binary32 number
within its margin is `N·2^ulpE(KB)`, `KB = E - 151 + dd`, normal unless `E + dd < 25`. -/
theorem RegionR.near {R : RegionR} (h : R.OK) (hp : R.parts ≠ []) {A μ0 d : ℝ}
    (hc : ConstEncR R.C.P R.cs R.st0 R.c A μ0 d) {J dd N E : ℕ} (hh : R.nearOK J dd N E = true)
    (hμ : μ0 + J * d ≤ π / 2) {V m : ℝ} (hV : V = A * sin (μ0 + J * d) * 2 ^ ((R.st0.E : ℤ) - 150))
    (hm : m ≤ R.C.K / 2 ^ R.C.M * V)
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24) (hx : |(n : ℝ) * 2 ^ e - V| ≤ m) :
    (n : ℝ) * 2 ^ e = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) ∧ N < 2 ^ 24 ∧
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) := by
  set L := R.cs.length
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨hP, -⟩ := checkR_facts (h.parts p0 hp0)
  unfold RegionR.nearOK nearR at hh
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, pow2_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨hE, -⟩, hlo⟩, hhi⟩, hN1⟩, hN2⟩, hk1⟩, hk2⟩ := hh
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hN1
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := laneR_enc hc (J / 2 ^ L) hj (by rw [Nat.div_add_mod']; exact hμ)
  rw [Nat.div_add_mod', ← hV, hE] at e1 e2
  exact ⟨near_of_enc hP e1 e2 (margin_le hm e2) hlo hhi hk1 hk2 he hn hx, hN2, hN1⟩

end Mathri.F32
