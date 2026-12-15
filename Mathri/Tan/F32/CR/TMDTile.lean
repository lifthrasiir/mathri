/-
A tile of the binary32 `tan` TMD proof (`Mathri.LaneGeo.tfTile`): from the enclosures at its base
angle and the rows of its shape, each lane it does not list is separated from the grid
(`tfTile_lane`), with its lanes enclosing `2^P·2^(150-Eo)·tan(c + w·2^-gU)`.
-/
module

public import Mathri.Tan.F32.CR.TMDBlock

@[expose] public section

open Real

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed

/-- The lanes' scale of a tile: `2^(150 - Eo)`. -/
private theorem sigTn_tf (cell : Bool) (E Eo Dn gU : ℕ) :
    sigTn (tfCc cell E Eo Dn) (tfG Dn gU Eo) = (2 : ℝ) ^ ((150 : ℤ) - Eo) := by
  show (2 : ℝ) ^ (150 - min Eo 150) / 2 ^ (Eo - 150) = _
  rcases le_or_gt Eo 150 with h | h
  · rw [min_eq_left h, show Eo - 150 = 0 by omega, pow_zero, div_one, ← zpow_natCast,
      show ((150 : ℤ) - Eo) = ((150 - Eo : ℕ) : ℤ) by omega]
  · rw [min_eq_right h.le, show 150 - 150 = 0 from rfl, pow_zero, one_div, ← zpow_natCast,
      ← zpow_neg, show ((150 : ℤ) - Eo) = -((Eo - 150 : ℕ) : ℤ) by omega]

/-- The step of a tile's series: `U = 2^-gU`. -/
private theorem uEnc_tf {Dn gU Eo : ℕ} (h : gU ≤ tfGX) : UEnc (tfG Dn gU Eo) (1 / 2 ^ gU) := by
  have e : ((2 ^ (tfGX - gU) : ℕ) : ℝ) / 2 ^ tfGX = 1 / 2 ^ gU := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by positivity) (by positivity), one_mul,
      ← pow_add, Nat.sub_add_cancel h]
  exact ⟨le_of_eq e, le_of_eq e.symm⟩

set_option maxRecDepth 20000 in
/-- **A lane of a passing tile**: in output binade `Eo`, lane `j` holds
`2^P·2^(150-Eo)·tan(c + w_j·2^-gU)`, `c ≡ ±θ` the base angle, and is separated from the grid
`tfGs cell`. -/
theorem tfTile_laneG {E : ℕ} {s : TfShape} {los : List ℕ} {bw : ℕ} {q : SQ} {K : ℕ} {ks : List ℕ}
    {cell : Bool} (h : tfTile E s los bw q K ks cell = true) {θ : ℝ} (hq : SEnc tfP1 q θ)
    {u1 u2 : ℝ} (hlo : TfLo tfW tfP s.Dn s.m (tfw s.A u1 u2) bw los)
    (hD1 : 1 ≤ s.Dn) (hD : s.Dn ≤ 16) (hgU : s.gU ≤ tfGX)
    {j : ℕ} (hj : j < s.m) (hks : j ∉ ks)
    (hw0 : 0 ≤ tfw s.A u1 u2 j) (hw1 : tfw s.A u1 u2 j ≤ 1) :
    ∃ Eo lo hi : ℕ, ∃ c : ℝ, 86 ≤ Eo ∧ Eo ≤ 214 ∧ tfKc cell E Eo ≤ 2 ^ 33 ∧ 0 < c ∧ c < π / 2 ∧
      tan c = tan (if s.neg then -θ else θ) ∧ c + tfw s.A u1 u2 j * (1 / 2 ^ s.gU) < π / 2 ∧
      TfLaneOK cell (min Eo 150) lo hi (cdiv (2 ^ (tfP + 2) * tfKc cell E Eo) (2 ^ tfM)) ∧
      (lo : ℝ) ≤ 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * tan (c + tfw s.A u1 u2 j * (1 / 2 ^ s.gU))) ∧
      2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * tan (c + tfw s.A u1 u2 j * (1 / 2 ^ s.gU))) ≤ hi := by
  unfold tfTile at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i Eo t hst
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨hEo, hK33⟩, hcfg⟩, htn⟩, hblk⟩ := h
    have hq' : SEnc tfP1 (if s.neg then q.neg else q) (if s.neg then -θ else θ) := by
      by_cases hn : s.neg = true
      · simp only [hn, ↓reduceIte]; exact neg_enc hq
      · simp only [Bool.not_eq_true] at hn; simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact hq
    obtain ⟨hty, h86, -, ht1, ht2⟩ := tfStart_spec hq' hst
    generalize (if s.neg then -θ else θ) = y at hty ht1 ht2 ⊢
    set c := arctan (tan y)
    have hc0 : 0 < c := arctan_pos.2 hty
    have hcπ : c < π / 2 := arctan_lt_pi_div_two _
    have htc : tan c = tan y := tan_arctan _
    set C := tfCc cell E Eo s.Dn
    set G := tfG s.Dn s.gU Eo
    set w := tfw s.A u1 u2 j
    set U : ℝ := 1 / 2 ^ s.gU
    have hsig : sigTn C G = (2 : ℝ) ^ ((150 : ℤ) - Eo) := sigTn_tf cell E Eo s.Dn s.gU
    have hlin : G.lin = false := rfl
    have hCP : C.P = tfP := rfl
    have hfc : fTn G.lin c = tan c := by simp [fTn, hlin]
    have hTn : TnEnc C G c t := ⟨hc0.le, fun _ => hcπ, by rw [hfc, hsig, hCP, htc]; exact ht1,
      by rw [hfc, hsig, hCP, htc]; exact ht2⟩
    have hU : UEnc G U := uEnc_tf hgU
    have he : G.e0 ≤ C.P + (150 - C.E) := by
      show Eo - 150 ≤ tfP + (150 - min Eo 150)
      have : tfP = 64 := rfl
      omega
    have hv : tfAtV C G t = tnAt C G t := tfAtV_eq hlin hD t
    rw [hv] at hblk
    obtain ⟨-, -, -, -, -, hK, -, -, -⟩ := cfgOK_facts hcfg
    have hrs : ∀ i < s.Dn, los.getD i 0 < 2 ^ (tfW * s.m) ∧
        ∀ k < s.m, lane tfW k (los.getD i 0) < 2 ^ (tfP + 1) := fun i hi =>
      ⟨(hlo.2 i hi).1, fun k hk => ((hlo.2 i hi).2 k hk).1⟩
    obtain ⟨he', htt, hal, hlane⟩ := tfBlock_soundG (C := C) hK (show tfM ≤ tfP + 2 by decide) hD hrs hblk hj hks
    have hT2 : 2 ^ tnS C G * fTn G.lin c ≤ t.2 := by
      have e := two_pow_tnS he
      calc (2 : ℝ) ^ tnS C G * fTn G.lin c = 2 ^ C.P * (sigTn C G * fTn G.lin c) := by rw [e]; ring
        _ ≤ t.2 := hTn.2.2.2
    obtain ⟨hcu, r, hr, hser⟩ := tn_series (S := tnS C G) hD1 hTn.1 hTn.2.1 hU hT2
      (tnOK_facts htn) hw0 hw1
    have hσ : 0 < sigTn C G := by rw [hsig]; positivity
    have heps := tnview_eps he htn
    have hreal := tf_lane_real (P := tfP) (D := s.Dn) (bw := bw)
      (L := fun i => lane tfW j (los.getD i 0)) (aL := fun i => (tnAt C G t).aLo.getD (2 * i) 0)
      (aH := fun i => (tnAt C G t).aHi.getD (2 * i) 0) (x := w) (T := sigTn C G * tan c)
      (rr := sigTn C G * r) (cf := fun i => cfTn C G c U (2 * i))
      (fun i => cfTn_nonneg hTn.1 hTn.2.1 hU.nonneg _)
      (fun i hi => by
        obtain ⟨a, b, c'⟩ := (hlo.2 i hi).2 j hj
        exact ⟨b, c', a⟩)
      (fun i hi => by
        have := tnview_coef he hTn hU (k := 2 * i) (show 2 * i < 2 * s.Dn by omega)
        exact ⟨this.1, this.2, hal i hi⟩)
      (by rw [tnAt_tLo, ← hfc, ← hCP]; exact hTn.2.2.1)
      (by rw [tnAt_tHi, ← hfc, ← hCP]; exact hTn.2.2.2)
      he' htt
      (by
        rw [abs_mul, abs_of_pos hσ]
        refine le_trans ?_ heps
        rw [hCP]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hσ.le) (by positivity))
    have hval : sigTn C G * tan c + ∑ i ∈ Finset.range s.Dn, cfTn C G c U (2 * i) * w ^ (i + 1) +
        sigTn C G * r = 2 ^ ((150 : ℤ) - Eo) * tan (c + w * U) := by
      have hs : ∀ i, cfTn C G c U (2 * i) = sigTn C G * alphaTn G.lin c U (i + 1) := fun i => by
        simp only [cfTn, show 2 * i % 2 = 0 by omega, show 2 * i / 2 = i by omega, ↓reduceIte]
      simp only [hs]
      rw [← hsig, show tan (c + w * U) = fTn G.lin (c + w * U) by simp [fTn, hlin], hser, hfc]
      simp only [mul_add, Finset.mul_sum, mul_assoc]
    rw [hval] at hreal
    have hwU : w * U ≤ U := mul_le_of_le_one_left hU.nonneg hw1
    have hcu' := hcu hlin
    refine ⟨Eo, _, _, c, h86, hEo, hK33, hc0, hcπ, by rw [htc], by linarith only [hcu', hwU], hlane,
      hreal.1, hreal.2⟩
  · exact absurd h (by simp)

set_option maxRecDepth 20000 in
/-- `tfTile_laneG` against the midpoints of the binary32 grid. -/
theorem tfTile_lane {E : ℕ} {s : TfShape} {los : List ℕ} {bw : ℕ} {q : SQ} {K : ℕ} {ks : List ℕ}
    (h : tfTile E s los bw q K ks = true) {θ : ℝ} (hq : SEnc tfP1 q θ)
    {u1 u2 : ℝ} (hlo : TfLo tfW tfP s.Dn s.m (tfw s.A u1 u2) bw los)
    (hD1 : 1 ≤ s.Dn) (hD : s.Dn ≤ 16) (hgU : s.gU ≤ tfGX)
    {j : ℕ} (hj : j < s.m) (hks : j ∉ ks)
    (hw0 : 0 ≤ tfw s.A u1 u2 j) (hw1 : tfw s.A u1 u2 j ≤ 1) :
    ∃ Eo lo hi : ℕ, ∃ c : ℝ, 86 ≤ Eo ∧ Eo ≤ 214 ∧ tfK E Eo ≤ 2 ^ 33 ∧ 0 < c ∧ c < π / 2 ∧
      tan c = tan (if s.neg then -θ else θ) ∧ c + tfw s.A u1 u2 j * (1 / 2 ^ s.gU) < π / 2 ∧
      LaneOK false tfP (min Eo 150) lo hi (cdiv (2 ^ (tfP + 2) * tfK E Eo) (2 ^ tfM)) ∧
      (lo : ℝ) ≤ 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * tan (c + tfw s.A u1 u2 j * (1 / 2 ^ s.gU))) ∧
      2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * tan (c + tfw s.A u1 u2 j * (1 / 2 ^ s.gU))) ≤ hi := by
  obtain ⟨Eo, lo, hi, c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
    tfTile_laneG h hq hlo hD1 hD hgU hj hks hw0 hw1
  exact ⟨Eo, lo, hi, c, a1, a2, a3, a4, a5, a6, a7, a8.laneOK, a9, a10⟩

/-! ## The geometry of a shape -/

/-- The facts of `tfShapeOK`. -/
theorem tfShapeOK_facts {cs : List SQ} {s : TfShape} (h : tfShapeOK cs s = true) :
    1 ≤ s.A ∧ 1 ≤ s.Dn ∧ s.Dn ≤ 16 ∧ s.gU + s.LB ≤ tfGX ∧
    2 ^ s.Dn * (2 ^ clog2 s.A) ^ s.Dn * 2 ^ 5 ≤ 2 ^ tfW ∧
    (∀ i < s.Dn, (s.A - 1) ^ (i + 1) *
      cdiv (s.d1h ^ (i + 1) * 2 ^ (tfP + tfKA)) (2 ^ ((i + 1) * (tfGX - s.gU))) < 2 ^ (tfW - 1)) ∧
    ((s.A - 1) * s.d1h + (2 ^ s.LB - 1) * s.d2h) * 2 ^ s.gU ≤ 2 ^ tfGX ∧
    tfDelta cs (s.sg s.m1) s.d1l s.d1h = true ∧ tfDelta cs (s.sg s.m2) s.d2l s.d2h = true := by
  simp only [tfShapeOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun i hi => ?_, h7, h8, h9⟩
  have := all_range h6 hi
  simpa only [Nat.blt_eq] using this

/-- `u = δ·2^gU` from `dl/2^GX < δ < dh/2^GX`, at the doubling level `lv`. -/
private theorem u_bounds {GX dl dh gU lv : ℕ} {δ : ℝ} (hg : gU + lv ≤ GX) (h1 : (dl : ℝ) / 2 ^ GX < δ)
    (h2 : δ < dh / 2 ^ GX) :
    (dl : ℝ) / 2 ^ (GX - gU - lv) ≤ 2 ^ lv * (δ * 2 ^ gU) ∧
      2 ^ lv * (δ * 2 ^ gU) ≤ (dh : ℝ) / 2 ^ (GX - gU - lv) := by
  have e : ∀ a : ℝ, a / 2 ^ (GX - gU - lv) = 2 ^ lv * (a / 2 ^ GX * 2 ^ gU) := fun a => by
    have : (2 : ℝ) ^ GX = 2 ^ (GX - gU - lv) * 2 ^ gU * 2 ^ lv := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this]; field_simp
  rw [e, e]
  have hp : (0 : ℝ) < 2 ^ lv := by positivity
  have hq : (0 : ℝ) < 2 ^ gU := by positivity
  constructor
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1.le hq.le) hp.le
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2.le hq.le) hp.le

set_option maxRecDepth 20000 in
/-- **The geometry of a passing shape**: its steps `σ·m_i·d ≡ δ_i (mod π)`, the rows enclose
`2^P·w^n`, `w_j = (a·δ1 + b·δ2)·2^gU ∈ [0, 1]`. -/
theorem tfShape_geo {cs : List SQ} {d : ℝ} (hcs : SEncList tfP1 cs d) (hl : cs.length = 25)
    {s : TfShape} (h : tfShapeOK cs s = true) :
    ∃ δ1 δ2 : ℝ, ∃ k1 k2 : ℤ, (s.sg s.m1 : ℝ) * d = δ1 + k1 * π ∧ (s.sg s.m2 : ℝ) * d = δ2 + k2 * π ∧
      0 < δ1 ∧ 0 < δ2 ∧
      (∀ j < s.m, 0 ≤ tfw s.A (δ1 * 2 ^ s.gU) (δ2 * 2 ^ s.gU) j ∧
        tfw s.A (δ1 * 2 ^ s.gU) (δ2 * 2 ^ s.gU) j ≤ 1) ∧
      ∀ {bw : ℕ} {los : List ℕ}, tfRowsLo s bw = some los →
        TfLo tfW tfP s.Dn s.m (tfw s.A (δ1 * 2 ^ s.gU) (δ2 * 2 ^ s.gU)) bw los := by
  obtain ⟨hA, hD1, hD, hgL, hB, hcA, hw, hd1, hd2⟩ := tfShapeOK_facts h
  obtain ⟨δ1, k1, a1, a2, -, e1⟩ := tfDelta_spec hcs hl hd1
  obtain ⟨δ2, k2, b1, b2, -, e2⟩ := tfDelta_spec hcs hl hd2
  have hG : (0 : ℝ) < 2 ^ tfGX := by positivity
  have hle : ∀ {dl dh : ℕ} {δ : ℝ}, (dl : ℝ) / 2 ^ tfGX < δ → δ < dh / 2 ^ tfGX → dl ≤ dh :=
    fun {dl dh δ} h1 h2 => by
      have : (dl : ℝ) / 2 ^ tfGX < dh / 2 ^ tfGX := h1.trans h2
      rw [div_lt_div_iff_of_pos_right hG] at this
      exact_mod_cast this.le
  have hδ0 : ∀ {dl : ℕ} {δ : ℝ}, (dl : ℝ) / 2 ^ tfGX < δ → 0 < δ := fun h1 =>
    lt_of_le_of_lt (by positivity) h1
  have hu1 : 0 ≤ δ1 * 2 ^ s.gU := by have := hδ0 a1; positivity
  have hu2 : 0 ≤ δ2 * 2 ^ s.gU := by have := hδ0 b1; positivity
  refine ⟨δ1, δ2, k1, k2, e1, e2, hδ0 a1, hδ0 b1, fun j hj => ⟨tfw_nonneg hu1 hu2 j, ?_⟩,
    fun {bw los} hr => ?_⟩
  · -- `w_j ≤ ((A-1)·d1h + (2^LB-1)·d2h)·2^gU/2^GX ≤ 1`
    have hja : j % s.A ≤ s.A - 1 := by have := Nat.mod_lt j (show 0 < s.A by omega); omega
    have hjb : j / s.A ≤ 2 ^ s.LB - 1 := by
      have : j / s.A < 2 ^ s.LB := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; unfold TfShape.m at hj; linarith
      omega
    have hwr : (((s.A - 1) * s.d1h + (2 ^ s.LB - 1) * s.d2h) * 2 ^ s.gU : ℕ) ≤ (2 ^ tfGX : ℝ) := by
      exact_mod_cast hw
    have hq : (0 : ℝ) < 2 ^ s.gU := by positivity
    unfold tfw
    have c1 : ((j % s.A : ℕ) : ℝ) * (δ1 * 2 ^ s.gU) ≤ ((s.A - 1 : ℕ) : ℝ) * (s.d1h / 2 ^ tfGX * 2 ^ s.gU) :=
      mul_le_mul (by exact_mod_cast hja) (mul_le_mul_of_nonneg_right a2.le hq.le) hu1 (Nat.cast_nonneg _)
    have c2 : ((j / s.A : ℕ) : ℝ) * (δ2 * 2 ^ s.gU) ≤ ((2 ^ s.LB - 1 : ℕ) : ℝ) * (s.d2h / 2 ^ tfGX * 2 ^ s.gU) :=
      mul_le_mul (by exact_mod_cast hjb) (mul_le_mul_of_nonneg_right b2.le hq.le) hu2 (Nat.cast_nonneg _)
    have e : ((s.A - 1 : ℕ) : ℝ) * (s.d1h / 2 ^ tfGX * 2 ^ s.gU) +
        ((2 ^ s.LB - 1 : ℕ) : ℝ) * (s.d2h / 2 ^ tfGX * 2 ^ s.gU) =
        (((s.A - 1) * s.d1h + (2 ^ s.LB - 1) * s.d2h) * 2 ^ s.gU : ℕ) / 2 ^ tfGX := by
      push_cast; field_simp
    have : (((s.A - 1) * s.d1h + (2 ^ s.LB - 1) * s.d2h) * 2 ^ s.gU : ℕ) / (2 ^ tfGX : ℝ) ≤ 1 := by
      rw [div_le_one hG]; exact hwr
    linarith only [c1, c2, e, this]
  · obtain ⟨l1, l2⟩ := u_bounds (dl := s.d1l) (dh := s.d1h) (gU := s.gU) (lv := 0) (by omega) a1 a2
    simp only [pow_zero, one_mul, Nat.sub_zero] at l1 l2
    exact tfRowsLo_spec s hA hD1 hD hB hcA (hle a1 a2) (hle b1 b2) l1 l2 hu2
      (fun lv hlv => u_bounds (by omega) b1 b2) hr

end Mathri.F32
