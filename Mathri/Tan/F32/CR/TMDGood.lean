/-
A lane of a passing tile of the binary32 `tan` TMD proof satisfies the axiom's statement at its
input (`tile_good`).
-/
module

public import Mathri.Tan.F32.CR.TMDMargin
public import Mathri.F32.Cell
import Mathri.F32.CellReal
import Mathri.F32.SinCell

@[expose] public section

open Real

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics.Packed
open Mathri.LaneGeo

set_option maxRecDepth 20000

/-- The statement of the axiom at `x`, outside the hard cases. -/
def TfGood (x : ℝ) : Prop :=
  Model.roundAt fmt (tan x - Mathri.TMD.tanfB x) = Model.roundAt fmt (tan x + Mathri.TMD.tanfB x)

private theorem tanfB_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Mathri.TMD.tanfB x := by
  unfold Mathri.TMD.tanfB Mathri.TMD.tanfH
  have : 0 ≤ (if x < 2 ^ 20 then x / 2 ^ 80 else 1 / 2 ^ 90 : ℝ) := by split_ifs <;> positivity
  positivity

/-- `TfGood` from `|tan x|`: both signs. -/
private theorem tfGood_of_abs {x : ℝ} (h : Model.roundAt fmt (|tan x| - Mathri.TMD.tanfB x) =
    Model.roundAt fmt (|tan x| + Mathri.TMD.tanfB x)) : TfGood x := by
  unfold TfGood
  rcases le_or_gt 0 (tan x) with hp | hn
  · rwa [abs_of_nonneg hp] at h
  · rw [abs_of_neg hn] at h
    rw [show tan x - Mathri.TMD.tanfB x = -(-tan x + Mathri.TMD.tanfB x) by ring,
      show tan x + Mathri.TMD.tanfB x = -(-tan x - Mathri.TMD.tanfB x) by ring,
      Model.roundAt_neg_nearest, Model.roundAt_neg_nearest, h]

/-- `tan (c + z) = tan (y + z)` when `tan c = tan y`. -/
private theorem tan_shift {c y z : ℝ} (h : tan c = tan y) (hc : cos c ≠ 0) (hy : cos y ≠ 0) :
    tan (c + z) = tan (y + z) := by
  have hs : sin (y - c) = 0 := by
    rw [sin_sub]
    have e1 : sin y = tan y * cos y := by rw [tan_eq_sin_div_cos]; field_simp
    have e2 : sin c = tan c * cos c := by rw [tan_eq_sin_div_cos]; field_simp
    rw [e1, e2, h]; ring
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hs
  rw [show c + z = y + z - k * π by linarith only [hk], tan_sub_int_mul_pi]

/-- `w_j·2^-gU = a·δ1 + b·δ2`. -/
private theorem tfw_U (A gU j : ℕ) (δ1 δ2 : ℝ) :
    tfw A (δ1 * 2 ^ gU) (δ2 * 2 ^ gU) j * (1 / 2 ^ gU) = (j % A : ℕ) * δ1 + (j / A : ℕ) * δ2 := by
  unfold tfw; field_simp

/-- A checked lane: `|tan x|` in its output binade, enclosed by the lanes, decides `x`. -/
private theorem good_of_tfLane {E Eo J lo hi : ℕ} (hJ : J < 2 ^ 23)
    (hok : LaneOK false tfP (min Eo 150) lo hi (cdiv (2 ^ (tfP + 2) * tfK E Eo) (2 ^ tfM)))
    (hK : tfK E Eo ≤ 2 ^ 33)
    (hlo : (lo : ℝ) ≤ 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * |tan (xOf E J)|))
    (hhi : 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * |tan (xOf E J)|) ≤ hi) : TfGood (xOf E J) := by
  set V := |tan (xOf E J)|
  have hlo1 : (2 : ℝ) ^ (tfP - 1) ≤ lo := by exact_mod_cast hok.lo_ge
  have hhi1 : (hi : ℝ) < 2 ^ (tfP + 2) := by exact_mod_cast hok.hi_lt
  have hP : (0 : ℝ) < 2 ^ tfP := by positivity
  have es : (2 : ℝ) ^ ((150 : ℤ) - Eo) * 2 ^ ((Eo : ℤ) - 150) = 1 := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have eV : V = 2 ^ ((Eo : ℤ) - 150) * (2 ^ ((150 : ℤ) - Eo) * V) := by
    rw [← mul_assoc, mul_comm (2 ^ ((Eo : ℤ) - 150) : ℝ), es, one_mul]
  have hz := zpow_pos (by norm_num : (0 : ℝ) < 2) ((Eo : ℤ) - 150)
  have hV1 : (2 : ℝ) ^ ((Eo : ℤ) - 151) ≤ V := by
    have a : (2 : ℝ) ^ (tfP - 1) ≤ 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * V) := hlo1.trans hlo
    have b : (2 : ℝ) ^ (tfP - 1) = 2 ^ tfP * 2 ^ (-1 : ℤ) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1
    rw [b] at a
    have c := le_of_mul_le_mul_left a hP
    calc (2 : ℝ) ^ ((Eo : ℤ) - 151) = 2 ^ ((Eo : ℤ) - 150) * 2 ^ (-1 : ℤ) := by
          rw [← zpow_add₀ (by norm_num)]; congr 1; ring
      _ ≤ 2 ^ ((Eo : ℤ) - 150) * (2 ^ ((150 : ℤ) - Eo) * V) := mul_le_mul_of_nonneg_left c hz.le
      _ = V := eV.symm
  have hV2 : V < 2 ^ ((Eo : ℤ) - 148) := by
    have a : 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * V) < 2 ^ tfP * 2 ^ (2 : ℤ) := by
      have := hhi.trans_lt hhi1
      rwa [pow_add, show (2 : ℝ) ^ 2 = 2 ^ (2 : ℤ) by norm_num] at this
    have c := lt_of_mul_lt_mul_left a hP.le
    calc V = 2 ^ ((Eo : ℤ) - 150) * (2 ^ ((150 : ℤ) - Eo) * V) := eV
      _ < 2 ^ ((Eo : ℤ) - 150) * 2 ^ (2 : ℤ) := mul_lt_mul_of_pos_left c hz
      _ = 2 ^ ((Eo : ℤ) - 148) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have hb := tanfB_le (E := E) (Eo := Eo) hJ hV1 hV2
  have hx0 : 0 ≤ xOf E J := le_trans (by positivity) (le_xOf E J)
  exact tfGood_of_abs (tf_round hok hK hlo hhi (tanfB_nonneg hx0) hb)

/-! ## Against the 25-bit grid -/

/-- The statement of the cell axiom at `V = |tan x|`, outside its listed inputs:
`V ± 2^-47·V` lie strictly inside one cell of the 25-bit grid. -/
def TfCellV (V : ℝ) : Prop :=
  ∃ n : ℕ, g25 n < V - 1 / 2 ^ 47 * V ∧ V + 1 / 2 ^ 47 * V < g25 (n + 1)

/-- The statement of the axiom at `x` that a lane decides: `TfGood`, or `TfCellV |tan x|`. -/
def TfGoodG (cell : Bool) (x : ℝ) : Prop := if cell then TfCellV |tan x| else TfGood x

/-- `SepPt` is `SepCell` with a tighter margin. -/
theorem sepCell_of_sepPt {s lo hi mg : ℕ} (h : SepPt s lo hi mg) : SepCell s lo hi mg :=
  ⟨lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)), h.2⟩

/-- **A lane separated from the 25-bit grid** of its binade `dd`, `s = 39 + dd`, the lane
`2^P·2^(150-Eo)·V`, with the margin of `2^-47·V`. -/
private theorem cell_of_sep {s dd Eo lo hi mg : ℕ} (hs : s = 39 + dd) (hEo : 86 ≤ Eo)
    (hsep : SepCell s lo hi mg) {V : ℝ} (hV0 : 0 ≤ V)
    (hlo : (lo : ℝ) ≤ 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * V))
    (hhi : 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * V) ≤ hi)
    (hmg : 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * (1 / 2 ^ 47 * V)) ≤ mg)
    (hV : (2 : ℝ) ^ (tfP + dd - 1) ≤ 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * V)) : TfCellV V := by
  set z : ℝ := 2 ^ ((150 : ℤ) - Eo)
  have hz : 0 < z := by positivity
  obtain ⟨hQ1, c1, c2⟩ := sepCell_cell (P := tfP) hsep (y := z * V) (b := z * (1 / 2 ^ 47 * V))
    hlo hhi hmg
  set Q := (hi + mg + 2 ^ s) / 2 ^ s
  set e : ℤ := (s : ℤ) - tfP - 150 + Eo
  have ee : (2 : ℝ) ^ ((s : ℤ) - tfP) = z * 2 ^ e := by
    simp only [z, e]; rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  rw [ee] at c1 c2
  have hb0 : 0 ≤ 1 / 2 ^ 47 * V := by positivity
  have d1 : (((Q - 1 : ℕ) : ℤ) : ℝ) * 2 ^ e < V - 1 / 2 ^ 47 * V := by
    have : z * ((((Q - 1 : ℕ) : ℤ) : ℝ) * 2 ^ e) < z * (V - 1 / 2 ^ 47 * V) := by
      push_cast; linarith only [c1]
    exact lt_of_mul_lt_mul_left this hz.le
  have d2 : V + 1 / 2 ^ 47 * V < ((((Q - 1 : ℕ) : ℤ) : ℝ) + 1) * 2 ^ e := by
    have eQ : (((Q - 1 : ℕ) : ℤ) : ℝ) + 1 = (Q : ℝ) := by
      push_cast [Nat.cast_sub hQ1]; ring
    rw [eQ]
    have : z * (V + 1 / 2 ^ 47 * V) < z * ((Q : ℝ) * 2 ^ e) := by linarith only [c2]
    exact lt_of_mul_lt_mul_left this hz.le
  have hP : tfP = 64 := rfl
  have he : -150 ≤ e := by simp only [e, hP, hs]; push_cast; omega
  have hw : (2 : ℝ) ^ (e + 24) ≤ V := by
    have a : (2 : ℝ) ^ (tfP + dd - 1) = 2 ^ tfP * (z * 2 ^ (e + 24)) := by
      simp only [z, e]
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1; simp only [hP, hs]; push_cast [show 1 ≤ 64 + dd by omega]; ring
    rw [a] at hV
    have := le_of_mul_le_mul_left hV (by positivity)
    exact le_of_mul_le_mul_left this hz
  exact cell_g25 he hw hb0 d1 d2

/-- **A checked lane against the 25-bit grid**: `|tan x|` in its output binade `Eo`, enclosed by
the lanes, lies with `±2^-47·|tan x|` inside one cell. -/
private theorem cell_of_tfLane {Eo lo hi : ℕ} (hEo : 86 ≤ Eo)
    (hok : TfLaneOK true (min Eo 150) lo hi (cdiv (2 ^ (tfP + 2) * 8192) (2 ^ tfM)))
    {V : ℝ} (hV0 : 0 ≤ V) (hlo : (lo : ℝ) ≤ 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * V))
    (hhi : 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * V) ≤ hi) : TfCellV V := by
  have hmg : cdiv (2 ^ (tfP + 2) * 8192) (2 ^ tfM) = 2 ^ 19 := by decide
  rw [hmg] at hok
  set Y := 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * V)
  have hhi1 : (hi : ℝ) < 2 ^ (tfP + 2) := by exact_mod_cast hok.hi_lt
  have hlo1 : (2 : ℝ) ^ (tfP - 1) ≤ lo := by exact_mod_cast hok.lo_ge
  have hm : 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * (1 / 2 ^ 47 * V)) ≤ ((2 ^ 19 : ℕ) : ℝ) := by
    have : 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * (1 / 2 ^ 47 * V)) = Y / 2 ^ 47 := by
      simp only [Y]; ring
    rw [this, div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (tfP + 2) = ((2 ^ 19 : ℕ) : ℝ) * 2 ^ 47 := by norm_num [tfP]
    linarith only [hhi, hhi1, this]
  have gs : ∀ dd ≤ 2, tfGs true (min Eo 150) dd = 39 + dd := fun dd hdd => by
    unfold tfGs gridS; simp only [↓reduceIte, tfP]; omega
  have go : ∀ dd ≤ 2, (2 : ℝ) ^ (tfP + dd - 1) ≤ Y →
      SepG true (tfGs true (min Eo 150) dd) lo hi (2 ^ 19) → TfCellV V := fun dd hdd hY hsp =>
    cell_of_sep (gs dd hdd) hEo (sepCell_of_sepPt hsp) hV0 hlo hhi hm hY
  have hly : (2 : ℝ) ^ (tfP - 1) ≤ Y := hlo1.trans hlo
  rcases lt_or_ge Y (2 ^ tfP) with h | h
  · refine go 0 (by norm_num) (by simpa using hly) (hok.sep0 ?_)
    have : (lo : ℝ) < 2 ^ tfP := lt_of_le_of_lt hlo h
    exact_mod_cast this
  rcases lt_or_ge Y (2 ^ (tfP + 1)) with h' | h'
  · refine go 1 (by norm_num) (by simpa using h) (hok.sep1 ?_)
    have : (lo : ℝ) < 2 ^ (tfP + 1) := lt_of_le_of_lt hlo h'
    exact_mod_cast this
  · refine go 2 (by norm_num) (by rwa [show tfP + 2 - 1 = tfP + 1 by decide]) (hok.sep2 ?_)
    have : (2 : ℝ) ^ (tfP + 1) ≤ hi := h'.trans hhi
    exact_mod_cast this

/-- **A lane of a passing tile** decides its input: lane `j` of the tile of shape `s` at `K`, at
`J = K - 2^23 + a·m1 + b·m2`. -/
private theorem tile_good {E K : ℕ} {cs : List SQ} {s : TfShape} {los : List ℕ} {bw : ℕ} {q : SQ}
    {ks : List ℕ} {cell : Bool} (hcs : SEncList tfP1 cs (2 ^ ((E : ℤ) - 150))) (hl : cs.length = 25)
    (hs : tfShapeOK cs s = true) (hr : tfRowsLo s bw = some los)
    (hq : SEnc tfP1 q (K * 2 ^ ((E : ℤ) - 150))) (h : tfTile E s los bw q K ks cell = true)
    {j : ℕ} (hj : j < s.m) (hks : j ∉ ks) {J : ℕ} (hJ : J < 2 ^ 23)
    (hJe : (J : ℤ) = K - 2 ^ 23 + tfOff s j) : TfGoodG cell (xOf E J) := by
  obtain ⟨hA, hD1, hD, hgL, -, -, -, -, -⟩ := tfShapeOK_facts hs
  obtain ⟨δ1, δ2, k1, k2, e1, e2, -, -, hw, hlo⟩ := tfShape_geo hcs hl hs
  obtain ⟨Eo, lo, hi, c, h86, -, hK, hc0, hcπ, htc, hcu, hok, hl1, hl2⟩ :=
    tfTile_laneG h hq (hlo hr) hD1 hD (by omega) hj hks (hw j hj).1 (hw j hj).2
  set d : ℝ := 2 ^ ((E : ℤ) - 150)
  set θ : ℝ := K * d
  set σ : ℝ := if s.neg then -1 else 1
  have hσ : ∀ m : ℤ, ((s.sg m : ℤ) : ℝ) = σ * m := fun m => by
    simp only [TfShape.sg, σ]; split <;> push_cast <;> ring
  have hy : (if s.neg then -θ else θ) = σ * θ := by simp only [σ]; split <;> ring
  rw [hy] at htc
  set a := j % s.A
  set b := j / s.A
  -- the lane's angle: `c + w·U ≡ σ·x (mod π)`
  have hwU := tfw_U s.A s.gU j δ1 δ2
  have hx : xOf E J = (K + tfOff s j : ℝ) * d := by
    unfold xOf
    have : ((2 ^ 23 + J : ℕ) : ℝ) = (K : ℤ) + tfOff s j := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hJe
      push_cast at this ⊢; linarith only [this]
    rw [this]; push_cast; ring
  have hoff : σ * (tfOff s j : ℝ) * d = a * δ1 + b * δ2 + ((a * k1 + b * k2 : ℤ) : ℝ) * π := by
    unfold tfOff
    rw [hσ] at e1 e2
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have : σ * ((a : ℝ) * s.m1 + (b : ℝ) * s.m2) * d = a * (σ * s.m1 * d) + b * (σ * s.m2 * d) := by ring
    rw [this, e1, e2]; ring
  have hcy : cos (σ * θ) ≠ 0 := by
    intro h0
    have : tan c = 0 := by rw [htc, tan_eq_sin_div_cos, h0, div_zero]
    have : 0 < tan c := tan_pos_of_pos_of_lt_pi_div_two hc0 hcπ
    linarith
  have hcc : cos c ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith only [hc0, pi_pos], hcπ⟩).ne'
  have hangle : tan (c + tfw s.A (δ1 * 2 ^ s.gU) (δ2 * 2 ^ s.gU) j * (1 / 2 ^ s.gU)) =
      σ * tan (xOf E J) := by
    rw [tan_shift htc hcc hcy, hwU]
    have : σ * θ + ((a : ℝ) * δ1 + b * δ2) = σ * xOf E J - ((a * k1 + b * k2 : ℤ) : ℝ) * π := by
      rw [hx]; simp only [θ]; linarith only [hoff]
    rw [this, tan_sub_int_mul_pi]
    simp only [σ]; split
    · rw [neg_one_mul, tan_neg]; ring
    · rw [one_mul, one_mul]
  -- `|tan x|` is the lane's value
  have hpos : 0 < tan (c + tfw s.A (δ1 * 2 ^ s.gU) (δ2 * 2 ^ s.gU) j * (1 / 2 ^ s.gU)) :=
    tan_pos_of_pos_of_lt_pi_div_two (by
      have := (hw j hj).1
      have : 0 ≤ tfw s.A (δ1 * 2 ^ s.gU) (δ2 * 2 ^ s.gU) j * (1 / 2 ^ s.gU) := by positivity
      linarith only [this, hc0]) hcu
  have habs : |tan (xOf E J)| = tan (c + tfw s.A (δ1 * 2 ^ s.gU) (δ2 * 2 ^ s.gU) j * (1 / 2 ^ s.gU)) := by
    rw [hangle] at hpos ⊢
    simp only [σ] at hpos ⊢
    by_cases hn : s.neg = true
    · simp only [hn, ↓reduceIte, neg_one_mul] at hpos ⊢
      rw [abs_of_neg (by linarith only [hpos])]
    · simp only [hn, Bool.false_eq_true, ↓reduceIte, one_mul] at hpos ⊢
      exact abs_of_pos hpos
  rw [← habs] at hl1 hl2
  cases cell
  · exact good_of_tfLane hJ hok.laneOK hK hl1 hl2
  · exact cell_of_tfLane h86 hok (abs_nonneg _) hl1 hl2

/-! ## Lanes alone -/

/-- `good_of_lane27` with the middle binade checked only when the enclosure reaches it. -/
private theorem good_of_sep27 {P E lo hi mg : ℕ} (hP : 26 ≤ P) (hlo1 : 2 ^ (P - 1) ≤ lo)
    (hhi1 : hi < 2 ^ (P + 2)) (s0 : lo < 2 ^ P → Sep (gridS P E 0) lo hi mg)
    (s1 : lo < 2 ^ (P + 1) → 2 ^ P ≤ hi → Sep (gridS P E 1) lo hi mg)
    (s2 : 2 ^ (P + 1) ≤ hi → Sep (gridS P E 2) lo hi mg) {V b : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)))
    (hhi : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) ≤ hi)
    (hb0 : 0 ≤ b) (hbm : 2 ^ P * (b / 2 ^ ((E : ℤ) - 150)) ≤ mg) (hbV : b ≤ V / 2 ^ 27) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := by
  have hlo1' : (2 : ℝ) ^ (P - 1) ≤ lo := by exact_mod_cast hlo1
  have hhi1' : (hi : ℝ) < 2 ^ (P + 2) := by exact_mod_cast hhi1
  set y := 2 ^ P * (V / 2 ^ ((E : ℤ) - 150))
  have go : ∀ dd : ℕ, (2 : ℝ) ^ (P + dd - 1) ≤ y → y < 2 ^ (P + dd) →
      Sep (gridS P E dd) lo hi mg →
      Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := fun dd h1 h2 hs => by
    obtain ⟨b1, b2⟩ := binade_of dd h1 h2 (by omega)
    exact good_of_near27 (by omega) b1 b2 hb0 hbV
      (near_of_sep hP (gridS_pos hP) hs hlo hhi hb0 hbm)
  have hly : (2 : ℝ) ^ (P - 1) ≤ y := hlo1'.trans hlo
  have hyh : y < 2 ^ (P + 2) := lt_of_le_of_lt hhi hhi1'
  rcases lt_or_ge y (2 ^ P) with h | h
  · refine go 0 (by simpa using hly) (by simpa using h) (s0 ?_)
    have : (lo : ℝ) < 2 ^ P := lt_of_le_of_lt hlo h
    exact_mod_cast this
  rcases lt_or_ge y (2 ^ (P + 1)) with h' | h'
  · refine go 1 (by simpa using h) h' (s1 ?_ ?_)
    · have : (lo : ℝ) < 2 ^ (P + 1) := lt_of_le_of_lt hlo h'
      exact_mod_cast this
    · have : (2 : ℝ) ^ P ≤ hi := h.trans hhi
      exact_mod_cast this
  · refine go 2 (by rwa [show P + 2 - 1 = P + 1 by omega]) hyh (s2 ?_)
    have : (2 : ℝ) ^ (P + 1) ≤ hi := h'.trans hhi
    exact_mod_cast this

/-- The axiom's `h` at lane `J` is `tfH`. -/
private theorem tanfH_le_tfH {E J : ℕ} (hJ : J < 2 ^ 23) :
    Mathri.TMD.tanfH (xOf E J) ≤ ((tfH E J).1 : ℝ) / 2 ^ (tfH E J).2 := by
  unfold Mathri.TMD.tanfH tfH
  have h1 := le_xOf E J
  have h2 := xOf_lt E J hJ
  split_ifs with hx hE hE
  · unfold xOf
    have e : (2 : ℝ) ^ ((E : ℤ) - 150) * 2 ^ (230 - E) = 2 ^ 80 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_natCast]; congr 1; push_cast [show E ≤ 230 by omega]; ring
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, e]
  · exfalso
    have : (2 : ℝ) ^ (20 : ℤ) ≤ 2 ^ ((E : ℤ) - 127) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ (20 : ℤ) = 2 ^ 20 := by norm_num
    linarith only [h1, hx, this, ‹(2 : ℝ) ^ (20 : ℤ) ≤ 2 ^ ((E : ℤ) - 127)›]
  · exfalso
    have : (2 : ℝ) ^ ((E : ℤ) - 126) ≤ 2 ^ (20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ (20 : ℤ) = 2 ^ 20 := by norm_num
    linarith only [h2, hx, this, ‹(2 : ℝ) ^ ((E : ℤ) - 126) ≤ 2 ^ (20 : ℤ)›]
  · simp

/-- **A lane checked alone** decides its input. -/
theorem tfLone_good {E J : ℕ} (hJ : J < 2 ^ 23) {q : SQ} (hq : SEnc tfP1 q (xOf E J))
    (h : tfLone E J q = true) : TfGood (xOf E J) := by
  have hH := tanfH_le_tfH (E := E) hJ
  have hx0 : 0 ≤ xOf E J := le_trans (by positivity) (le_xOf E J)
  have hB0 := tanfB_nonneg hx0
  have hH0 : 0 ≤ Mathri.TMD.tanfH (xOf E J) := by
    unfold Mathri.TMD.tanfH; split_ifs <;> positivity
  obtain ⟨c1, c2, cp, hc⟩ : ∃ c1 c2 cp, absEnc q.cLo q.cHi = some (c1, c2, cp) := by
    cases e : absEnc q.cLo q.cHi with
    | none => simp [tfLone, e] at h
    | some v => exact ⟨v.1, v.2.1, v.2.2, rfl⟩
  obtain ⟨pos, t, ht⟩ : ∃ pos t, tfTanRaw q = some (pos, t) := by
    cases e : tfTanRaw q with
    | none => simp [tfLone, e, hc] at h
    | some v => exact ⟨v.1, v.2, rfl⟩
  unfold tfLone at h
  rw [hc, ht] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at h
  generalize hk : Nat.log2 t.1 + 1 - tfP = k at h
  obtain ⟨-, ⟨⟨⟨⟨⟨⟨hlo1, hhi1⟩, hkP⟩, hmg⟩, s0⟩, s1⟩, s2⟩⟩ := h
  obtain ⟨hc0, hc1, -, -, -⟩ := absEnc_spec hq.1 hq.2.1 hc
  obtain ⟨hcos, ht1, ht2, -, -⟩ := tfTanRaw_spec hq ht
  set V := |tan (xOf E J)|
  set H := Mathri.TMD.tanfH (xOf E J)
  have hP : (0 : ℝ) < 2 ^ tfP1 := by positivity
  have hc0' : (0 : ℝ) < c1 := by exact_mod_cast hc0
  have hca : 0 < |cos (xOf E J)| := abs_pos.2 hcos
  -- the scale `σ = 2^(P+64-k)`
  have hσ : (2 : ℝ) ^ (tfP + 64) / 2 ^ k = ((2 ^ (tfP + 64 - k) : ℕ) : ℝ) := by
    push_cast; rw [pow_sub₀ _ (by norm_num) hkP, div_eq_mul_inv]
  set σ : ℝ := (2 : ℝ) ^ (tfP + 64) / 2 ^ k
  have hσ0 : 0 < σ := by positivity
  have es : ∀ Y : ℝ, 2 ^ tfP * (Y / 2 ^ (((86 + k : ℕ) : ℤ) - 150)) = σ * Y := fun Y => by
    rw [show ((86 + k : ℕ) : ℤ) - 150 = (k : ℤ) - (64 : ℕ) by push_cast; ring, zpow_sub₀ (by norm_num),
      zpow_natCast, zpow_natCast]
    simp only [σ, pow_add]; field_simp
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hlo : ((t.1 / 2 ^ k : ℕ) : ℝ) ≤ σ * V := by
    simp only [σ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
    calc ((t.1 / 2 ^ k : ℕ) : ℝ) * 2 ^ k ≤ t.1 := by exact_mod_cast Nat.div_mul_le_self _ _
      _ ≤ _ := ht1
  have hhi : σ * V ≤ (cdiv t.2 (2 ^ k) : ℕ) := by
    refine le_trans ?_ (le_cdiv_real _ _ (Nat.two_pow_pos _))
    simp only [σ]; push_cast
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ht2 hk0.le
  -- the margin
  have hm1 : σ * (1 / 2 ^ 48 * V) ≤ (cdiv (cdiv t.2 (2 ^ k)) (2 ^ 48) : ℕ) := by
    refine le_trans ?_ (le_cdiv_real _ _ (Nat.two_pow_pos _))
    push_cast
    calc σ * (1 / 2 ^ 48 * V) = σ * V / 2 ^ 48 := by ring
      _ ≤ ((cdiv t.2 (2 ^ k) : ℕ) : ℝ) / 2 ^ 48 := div_le_div_of_nonneg_right hhi (by positivity)
      _ = _ := by norm_num
  have hic : 1 / |cos (xOf E J)| ≤ 2 ^ tfP1 / c1 := by
    rw [div_le_div_iff₀ hca hc0', one_mul]
    rwa [abs_mul, abs_of_pos hP] at hc1
  have hm2 : σ * (2 * (H * (1 + V) / |cos (xOf E J)|)) ≤
      (cdiv (2 * (tfH E J).1 * (2 ^ (tfP + 64 - k) + cdiv t.2 (2 ^ k)) * 2 ^ tfP1)
        (c1 * 2 ^ (tfH E J).2) : ℕ) := by
    refine le_trans ?_ (le_cdiv_real _ _ (Nat.mul_pos hc0 (Nat.two_pow_pos _)))
    have hY : σ * (1 + V) ≤ ((2 ^ (tfP + 64 - k) + cdiv t.2 (2 ^ k) : ℕ) : ℝ) := by
      have h' := hσ
      push_cast at h' ⊢
      linarith only [hhi, h']
    have hV0 : 0 ≤ V := abs_nonneg _
    calc σ * (2 * (H * (1 + V) / |cos (xOf E J)|))
        = 2 * H * (σ * (1 + V)) * (1 / |cos (xOf E J)|) := by ring
      _ ≤ 2 * (((tfH E J).1 : ℝ) / 2 ^ (tfH E J).2) * ((2 ^ (tfP + 64 - k) + cdiv t.2 (2 ^ k) : ℕ) : ℝ) *
          (2 ^ tfP1 / c1) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num)) hY
          (by positivity) (by positivity)) hic (by positivity) (by positivity)
      _ = _ := by push_cast; field_simp
  have hbm : σ * Mathri.TMD.tanfB (xOf E J) ≤
      (cdiv (cdiv t.2 (2 ^ k)) (2 ^ 48) + cdiv (2 * (tfH E J).1 * (2 ^ (tfP + 64 - k) + cdiv t.2 (2 ^ k)) *
        2 ^ tfP1) (c1 * 2 ^ (tfH E J).2) : ℕ) := by
    show σ * (1 / 2 ^ 48 * V + 2 * (H * (1 + V) / |cos (xOf E J)|)) ≤ _
    push_cast
    rw [mul_add]
    exact add_le_add (by exact_mod_cast hm1) (by exact_mod_cast hm2)
  have hmg' : ((cdiv (cdiv t.2 (2 ^ k)) (2 ^ 48) + cdiv (2 * (tfH E J).1 *
      (2 ^ (tfP + 64 - k) + cdiv t.2 (2 ^ k)) * 2 ^ tfP1) (c1 * 2 ^ (tfH E J).2) : ℕ) : ℝ) * 2 ^ 30 <
      (t.1 / 2 ^ k : ℕ) := by exact_mod_cast hmg
  refine tfGood_of_abs (good_of_sep27 (E := 86 + k) (by decide) hlo1 hhi1
    (fun h => s0.resolve_left (not_le.2 h))
    (fun h h' => s1.resolve_left (by rintro (h1 | h1) <;> omega))
    (fun h => s2.resolve_left (not_lt.2 h)) ?_ ?_ hB0 ?_ ?_)
  · rw [es]; exact hlo
  · rw [es]; exact hhi
  · rw [es]; exact hbm
  · -- `σ·b·2^30 < σ·V`
    have a : σ * Mathri.TMD.tanfB (xOf E J) * 2 ^ 30 < σ * V := by
      have := mul_le_mul_of_nonneg_right hbm (by positivity : (0 : ℝ) ≤ 2 ^ 30)
      exact lt_of_le_of_lt this (lt_of_lt_of_le hmg' hlo)
    have b : Mathri.TMD.tanfB (xOf E J) * 2 ^ 30 < V := by
      rw [mul_assoc] at a; exact lt_of_mul_lt_mul_left a hσ0.le
    rw [le_div_iff₀ (by positivity)]
    have : Mathri.TMD.tanfB (xOf E J) * 2 ^ 27 ≤ Mathri.TMD.tanfB (xOf E J) * 2 ^ 30 :=
      mul_le_mul_of_nonneg_left (by norm_num) hB0
    linarith only [this, b]

/-- **A lane checked alone against the 25-bit grid** decides its input. -/
theorem tfLoneCell_good {x : ℝ} {q : SQ} (hq : SEnc tfP1 q x) (h : tfLoneCell q = true) :
    TfCellV |tan x| := by
  obtain ⟨pos, t, ht⟩ : ∃ pos t, tfTanRaw q = some (pos, t) := by
    cases e : tfTanRaw q with
    | none => simp [tfLoneCell, e] at h
    | some v => exact ⟨v.1, v.2, rfl⟩
  unfold tfLoneCell at h
  rw [ht] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at h
  generalize hk : Nat.log2 t.1 + 1 - tfP = k at h
  obtain ⟨-, ⟨⟨⟨⟨⟨hlo1, hhi1⟩, hkP⟩, s0⟩, s1⟩, s2⟩⟩ := h
  obtain ⟨-, ht1, ht2, -, -⟩ := tfTanRaw_spec hq ht
  set V := |tan x|
  have hσ : (2 : ℝ) ^ (tfP + 64) / 2 ^ k = ((2 ^ (tfP + 64 - k) : ℕ) : ℝ) := by
    push_cast; rw [pow_sub₀ _ (by norm_num) hkP, div_eq_mul_inv]
  set σ : ℝ := (2 : ℝ) ^ (tfP + 64) / 2 ^ k
  have hσ0 : 0 < σ := by positivity
  have es : ∀ Y : ℝ, 2 ^ tfP * (2 ^ ((150 : ℤ) - ((86 + k : ℕ) : ℤ)) * Y) = σ * Y := fun Y => by
    rw [show (150 : ℤ) - ((86 + k : ℕ) : ℤ) = (64 : ℕ) - (k : ℤ) by push_cast; ring,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    simp only [σ, pow_add]; field_simp
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hlo : ((t.1 / 2 ^ k : ℕ) : ℝ) ≤ σ * V := by
    simp only [σ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
    calc ((t.1 / 2 ^ k : ℕ) : ℝ) * 2 ^ k ≤ t.1 := by exact_mod_cast Nat.div_mul_le_self _ _
      _ ≤ _ := ht1
  have hhi : σ * V ≤ (cdiv t.2 (2 ^ k) : ℕ) := by
    refine le_trans ?_ (le_cdiv_real _ _ (Nat.two_pow_pos _))
    simp only [σ]; push_cast
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ht2 hk0.le
  have hm : σ * (1 / 2 ^ 47 * V) ≤ (cdiv (cdiv t.2 (2 ^ k)) (2 ^ 47) : ℕ) := by
    refine le_trans ?_ (le_cdiv_real _ _ (Nat.two_pow_pos _))
    push_cast
    calc σ * (1 / 2 ^ 47 * V) = σ * V / 2 ^ 47 := by ring
      _ ≤ ((cdiv t.2 (2 ^ k) : ℕ) : ℝ) / 2 ^ 47 := div_le_div_of_nonneg_right hhi (by positivity)
      _ = _ := by norm_num
  have gs : ∀ dd ≤ 2, tfGs true (86 + k) dd = 39 + dd := fun dd hdd => by
    unfold tfGs gridS; simp only [↓reduceIte, tfP]; omega
  have go : ∀ dd ≤ 2, (2 : ℝ) ^ (tfP + dd - 1) ≤ σ * V →
      SepCell (tfGs true (86 + k) dd) (t.1 / 2 ^ k) (cdiv t.2 (2 ^ k))
        (cdiv (cdiv t.2 (2 ^ k)) (2 ^ 47)) → TfCellV V := fun dd hdd hY hsp =>
    cell_of_sep (Eo := 86 + k) (gs dd hdd) (by omega) hsp (abs_nonneg _) (by rw [es]; exact hlo)
      (by rw [es]; exact hhi) (by rw [es]; exact hm) (by rw [es]; exact hY)
  have hlo1' : (2 : ℝ) ^ (tfP - 1) ≤ (t.1 / 2 ^ k : ℕ) := by exact_mod_cast hlo1
  have hly : (2 : ℝ) ^ (tfP - 1) ≤ σ * V := hlo1'.trans hlo
  rcases lt_or_ge (σ * V) (2 ^ tfP) with h | h
  · refine go 0 (by norm_num) (by simpa using hly) (s0.resolve_left ?_)
    have : ((t.1 / 2 ^ k : ℕ) : ℝ) < 2 ^ tfP := lt_of_le_of_lt hlo h
    exact not_le.2 (by exact_mod_cast this)
  rcases lt_or_ge (σ * V) (2 ^ (tfP + 1)) with h' | h'
  · refine go 1 (by norm_num) (by simpa using h) (s1.resolve_left (not_or.2 ⟨?_, ?_⟩))
    · have : ((t.1 / 2 ^ k : ℕ) : ℝ) < 2 ^ (tfP + 1) := lt_of_le_of_lt hlo h'
      exact not_le.2 (by exact_mod_cast this)
    · have : (2 : ℝ) ^ tfP ≤ (cdiv t.2 (2 ^ k) : ℕ) := h.trans hhi
      exact not_lt.2 (by exact_mod_cast this)
  · refine go 2 (by norm_num) (by rwa [show tfP + 2 - 1 = tfP + 1 by decide]) (s2.resolve_left ?_)
    have : (2 : ℝ) ^ (tfP + 1) ≤ (cdiv t.2 (2 ^ k) : ℕ) := h'.trans hhi
    exact not_lt.2 (by exact_mod_cast this)

/-! ## Runs of tiles -/

/-- The lane `J` of the binade: a hard case or decided. -/
def TfLane (E : ℕ) (hard : List ℕ) (J : ℕ) : Prop := J ∈ hard ∨ TfGood (xOf E J)

/-- The lane `J` of the binade: a hard case (`cell`: a listed input) or decided. -/
def TfLaneG (cell : Bool) (E : ℕ) (hard : List ℕ) (J : ℕ) : Prop :=
  J ∈ hard ∨ TfGoodG cell (xOf E J)

private theorem one_enc : SEnc tfP1 (SQ.one tfP1) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [SQ.one, pow2_eq]

private theorem tfTile_K {E : ℕ} {s : TfShape} {los : List ℕ} {bw : ℕ} {q : SQ} {K : ℕ} {ks : List ℕ}
    {cell : Bool} (h : tfTile E s los bw q K ks cell = true) : K < 2 ^ 25 := by
  unfold tfTile at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact h.1

/-- A listed lane of a tile. -/
private theorem tfExc_lane {E : ℕ} {cs : List SQ} (hcs : SEncList tfP1 cs (2 ^ ((E : ℤ) - 150)))
    (hl : cs.length = 25) {hard : List ℕ} {J : ℕ} {cell : Bool} (hJ : J < 2 ^ 23)
    (h : tfExc E cs hard (J : ℤ) cell = true) : TfLaneG cell E hard J := by
  have hq : SEnc tfP1 (tfAt cs (2 ^ 23 + J)) (xOf E J) := by
    have := tfAt_enc hcs hl (K := 2 ^ 23 + J) (by omega)
    simpa [xOf] using this
  unfold tfExc at h
  cases cell <;>
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Int.toNat_natCast, List.contains_iff_mem,
      Bool.false_eq_true, ↓reduceIte] at h
    rcases h with ((h | h) | h) | h
    · omega
    · omega
    · exact Or.inl h
    · first
      | exact Or.inr (tfLone_good hJ hq h)
      | exact Or.inr (tfLoneCell_good hq h)

/-- **A run of tiles**: every lane of every tile is a hard case or decided. -/
private theorem tfRun_lane {E : ℕ} {cs : List SQ} (hcs : SEncList tfP1 cs (2 ^ ((E : ℤ) - 150)))
    (hl : cs.length = 25) {hard : List ℕ} {s : TfShape} {los : List ℕ} {bw : ℕ} {cell : Bool}
    (hs : tfShapeOK cs s = true) (hr : tfRowsLo s bw = some los) {st : List (ℤ × SQ)}
    (hst : ∀ p ∈ st, SEnc tfP1 p.2 (p.1 * 2 ^ ((E : ℤ) - 150))) :
    ∀ (ts : List (ℕ × ℕ × List ℕ)) (K0 : ℕ) (q0 : SQ), SEnc tfP1 q0 (K0 * 2 ^ ((E : ℤ) - 150)) →
      tfRun E cs hard s los bw st cell K0 q0 ts = true →
      ∀ p ∈ ts, ∀ j < s.m, ∀ J : ℕ, J < 2 ^ 23 → (J : ℤ) = p.1 - 2 ^ 23 + tfOff s j →
        TfLaneG cell E hard J
  | [], _, _, _, _ => by simp
  | (K, i, ks) :: r, K0, q0, hq0, h => by
    simp only [tfRun, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨hK, htile⟩, hks⟩, hrest⟩ := h
    generalize hqd : (if i = 0 then tfAt cs K else
      rotS tfP1 q0 (st.getD (i - 1) (0, SQ.one tfP1)).2) = q at htile hrest
    have hK25 := tfTile_K htile
    have hq : SEnc tfP1 q (K * 2 ^ ((E : ℤ) - 150)) := by
      subst hqd
      split
      · exact tfAt_enc hcs hl hK25
      · rename_i hi
        have hstep : SEnc tfP1 (st.getD (i - 1) (0, SQ.one tfP1)).2
            ((st.getD (i - 1) (0, SQ.one tfP1)).1 * 2 ^ ((E : ℤ) - 150)) := by
          rcases lt_or_ge (i - 1) st.length with h' | h'
          · rw [List.getD_eq_getElem _ _ h']; exact hst _ (List.getElem_mem h')
          · rw [List.getD_eq_default _ _ h']; simpa using one_enc
        have hK' := hK.resolve_left hi
        have e : (K : ℝ) * 2 ^ ((E : ℤ) - 150) = K0 * 2 ^ ((E : ℤ) - 150) +
            (st.getD (i - 1) (0, SQ.one tfP1)).1 * 2 ^ ((E : ℤ) - 150) := by
          have := congrArg (fun z : ℤ => (z : ℝ)) hK'
          push_cast at this; rw [this]; ring
        rw [e]; exact rotS_enc hq0 hstep
    intro p hp j hj J hJ hJe
    rcases List.mem_cons.1 hp with rfl | hp
    · by_cases hjk : j ∈ ks
      · have := (hks j hjk).2
        rw [← hJe] at this
        exact tfExc_lane hcs hl hJ this
      · exact Or.inr (tile_good hcs hl hs hr hq htile hj hjk hJ hJe)
    · exact tfRun_lane hcs hl hs hr hst r K q hq hrest p hp j hj J hJ hJe

/-- **A chunk of tiles**: every lane of every tile is a hard case (`cell`: a listed input) or
decided. -/
theorem tfChunk_laneG {E : ℕ} {cs : List SQ} (hcs : SEncList tfP1 cs (2 ^ ((E : ℤ) - 150)))
    (hl : cs.length = 25) {hard : List ℕ} {c : TfChunk} {cell : Bool}
    (h : tfChunkOK E cs hard c cell = true) :
    1 ≤ c.s.A ∧ ∀ p ∈ c.ts, ∀ j < c.s.m, ∀ J : ℕ, J < 2 ^ 23 → (J : ℤ) = p.1 - 2 ^ 23 + tfOff c.s j →
      TfLaneG cell E hard J := by
  unfold tfChunkOK tfTiles at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hs, hst⟩, h⟩ := h
  refine ⟨(tfShapeOK_facts hs).1, ?_⟩
  split at h
  · rename_i los hr
    refine tfRun_lane hcs hl hs hr ?_ c.ts 0 (SQ.one tfP1) (by simpa using one_enc) h
    intro p hp
    obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hp
    exact tfStepQ_enc hcs hl (hst Δ hΔ)
  · exact absurd h (by simp)

/-- **A chunk of tiles**: every lane of every tile is a hard case or decided. -/
theorem tfChunk_lane {E : ℕ} {cs : List SQ} (hcs : SEncList tfP1 cs (2 ^ ((E : ℤ) - 150)))
    (hl : cs.length = 25) {hard : List ℕ} {c : TfChunk} (h : tfChunkOK E cs hard c = true) :
    1 ≤ c.s.A ∧ ∀ p ∈ c.ts, ∀ j < c.s.m, ∀ J : ℕ, J < 2 ^ 23 → (J : ℤ) = p.1 - 2 ^ 23 + tfOff c.s j →
      TfLane E hard J := by
  obtain ⟨a, b⟩ := tfChunk_laneG hcs hl h
  exact ⟨a, fun p hp j hj J hJ he => b p hp j hj J hJ he⟩

end Mathri.F32
