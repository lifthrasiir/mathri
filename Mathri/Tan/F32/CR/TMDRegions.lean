/-
The statement of the binary32 `tan` TMD axiom, from its binades and hard cases: a binade's tiles,
lanes alone and cover decide every lane but the axiom's hard cases (`tf_binade`), a hard case's
lane computed alone rounds to its word (`tfHard_sound`), and every finite `x ≥ 2^-12` is a lane of
the binade of its exponent field (`tanf_of_regions`).
-/
module

public import Mathri.Tan.F32.CR.TMDCover
public import Mathri.F32.SinTMD
import Mathri.F32.SinHard
public import Mathri.F32.SinChainData
public import Mathri.Tan.F32.CR.TMD
import Mathri.F32.Cmp
import Mathri.F32.Interval

@[expose] public section

namespace Mathri.LaneGeo

/-- **A hard case**: the enclosure of `2^(P+64)·|tan x|` at lane `J` lies within half an ulp of
the value of the word `y` (`hardIn`), whose sign is that of `tan x`. -/
def tfHard (cs : List SQ) (J y : Nat) : Bool :=
  match tfTanRaw (tfAt cs (2 ^ 23 + J)) with
  | some (pos, t) =>
    Nat.blt y (2 ^ 32) && Nat.ble 24 (y / 2 ^ 23 % 256) && Nat.blt (y / 2 ^ 23 % 256) 255 &&
      (pos == decide (y / 2 ^ 31 = 0)) &&
      hardIn (y % 2 ^ 23) ((2 ^ (tfP + 64 + y / 2 ^ 23 % 256 - 151) : Nat) : Int) t.1 t.2
  | none => false

end Mathri.LaneGeo

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- **A hard case**: a passing `tfHard` rounds `tan` at lane `J` to the word `y`. -/
private theorem tfHard_sound {E : ℕ} {cs : List SQ} (hcs : SEncList tfP1 cs (2 ^ ((E : ℤ) - 150)))
    (hl : cs.length = 25) {J y : ℕ} (hJ : J < 2 ^ 23) (h : tfHard cs J y = true) :
    Model.roundAt fmt (Real.tan (xOf E J)) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hq : SEnc tfP1 (tfAt cs (2 ^ 23 + J)) (xOf E J) := by
    have := tfAt_enc hcs hl (K := 2 ^ 23 + J) (by omega)
    simpa [xOf] using this
  unfold tfHard at h
  split at h
  · rename_i pos t ht
    obtain ⟨-, v1, v2, hp, hn⟩ := tfTanRaw_spec hq ht
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hy, hE3⟩, hE⟩, hpos⟩, hs⟩ := h
    have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits y : Binary32) = y :=
      ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) y hy
    have hfin : ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits y : Binary32) = true :=
      (fin_iff_word _).2 (by rw [hb]; omega)
    rw [val_of_word _ hfin (by rw [hb]; omega), hb]
    have hM := Nat.mod_lt y (by norm_num : 0 < 2 ^ 23)
    have hP : tfP + 64 = 128 := rfl
    rw [hP] at v1 v2 hs
    by_cases hs0 : y / 2 ^ 31 = 0
    · have hT := hp (by rw [hpos]; exact decide_eq_true hs0)
      rw [abs_of_pos hT] at v1 v2
      simp only [show ¬ y / 2 ^ 31 = 1 by omega, ↓reduceIte, one_mul]
      exact hardIn_round (by omega) (by omega) hM v1 v2 hs
    · have hs1 : y / 2 ^ 31 = 1 := by omega
      have hT := hn (by rw [hpos]; exact decide_eq_false hs0)
      rw [abs_of_neg hT] at v1 v2
      simp only [hs1, ↓reduceIte]
      have r := hardIn_round (F := -Real.tan (xOf E J)) (by omega) (by omega) hM v1 v2 hs
      rw [show Real.tan (xOf E J) = -(-Real.tan (xOf E J)) by ring, Model.roundAt_neg_nearest, r]
      ring
  · exact absurd h (by simp)

/-- **A hard case of the axiom**, from its word `w` of lane `J` in the binade `E`. -/
theorem tf_hard_of {E J w y : ℕ} (hw : w = E * 2 ^ 23 + J) (hJ : J < 2 ^ 23) (hE1 : 115 ≤ E)
    (hE2 : E ≤ 254) (h : tfHard (tfChain SinChainData.chain E) J y = true) :
    Model.roundAt fmt (Real.tan (val (ExecFloat.Binary.ofNatBits w : Binary32))) =
      val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  rw [hw, val_lane hJ (by omega) hE2]
  exact tfHard_sound (tfChain_enc SinChainData.chain_ok SinChainData.chain_len hE1 hE2)
    (tfChain_length _ _) hJ h

/-- **A binade, from its certificate**: every lane is a listed one (the axiom's hard cases, or
for `cell` the inputs the cell axiom lists) or decided. -/
theorem tf_binadeG {E : ℕ} (hE1 : 115 ≤ E) (hE2 : E ≤ 254) {hard lone : List ℕ} {cell : Bool}
    {sts : List TfChunk}
    (htiles : sts.all (fun c => tfChunkOK E (tfChain SinChainData.chain E) hard c cell) = true)
    (hlone : lone.all (fun J => hard.contains J ||
      if cell then tfLoneCell (tfAt (tfChain SinChainData.chain E) (2 ^ 23 + J))
      else tfLone E J (tfAt (tfChain SinChainData.chain E) (2 ^ 23 + J))) = true)
    (hcov : tfCoverOK sts lone = true) :
    ∀ J < 2 ^ 23, TfLaneG cell E hard J := by
  intro J hJ
  have hcs := tfChain_enc SinChainData.chain_ok SinChainData.chain_len hE1 hE2
  have hl := tfChain_length SinChainData.chain E
  rw [List.all_eq_true] at htiles hlone
  rcases tfCover_lane hcov (fun c hc => (tfChunk_laneG hcs hl (htiles c hc)).1) hJ with
    hj | ⟨c, hc, p, hp, j, hj, he⟩
  · have hq : SEnc tfP1 (tfAt (tfChain SinChainData.chain E) (2 ^ 23 + J)) (xOf E J) := by
      have := tfAt_enc hcs hl (K := 2 ^ 23 + J) (by omega)
      simpa [xOf] using this
    have := hlone J hj
    simp only [Bool.or_eq_true, List.contains_iff_mem] at this
    rcases this with h | h
    · exact Or.inl h
    · cases cell
      · exact Or.inr (tfLone_good hJ hq h)
      · exact Or.inr (tfLoneCell_good hq h)
  · exact (tfChunk_laneG hcs hl (htiles c hc)).2 p hp j hj J hJ he

/-- **A binade, from its certificate**: every lane but the axiom's hard cases is decided. -/
theorem tf_binade {E : ℕ} (hE1 : 115 ≤ E) (hE2 : E ≤ 254) {hard lone : List ℕ}
    {sts : List TfChunk}
    (htiles : sts.all (tfChunkOK E (tfChain SinChainData.chain E) hard) = true)
    (hlone : lone.all (fun J => hard.contains J ||
      tfLone E J (tfAt (tfChain SinChainData.chain E) (2 ^ 23 + J))) = true)
    (hcov : tfCoverOK sts lone = true)
    (hhard : hard.all (hardAt Mathri.TMD.tanfHard E) = true) :
    ∀ J < 2 ^ 23, hardAt Mathri.TMD.tanfHard E J = false → TfGood (xOf E J) := by
  intro J hJ hnh
  rw [List.all_eq_true] at hhard
  rcases tf_binadeG (cell := false) hE1 hE2 htiles (by simpa using hlone) hcov J hJ with h | h
  · rw [hhard J h] at hnh; exact absurd hnh (by simp)
  · exact h

/-- **A binade against the 25-bit grid, from its certificate**: every lane but the listed inputs
`near` lies with `±2^-47·|tan x|` inside one cell. -/
theorem tf_binade_cell {E : ℕ} (hE1 : 115 ≤ E) (hE2 : E ≤ 254) {hard lone : List ℕ}
    {sts : List TfChunk} {near : List (ℕ × ℕ)}
    (htiles : sts.all (fun c => tfChunkOK E (tfChain SinChainData.chain E) hard c true) = true)
    (hlone : lone.all (fun J => hard.contains J ||
      tfLoneCell (tfAt (tfChain SinChainData.chain E) (2 ^ 23 + J))) = true)
    (hcov : tfCoverOK sts lone = true)
    (hhard : hard.all (hardAt near E) = true) :
    ∀ J < 2 ^ 23, hardAt near E J = false → TfCellV |Real.tan (xOf E J)| := by
  intro J hJ hnh
  rw [List.all_eq_true] at hhard
  rcases tf_binadeG (cell := true) hE1 hE2 htiles hlone hcov J hJ with h | h
  · rw [hhard J h] at hnh; exact absurd hnh (by simp)
  · exact h

/-- A finite binary32 `x ≥ 2^-12` is lane `J` of a binade `E` from `115` to `254`. -/
theorem tf_word {x : Binary32} (hx : Fin32 x) (h1 : 1 / 2 ^ 12 ≤ val x) :
    ∃ E J : ℕ, 115 ≤ E ∧ E ≤ 254 ∧ J < 2 ^ 23 ∧ ExecFloat.Binary.toNatBits x = E * 2 ^ 23 + J ∧
      val x = xOf E J := by
  have h0 : 0 < val x := lt_of_lt_of_le (by norm_num) h1
  obtain ⟨-, hw⟩ := word_pos hx h0
  have hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by
    intro hE
    have := abs_val_lt_of_word32 (x := x) (by omega)
    rw [abs_of_pos h0] at this
    have a : (2 : ℝ) ^ (-126 : ℤ) < 2 ^ (-12 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    have b : (2 : ℝ) ^ (-12 : ℤ) = 1 / 2 ^ 12 := by norm_num
    rw [b] at a
    exact absurd h1 (not_le.2 (this.trans a))
  have hv := val_of_word x hx hE0
  generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv ⊢
  have hs : ¬ w / 2 ^ 31 = 1 := by omega
  simp only [hs, ↓reduceIte, one_mul] at hv
  set E := w / 2 ^ 23 % 256
  set J := w % 2 ^ 23
  have hJ : J < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  have hxv : val x = xOf E J := hv
  have hE1 : 115 ≤ E := by
    by_contra hc
    have a := xOf_lt E J hJ
    have b : (2 : ℝ) ^ ((E : ℤ) - 126) ≤ 2 ^ (-12 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have c : (2 : ℝ) ^ (-12 : ℤ) = 1 / 2 ^ 12 := by norm_num
    rw [c] at b
    rw [hxv] at h1
    exact absurd h1 (not_le.2 (a.trans_le b))
  exact ⟨E, J, hE1, by omega, hJ, by omega, hxv⟩

/-- **The statement of the axiom**, from every binade and every hard case. -/
theorem tanf_of_regions {hard : List (ℕ × ℕ)}
    (hR : ∀ E, 115 ≤ E → E ≤ 254 → ∀ J < 2 ^ 23, hardAt hard E J = false → TfGood (xOf E J))
    (hH : ∀ p ∈ hard, Model.roundAt fmt (Real.tan (val (ExecFloat.Binary.ofNatBits p.1 :
      Binary32))) = val (ExecFloat.Binary.ofNatBits p.2 : Binary32)) :
    Mathri.TMD.TanfTMD hard := by
  intro x hx h1
  split
  · rename_i y hy
    have := hH _ (lookup_mem hy)
    rwa [ExecFloat.Binary.ofNatBits_toNatBits] at this
  · rename_i hy
    have h0 : 0 < val x := lt_of_lt_of_le (by norm_num) h1
    obtain ⟨-, hw⟩ := word_pos hx h0
    have hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by
      intro hE
      have := abs_val_lt_of_word32 (x := x) (by omega)
      rw [abs_of_pos h0] at this
      have a : (2 : ℝ) ^ (-126 : ℤ) < 2 ^ (-12 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
      have b : (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 := by norm_num
      rw [b] at a
      exact absurd h1 (not_le.2 (this.trans a))
    have hv := val_of_word x hx hE0
    have hnh := lookup_none_hard hy
    generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv hnh
    have hs : ¬ w / 2 ^ 31 = 1 := by omega
    simp only [hs, ↓reduceIte, one_mul] at hv
    set E := w / 2 ^ 23 % 256
    set J := w % 2 ^ 23
    have hJ : J < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    have hxv : val x = xOf E J := hv
    have hE1 : 115 ≤ E := by
      by_contra hc
      have a := xOf_lt E J hJ
      have b : (2 : ℝ) ^ ((E : ℤ) - 126) ≤ 2 ^ (-12 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have c : (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 := by norm_num
      rw [c] at b
      rw [hxv] at h1
      exact absurd h1 (not_le.2 (a.trans_le b))
    have hE2 : E ≤ 254 := by omega
    have hwE : w = E * 2 ^ 23 + J := by omega
    have r := hR E hE1 hE2 J hJ (hardAt_false fun p hp => by rw [← hwE]; exact hnh p hp)
    rw [hxv]
    exact r

end Mathri.F32
