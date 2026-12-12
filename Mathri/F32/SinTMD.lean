/-
The statement of the binary32 `sin` and `cos` TMD axioms, from their binades and hard cases
(`tmd_of_regions`): a finite `x ≥ 2^-12` is the lane `J` of its word's mantissa in the binade `E`
of its exponent field, `x = (2^23 + J)·2^(E-150)`, `115 ≤ E ≤ 254`.
-/
import Mathri.F32.SinCover
import Mathri.F32.Interval
import Mathri.F32.Cmp

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem lookup_mem_hard {hard : List (ℕ × ℕ)} {w y : ℕ} (h : hard.lookup w = some y) :
    (w, y) ∈ hard := by
  induction hard with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hw : w = a
    · subst hw; simp [List.lookup] at h; subst h; simp
    · have : (w == a) = false := by simpa using hw
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_none_hard {hard : List (ℕ × ℕ)} {w : ℕ} (h : hard.lookup w = none) :
    ∀ p ∈ hard, p.1 ≠ w := by
  induction hard with
  | nil => simp
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hw : w = a
    · subst hw; simp [List.lookup] at h
    · have : (w == a) = false := by simpa using hw
      simp only [List.lookup, this] at h
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Ne.symm hw
      · exact ih h q hq

set_option maxRecDepth 4000 in
/-- The value of the word of lane `J` in the binade `E`. -/
theorem val_lane {E J : ℕ} (hJ : J < 2 ^ 23) (hE1 : 1 ≤ E) (hE2 : E ≤ 254) :
    val (ExecFloat.Binary.ofNatBits (E * 2 ^ 23 + J) : Binary32) = xOf E J := by
  have hlt : E * 2 ^ 23 + J < 2 ^ 32 := by omega
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (E * 2 ^ 23 + J) : Binary32) =
      E * 2 ^ 23 + J := ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) _ hlt
  have hE : (E * 2 ^ 23 + J) / 2 ^ 23 % 256 = E := by omega
  have hfin : ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits (E * 2 ^ 23 + J) : Binary32) =
      true := (fin_iff_word _).2 (by rw [hb, hE]; omega)
  rw [val_of_word _ hfin (by rw [hb, hE]; omega), hb, hE]
  have hs : ¬ (E * 2 ^ 23 + J) / 2 ^ 31 = 1 := by omega
  have hm : (E * 2 ^ 23 + J) % 2 ^ 23 = J := by omega
  simp only [hs, ↓reduceIte, one_mul, hm]
  rfl

/-- **A hard case**, from its lane at `2^400`. -/
theorem hard_of {cos : Bool} {ch : List SQ} (hch : chainOK pow2Q (startS pow2Q) ch = true)
    (hlen : 162 ≤ ch.length) {E J w y : ℕ} (hw : w = E * 2 ^ 23 + J) (hJ : J < 2 ^ 23)
    (hE1 : 115 ≤ E) (hE2 : E ≤ 254)
    (h : hardSin (hardCfg cos) (csAt 400 ch E) (dsAt 400 ch E) (x0At 400 ch E) J y = true) :
    Model.roundAt fmt (fnB cos (val (ExecFloat.Binary.ofNatBits w : Binary32))) =
      val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hP : (400 : ℕ) ≤ pow2Q := le_rfl
  have hcs : SEncList 400 (csAt 400 ch E) (2 ^ ((E : ℤ) - 150)) :=
    powList_enc hP hch 16 _ (by omega) (by omega)
  have hds0 : SEncList 400 (dsAt 400 ch E) (2 ^ ((E : ℤ) - 134)) :=
    powList_enc hP hch 7 _ (by omega) (by omega)
  have hcl : (csAt 400 ch E).length = 16 := powList_length _ _ _ _
  have hdl : (dsAt 400 ch E).length = 7 := powList_length _ _ _ _
  have hds : SEncList 400 (dsAt 400 ch E) (2 ^ (csAt 400 ch E).length * 2 ^ ((E : ℤ) - 150)) := by
    rw [hcl, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    convert hds0 using 2; push_cast; ring
  have hx0 : SEnc 400 (x0At 400 ch E) (2 ^ ((E : ℤ) - 127)) :=
    pow2C_enc hP hch (by omega) (by omega)
  have r := hardSin_sound (C := hardCfg cos) hcs hds hx0 (by rw [hcl, hdl]; omega) h
  rw [← xOf_eq] at r
  rw [hw, val_lane hJ (by omega) hE2]
  exact r

set_option maxRecDepth 4000 in
/-- **The statement of the axioms**, from every binade and every hard case. -/
theorem tmd_of_regions {cos : Bool} {f : ℝ → ℝ} (hf : ∀ t, f t = fnB cos t)
    {hard : List (ℕ × ℕ)} (hR : ∀ E, 115 ≤ E → E ≤ 254 → RegionGood cos hard E)
    (hH : ∀ p ∈ hard, Model.roundAt fmt (f (val (ExecFloat.Binary.ofNatBits p.1 : Binary32))) =
      val (ExecFloat.Binary.ofNatBits p.2 : Binary32)) :
    ∀ x : Binary32, Fin32 x → 1 / 4096 ≤ val x →
      match hard.lookup (ExecFloat.Binary.toNatBits x) with
      | some y => Model.roundAt fmt (f (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32)
      | none => Model.roundAt fmt (f (val x) - (25 / 2 ^ 54 * |f (val x)| + hB (val x))) =
          Model.roundAt fmt (f (val x) + (25 / 2 ^ 54 * |f (val x)| + hB (val x))) := by
  intro x hx h1
  split
  · rename_i y hy
    have := hH _ (lookup_mem_hard hy)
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
    unfold RoundOK at r
    rw [hxv, hf]
    exact r

end Mathri.F32
