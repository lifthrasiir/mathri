/-
The ends of a binary64 in the cell of `f` on the 25-bit grid, for `f` of either sign
(`tailM_enclX_cell_signed`), as `Mathri.F32.tailM_enclX_cell` for a positive `f`: when `|v|` and
`|f|` lie strictly inside one cell and `v`, `f` have one sign, no binary32 lies between them, so the
ends of `v` in any mode are those of `f`.

* `gap_of_cell_signed`: every binary32 lies on one side of both (a negative cell is the mirror of a
  positive one).
* `enclX_of_margin`: a kernel value within `b` of `f`, when the axiom's cell holds `|f| ± b`.
* `cpLook_some'`, `cpLook_none'`, `notin_of_cover`: the lookup of the listed inputs.
-/
module

public import Mathri.F32.CellIn
import Mathri.F32.Ops
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.F32

open Mathri.IR Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem g25_nonneg' (n : ℕ) : 0 ≤ g25 n := by
  unfold g25; split_ifs <;> positivity

/-- Two reals of one sign, their magnitudes inside one cell, have every binary32 on the same
side. -/
theorem gap_of_cell_signed {n : ℕ} {a b : ℝ} (hs : a < 0 ↔ b < 0) (ha1 : g25 n < |a|)
    (ha2 : |a| < g25 (n + 1)) (hb1 : g25 n < |b|) (hb2 : |b| < g25 (n + 1)) (y : Binary32)
    (hy : Fin32 y) :
    (val y < a ∧ val y < b) ∨ (a < val y ∧ b < val y) := by
  have hg := g25_nonneg' n
  rcases lt_or_ge a 0 with h | h
  · have hb := hs.1 h
    rw [abs_of_neg h] at ha1 ha2
    rw [abs_of_neg hb] at hb1 hb2
    rcases gap_of_cell ha1 ha2 hb1 hb2 (-y) (neg_fin hy) with h' | h'
    · rw [val_neg hy] at h'
      exact .inr ⟨by linarith only [h'.1], by linarith only [h'.2]⟩
    · rw [val_neg hy] at h'
      exact .inl ⟨by linarith only [h'.1], by linarith only [h'.2]⟩
  · have hb : 0 ≤ b := by
      by_contra hb; push Not at hb; exact absurd (hs.2 hb) (not_lt.2 h)
    rw [abs_of_nonneg h] at ha1 ha2
    rw [abs_of_nonneg hb] at hb1 hb2
    exact gap_of_cell ha1 ha2 hb1 hb2 y hy

/-- **The ends of a binary64 in the cell of `f`, signed**, enclose `f` strictly in any mode, for
`|f| ≥ 2^-149`. -/
theorem tailM_enclX_cell_signed (m : Mode) {v : Binary64} {f : ℝ} {n : ℕ} (hv : F64.Fin64 v)
    (hmax : |F64.val v| ≤ maxR) (hf : 2 ^ (-149 : ℤ) ≤ |f|) (hs : F64.val v < 0 ↔ f < 0)
    (hv1 : g25 n < |F64.val v|) (hv2 : |F64.val v| < g25 (n + 1)) (hf1 : g25 n < |f|)
    (hf2 : |f| < g25 (n + 1)) :
    EnclX (tailFM m v).1 (tailFM m v).2.1 f := by
  have hG := gap_of_cell_signed hs.symm hf1 hf2 hv1 hv2
  obtain ⟨hc, hcv⟩ := rndM_roundAt m hv hmax
  obtain ⟨Pf, Pv⟩ := of_decodes (w := 1) (q := 1 / 2 ^ 149) (by decide +kernel)
  have hP : val (ExecFloat.Binary.ofNatBits 1 : Binary32) = 2 ^ (-149 : ℤ) := by
    rw [Pv]; push_cast; norm_num
  have p0 : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  have gP := (onGrid_iff _).2 (onGrid_val Pf)
  have gN := (onGrid_iff _).2 (onGrid_val (neg_fin Pf))
  have h0 : val (F64.rndM m v) ≠ 0 := by
    rcases lt_or_ge f 0 with hn | hp
    · rw [abs_of_neg hn] at hf
      have hvP : F64.val v < -2 ^ (-149 : ℤ) := by
        rcases hG _ (neg_fin Pf) with h | h
        · rw [val_neg Pf, hP] at h; linarith only [h.1, hf]
        · rw [val_neg Pf, hP] at h; exact h.2
      have hr := Model.roundAt_mono fmt hvP.le m
      rw [← hP, ← val_neg Pf, Model.roundAt_of_genericFormat fmt gN m, ← hcv, val_neg Pf, hP] at hr
      intro e; rw [e] at hr; linarith only [hr, p0]
    · rw [abs_of_nonneg hp] at hf
      have hvP : 2 ^ (-149 : ℤ) < F64.val v := by
        rcases hG _ Pf with h | h
        · rw [hP] at h; exact h.2
        · rw [hP] at h; linarith only [h.1, hf]
      have hr := Model.roundAt_mono fmt hvP.le m
      rw [← hP, Model.roundAt_of_genericFormat fmt gP m, ← hcv, hP] at hr
      intro e; rw [e] at hr; linarith only [hr, p0]
  have hgM : OnGrid maxR := by
    rw [maxR, posMax_eq]; exact_mod_cast onGrid_of_int 16777215 104 (by norm_num) (by norm_num)
  have hgm : OnGrid (-maxR) := by
    rw [maxR, posMax_eq]
    have := onGrid_of_int (-16777215) 104 (by norm_num) (by norm_num)
    push_cast at this; rwa [neg_mul] at this
  have hcmax : |val (F64.rndM m v)| ≤ maxR := by
    have h1 := Model.roundAt_mono fmt (abs_le.1 hmax).2 m
    have h2 := Model.roundAt_mono fmt (abs_le.1 hmax).1 m
    rw [Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 hgM) m, ← hcv] at h1
    rw [Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 hgm) m, ← hcv] at h2
    exact abs_le.2 ⟨h2, h1⟩
  refine tailM_enclX_gap m hv hc hcv h0 ?_ hG
  have hm : maxR ≤ 2 ^ (1022 : ℤ) := by
    rw [maxR, posMax_eq]
    calc (16777215 : ℝ) * 2 ^ (104 : ℤ) ≤ 2 ^ 128 := by norm_num
      _ = 2 ^ (128 : ℤ) := by norm_num
      _ ≤ 2 ^ (1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
    rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add_one₀ two_ne_zero]; ring
  calc |F64.val v - val (F64.rndM m v)| ≤ |F64.val v| + |val (F64.rndM m v)| := abs_sub _ _
    _ ≤ 2 ^ (1023 : ℤ) := by rw [e]; linarith only [hmax, hcmax, hm]

/-- **A kernel value within the axiom's margin**: `|v - f| < b`, the cell of `|f|` holds
`|f| ± b`, `b ≤ |f|`, `|f| + b ≤ maxR` and `|f| ≥ 2^-149`: its ends enclose `f` strictly in any
mode. -/
theorem enclX_of_margin (m : Mode) {v : Binary64} (hv : F64.Fin64 v) {f b : ℝ} {n : ℕ}
    (hb : |F64.val v - f| < b) (hbf : b ≤ |f|) (hfm : |f| + b ≤ maxR)
    (hf : 2 ^ (-149 : ℤ) ≤ |f|) (h1 : g25 n < |f| - b) (h2 : |f| + b < g25 (n + 1)) :
    EnclX (tailFM m v).1 (tailFM m v).2.1 f := by
  have ha := abs_sub_abs_le_abs_sub (F64.val v) f
  have hb' := abs_sub_abs_le_abs_sub f (F64.val v)
  rw [abs_sub_comm] at hb'
  have hg := g25_nonneg' n
  have hyv := abs_lt.1 hb
  have hsg : (F64.val v < 0 ↔ f < 0) := by
    constructor
    · intro h; by_contra h'; push Not at h'; rw [abs_of_nonneg h'] at hbf; linarith
    · intro h; rw [abs_of_neg h] at hbf; linarith
  exact tailM_enclX_cell_signed m hv (n := n) (by linarith) hf hsg (by linarith) (by linarith)
    (by linarith) (by linarith)

/-! ## The listed inputs -/

theorem cpLook_some' {E : List (ℕ × ℕ)} {a : BitVec 32} {z : ℕ} (h : cpLook E a = some z) :
    ∃ p ∈ E, BitVec.ofNat 32 p.1 = a ∧ p.2 = z := by
  induction E with
  | nil => simp [cpLook] at h
  | cons q r ih =>
    by_cases hw : a = BitVec.ofNat 32 q.1
    · simp only [cpLook, hw, ↓reduceIte, Option.some_inj] at h
      exact ⟨q, List.mem_cons_self .., hw.symm, h⟩
    · simp only [cpLook, hw, ↓reduceIte] at h
      obtain ⟨q', hq', e⟩ := ih h
      exact ⟨q', List.mem_cons_of_mem _ hq', e⟩

theorem cpLook_none' {E : List (ℕ × ℕ)} {a : BitVec 32} (h : cpLook E a = none) :
    ∀ p ∈ E, BitVec.ofNat 32 p.1 ≠ a := by
  induction E with
  | nil => simp
  | cons q r ih =>
    by_cases hw : a = BitVec.ofNat 32 q.1
    · simp [cpLook, hw] at h
    · simp only [cpLook, hw, ↓reduceIte] at h
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact fun e => hw e.symm
      · exact ih h p hp

/-- A word not listed in `Ein` is none of the words of `L` when `Ein` covers `L`. -/
theorem notin_of_cover {Ein : List (ℕ × ℕ)} {L : List ℕ}
    (hcov : L.all (fun w => (Ein.map Prod.fst).contains w) = true) {x : Binary32}
    (hl : cpLook Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = none) :
    L.contains (ExecFloat.Binary.toNatBits x) = false := by
  rw [Bool.eq_false_iff]
  intro hc
  have hm := List.all_eq_true.1 hcov _ (List.contains_iff_mem.1 hc)
  obtain ⟨p, hp, e⟩ : ∃ p ∈ Ein, p.1 = ExecFloat.Binary.toNatBits x := by
    simpa using hm
  exact cpLook_none' hl p hp (by rw [e])

end Mathri.F32
