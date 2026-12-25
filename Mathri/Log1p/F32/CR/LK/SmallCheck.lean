/-
The check of the words of the small arm (`Mathri.Log.LK.SmOK`), in rationals: `λ` lies in `[a, b]`.
-/
module

public import Mathri.Log1p.F32.CR.LK.Small
public import Mathri.Log.F32.CR.LK.Check

@[expose] public section

namespace Mathri.Log.LK

open Mathri.F64 FloatLib.Floats

/-- `w` is the word of `q`, within `2^-52` of `s·λ` for every `λ` of `[a, b]`. -/
def smWord (a b s : ℚ) (w : ℕ) (q : ℚ) : Bool :=
  decodes w q && decide (|q - s * a| ≤ 1 / 2 ^ 52) && decide (|q - s * b| ≤ 1 / 2 ^ 52)

theorem smWord_spec {a b s q : ℚ} {w : ℕ} (h : smWord a b s w q = true) {lam : ℝ} (h1 : (a : ℝ) ≤ lam)
    (h2 : lam ≤ b) : Fin64 (f64w w) ∧ |val (f64w w) - s * lam| ≤ 1 / 2 ^ 52 := by
  simp only [smWord, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, ha⟩, hb⟩ := h
  obtain ⟨f, v⟩ := of_decodes hd
  replace ha := (Rat.cast_le (K := ℝ)).2 ha
  replace hb := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at ha hb
  refine ⟨f, ?_⟩
  rw [show val (f64w w) = q from v]
  rw [abs_le] at ha hb ⊢
  rcases le_total 0 (s : ℝ) with hs | hs
  · have m1 := mul_le_mul_of_nonneg_left h1 hs
    have m2 := mul_le_mul_of_nonneg_left h2 hs
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, m1, m2]
  · have m1 := mul_le_mul_of_nonpos_left h1 hs
    have m2 := mul_le_mul_of_nonpos_left h2 hs
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, m1, m2]

theorem smOK_of {lam : ℝ} {a b c1 c2 : ℚ} (he : Encl lam a b c1 c2) {S : SmWords}
    (q1 q2 q3 q4 q5 q6 : ℚ)
    (h : (smWord a b 1 S.lam q1 && smWord a b (-1 / 2) S.c2 q2 && smWord a b (1 / 3) S.c3 q3 &&
      smWord a b (-1 / 4) S.c4 q4 && smWord a b (1 / 5) S.c5 q5 && smWord a b (-1 / 6) S.c6 q6) = true) :
    SmOK lam S := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hla := he.la
  have hlb := he.lb
  have w := fun {s q : ℚ} {w : ℕ} (h : smWord a b s w q = true) => smWord_spec h hla hlb
  have a0 := (Rat.cast_le (K := ℝ)).2 he.a0
  have b0 := (Rat.cast_le (K := ℝ)).2 he.b0
  push_cast at a0 b0
  have r : ∀ {s : ℚ} {W : ℕ} {t : ℝ}, (s : ℝ) * lam = t →
      Fin64 (f64w W) ∧ |val (f64w W) - s * lam| ≤ 1 / 2 ^ 52 →
        Fin64 (f64w W) ∧ |val (f64w W) - t| ≤ 1 / 2 ^ 52 := fun e h => e ▸ h
  refine ⟨a0.trans hla, hlb.trans b0, r (by push_cast; ring) (w h1), ?_, r (by push_cast; ring) (w h3), ?_,
    r (by push_cast; ring) (w h5), ?_⟩
  · rw [← sub_neg_eq_add]; exact r (by push_cast; ring) (w h2)
  · rw [← sub_neg_eq_add]; exact r (by push_cast; ring) (w h4)
  · rw [← sub_neg_eq_add]; exact r (by push_cast; ring) (w h6)

end Mathri.Log.LK
