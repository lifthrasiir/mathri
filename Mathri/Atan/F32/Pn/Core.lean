/-
The branches of a tier (`Mathri.Atan.Pn.Tier`) from its checked pieces, as
`Mathri.Atan.P1.lo_core` and `hi_core`: the bounds of the inputs hold (`EnvOK`), so the result is
within `2^N` ulp of any `F` within `Tier.err` of the ideal sum; above `1/2`, `w = (1 - a)/2` is exact
and `u = RN(√w)` lies in the piece's `[ulo, uhi]`.
-/
module

public import Mathri.Atan.F32.Pn.Tier
public import Mathri.Atan.F32.P1.Ker

@[expose] public section

namespace Mathri.Atan.Pn

open Mathri.F32 Mathri.Atan Mathri.Atan.P1 Mathri.Atan.F32.P1.Data FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

namespace Tier

variable (T : Tier)

/-- The sum above `1/2`, on `u = RN(√w)` and `w`. -/
abbrev hiSum (k : Kind) (a : Binary32) : Binary32 :=
  T.cN.evF (env5 (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32))
    ((d32 wOne32 - a) * d32 wHalf32) k.kF k.cF k.dF) +
  (T.d k).evF (env5 (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32))
    ((d32 wOne32 - a) * d32 wHalf32) k.kF k.cF k.dF)

/-- The sum below `1/2` (and for `atan`), on `u`. -/
abbrev loSum (k : Kind) (u : Binary32) : Binary32 :=
  T.cN.evF (env5 u (d32 wZero32) k.kF k.cF k.dF) + (T.d k).evF (env5 u (d32 wZero32) k.kF k.cF k.dF)

variable {T}

/-- **A branch on `u = a`** (`asin`, `acos` below `1/2`, `atan`). -/
theorem lo_core {k : Kind} {ps : List Piece} (hk : k.hi = false) (hδ : k.dom.2.2 = 0)
    (h : T.allOK k ps = true) {a : Binary32} (fa : Fin32 a) (hL : (k.dom.1 : ℝ) ≤ val a)
    (hH : val a ≤ k.dom.2.1) {F : ℝ}
    (hF : ∀ p : Piece, (p.lo : ℝ) ≤ val a → val a ≤ p.hi →
      |F - (cT.evR (env5 (val a) 0 (k.kcd.1.q : ℝ) k.kcd.2.1.q k.kcd.2.2.q) +
        (T.d k).evR (env5 (val a) 0 (k.kcd.1.q : ℝ) k.kcd.2.1.q k.kcd.2.2.q))| ≤
        (T.err k p : ℝ)) :
    Fin32 (T.loSum k a) ∧ |val (T.loSum k a) - F| ≤ 2 ^ (T.N : ℤ) * ulp F := by
  obtain ⟨p, -, hok, hp1, hp2⟩ := T.piece h hL hH (Or.inl hδ)
  obtain ⟨c1, c2, c3, hlo0⟩ := Kind.pOK_c (T.pOK_of hok)
  refine T.kindOK_sound hok ?_ (hF p hp1 hp2)
  intro i A hA
  simp only [Kind.Γ, hk, Bool.false_eq_true, ↓reduceIte] at hA
  match i, hA with
  | 0, hA =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hA; subst hA
    refine ⟨fa, hp1, hp2, by simp [env5], fun g hg => ?_⟩
    simp only [Option.some.injEq] at hg; subst hg
    exact gOf_ok fa (hp1.trans (le_abs_self _))
  | 1, hA => simp at hA; subst hA; exact zero_ok
  | 2, hA => simp at hA; subst hA; exact Cst.ab_ok c1
  | 3, hA => simp at hA; subst hA; exact Cst.ab_ok c2
  | 4, hA => simp at hA; subst hA; exact Cst.ab_ok c3
  | n + 5, hA => simp at hA

/-- **A branch above `1/2`** (`asin`, `acos`). -/
theorem hi_core {k : Kind} {ps : List Piece} (hk : k.hi = true) (hδ : k.dom.2.2 = 1 / 2 ^ 24)
    (hL : k.dom.1 = 1 / 2)
    (h : T.allOK k ps = true) {a : Binary32} (fa : Fin32 a) (h0 : (1 / 2 : ℝ) ≤ val a)
    (hH : val a ≤ k.dom.2.1) (h1 : val a ≤ 1) {F : ℝ}
    (hF : ∀ p : Piece, k.pOK p = true → (p.lo : ℝ) ≤ val a → val a ≤ p.hi →
      (p.ulo : ℝ) ≤ val (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32)) →
      val (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32)) ≤ p.uhi →
      |F - (cT.evR (env5 (val (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32)))
          ((1 - val a) / 2) (k.kcd.1.q : ℝ) k.kcd.2.1.q k.kcd.2.2.q) +
        (T.d k).evR (env5 (val (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32)))
          ((1 - val a) / 2) (k.kcd.1.q : ℝ) k.kcd.2.1.q k.kcd.2.2.q))| ≤ (T.err k p : ℝ)) :
    Fin32 (T.hiSum k a) ∧ |val (T.hiSum k a) - F| ≤ 2 ^ (T.N : ℤ) * ulp F := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fa) (-1) (by
    rw [abs_of_pos (by linarith only [h0])]; norm_num; linarith only [h0])
  have hn' : val a = n * (1 / 2 ^ 24 : ℚ) := by rw [hn]; norm_num
  obtain ⟨p, -, hok, hp1, hp2⟩ := T.piece h (by rw [hL]; push_cast; exact h0) hH
    (Or.inr ⟨n, by rw [hδ]; exact hn'⟩)
  have hpo := T.pOK_of hok
  obtain ⟨c1, c2, c3, -⟩ := Kind.pOK_c hpo
  obtain ⟨-, -, g3, g4, g5, g6, g7, -, g9⟩ := Kind.pOK_hi hk hpo
  obtain ⟨fw, vw, m, hm⟩ := w_exact fa h0 h1
  have hwl : (((1 - p.hi) / 2 : ℚ) : ℝ) ≤ val ((d32 wOne32 - a) * d32 wHalf32) := by
    rw [vw]; push_cast; linarith only [hp2]
  have hwh : val ((d32 wOne32 - a) * d32 wHalf32) ≤ (((1 - p.lo) / 2 : ℚ) : ℝ) := by
    rw [vw]; push_cast; linarith only [hp1]
  have hu := u_ok g3 g4 g5 g6 g7 g9 fw hm hwl hwh
  refine T.kindOK_sound hok ?_ (hF p hpo hp1 hp2 hu.2.1 hu.2.2.1)
  intro i A hA
  simp only [Kind.Γ, hk, ↓reduceIte] at hA
  match i, hA with
  | 0, hA => simp only [List.getElem?_cons_zero, Option.some.injEq] at hA; subst hA; exact hu
  | 1, hA =>
    simp at hA; subst hA
    refine ⟨fw, ?_, ?_,
      by simp only [env5, vw, sub_self, abs_zero, Rat.cast_zero, le_refl], fun g hg => ?_⟩
    · simp only [env5]; push_cast; linarith only [hp2]
    · simp only [env5]; push_cast; linarith only [hp1]
    · simp only [Option.some.injEq] at hg; subst hg; exact ⟨m, by simp only [env5]; exact hm⟩
  | 2, hA => simp at hA; subst hA; exact Cst.ab_ok c1
  | 3, hA => simp at hA; subst hA; exact Cst.ab_ok c2
  | 4, hA => simp at hA; subst hA; exact Cst.ab_ok c3
  | n + 5, hA => simp at hA

end Tier

end Mathri.Atan.Pn
