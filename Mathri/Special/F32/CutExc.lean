/-
`Mathri.F32.cutF_spec` for a kernel whose range holds zeros or poles of the function: there it is enough that
the test of the truncation fails (`truncOK` of the kernel's word is false), which gives NaN.
-/
module

public import Mathri.Special.F32.CutTry
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.F32

open Mathri.IR Mathri.FastM FloatLib.Floats

/-- **The branch of a kernel is right or NaN**, if `els` is, where the kernel is either within `ε` or
failing the test. -/
theorem cutF_specExc {R : Range} (hR : R.ok) {T : BitVec 32} (T0 : 0 < T.toNat) (hT : T.toNat < 2 ^ 27)
    {K : Binary32 → Binary64} {els : Binary32 → Binary32 × Binary32} {D : ℝ → Prop} {f : ℝ → ℝ} {ε : ℝ}
    (ε0 : 0 ≤ ε) (hε : ε * 2 ^ 53 * (1 + 1 / 2 ^ 10) ≤ T.toNat) (hε1 : ε ≤ 1 / 2 ^ 11)
    (hels : ∀ x, NaNOr D f x (els x))
    (hK : ∀ x : Binary32, Fin32 x → R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi → wordAbs32 R.lo ≤ |val x| → |val x| < wordAbs32 R.hi →
      truncOK T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (K x))) = false ∨
      (D (val x) ∧ (2 : ℝ) ^ (-120 : ℤ) ≤ |f (val x)| ∧ |f (val x)| ≤ 2 ^ (127 : ℤ) ∧
        F64.Fin64 (K x) ∧ |F64.val (K x) - f (val x)| ≤ ε * |f (val x)|))
    (x : Binary32) : NaNOr D f x (cutF R T K els x) := by
  have hw := bits32_lt x
  by_cases h : R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  swap
  · unfold cutF; rw [ite_eq_right h]; exact hels x
  have e : cutF R T K els x = truncF T (K x) nanEnds := by unfold cutF; rw [ite_eq_left h]
  rw [e]
  obtain ⟨r1, r2, r3⟩ := hR
  have h' := h
  unfold Range.mag at h'
  rw [BitVec.toNat_sub, word_abs_toNat _ hw] at h'
  simp only [BitVec.toNat_ofNat] at h'
  have a : R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have b : ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi := by omega
  have hx : Fin32 x := fin_of_magword (b.trans_le r3)
  obtain ⟨-, c2, c3⟩ := word_cmp32 hx r1
  rcases hK x hx a b (by
      rcases a.eq_or_lt with h | h
      · exact (c2 h.symm).ge
      · exact (c3 h).le) ((word_cmp32 hx (r1.trans r2.le)).1 b) with hf | ⟨d, y1, y2, fy, err⟩
  · refine Or.inl ?_
    unfold truncF
    dsimp only
    rw [ite_eq_right (by rw [hf]; decide)]
    exact nanEnds_nan
  · have := cutF_spec (R := R) ⟨r1, r2, r3⟩ T0 hT (K := fun _ => K x) (els := fun _ => nanEnds)
      (D := fun _ => True) (f := fun _ => f (val x)) ε0 hε hε1 (fun _ => nanOr_nan _ _ _)
      (fun _ _ _ _ _ _ => ⟨trivial, y1, y2, fy, err⟩) x
    unfold cutF at this
    rw [ite_eq_left h] at this
    exact this.imp_right fun ⟨hx, _, hE⟩ => ⟨hx, d, hE⟩

end Mathri.F32
