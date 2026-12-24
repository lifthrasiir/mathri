/-
The check of the table of `mathri_cbrt_cr` with FMA (`Mathri.Cbrt.F64.CR.D6Data`), decided by the
kernel there, and what it gives on real numbers: for `n = 128i + j`, `T[2n]` is `G[n]` of
`Mathri.Cbrt.Data`, and `T[2n + 1] = lam`, `|lam| ≤ 2^-53`, takes it to `∛(2^i/R[j])`:
`(G[n]·(1 + lam))³·R[j]` is within `2^-100` of `2^i`.
-/
module

public import Mathri.Cbrt.Data

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.Cbrt Mathri.F64 FloatLib.Floats

/-- The obligations of `lam`, with `R[j] = r` and `G[128i + j] = g`. -/
def d6LamOK (i : ℕ) (r g lam : ℚ) : Bool :=
  decide (|lam| ≤ 1 / 2 ^ 53) && decide (|(g * (1 + lam)) ^ 3 * r - 2 ^ i| ≤ 1 / 2 ^ 100)

/-- **The check of the table.** -/
def d6TabOK (R G T : List (BitVec 64)) : Bool :=
  T.length == 1024 &&
  (List.range 128).all fun j => (List.range 3).all fun i =>
    T.getD (2 * (128 * i + j)) 0 == G.getD (128 * i + j) 0 &&
    match cbQ (R.getD j 0).toNat, cbQ (G.getD (128 * i + j) 0).toNat,
        cbQ (T.getD (2 * (128 * i + j) + 1) 0).toNat with
    | some r, some g, some lam => d6LamOK i r g lam
    | _, _, _ => false

/-- The facts of `lam`. -/
structure D6L (r g lam : ℝ) (i : ℕ) : Prop where
  small : |lam| ≤ 1 / 2 ^ 53
  cube : |(g * (1 + lam)) ^ 3 * r - 2 ^ i| ≤ 1 / 2 ^ 100

private theorem qle {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := (Rat.cast_le (K := ℝ)).2 h

/-- **What the check gives.** -/
theorem d6TabOK_spec {R G T : List (BitVec 64)} (h : d6TabOK R G T = true) :
    T.length = 1024 ∧ ∀ j < 128, ∀ i < 3,
      T.getD (2 * (128 * i + j)) 0 = G.getD (128 * i + j) 0 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (T.getD (2 * (128 * i + j) + 1) 0).toNat : Binary64) ∧
      D6L (val (ExecFloat.Binary.ofNatBits (R.getD j 0).toNat : Binary64))
        (val (ExecFloat.Binary.ofNatBits (G.getD (128 * i + j) 0).toNat : Binary64))
        (val (ExecFloat.Binary.ofNatBits (T.getD (2 * (128 * i + j) + 1) 0).toNat : Binary64)) i := by
  unfold d6TabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun j hj i hi => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 j hj i hi
  refine ⟨h1, ?_⟩
  cases ha : cbQ (R.getD j 0).toNat with
  | none => rw [ha] at h2; simp at h2
  | some r =>
    cases hb : cbQ (G.getD (128 * i + j) 0).toNat with
    | none => rw [ha, hb] at h2; simp at h2
    | some g =>
      cases hc : cbQ (T.getD (2 * (128 * i + j) + 1) 0).toNat with
      | none => rw [ha, hb, hc] at h2; simp at h2
      | some lam =>
        rw [ha, hb, hc] at h2
        simp only [d6LamOK, Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨-, vr⟩ := cbQ_spec ha
        obtain ⟨-, vg⟩ := cbQ_spec hb
        obtain ⟨fl, vl⟩ := cbQ_spec hc
        refine ⟨fl, ?_, ?_⟩
        · rw [vl]; have := qle h2.1; push_cast at this; exact this
        · rw [vr, vg, vl]; have := qle h2.2; push_cast at this; exact this

end Mathri.Cbrt.F64
