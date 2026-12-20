/-
The checks of the tables of `cbrtf` (`Mathri.Cbrt.F32.Data`), decided by the kernel there, and what
they give on real numbers. For `j < 128` (the interval `[1 + j/128, 1 + (j+1)/128)` of the
significand `m`) and `i < 3`:

* `R[j] = r`, a multiple of `2^-9` in `(1/2, 1]`, with `|m·r - 1| ≤ τ = 299/65536` at both ends of
  the interval (so on all of it: `m·r - 1` is linear in `m`);
* `G[128i + j] = g`, within `2^-53` of `∛(2^i/r)` relatively: `2^i(1 - 2^-53)³ ≤ g³·r ≤
  2^i(1 + 2^-53)³`, `0 < g ≤ 2`, and its word has the exponent field of `[1, 2)`.
-/
module

public import Mathri.F64.Ops
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The value of a word, if it is finite. -/
def cbQ (w : ℕ) : Option ℚ := ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary64)

/-- The bound of `|m·r - 1|`. -/
def tauQ : ℚ := 299 / 65536

/-- The obligations of `R[j] = r`. -/
def cbROK (j : ℕ) (r : ℚ) : Bool :=
  decide (1 / 2 < r) && decide (r ≤ 1) && (r * 2 ^ 9).den == 1 &&
    decide (|(1 + j / 128) * r - 1| ≤ tauQ) && decide (|(1 + (j + 1) / 128) * r - 1| ≤ tauQ)

/-- The obligations of `G[128i + j] = g`, with `R[j] = r`. -/
def cbGOK (i : ℕ) (r g : ℚ) : Bool :=
  decide (0 < g) && decide (g ≤ 2) && decide (g ^ 3 * r ≤ 2 ^ i * (1 + 1 / 2 ^ 53) ^ 3) &&
    decide (2 ^ i * (1 - 1 / 2 ^ 53) ^ 3 ≤ g ^ 3 * r)

/-- **The check of the tables.** -/
def cbTabOK (R G : List (BitVec 64)) : Bool :=
  R.length == 128 && G.length == 512 &&
  (List.range 128).all fun j =>
    match cbQ (R.getD j 0).toNat with
    | some r => cbROK j r && (List.range 3).all fun i =>
        (G.getD (128 * i + j) 0).toNat / 2 ^ 52 == 1023 &&
        match cbQ (G.getD (128 * i + j) 0).toNat with
        | some g => cbGOK i r g
        | none => false
    | none => false

/-! ## Their meaning -/

theorem cbQ_spec {w : ℕ} {q : ℚ} (h : cbQ w = some q) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧ val (ExecFloat.Binary.ofNatBits w : Binary64) = q :=
  ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel _) h,
    ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩

/-- The facts of `R[j] = r`. -/
structure CbR (r : ℝ) (j : ℕ) : Prop where
  r1 : 1 / 2 < r
  r2 : r ≤ 1
  rM : ∃ n : ℤ, r = n / 2 ^ 9
  rlo : |(1 + j / 128) * r - 1| ≤ 299 / 65536
  rhi : |(1 + (j + 1) / 128) * r - 1| ≤ 299 / 65536

/-- The facts of `G[128i + j] = g`, with `R[j] = r`. -/
structure CbG (r g : ℝ) (i : ℕ) : Prop where
  g0 : 0 < g
  g2 : g ≤ 2
  gu : g ^ 3 * r ≤ 2 ^ i * (1 + 1 / 2 ^ 53) ^ 3
  gl : 2 ^ i * (1 - 1 / 2 ^ 53) ^ 3 ≤ g ^ 3 * r

private theorem qle {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := (Rat.cast_le (K := ℝ)).2 h

private theorem qlt {a b : ℚ} (h : a < b) : (a : ℝ) < (b : ℝ) := (Rat.cast_lt (K := ℝ)).2 h

private theorem cbR_spec {j : ℕ} {r : ℚ} (h : cbROK j r = true) : CbR r j := by
  unfold cbROK tauQ at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, hd⟩, hlo⟩, hhi⟩ := h
  refine ⟨by have := qlt h1; push_cast at this; exact this,
    by have := qle h2; push_cast at this; exact this, ⟨(r * 2 ^ 9).num, ?_⟩, ?_, ?_⟩
  · have hq : (((r * 2 ^ 9).num : ℚ) : ℝ) = ((r * 2 ^ 9 : ℚ) : ℝ) :=
      congrArg _ ((Rat.den_eq_one_iff _).1 hd)
    push_cast at hq; rw [hq]; field_simp
  · have := qle hlo; push_cast at this; exact this
  · have := qle hhi; push_cast at this; exact this

private theorem cbG_spec {i : ℕ} {r g : ℚ} (h : cbGOK i r g = true) : CbG r g i := by
  unfold cbGOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h2⟩, hu⟩, hl⟩ := h
  refine ⟨by have := qlt h0; push_cast at this; exact this,
    by have := qle h2; push_cast at this; exact this, ?_, ?_⟩
  · have := qle hu; push_cast at this; exact this
  · have := qle hl; push_cast at this; exact this

/-- **What the check gives.** -/
theorem cbTabOK_spec {R G : List (BitVec 64)} (h : cbTabOK R G = true) :
    R.length = 128 ∧ G.length = 512 ∧ ∀ j < 128,
      Fin64 (ExecFloat.Binary.ofNatBits (R.getD j 0).toNat : Binary64) ∧
      CbR (val (ExecFloat.Binary.ofNatBits (R.getD j 0).toNat : Binary64)) j ∧
      ∀ i < 3, (G.getD (128 * i + j) 0).toNat / 2 ^ 52 = 1023 ∧
        Fin64 (ExecFloat.Binary.ofNatBits (G.getD (128 * i + j) 0).toNat : Binary64) ∧
        CbG (val (ExecFloat.Binary.ofNatBits (R.getD j 0).toNat : Binary64))
          (val (ExecFloat.Binary.ofNatBits (G.getD (128 * i + j) 0).toNat : Binary64)) i := by
  unfold cbTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hR, hG⟩, ht⟩ := h
  refine ⟨hR, hG, fun j hj => ?_⟩
  have h' := ht j hj
  cases ha : cbQ (R.getD j 0).toNat with
  | none => rw [ha] at h'; simp at h'
  | some r =>
    rw [ha] at h'
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h'
    obtain ⟨fr, vr⟩ := cbQ_spec ha
    refine ⟨fr, vr ▸ cbR_spec h'.1, fun i hi => ?_⟩
    have hi' := h'.2 i hi
    simp only [beq_iff_eq] at hi'
    obtain ⟨hE, hi'⟩ := hi'
    cases hb : cbQ (G.getD (128 * i + j) 0).toNat with
    | none => rw [hb] at hi'; simp at hi'
    | some g =>
      rw [hb] at hi'
      obtain ⟨fg, vg⟩ := cbQ_spec hb
      exact ⟨hE, fg, by rw [vr, vg]; exact cbG_spec hi'⟩

end Mathri.Cbrt.F32
