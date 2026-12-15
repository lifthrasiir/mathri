/-
The checks of the words of a CellPoly instance (`CPWords`), decided by the kernel in the instance
module, and what they give on real numbers:

* the tables at `t_j = 1 + j/128`, `j < 128`: `0 < IT[j] ≤ 1` with `|t_j·IT[j] - 1| ≤ 2^-53`,
  `LH[j]` a multiple of `2^-44` with `|LH[j]| ≤ 1`, `|LL[j]| ≤ 2^-44`, and `LH[j] + LL[j]` within
  `2^-80` of `log t_j` (against FloatLib's enclosure, the series of degree `cpLogDeg`); at `j = 0`,
  `IT = 1` and `LH = LL = 0`;
* `L2H` a multiple of `2^-44` with `|L2H| ≤ 1`, `|L2L| ≤ 2^-44`, `L2H + L2L` within `2^-80` of
  `log 2`;
* the coefficients `c2 … c7` are the words `wC2 … wC7`, of magnitude at most `1`.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Fn
import Mathri.Real.Log2
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The degree of the series that encloses `log t_j`. -/
def cpLogDeg : ℕ := 56

/-- The enclosure of `log q`. -/
def cpLogE (q : ℚ) : FloatLib.Numerics.RationalInterval :=
  FloatLib.Numerics.Enclosure.logSeries q cpLogDeg

/-- `q` within `ε` of both ends of an enclosure. -/
def cpNear (q ε : ℚ) (I : FloatLib.Numerics.RationalInterval) : Bool :=
  decide (|q - I.lo| ≤ ε) && decide (|q - I.hi| ≤ ε)

/-- The obligations of the entry `j`: `IT = it`, `LH = lh`, `LL = ll`. -/
def cpEntryOK (j : ℕ) (it lh ll : ℚ) : Bool :=
  decide (0 < it) && decide (it ≤ 1) && decide (|(1 + j / 128) * it - 1| ≤ 1 / 2 ^ 53) &&
    (lh * 2 ^ 44).den == 1 && decide (|lh| ≤ 1) && decide (|ll| ≤ 1 / 2 ^ 44) &&
    cpNear (lh + ll) (1 / 2 ^ 80) (cpLogE (1 + j / 128)) &&
    (if j = 0 then decide (it = 1) && decide (lh = 0) && decide (ll = 0) else true)

/-- The value of a word, if it is finite. -/
def cpQ (w : ℕ) : Option ℚ := ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary64)

/-- `|c| ≤ 1` for the word of a coefficient. -/
def cpCoefOK (w : ℕ) (c : ℚ) : Bool :=
  match cpQ w with
  | some q => decide (q = c) && decide (|c| ≤ 1)
  | none => false

/-- **The check of the words.** -/
def cpWordsOK (W : CPWords) (c2 c3 c4 c5 c6 c7 : ℚ) : Bool :=
  W.IT.length == 128 && W.LH.length == 128 && W.LL.length == 128 &&
  cpCoefOK W.wC2 c2 && cpCoefOK W.wC3 c3 && cpCoefOK W.wC4 c4 && cpCoefOK W.wC5 c5 &&
  cpCoefOK W.wC6 c6 && cpCoefOK W.wC7 c7 &&
  (match cpQ W.wL2H, cpQ W.wL2L with
    | some h, some l => (h * 2 ^ 44).den == 1 && decide (|h| ≤ 1) && decide (|l| ≤ 1 / 2 ^ 44) &&
        decide (|h + l - Mathri.Real.ln2Lo| ≤ 1 / 2 ^ 80) &&
        decide (|h + l - Mathri.Real.ln2Hi| ≤ 1 / 2 ^ 80)
    | _, _ => false) &&
  (List.range 128).all fun j =>
    match cpQ (W.IT.getD j 0).toNat, cpQ (W.LH.getD j 0).toNat, cpQ (W.LL.getD j 0).toNat with
    | some it, some lh, some ll => cpEntryOK j it lh ll
    | _, _, _ => false

/-! ## Their meaning -/

theorem cpQ_spec {w : ℕ} {q : ℚ} (h : cpQ w = some q) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧ val (ExecFloat.Binary.ofNatBits w : Binary64) = q :=
  ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel _) h,
    ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩

private theorem cpCoef_spec {w : ℕ} {c : ℚ} (h : cpCoefOK w c = true) :
    Fin64 (f64w w) ∧ val (f64w w) = c ∧ |(c : ℝ)| ≤ 1 := by
  unfold cpCoefOK at h
  cases hq : cpQ w with
  | none => rw [hq] at h; exact absurd h (by simp)
  | some q =>
    rw [hq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨f, v⟩ := cpQ_spec hq
    refine ⟨f, by rw [v, h.1], ?_⟩
    have := h.2; exact_mod_cast this

private theorem qabs {a b : ℚ} (h : |a| ≤ b) : |(a : ℝ)| ≤ (b : ℝ) := by
  have := (Rat.cast_le (K := ℝ)).2 h; rwa [Rat.cast_abs] at this

/-- A multiple of `2^-44`, from the denominator. -/
private theorem mul44 {q : ℚ} (h : (q * 2 ^ 44).den = 1) : ∃ n : ℤ, (q : ℝ) = n / 2 ^ 44 := by
  refine ⟨(q * 2 ^ 44).num, ?_⟩
  have hq : (((q * 2 ^ 44).num : ℚ) : ℝ) = ((q * 2 ^ 44 : ℚ) : ℝ) :=
    congrArg _ ((Rat.den_eq_one_iff _).1 h)
  push_cast at hq; rw [hq]; field_simp

/-- A rational within `ε` of both ends of an enclosure of `x` is within `ε` of `x`. -/
private theorem near_spec {q ε : ℚ} {I : FloatLib.Numerics.RationalInterval} {x : ℝ}
    (h : cpNear q ε I = true) (h1 : (I.lo : ℝ) ≤ x) (h2 : x ≤ I.hi) : |(q : ℝ) - x| ≤ ε := by
  unfold cpNear at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have a := abs_le.1 (show |((q - I.lo : ℚ) : ℝ)| ≤ ε by exact_mod_cast h.1)
  have b := abs_le.1 (show |((q - I.hi : ℚ) : ℝ)| ≤ ε by exact_mod_cast h.2)
  push_cast at a b
  rw [abs_le]; constructor <;> linarith

/-- The facts of the table entry `j`. -/
structure CPEntry (it lh ll : ℝ) (j : ℕ) : Prop where
  it0 : 0 < it
  it1 : it ≤ 1
  itE : |(1 + j / 128) * it - 1| ≤ 1 / 2 ^ 53
  lhM : ∃ n : ℤ, lh = n / 2 ^ 44
  lhB : |lh| ≤ 1
  llB : |ll| ≤ 1 / 2 ^ 44
  logE : |lh + ll - Real.log (1 + j / 128)| ≤ 1 / 2 ^ 80
  zero : j = 0 → it = 1 ∧ lh = 0 ∧ ll = 0

private theorem cpEntry_spec {j : ℕ} {it lh ll : ℚ} (h : cpEntryOK j it lh ll = true) :
    CPEntry it lh ll j := by
  unfold cpEntryOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hE⟩, hd⟩, hlh⟩, hll⟩, hn⟩, hz⟩ := h
  have hq : (0 : ℚ) < 1 + j / 128 := by positivity
  obtain ⟨l1, l2⟩ := Mathri.Real.log_mem_logSeries (1 + j / 128) hq cpLogDeg
  have hn' := near_spec hn l1 l2
  refine ⟨by exact_mod_cast h0, by exact_mod_cast h1, ?_, mul44 hd, by exact_mod_cast hlh,
    by have := qabs hll; push_cast at this; exact this, by push_cast at hn' ⊢; exact hn',
    fun hj => ?_⟩
  · have := qabs hE; push_cast at this; exact this
  · simp only [hj, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hz
    exact ⟨by exact_mod_cast hz.1.1, by exact_mod_cast hz.1.2, by exact_mod_cast hz.2⟩

/-- **What the check gives.** -/
structure CPWordsFacts (W : CPWords) (c2 c3 c4 c5 c6 c7 : ℚ) : Prop where
  lenIT : W.IT.length = 128
  lenLH : W.LH.length = 128
  lenLL : W.LL.length = 128
  coef : (Fin64 (f64w W.wC2) ∧ val (f64w W.wC2) = c2 ∧ |(c2 : ℝ)| ≤ 1) ∧
    (Fin64 (f64w W.wC3) ∧ val (f64w W.wC3) = c3 ∧ |(c3 : ℝ)| ≤ 1) ∧
    (Fin64 (f64w W.wC4) ∧ val (f64w W.wC4) = c4 ∧ |(c4 : ℝ)| ≤ 1) ∧
    (Fin64 (f64w W.wC5) ∧ val (f64w W.wC5) = c5 ∧ |(c5 : ℝ)| ≤ 1) ∧
    (Fin64 (f64w W.wC6) ∧ val (f64w W.wC6) = c6 ∧ |(c6 : ℝ)| ≤ 1) ∧
    (Fin64 (f64w W.wC7) ∧ val (f64w W.wC7) = c7 ∧ |(c7 : ℝ)| ≤ 1)
  l2 : Fin64 (f64w W.wL2H) ∧ Fin64 (f64w W.wL2L) ∧
    (∃ n : ℤ, val (f64w W.wL2H) = n / 2 ^ 44) ∧ |val (f64w W.wL2H)| ≤ 1 ∧
    |val (f64w W.wL2L)| ≤ 1 / 2 ^ 44 ∧
    |val (f64w W.wL2H) + val (f64w W.wL2L) - Real.log 2| ≤ 1 / 2 ^ 80
  tab : ∀ j < 128,
    Fin64 (ExecFloat.Binary.ofNatBits (W.IT.getD j 0).toNat : Binary64) ∧
    Fin64 (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat : Binary64) ∧
    Fin64 (ExecFloat.Binary.ofNatBits (W.LL.getD j 0).toNat : Binary64) ∧
    CPEntry (val (ExecFloat.Binary.ofNatBits (W.IT.getD j 0).toNat : Binary64))
      (val (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat : Binary64))
      (val (ExecFloat.Binary.ofNatBits (W.LL.getD j 0).toNat : Binary64)) j

theorem cpWordsOK_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (h : cpWordsOK W c2 c3 c4 c5 c6 c7 = true) : CPWordsFacts W c2 c3 c4 c5 c6 c7 := by
  unfold cpWordsOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hIT, hLH⟩, hLL⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, hl2⟩, ht⟩ := h
  refine ⟨hIT, hLH, hLL, ⟨cpCoef_spec k2, cpCoef_spec k3, cpCoef_spec k4, cpCoef_spec k5,
    cpCoef_spec k6, cpCoef_spec k7⟩, ?_, fun j hj => ?_⟩
  · cases ha : cpQ W.wL2H with
    | none => rw [ha] at hl2; exact absurd hl2 (by simp)
    | some hq =>
      cases hb : cpQ W.wL2L with
      | none => rw [ha, hb] at hl2; exact absurd hl2 (by simp)
      | some lq =>
        rw [ha, hb] at hl2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl2
        obtain ⟨⟨⟨⟨hd, hh⟩, hlB⟩, e1⟩, e2⟩ := hl2
        obtain ⟨f1, v1⟩ := cpQ_spec ha
        obtain ⟨f2, v2⟩ := cpQ_spec hb
        obtain ⟨L1, L2⟩ := Mathri.Real.ln2_mem
        have e1' := abs_le.1 (qabs e1)
        have e2' := abs_le.1 (qabs e2)
        push_cast at e1' e2'
        refine ⟨f1, f2, by rw [v1]; exact mul44 hd, by rw [v1]; exact_mod_cast hh,
          by rw [v2]; have := qabs hlB; push_cast at this; exact this, ?_⟩
        rw [v1, v2, abs_le]; constructor <;> linarith
  · have h' := ht j hj
    cases ha : cpQ (W.IT.getD j 0).toNat with
    | none => rw [ha] at h'; simp at h'
    | some it =>
      cases hb : cpQ (W.LH.getD j 0).toNat with
      | none => rw [ha, hb] at h'; simp at h'
      | some lh =>
        cases hc : cpQ (W.LL.getD j 0).toNat with
        | none => rw [ha, hb, hc] at h'; simp at h'
        | some ll =>
          rw [ha, hb, hc] at h'
          obtain ⟨f1, v1⟩ := cpQ_spec ha
          obtain ⟨f2, v2⟩ := cpQ_spec hb
          obtain ⟨f3, v3⟩ := cpQ_spec hc
          refine ⟨f1, f2, f3, ?_⟩
          rw [v1, v2, v3]
          exact cpEntry_spec h'

end Mathri.Asinh
