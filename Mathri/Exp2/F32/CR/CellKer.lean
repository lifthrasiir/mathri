/-
What the table kernels of the binary32 exponentials (`Mathri.FastM`) know of a value `y` for the function's `v`:

    `CellKer`: `v` with its margin lies in the cell that the axiom gives, `y` within less than that margin of `v`

It gives the rounding in the mode `m` (`CellKer.isRound`, `Mathri.FastM.fast_isRound`), and both ends of the
binary32 interval around `v` (`CellKer.enclX`): for an input that the axiom does not list, `y` lies in the cell
of `v`, and `Mathri.F32.tail2FM` gives its ends; the listed ones are evaluated (`hardIn`).
-/
module

public import Mathri.Exp2.F32.CR.FastM
public import Mathri.F32.EndsSel
public import Mathri.F32.Directed
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Step
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.FastM

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The hypotheses of `fast_isRound` on a value `y` of the kernel, for the input `x` and the function's `v`. -/
def CellKer (sgn : Bool) (near : List (ℕ × ℕ)) (x : Binary32) (v : ℝ) (y : Binary64) : Prop :=
  ∃ b b' : ℝ, (v < 0 ↔ (sgn && decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x)) = true) ∧
    v ≠ 0 ∧ |v| ≤ 2 ^ (127 : ℤ) ∧ b' < b ∧ b ≤ 1 / 2 ∧
    (match near.lookup (ExecFloat.Binary.toNatBits x) with
      | some n => F32.g25 n < |v| ∧ |v| < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < |v| - b * |v| ∧ |v| + b * |v| < F32.g25 (n + 1)) ∧
    Fin64 y ∧ |val y - v| ≤ b' * |v|

theorem CellKer.isRound {m : Mode} {R : Range} {sgn : Bool} {K : Mode → Binary32 → Binary64}
    {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} (h : HardOK R sgn K near hard) {x : Binary32}
    (hR : R.has (ExecFloat.Binary.toNatBits x) = true) {v : ℝ} (hk : CellKer sgn near x v (K m x)) :
    F32.IsRound m v (rndM m (K m x)) := by
  obtain ⟨b, b', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk
  exact fast_isRound h hR h1 h2 h3 h4 h5 h6 h7 h8

/-- `v` is no binary32. -/
theorem CellKer.no_float {sgn : Bool} {near : List (ℕ × ℕ)} {x : Binary32} {v : ℝ} {y : Binary64}
    (hk : CellKer sgn near x v y) (z : Binary32) (hz : F32.Fin32 z) : F32.val z ≠ v := by
  obtain ⟨b, b', -, h0, -, hb, -, hc, -, hK⟩ := hk
  have hva : 0 < |v| := abs_pos.2 h0
  have hb0 : 0 ≤ b * |v| := ((abs_nonneg _).trans hK).trans (mul_le_mul_of_nonneg_right hb.le hva.le)
  obtain ⟨n, h1, h2⟩ : ∃ n : ℕ, F32.g25 n < |v| ∧ |v| < F32.g25 (n + 1) := by
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => rw [hl] at hc; exact ⟨n, hc⟩
    | none =>
      rw [hl] at hc; obtain ⟨n, a, b⟩ := hc
      exact ⟨n, by linarith only [a, hb0], by linarith only [b, hb0]⟩
  rintro rfl
  rcases le_or_gt 0 (F32.val z) with h | h
  · rw [abs_of_nonneg h] at h1 h2; exact F32.no_float_in_cell hz h1 h2
  · rw [abs_of_neg h, ← F32.val_neg hz] at h1 h2
    exact F32.no_float_in_cell (F32.neg_fin hz) h1 h2

/-- **The two directed roundings enclose** a real that is no binary32. -/
theorem enclX_of_rounds {v : ℝ} {lo hi : Binary32} (hl : F32.IsRound .down v lo) (hh : F32.IsRound .up v hi)
    (hv : |v| ≤ 2 ^ (127 : ℤ)) (hz : ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ v) : F32.EnclX lo hi v := by
  have hM : (2 : ℝ) ^ (127 : ℤ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have g1 : F32.OnGrid ((2 : ℝ) ^ (127 : ℤ)) := ⟨1, 127, by norm_num, by norm_num, by norm_num⟩
  have gr (m : Mode) : |Model.roundAt F32.fmt v m| ≤ F32.maxR := by
    have a := Model.roundAt_mono F32.fmt (abs_le.1 hv).2 m
    have b := Model.roundAt_mono F32.fmt (abs_le.1 hv).1 m
    rw [Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 g1) m] at a
    rw [Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 (F32.onGrid_neg g1)) m] at b
    exact (abs_le.2 ⟨b, a⟩).trans hM
  unfold F32.IsRound at hl hh
  rw [ite_eq_left (gr _)] at hl hh
  obtain ⟨lf, lv, ls⟩ := hl
  obtain ⟨hf, hv', hs⟩ := hh
  have fix (m : Mode) (z : Binary32) (h : F32.Fin32 z) : Model.roundAt F32.fmt (F32.val z) m = F32.val z :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 (F32.onGrid_val h)) m
  have hlo : F32.val lo ≤ v := by rw [lv]; exact (FloatLib.Floats.Formats.Flocq.round_floor_point v).2.1
  have hhi : v ≤ F32.val hi := by rw [hv']; exact (FloatLib.Floats.Formats.Flocq.round_ceil_point v).2.1
  refine ⟨⟨.inr ⟨lf, hlo⟩, .inr ⟨hf, hhi⟩, fun z h a b => ?_⟩, fun _ => hz, fun h _ h0 => ?_, fun h _ h0 => ?_⟩
  · rcases a with a | ⟨-, a⟩
    · rw [a] at lf; exact absurd lf (by decide)
    rcases b with b | ⟨-, b⟩
    · rw [b] at hf; exact absurd hf (by decide)
    rcases le_total (F32.val z) v with c | c
    · have := Model.roundAt_mono F32.fmt c .down
      rw [fix _ z h, ← lv] at this; exact absurd a (not_lt.2 this)
    · have := Model.roundAt_mono F32.fmt c .up
      rw [fix _ z h, ← hv'] at this; exact absurd b (not_lt.2 this)
  · by_contra hc
    exact absurd ((ls (lv ▸ h0)).1 (by simpa using hc)) (not_lt.2 h.le)
  · exact (hs (hv' ▸ h0)).2 h

/-- The value is a binary32: the test in front of the ends. -/
def isF32 (m : Mode) (y : Binary64) : Bool :=
  decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m (rndM m y))) =
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))

/-- A value that is a binary32, not zero, passes the test. -/
theorem isF32_of_val (m : Mode) {y : Binary64} (hy : Fin64 y) (hr : |val y| ≤ F32.maxR) (h0 : val y ≠ 0)
    {z : Binary32} (hz : F32.Fin32 z) (he : val y = F32.val z) : isF32 m y = true := by
  obtain ⟨cf, cv⟩ := F32.rndM_roundAt m hy hr
  obtain ⟨-, ev⟩ := extM_spec m cf
  rw [cv, he, Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 (F32.onGrid_val hz)) m, ← he] at ev
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel (extM m (rndM m y)))
    (y := ExecFloat.Binary.toModel y) ev (fun h => h0 (by rw [← ev]; exact h))
  have e : ExecFloat.Binary.toNatBits (extM m (rndM m y)) = ExecFloat.Binary.toNatBits y := by
    show (ExecFloat.Binary.toModel _).bits.toNat = (ExecFloat.Binary.toModel y).bits.toNat
    rw [this]
  exact decide_eq_true (by rw [e])

/-- At every hard input where the test fails the ends are the words of `rs` for `down` and `up`. -/
def hardIn (K : Binary32 → Binary64) (m : Mode) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p =>
    let y := K (ExecFloat.Binary.ofNatBits p.1)
    isF32 m y || decide ((F32.tail2FM m y).1 = ExecFloat.Binary.ofNatBits (p.2.getD 2 0)) &&
      decide ((F32.tail2FM m y).2.1 = ExecFloat.Binary.ofNatBits (p.2.getD 3 0))

/-- **The ends of the interval around `v`**, in any mode `m`, from the value of the kernel in `m`. -/
theorem CellKer.enclX {R : Range} {sgn : Bool} {K : Mode → Binary32 → Binary64}
    {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} (h : HardOK R sgn K near hard) (m : Mode)
    (hi : hardIn (K m) m hard = true) {x : Binary32}
    (hR : R.has (ExecFloat.Binary.toNatBits x) = true) {v : ℝ} (hk : ∀ m, CellKer sgn near x v (K m x))
    (hv : 2 ^ (-149 : ℤ) ≤ |v|) (ht : isF32 m (K m x) = false) :
    F32.EnclX (F32.tail2FM m (K m x)).1 (F32.tail2FM m (K m x)).2.1 v := by
  have hd := CellKer.isRound h hR (hk .down)
  have hu := CellKer.isRound h hR (hk .up)
  have hnf := (hk m).no_float
  obtain ⟨b, b', -, h0, hv1, hb, hb1, hc, hf, hK⟩ := hk m
  have hva : 0 < |v| := abs_pos.2 h0
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hc
    obtain ⟨n, a1, a2⟩ := hc
    have hbv : b * |v| ≤ 1 / 2 * |v| := mul_le_mul_of_nonneg_right hb1 hva.le
    refine F32.enclX2_of_margin m hf (hK.trans_lt (mul_lt_mul_of_pos_right hb hva))
      (by linarith only [hbv, hva]) ?_ hv a1 a2
    have : |v| + b * |v| ≤ 3 / 2 * 2 ^ (127 : ℤ) := by linarith only [hbv, hv1]
    refine this.trans ?_
    rw [F32.maxR, F32.posMax_eq]; norm_num
  | some n =>
    have hcv := List.all_eq_true.1 h.cover _ (mem_of_lookup hl)
    simp only [hR, Bool.not_true, Bool.false_or] at hcv
    obtain ⟨rs, hp⟩ : ∃ rs, (ExecFloat.Binary.toNatBits x, rs) ∈ hard := by simpa using hcv
    have e1 := List.all_eq_true.1 (h.eval .down) _ hp
    have e2 := List.all_eq_true.1 (h.eval .up) _ hp
    have e3 := List.all_eq_true.1 hi _ hp
    simp only [decide_eq_true_eq, ExecFloat.Binary.ofNatBits_toNatBits, modeIx] at e1 e2
    simp only [ExecFloat.Binary.ofNatBits_toNatBits, ht, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at e3
    rw [e3.1, e3.2, ← e1, ← e2]
    exact enclX_of_rounds hd hu hv1 hnf

end Mathri.FastM
