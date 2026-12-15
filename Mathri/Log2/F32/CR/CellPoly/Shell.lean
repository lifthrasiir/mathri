/-
The shell of `mathri_log2f_cr` and `mathri_logf_cr` (`Mathri.Log2.lcpShell`), for any kernel and
exceptions: the special inputs (`lcpShell_ends`); `+0` at `x = 1`, the rounding of `0` in every
mode (`lcpShell_pos`); the exceptions, whose binary64 lies in the listed cell (`lcp_exc`); and the
check by evaluation of the inputs that the rational check leaves (`lcpHardEval`).
-/
module

public import Mathri.Log2.F32.CR.CellPoly.Near
public import Mathri.Log2.Spec
import Mathri.Log2.F32.Spec
public import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word_abs_toNat inf32 ninf32)

set_option exponentiation.threshold 2000

/-! ## The shell -/

/-- The ends and the non-finite inputs, for any kernel and exceptions. -/
theorem lcpShell_ends (m : Mode) (E : List (ℕ × ℕ)) (ker : Binary32 → Binary64) :
    Log2SpecEnds32 (lcpShell m E ker) := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hmain : ∀ x : Binary32,
      ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000) →
      ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat :=
    fun x h h' => h ((l2Test _ (hw x)).1 h')
  have hne : ∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ∀ c : BitVec 32,
      (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
      ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
    intro x hx c hc hxc
    have : x = ExecFloat.Binary.ofNatBits c.toNat := by
      rw [← hxc, Mathri.F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [this, hc] at hx; exact Bool.false_ne_true hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx h0
    obtain ⟨-, -, h3, -⟩ := F32.val_word_sign x hx
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact h3 h h0
    have ht := hmain x (by omega)
    have ha : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [word_abs_toNat _ (hw x), hz]; decide
    unfold lcpShell; simp only [ht, ha, ite_false, ite_true]; rfl
  · intro x hx hneg
    obtain ⟨h1, -, h3, h4⟩ := F32.val_word_sign x hx
    have hs : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; push Not at h; linarith [h1 h]
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
      intro h; linarith [h4 h]
    have ht := hmain x (by omega)
    have ha : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [word_abs_toNat _ (hw x)]; simp only [BitVec.toNat_ofNat]; omega
    have hi : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [Mathri.F32.word32_toNat] at this
      simp only [BitVec.toNat_ofNat] at this; omega
    unfold lcpShell; simp only [ht, ha, hi, ite_false]; decide
  · intro x hx
    have hnf : ¬ F32.Fin32 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hnf ((F32.fin_iff_word x).2 h)
    have ht := hmain x (by have := hw x; omega)
    have ha : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [word_abs_toNat _ (hw x)]; simp only [BitVec.toNat_ofNat]; omega
    unfold lcpShell
    simp only [ht, ha, hne x hx 0x7f800000#32 (by decide), ite_false]
    decide
  · unfold lcpShell inf32; simp +decide only [ite_true, ite_false]
  · unfold lcpShell ninf32; simp +decide only [ite_false]

/-- The rounding of `0` is `+0` in every mode. -/
theorem isRound_zero (m : Mode) : F32.IsRound m 0 (ExecFloat.Binary.ofNatBits 0) := by
  obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  have h0 : Model.roundAt F32.fmt (0 : ℝ) m = 0 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _
  unfold F32.IsRound
  rw [h0, abs_zero, ite_eq_left (by rw [F32.maxR, F32.posMax_eq]; positivity)]
  refine ⟨hzf, by rw [hzv]; simp, fun _ => ?_⟩
  simp only [lt_irrefl, iff_false]
  decide

/-- **The shell on a positive finite input**: `+0` at `1`, else the exceptions around the rounded
kernel. -/
theorem lcpShell_pos (m : Mode) (E : List (ℕ × ℕ)) (ker : Binary32 → Binary64) {x : Binary32}
    (hx : F32.Fin32 x) (hpos : 0 < F32.val x) {g : ℝ → ℝ} (hg1 : g 1 = 0)
    (hrest : F32.val x ≠ 1 → F32.IsRound m (g (F32.val x))
      (cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (ker x)))) :
    F32.IsRound m (g (F32.val x)) (lcpShell m E ker x) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have ht := (l2Test _ hw).2 (word_pos hx hpos)
  unfold lcpShell; simp only [ht, ite_true]
  split_ifs with h1
  · have hx1 : F32.val x = 1 := by
      have hb : ExecFloat.Binary.toNatBits x = 0x3f800000 := by
        have := congrArg BitVec.toNat h1
        rwa [Mathri.F32.word32_toNat] at this
      obtain ⟨-, hv⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      rw [← hb, ExecFloat.Binary.ofNatBits_toNatBits] at hv
      rw [hv]; norm_num
    rw [hx1, hg1]; exact isRound_zero m
  · apply hrest
    intro hx1
    apply h1
    obtain ⟨-, hv⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
    have hxx : x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
      apply Configured.Family.toModel_injective
      apply Model.eq_of_toReal_eq_of_nonzero
      · show F32.val x = F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32)
        rw [hv, hx1]; norm_num
      · show F32.val x ≠ 0
        rw [hx1]; norm_num
    rw [hxx, Mathri.F32.toNatBits_ofNatBits32 _ (by norm_num)]

/-- The inputs that the rational check leaves, evaluated in mode `m`: each with a binary64 `z`,
and the kernel's result rounds to the same binary32 as `z`. That `z` lies in the cell of `f(x)` is
checked apart, as for the exceptions (`lcpExcOK`). The kernel's own result may lie on an end of the
cell: a midpoint that rounds the right way. -/
def lcpHardEval (m : Mode) (ker : Binary32 → Binary64) (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.toNatBits (rndM m (ker (ExecFloat.Binary.ofNatBits p.1))) ==
      ExecFloat.Binary.toNatBits (rndM m (f64w p.2))

theorem lcpHardEval_append (m : Mode) (ker : Binary32 → Binary64) (a b : List (ℕ × ℕ)) :
    lcpHardEval m ker (a ++ b) = (lcpHardEval m ker a && lcpHardEval m ker b) := by
  simp [lcpHardEval, List.all_append]

/-- An input evaluated in mode `m` rounds as its `z`. -/
theorem lcp_hardEq {hard : List (ℕ × ℕ)} {m : Mode} {ker : Binary32 → Binary64}
    (h : lcpHardEval m ker hard = true) {x : Binary32} {p : ℕ × ℕ} (hp : p ∈ hard)
    (hpx : p.1 = ExecFloat.Binary.toNatBits x) :
    rndM m (ker x) = rndM m (f64w p.2) := by
  have hev := List.all_eq_true.1 h p hp
  rw [hpx, ExecFloat.Binary.ofNatBits_toNatBits, beq_iff_eq] at hev
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndM m (ker x)), hev,
    ExecFloat.Binary.ofNatBits_toNatBits]

/-! ## The cases -/

/-- The sign of `log2 x`. -/
theorem logb2_neg_iff {X : ℝ} (hX : 0 < X) : Real.logb 2 X < 0 ↔ X < 1 :=
  Real.logb_neg_iff (by norm_num) hX

/-- An exception: its listed binary64 rounds like `g x` in every mode, for a `g` with the sign of
`log x` whose magnitude lies in the listed cell. -/
theorem lcp_exc {E near : List (ℕ × ℕ)} (hE : lcpExcOK E near = true) (m : Mode) {g : ℝ → ℝ}
    (hcell : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → (∀ k : ℤ, F32.val x ≠ 2 ^ k) →
      ∀ n, near.lookup (ExecFloat.Binary.toNatBits x) = some n →
        F32.g25 n < |g (F32.val x)| ∧ |g (F32.val x)| < F32.g25 (n + 1))
    (hsg : ∀ X : ℝ, 0 < X → (g X < 0 ↔ X < 1))
    {x : Binary32} {p : ℕ × ℕ} (hp : p ∈ E)
    (hpx : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 32 p.1) :
    F32.IsRound m (g (F32.val x)) (rndM m (f64w p.2)) := by
  unfold lcpExcOK at hE
  have h := List.all_eq_true.1 hE p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp32, hnp⟩, hc⟩ := h
  have hxw : ExecFloat.Binary.toNatBits x = p.1 := by
    have := congrArg BitVec.toNat hpx
    rwa [Mathri.F32.word32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32] at this
  rw [← hxw] at hnp hc
  obtain ⟨hx, hpos, hnp'⟩ := cpNotPow2_spec hnp
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at hc
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none => rw [hl] at hc; exact absurd hc (by simp)
  | some n =>
  cases hq : ExecFloat.Binary.toRat? x with
  | none => rw [hl, hq] at hc; exact absurd hc (by simp)
  | some q =>
  rw [hl, hq] at hc
  have hxq : F32.val x = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
  have hm := List.all_eq_true.1 hc m (mem_allModes m)
  obtain ⟨c1, c2⟩ := hcell x hx hpos hnp' n hl
  refine cpInCellMS_spec hm ?_ c1 c2
  rw [hsg _ hpos, hxq, decide_eq_true_iff]; norm_cast

/-! ## Rounding -/

/-- A real of magnitude at most `150` rounds to at most the largest binary32 in round-to-nearest. -/
theorem roundAt_le_max {v : ℝ} (h : |v| ≤ 150) :
    |Model.roundAt F32.fmt v .nearest| ≤ F32.maxR := by
  have hM : Model.roundAt F32.fmt (150 : ℝ) .nearest = 150 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨150, 0, by norm_num, by norm_num, by norm_num⟩) _
  have hMn : Model.roundAt F32.fmt (-150 : ℝ) .nearest = -150 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨-150, 0, by norm_num, by norm_num, by norm_num⟩) _
  have h1 := hM ▸ Model.roundAt_mono F32.fmt (abs_le.1 h).2 .nearest
  have h2 := hMn ▸ Model.roundAt_mono F32.fmt (abs_le.1 h).1 .nearest
  have : (150 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  rw [abs_le]; constructor <;> linarith

/-- **A kernel within the axiom's margin** rounds like `v`: its magnitude lies in the cell of
`|v|`, with the sign of `v`. -/
theorem isRound_of_margin (m : Mode) {y : Binary64} (fy : Fin64 y) {v b : ℝ} {n : ℕ}
    (hb : |val y - v| < b) (hbv : b ≤ |v|) (hv150 : |v| + b ≤ 151)
    (h1 : F32.g25 n < |v| - b) (h2 : |v| + b < F32.g25 (n + 1)) :
    F32.IsRound m v (rndM m y) := by
  have ha := abs_sub_abs_le_abs_sub (val y) v
  have hb' := abs_sub_abs_le_abs_sub v (val y)
  rw [abs_sub_comm] at hb'
  have hg := g25_nonneg n
  have hyv := abs_lt.1 hb
  have hy0 : val y ≠ 0 := by
    intro h; rw [h, zero_sub, abs_neg] at hb; linarith
  have hsg : (val y < 0 ↔ v < 0) := by
    constructor
    · intro h; by_contra h'; push Not at h'; rw [abs_of_nonneg h'] at hbv; linarith
    · intro h; rw [abs_of_neg h] at hbv; linarith
  have hmax : (151 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  exact F32.isRound_of_cell_signed m n fy hy0 hsg (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)

end Mathri.Log2
