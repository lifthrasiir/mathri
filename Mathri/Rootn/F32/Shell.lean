/-
The shell of `rootnf` (`Mathri.Rootn.rootnfGN`) keeps its promises around any core: the special
values of Annex F (`rootnfG_ends`), and on `RootnDom32` the core's magnitude word with the sign of
`x` (`rootnfG_dom`).
-/
module

public import Mathri.Rootn.F32.Fn
public import Mathri.Rootn.Spec
public import Mathri.Pow.F32.Shell
import Mathri.Pow.ShellN
public import Mathri.F32.Class

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow
open Mathri.F32 (ax_toNat wordOf word_not_nan word_inf word_fin word_zero word_nonzero
  fin_of_magword inf_of_magword nan_not_fin)

set_option exponentiation.threshold 2000

section
variable (mag : BitVec 32 → BitVec 64 → BitVec 32)

/-- `rootnfGN` with every test on numbers. -/
def rootnfN (x : Binary32) (n : BitVec 64) : Binary32 :=
  let B := ExecFloat.Binary.toNatBits x
  let ax := wordOf x &&& 0x7fffffff#32
  if decide (n = 0#64) then ExecFloat.Binary.ofNatBits 0x7fc00000
  else if decide (0x7f800000 < B % 2 ^ 31) then ExecFloat.Binary.ofNatBits 0x7fc00000
  else
    let nneg := decide (n.toInt < 0)
    let odd := decide (n.toInt % 2 = 1)
    let rest := if decide (B % 2 ^ 31 = 0x7f800000) then
        (if nneg then ExecFloat.Binary.ofNatBits (if B < 2 ^ 31 then 0 else 0x80000000) else x)
      else ofW32 (mag ax n ||| (wordOf x &&& 0x80000000#32))
    if decide (B % 2 ^ 31 < 1) then
      (if nneg then (if odd then ExecFloat.Binary.ofNatBits (if B < 2 ^ 31 then 0x7f800000 else 0xff800000)
          else ExecFloat.Binary.ofNatBits 0x7f800000)
        else (if odd then x else ExecFloat.Binary.ofNatBits 0))
    else if odd then rest
    else if decide (¬ B < 2 ^ 31) then ExecFloat.Binary.ofNatBits 0x7fc00000
    else rest

private theorem sx_word (x : Binary32) :
    ofW32 (wordOf x &&& 0x80000000#32) =
      ExecFloat.Binary.ofNatBits (if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0 else 0x80000000) := by
  show ExecFloat.Binary.ofNatBits (wordOf x &&& 0x80000000#32).toNat = _
  rw [sx_toNat]
  split_ifs <;> rfl

private theorem sx_dec (x : Binary32) :
    decide (wordOf x &&& 0x80000000#32 = 0x80000000#32) =
      decide (¬ ExecFloat.Binary.toNatBits x < 2 ^ 31) := by
  apply decide_eq_decide.2
  rw [← BitVec.toNat_inj, sx_toNat]
  split_ifs with h <;> simp <;> omega

private theorem rootnfG_eq (x : Binary32) (n : BitVec 64) : rootnfGN mag x n = rootnfN mag x n := by
  have hn : decide (9223372036854775807 < n.toNat) = decide (n.toInt < 0) :=
    decide_eq_decide.2 (nneg_iff n)
  unfold rootnfGN rootnfN
  simp only [ax_toNat, odd_dec, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    bv32_eq_dec _ _ (by norm_num : 0x7f800000 < 2 ^ 32), sx_inf, sx_word, sx_dec]
  simp only [ofW32_ofNat _ (by norm_num : 0x7fc00000 < 2 ^ 32),
    ofW32_ofNat _ (by norm_num : 0x7f800000 < 2 ^ 32), ofW32_ofNat _ (by norm_num : 0 < 2 ^ 32), hn]

/-! ## The special values -/

private theorem rootnfN_zero (x : Binary32) :
    rootnfN mag x 0 = ExecFloat.Binary.ofNatBits 0x7fc00000 := by
  simp only [rootnfN]; rfl

private theorem nan_word : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7fc00000 : Binary32) = true := by
  decide

private theorem rootnfN_nan {x : Binary32} {n : BitVec 64} (hx : ExecFloat.Binary.isNaN x = true)
    (hn : n ≠ 0) : ExecFloat.Binary.isNaN (rootnfN mag x n) = true := by
  have : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
    · exact nan_not_fin hx (fin_of_magword h)
    · rw [(inf_of_magword h).2] at hx; exact Bool.noConfusion hx
  simp only [rootnfN, n_ne_dec n hn, this, decide_true, Bool.false_eq_true, ite_false, ite_true]
  exact nan_word

open Classical in
private theorem rootnfN_xzero {x : Binary32} {n : BitVec 64} (hxf : F32.Fin32 x) (hx0 : F32.val x = 0)
    (hn : n ≠ 0) :
    rootnfN mag x n = if n.toInt < 0 then
        (if n.toInt % 2 = 1 then ExecFloat.Binary.ofNatBits
          (if PNeg ExecFloat.Binary.toNatBits pw32 x then 0x7f800000 + 0x80000000 else 0x7f800000)
          else ExecFloat.Binary.ofNatBits 0x7f800000)
      else (if n.toInt % 2 = 1 then x else ExecFloat.Binary.ofNatBits 0) := by
  have hX := word_zero hxf hx0
  simp only [rootnfN, n_ne_dec n hn, hX, show ¬ 0x7f800000 < 0 by norm_num, show 0 < 1 by norm_num,
    decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
  have hB := F32.bits32_lt x
  by_cases h1 : n.toInt < 0 <;> by_cases h2 : n.toInt % 2 = 1 <;>
    simp only [h1, h2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · rw [ite_eq_left hs, ite_eq_right (by unfold PNeg pw32; simp only []; omega)]
  · rw [ite_eq_right hs, ite_eq_left (by unfold PNeg pw32; simp only []; omega)]

private theorem rootnfN_xinf_nan {x : Binary32} {n : BitVec 64} (hxf : ExecFloat.Binary.isFinite x = false)
    (hxn : ExecFloat.Binary.isNaN x = false) (hn : n ≠ 0) (hs : PNeg ExecFloat.Binary.toNatBits pw32 x)
    (ho : ¬ n.toInt % 2 = 1) : ExecFloat.Binary.isNaN (rootnfN mag x n) = true := by
  have hX := word_inf hxf hxn
  have hs' : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    unfold PNeg pw32 at hs; simp only [] at hs; omega
  simp only [rootnfN, n_ne_dec n hn, hX, show ¬ 0x7f800000 < 0x7f800000 by norm_num,
    show ¬ 0x7f800000 < 1 by norm_num, ho, hs', decide_true, decide_false, Bool.false_eq_true,
    ite_true, ite_false, not_false_eq_true]
  exact nan_word

open Classical in
private theorem rootnfN_xinf {x : Binary32} {n : BitVec 64} (hxf : ExecFloat.Binary.isFinite x = false)
    (hxn : ExecFloat.Binary.isNaN x = false) (hn : n ≠ 0)
    (hso : PNeg ExecFloat.Binary.toNatBits pw32 x → n.toInt % 2 = 1) :
    rootnfN mag x n = if n.toInt < 0 then ExecFloat.Binary.ofNatBits
        (if PNeg ExecFloat.Binary.toNatBits pw32 x then 0 + 0x80000000 else 0) else x := by
  have hX := word_inf hxf hxn
  have hB := F32.bits32_lt x
  have hP : PNeg ExecFloat.Binary.toNatBits pw32 x ↔ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    unfold PNeg pw32; simp only []; omega
  have hr : (if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0 else 0x80000000) =
      (if PNeg ExecFloat.Binary.toNatBits pw32 x then 0 + 0x80000000 else 0) := by
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [ite_eq_left hs, ite_eq_right (fun h => hP.1 h hs)]
    · rw [ite_eq_right hs, ite_eq_left (hP.2 hs)]
  simp only [rootnfN, n_ne_dec n hn, hX, show ¬ 0x7f800000 < 0x7f800000 by norm_num,
    show ¬ 0x7f800000 < 1 by norm_num, decide_true, decide_false, Bool.false_eq_true, ite_true,
    ite_false, hr]
  by_cases ho : n.toInt % 2 = 1
  · simp only [ho, decide_true, ite_true, decide_eq_true_eq]
  · have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      by_contra h; exact ho (hso (hP.2 h))
    simp only [ho, hs, decide_false, not_true_eq_false, Bool.false_eq_true, ite_false,
      decide_eq_true_eq]

private theorem rootnfN_neg {x : Binary32} {n : BitVec 64} (hxf : F32.Fin32 x) (hx : F32.val x < 0)
    (hn : n ≠ 0) (ho : ¬ n.toInt % 2 = 1) : ExecFloat.Binary.isNaN (rootnfN mag x n) = true := by
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx.ne
  have hs := neg_word hxf hx
  have hXn : ¬ 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 1 := by omega
  have hs' : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by omega
  simp only [rootnfN, n_ne_dec n hn, hXn, hX0, ho, hs', decide_true, decide_false,
    Bool.false_eq_true, ite_true, ite_false, not_false_eq_true]
  exact nan_word

/-- **The special values of `rootnf`**, around any core. -/
theorem rootnfGN_ends : RootnEnds32 (rootnfGN mag) := by
  unfold RootnEnds32 RootnEnds OddN
  simp only [rootnfG_eq]
  refine ⟨fun x => by rw [rootnfN_zero]; exact nan_word, fun x n hx => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hn : n = 0
    · subst hn; rw [rootnfN_zero]; exact nan_word
    · exact rootnfN_nan mag hx hn
  · rintro x n ⟨hxf, hx0⟩ hn
    convert rootnfN_xzero mag hxf hx0 hn using 6 <;> simp only [pw32, PSg]
  · rintro x n ⟨hxf, hxn⟩ hn hs ho
    exact rootnfN_xinf_nan mag hxf hxn hn hs ho
  · rintro x n ⟨hxf, hxn⟩ hn hso
    convert rootnfN_xinf mag hxf hxn hn hso using 4
    simp only [pw32, PSg]
  · intro x n hxf hx hn ho
    exact rootnfN_neg mag hxf hx hn ho

/-! ## The domain -/

/-- **The shell on `RootnDom32`**, for a property `Q` of the core's words that passes to the
negation. -/
theorem rootnfGN_dom (Q : Binary32 → ℝ → Prop)
    (hQneg : ∀ m r, m.toNat < 2 ^ 31 → Q (ofW32 m) r → Q (ofW32 (m ||| 0x80000000#32)) (-r))
    {n : BitVec 64}
    (hmag : n ≠ 0 → ∀ ax, F32.Fin32 (ofW32 ax) → 0 < F32.val (ofW32 ax) →
        (mag ax n).toNat < 2 ^ 31 ∧
          Q (ofW32 (mag ax n)) (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)))
    {x : Binary32} (hd : RootnDom32 x n) : Q (rootnfGN mag x n) (rootR (F32.val x) n.toInt) := by
  obtain ⟨hxf, hx0, hn, hpo⟩ := hd
  rw [rootnfG_eq mag]
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  have hXn : ¬ 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 1 := by omega
  have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 := by omega
  have hax := ofW32_ax x
  have haf : F32.Fin32 (ofW32 (wordOf x &&& 0x7fffffff#32)) := by rw [hax]; exact F32.abs_fin hxf
  have hav : F32.val (ofW32 (wordOf x &&& 0x7fffffff#32)) = |F32.val x| := by
    rw [hax]; exact F32.val_abs hxf
  obtain ⟨hm, hQ⟩ := hmag hn _ haf (by rw [hav]; exact abs_pos.2 hx0)
  rw [hav] at hQ
  simp only [rootnfN, n_ne_dec n hn, hXn, hX0, hXi, decide_false, Bool.false_eq_true, ite_false]
  unfold rootR
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hxp : 0 < F32.val x :=
      lt_of_le_of_ne ((F32.val_word_sign x hxf).1 hs) (Ne.symm hx0)
    have hsx : wordOf x &&& 0x80000000#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [sx_toNat, ite_eq_left hs]; rfl
    rw [ite_eq_right_iff.2 (fun h => absurd h (not_lt.2 hxp.le)), hsx, BitVec.or_zero]
    rw [abs_of_pos hxp] at hQ
    simp only [hs, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_self]
    exact hQ
  · have hxn : F32.val x < 0 := lt_of_le_of_ne ((F32.val_word_sign x hxf).2.1 (by omega)) hx0
    have hsx : wordOf x &&& 0x80000000#32 = 0x80000000#32 := by
      apply BitVec.eq_of_toNat_eq; rw [sx_toNat, ite_eq_right hs]; rfl
    have ho : n.toInt % 2 = 1 := by
      rcases hpo with h | h
      · exact absurd h (not_lt.2 hxn.le)
      · exact h
    rw [ite_eq_left_iff.2 (fun h => absurd hxn h), hsx]
    rw [abs_of_neg hxn] at hQ
    simp only [ho, decide_true, ite_true]
    exact hQneg _ _ hm hQ
end

/-- **Two shells on `RootnDom32`**, around cores `mag₁` and `mag₂` (the ends of an interval), for a
property `Q` of both results that passes to the negation. -/
theorem rootnfGN_dom2 (mag₁ mag₂ : BitVec 32 → BitVec 64 → BitVec 32)
    (Q : Binary32 → Binary32 → ℝ → Prop)
    (hQneg : ∀ m₁ m₂ r, m₁.toNat < 2 ^ 31 → m₂.toNat < 2 ^ 31 → Q (ofW32 m₁) (ofW32 m₂) r →
      Q (ofW32 (m₁ ||| 0x80000000#32)) (ofW32 (m₂ ||| 0x80000000#32)) (-r))
    {n : BitVec 64}
    (hmag : n ≠ 0 → ∀ ax, F32.Fin32 (ofW32 ax) → 0 < F32.val (ofW32 ax) →
        (mag₁ ax n).toNat < 2 ^ 31 ∧ (mag₂ ax n).toNat < 2 ^ 31 ∧
          Q (ofW32 (mag₁ ax n)) (ofW32 (mag₂ ax n)) (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)))
    {x : Binary32} (hd : RootnDom32 x n) :
    Q (rootnfGN mag₁ x n) (rootnfGN mag₂ x n) (rootR (F32.val x) n.toInt) := by
  obtain ⟨hxf, hx0, hn, hpo⟩ := hd
  rw [rootnfG_eq mag₁, rootnfG_eq mag₂]
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  have hXn : ¬ 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 1 := by omega
  have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 := by omega
  have hax := ofW32_ax x
  have haf : F32.Fin32 (ofW32 (wordOf x &&& 0x7fffffff#32)) := by rw [hax]; exact F32.abs_fin hxf
  have hav : F32.val (ofW32 (wordOf x &&& 0x7fffffff#32)) = |F32.val x| := by
    rw [hax]; exact F32.val_abs hxf
  obtain ⟨hm1, hm2, hQ⟩ := hmag hn _ haf (by rw [hav]; exact abs_pos.2 hx0)
  rw [hav] at hQ
  simp only [rootnfN, n_ne_dec n hn, hXn, hX0, hXi, decide_false, Bool.false_eq_true, ite_false]
  unfold rootR
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hxp : 0 < F32.val x :=
      lt_of_le_of_ne ((F32.val_word_sign x hxf).1 hs) (Ne.symm hx0)
    have hsx : wordOf x &&& 0x80000000#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [sx_toNat, ite_eq_left hs]; rfl
    rw [ite_eq_right_iff.2 (fun h => absurd h (not_lt.2 hxp.le)), hsx, BitVec.or_zero,
      BitVec.or_zero]
    rw [abs_of_pos hxp] at hQ
    simp only [hs, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_self]
    exact hQ
  · have hxn : F32.val x < 0 := lt_of_le_of_ne ((F32.val_word_sign x hxf).2.1 (by omega)) hx0
    have hsx : wordOf x &&& 0x80000000#32 = 0x80000000#32 := by
      apply BitVec.eq_of_toNat_eq; rw [sx_toNat, ite_eq_right hs]; rfl
    have ho : n.toInt % 2 = 1 := by
      rcases hpo with h | h
      · exact absurd h (not_lt.2 hxn.le)
      · exact h
    rw [ite_eq_left_iff.2 (fun h => absurd hxn h), hsx]
    rw [abs_of_neg hxn] at hQ
    simp only [ho, decide_true, ite_true]
    exact hQneg _ _ _ hm1 hm2 hQ

/-! ## Around a core of `(ax, 1/(double)n)` -/

theorem rootnfG_ends (mag : BitVec 32 → Binary64 → BitVec 32) : RootnEnds32 (rootnfG mag) :=
  rootnfGN_ends _

theorem rootnfG_dom (mag : BitVec 32 → Binary64 → BitVec 32) (Q : Binary32 → ℝ → Prop)
    (hQneg : ∀ m r, m.toNat < 2 ^ 31 → Q (ofW32 m) r → Q (ofW32 (m ||| 0x80000000#32)) (-r))
    {n : BitVec 64}
    (hmag : n ≠ 0 → ∀ ax, F32.Fin32 (ofW32 ax) → 0 < F32.val (ofW32 ax) →
        (mag ax (ydOf n)).toNat < 2 ^ 31 ∧
          Q (ofW32 (mag ax (ydOf n))) (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)))
    {x : Binary32} (hd : RootnDom32 x n) : Q (rootnfG mag x n) (rootR (F32.val x) n.toInt) :=
  rootnfGN_dom _ Q hQneg hmag hd

end Mathri.Rootn
