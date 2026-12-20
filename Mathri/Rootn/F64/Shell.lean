/-
The shell of the binary64 `rootn` (`Mathri.Rootn.rootnG`) keeps its promises around any core: the special
values of Annex F (`rootnG_ends`), and on `RootnDom64` the core's magnitude word with the sign of
`x` (`rootnG_dom`). A port of the binary32 shell's proofs (`Mathri.Rootn.rootnfG_ends`).
-/
module

public import Mathri.Rootn.F64.Fn
public import Mathri.Rootn.Spec
public import Mathri.Pow.F64.Shell
import Mathri.Pow.F64.ShellR
import Mathri.Pow.ShellN

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow

set_option exponentiation.threshold 2000

section
variable (mag : BitVec 64 → BitVec 64 → BitVec 64)

/-- `rootnG` with every test on numbers. -/
def rootnN (x : Binary64) (n : BitVec 64) : Binary64 :=
  let B := ExecFloat.Binary.toNatBits x
  let ax := word64 x &&& 0x7fffffffffffffff#64
  if decide (n = 0#64) then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
  else if decide (0x7ff0000000000000 < B % 2 ^ 63) then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
  else
    let nneg := decide (n.toInt < 0)
    let odd := decide (n.toInt % 2 = 1)
    let rest := if decide (B % 2 ^ 63 = 0x7ff0000000000000) then
        (if nneg then ExecFloat.Binary.ofNatBits (if B < 2 ^ 63 then 0 else 0x8000000000000000) else x)
      else ofW64 (mag ax n ||| (word64 x &&& 0x8000000000000000#64))
    if decide (B % 2 ^ 63 < 1) then
      (if nneg then (if odd then ExecFloat.Binary.ofNatBits (if B < 2 ^ 63 then 0x7ff0000000000000 else 0xfff0000000000000)
          else ExecFloat.Binary.ofNatBits 0x7ff0000000000000)
        else (if odd then x else ExecFloat.Binary.ofNatBits 0))
    else if odd then rest
    else if decide (¬ B < 2 ^ 63) then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
    else rest

private theorem sx_word (x : Binary64) :
    ofW64 (word64 x &&& 0x8000000000000000#64) =
      ExecFloat.Binary.ofNatBits (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0 else 0x8000000000000000) := by
  show ExecFloat.Binary.ofNatBits (word64 x &&& 0x8000000000000000#64).toNat = _
  rw [sx_toNatD]
  split_ifs <;> rfl

private theorem sx_dec (x : Binary64) :
    decide (word64 x &&& 0x8000000000000000#64 = 0x8000000000000000#64) =
      decide (¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) := by
  apply decide_eq_decide.2
  rw [← BitVec.toNat_inj, sx_toNatD]
  split_ifs with h <;> simp <;> omega

private theorem rootnG_eq (x : Binary64) (n : BitVec 64) : rootnG mag x n = rootnN mag x n := by
  have hn : decide (9223372036854775807 < n.toNat) = decide (n.toInt < 0) :=
    decide_eq_decide.2 (nneg_iff n)
  unfold rootnG rootnN
  simp only [ax_toNatD, odd_dec, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    bv64_eq_dec _ _ (by norm_num : 0x7ff0000000000000 < 2 ^ 64), sx_infD, sx_word, sx_dec]
  simp only [ofW64_ofNat _ (by norm_num : 0x7ff8000000000000 < 2 ^ 64),
    ofW64_ofNat _ (by norm_num : 0x7ff0000000000000 < 2 ^ 64), ofW64_ofNat _ (by norm_num : 0 < 2 ^ 64), hn]

/-! ## The special values -/

private theorem rootnN_zero (x : Binary64) :
    rootnN mag x 0 = ExecFloat.Binary.ofNatBits 0x7ff8000000000000 := by
  simp only [rootnN]; rfl

private theorem nan_word : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7ff8000000000000 : Binary64) = true := by
  decide

private theorem rootnN_nan {x : Binary64} {n : BitVec 64} (hx : ExecFloat.Binary.isNaN x = true)
    (hn : n ≠ 0) : ExecFloat.Binary.isNaN (rootnN mag x n) = true := by
  have : 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
    · exact nan_not_fin hx (fin_of_magword h)
    · rw [(inf_of_magword h).2] at hx; exact Bool.noConfusion hx
  simp only [rootnN, n_ne_dec n hn, this, decide_true, Bool.false_eq_true, ite_false, ite_true]
  exact nan_word

open Classical in
private theorem rootnN_xzero {x : Binary64} {n : BitVec 64} (hxf : Fin64 x) (hx0 : val x = 0)
    (hn : n ≠ 0) :
    rootnN mag x n = if n.toInt < 0 then
        (if n.toInt % 2 = 1 then ExecFloat.Binary.ofNatBits
          (if PNeg ExecFloat.Binary.toNatBits pw64 x then 0x7ff0000000000000 + 0x8000000000000000 else 0x7ff0000000000000)
          else ExecFloat.Binary.ofNatBits 0x7ff0000000000000)
      else (if n.toInt % 2 = 1 then x else ExecFloat.Binary.ofNatBits 0) := by
  have hX := word_zero hxf hx0
  simp only [rootnN, n_ne_dec n hn, hX, show ¬ 0x7ff0000000000000 < 0 by norm_num, show 0 < 1 by norm_num,
    decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
  have hB := toNatBits_lt64 x
  by_cases h1 : n.toInt < 0 <;> by_cases h2 : n.toInt % 2 = 1 <;>
    simp only [h1, h2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left hs, ite_eq_right (by unfold PNeg pw64; simp only []; omega)]
  · rw [ite_eq_right hs, ite_eq_left (by unfold PNeg pw64; simp only []; omega)]

private theorem rootnN_xinf_nan {x : Binary64} {n : BitVec 64} (hxf : ExecFloat.Binary.isFinite x = false)
    (hxn : ExecFloat.Binary.isNaN x = false) (hn : n ≠ 0) (hs : PNeg ExecFloat.Binary.toNatBits pw64 x)
    (ho : ¬ n.toInt % 2 = 1) : ExecFloat.Binary.isNaN (rootnN mag x n) = true := by
  have hX := word_inf hxf hxn
  have hs' : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    unfold PNeg pw64 at hs; simp only [] at hs; omega
  simp only [rootnN, n_ne_dec n hn, hX, show ¬ 0x7ff0000000000000 < 0x7ff0000000000000 by norm_num,
    show ¬ 0x7ff0000000000000 < 1 by norm_num, ho, hs', decide_true, decide_false, Bool.false_eq_true,
    ite_true, ite_false, not_false_eq_true]
  exact nan_word

open Classical in
private theorem rootnN_xinf {x : Binary64} {n : BitVec 64} (hxf : ExecFloat.Binary.isFinite x = false)
    (hxn : ExecFloat.Binary.isNaN x = false) (hn : n ≠ 0)
    (hso : PNeg ExecFloat.Binary.toNatBits pw64 x → n.toInt % 2 = 1) :
    rootnN mag x n = if n.toInt < 0 then ExecFloat.Binary.ofNatBits
        (if PNeg ExecFloat.Binary.toNatBits pw64 x then 0 + 0x8000000000000000 else 0) else x := by
  have hX := word_inf hxf hxn
  have hB := toNatBits_lt64 x
  have hP : PNeg ExecFloat.Binary.toNatBits pw64 x ↔ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    unfold PNeg pw64; simp only []; omega
  have hr : (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0 else 0x8000000000000000) =
      (if PNeg ExecFloat.Binary.toNatBits pw64 x then 0 + 0x8000000000000000 else 0) := by
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [ite_eq_left hs, ite_eq_right (fun h => hP.1 h hs)]
    · rw [ite_eq_right hs, ite_eq_left (hP.2 hs)]
  simp only [rootnN, n_ne_dec n hn, hX, show ¬ 0x7ff0000000000000 < 0x7ff0000000000000 by norm_num,
    show ¬ 0x7ff0000000000000 < 1 by norm_num, decide_true, decide_false, Bool.false_eq_true, ite_true,
    ite_false, hr]
  by_cases ho : n.toInt % 2 = 1
  · simp only [ho, decide_true, ite_true, decide_eq_true_eq]
  · have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra h; exact ho (hso (hP.2 h))
    simp only [ho, hs, decide_false, not_true_eq_false, Bool.false_eq_true, ite_false,
      decide_eq_true_eq]

private theorem rootnN_neg {x : Binary64} {n : BitVec 64} (hxf : Fin64 x) (hx : val x < 0)
    (hn : n ≠ 0) (ho : ¬ n.toInt % 2 = 1) : ExecFloat.Binary.isNaN (rootnN mag x n) = true := by
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx.ne
  have hs := neg_wordD hxf hx
  have hXn : ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 := by omega
  have hs' : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
  simp only [rootnN, n_ne_dec n hn, hXn, hX0, ho, hs', decide_true, decide_false,
    Bool.false_eq_true, ite_true, ite_false, not_false_eq_true]
  exact nan_word

/-- **The special values of `rootnf`**, around any core. -/
theorem rootnG_ends : RootnEnds64 (rootnG mag) := by
  unfold RootnEnds64 RootnEnds OddN
  simp only [rootnG_eq]
  refine ⟨fun x => by rw [rootnN_zero]; exact nan_word, fun x n hx => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hn : n = 0
    · subst hn; rw [rootnN_zero]; exact nan_word
    · exact rootnN_nan mag hx hn
  · rintro x n ⟨hxf, hx0⟩ hn
    convert rootnN_xzero mag hxf hx0 hn using 6 <;> simp only [pw64, PSg]
  · rintro x n ⟨hxf, hxn⟩ hn hs ho
    exact rootnN_xinf_nan mag hxf hxn hn hs ho
  · rintro x n ⟨hxf, hxn⟩ hn hso
    convert rootnN_xinf mag hxf hxn hn hso using 4
    simp only [pw64, PSg]
  · intro x n hxf hx hn ho
    exact rootnN_neg mag hxf hx hn ho

/-! ## The domain -/

/-- **The shell on `RootnDom64`**, for a property `Q` of the core's words that passes to the
negation. -/
theorem rootnG_dom (Q : Binary64 → ℝ → Prop)
    (hQneg : ∀ m r, m.toNat < 2 ^ 63 → Q (ofW64 m) r → Q (ofW64 (m ||| 0x8000000000000000#64)) (-r))
    {n : BitVec 64}
    (hmag : n ≠ 0 → ∀ ax, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) →
        (mag ax n).toNat < 2 ^ 63 ∧
          Q (ofW64 (mag ax n)) (val (ofW64 ax) ^ ((1 : ℝ) / n.toInt)))
    {x : Binary64} (hd : RootnDom64 x n) : Q (rootnG mag x n) (rootR (val x) n.toInt) := by
  obtain ⟨hxf, hx0, hn, hpo⟩ := hd
  rw [rootnG_eq mag]
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  have hXn : ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 := by omega
  have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 := by omega
  have hax := ofW64_ax x
  have haf : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) := by rw [hax]; exact abs_fin hxf
  have hav : val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) = |val x| := by
    rw [hax]; exact val_abs hxf
  obtain ⟨hm, hQ⟩ := hmag hn _ haf (by rw [hav]; exact abs_pos.2 hx0)
  rw [hav] at hQ
  simp only [rootnN, n_ne_dec n hn, hXn, hX0, hXi, decide_false, Bool.false_eq_true, ite_false]
  unfold rootR
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have hxp : 0 < val x :=
      lt_of_le_of_ne ((val_word_sign x hxf).1 hs) (Ne.symm hx0)
    have hsx : word64 x &&& 0x8000000000000000#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [sx_toNatD, ite_eq_left hs]; rfl
    rw [ite_eq_right_iff.2 (fun h => absurd h (not_lt.2 hxp.le)), hsx, BitVec.or_zero]
    rw [abs_of_pos hxp] at hQ
    simp only [hs, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_self]
    exact hQ
  · have hxn : val x < 0 := lt_of_le_of_ne ((val_word_sign x hxf).2.1 (by omega)) hx0
    have hsx : word64 x &&& 0x8000000000000000#64 = 0x8000000000000000#64 := by
      apply BitVec.eq_of_toNat_eq; rw [sx_toNatD, ite_eq_right hs]; rfl
    have ho : n.toInt % 2 = 1 := by
      rcases hpo with h | h
      · exact absurd h (not_lt.2 hxn.le)
      · exact h
    rw [ite_eq_left_iff.2 (fun h => absurd hxn h), hsx]
    rw [abs_of_neg hxn] at hQ
    simp only [ho, decide_true, ite_true]
    exact hQneg _ _ hm hQ
end

end Mathri.Rootn
