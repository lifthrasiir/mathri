/-
The shell of the binary64 `pown` (`Mathri.Pow.pownG`) keeps its promises around any core: the
special values of Annex F (`pownG_ends`), and on finite `x ≠ 0`, `1` at `n = 0`, else the core's
magnitude word with the sign of `x^n` (`pownG_dom`). A port of the binary32 shell's proofs.
-/
module

public import Mathri.Pow.F64.FnN
import Mathri.Pow.F64.ShellR
public import Mathri.Pow.ShellN

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The shell in numbers -/

section
variable (mag : BitVec 64 → BitVec 64 → BitVec 64)

/-- `pownG` with every test on numbers. -/
def pownN (x : Binary64) (n : BitVec 64) : Binary64 :=
  let B := ExecFloat.Binary.toNatBits x
  let ax := word64 x &&& 0x7fffffffffffffff#64
  if decide (n = 0#64) then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
  else if decide (0x7ff0000000000000 < B % 2 ^ 63) then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
  else
    let nneg := decide (n.toInt < 0)
    let odd := decide (n.toInt % 2 = 1)
    if decide (B % 2 ^ 63 < 1) then
      (if nneg then (if odd then ExecFloat.Binary.ofNatBits (if B < 2 ^ 63 then 0x7ff0000000000000 else 0xfff0000000000000)
          else ExecFloat.Binary.ofNatBits 0x7ff0000000000000)
        else (if odd then x else ExecFloat.Binary.ofNatBits 0))
    else if decide (B % 2 ^ 63 = 0x7ff0000000000000) then
      (if nneg then (if odd then ExecFloat.Binary.ofNatBits (if B < 2 ^ 63 then 0 else 0x8000000000000000)
          else ExecFloat.Binary.ofNatBits 0)
        else (if odd then x else ExecFloat.Binary.ofNatBits 0x7ff0000000000000))
    else ofW64 (mag ax n ||| (if odd then word64 x &&& 0x8000000000000000#64 else 0#64))

private theorem sx_wordD (x : Binary64) :
    ofW64 (word64 x &&& 0x8000000000000000#64) =
      ExecFloat.Binary.ofNatBits (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0 else 0x8000000000000000) := by
  show ExecFloat.Binary.ofNatBits (word64 x &&& 0x8000000000000000#64).toNat = _
  rw [sx_toNatD]
  split_ifs <;> rfl

private theorem pownG_eq (x : Binary64) (n : BitVec 64) : pownG mag x n = pownN mag x n := by
  have hB : ExecFloat.Binary.toNatBits x % 18446744073709551616 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have hn : decide (9223372036854775807 < n.toNat) = decide (n.toInt < 0) :=
    decide_eq_decide.2 (nneg_iff n)
  unfold pownG pownN
  simp only [ax_toNatD, odd_dec, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    bv64_eq_dec _ _ (by norm_num : 0x7ff0000000000000 < 2 ^ 64), sx_infD, sx_wordD]
  simp only [ofW64_ofNat _ (by norm_num : 0x3ff0000000000000 < 2 ^ 64), ofW64_ofNat _ (by norm_num : 0x7ff8000000000000 < 2 ^ 64),
    ofW64_ofNat _ (by norm_num : 0x7ff0000000000000 < 2 ^ 64), ofW64_ofNat _ (by norm_num : 0 < 2 ^ 64), hn]

/-! ## The special values -/

private theorem pownN_zero (x : Binary64) : pownN mag x 0 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
  simp only [pownN]; rfl

private theorem pownN_nan {x : Binary64} {n : BitVec 64} (hx : ExecFloat.Binary.isNaN x = true) (hn : n ≠ 0) :
    ExecFloat.Binary.isNaN (pownN mag x n) = true := by
  have : 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
    · exact nan_not_fin hx (fin_of_magword h)
    · rw [(inf_of_magword h).2] at hx; exact Bool.noConfusion hx
  simp only [pownN, n_ne_dec n hn, this, decide_true, Bool.false_eq_true, ite_false, ite_true]
  decide

open Classical in
private theorem pownN_xzero {x : Binary64} {n : BitVec 64} (hxf : Fin64 x) (hx0 : val x = 0) (hn : n ≠ 0) :
    pownN mag x n = if n.toInt < 0 then
        (if n.toInt % 2 = 1 then ExecFloat.Binary.ofNatBits
          (if PNeg ExecFloat.Binary.toNatBits pw64 x then 0x7ff0000000000000 + 0x8000000000000000 else 0x7ff0000000000000)
          else ExecFloat.Binary.ofNatBits 0x7ff0000000000000)
      else (if n.toInt % 2 = 1 then x else ExecFloat.Binary.ofNatBits 0) := by
  have hX := word_zero hxf hx0
  simp only [pownN, n_ne_dec n hn, hX, show ¬ 0x7ff0000000000000 < 0 by norm_num, show 0 < 1 by norm_num,
    decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
  have hB := toNatBits_lt64 x
  by_cases h1 : n.toInt < 0 <;> by_cases h2 : n.toInt % 2 = 1 <;>
    simp only [h1, h2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left hs, ite_eq_right (by unfold PNeg pw64; simp only []; omega)]
  · rw [ite_eq_right hs, ite_eq_left (by unfold PNeg pw64; simp only []; omega)]

open Classical in
private theorem pownN_xinf {x : Binary64} {n : BitVec 64} (hxf : ExecFloat.Binary.isFinite x = false)
    (hxn : ExecFloat.Binary.isNaN x = false) (hn : n ≠ 0) :
    pownN mag x n = if 0 < n.toInt then
        (if n.toInt % 2 = 1 then x else ExecFloat.Binary.ofNatBits 0x7ff0000000000000)
      else (if n.toInt % 2 = 1 then ExecFloat.Binary.ofNatBits
          (if PNeg ExecFloat.Binary.toNatBits pw64 x then 0 + 0x8000000000000000 else 0)
          else ExecFloat.Binary.ofNatBits 0) := by
  have hX := word_inf hxf hxn
  have hn' : n.toInt ≠ 0 := by
    intro h; apply hn; exact BitVec.eq_of_toInt_eq (by rw [h]; rfl)
  simp only [pownN, n_ne_dec n hn, hX, show ¬ 0x7ff0000000000000 < 0x7ff0000000000000 by norm_num,
    show ¬ 0x7ff0000000000000 < 1 by norm_num, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
  have hB := toNatBits_lt64 x
  by_cases h1 : n.toInt < 0
  · have h1' : ¬ 0 < n.toInt := by omega
    by_cases h2 : n.toInt % 2 = 1 <;>
      simp only [h1, h1', h2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [ite_eq_left hs, ite_eq_right (by unfold PNeg pw64; simp only []; omega)]
    · rw [ite_eq_right hs, ite_eq_left (by unfold PNeg pw64; simp only []; omega)]
  · have h1' : 0 < n.toInt := by omega
    by_cases h2 : n.toInt % 2 = 1 <;>
      simp only [h1, h1', h2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

/-- **The special values of `pownf`**, around any core. -/
theorem pownG_ends : PownEnds64 (pownG mag) := by
  unfold PownEnds64 PownEnds
  simp only [pownG_eq]
  refine ⟨fun x => pownN_zero mag x, fun x n hx hn => pownN_nan mag hx hn, ?_, ?_⟩
  · rintro x n ⟨hxf, hx0⟩ hn
    convert pownN_xzero mag hxf hx0 hn using 6 <;> simp only [pw64, PSg]
  · rintro x n ⟨hxf, hxn⟩ hn
    convert pownN_xinf mag hxf hxn hn using 6 <;> simp only [pw64, PSg]

/-! ## The domain -/

open Classical in
/-- **The shell on finite `x ≠ 0`, around two cores**, for a property `Q` of two results that holds
of `1` and the cores' words at `(|x|, n)` and passes to the negation. -/
theorem pownG_dom2_at (mag₁ mag₂ : BitVec 64 → BitVec 64 → BitVec 64) (Q : Binary64 → Binary64 → ℝ → Prop)
    (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1)
    (hQneg : ∀ m₁ m₂ r, m₁.toNat < 2 ^ 63 → m₂.toNat < 2 ^ 63 → Q (ofW64 m₁) (ofW64 m₂) r →
      Q (ofW64 (m₁ ||| 0x8000000000000000#64)) (ofW64 (m₂ ||| 0x8000000000000000#64)) (-r))
    {n : BitVec 64} {x : Binary64}
    (hmag : n ≠ 0 → Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
        0 < val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
        (mag₁ (word64 x &&& 0x7fffffffffffffff#64) n).toNat < 2 ^ 63 ∧
        (mag₂ (word64 x &&& 0x7fffffffffffffff#64) n).toNat < 2 ^ 63 ∧
          Q (ofW64 (mag₁ (word64 x &&& 0x7fffffffffffffff#64) n))
            (ofW64 (mag₂ (word64 x &&& 0x7fffffffffffffff#64) n))
            (val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) ^ n.toInt))
    (hxf : Fin64 x) (hx0 : val x ≠ 0) : Q (pownG mag₁ x n) (pownG mag₂ x n) (val x ^ n.toInt) := by
  rw [pownG_eq mag₁, pownG_eq mag₂]
  by_cases hn : n = 0
  · subst hn
    rw [pownN_zero, pownN_zero, show (BitVec.toInt (0 : BitVec 64)) = 0 from rfl, zpow_zero]
    exact hQ1
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  have hXn : ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 := by omega
  have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 := by omega
  have hax := ofW64_ax x
  have haf : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) := by rw [hax]; exact abs_fin hxf
  have hav : val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) = |val x| := by
    rw [hax]; exact val_abs hxf
  obtain ⟨hm₁, hm₂, hQ⟩ := hmag hn haf (by rw [hav]; exact abs_pos.2 hx0)
  rw [hav] at hQ
  rw [zpow_sign hx0]
  simp only [pownN, n_ne_dec n hn, hXn, hX0, hXi, decide_false, Bool.false_eq_true, ite_false]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have hxp : ¬ val x < 0 := fun h => by have := neg_wordD hxf h; omega
    have hsx : word64 x &&& 0x8000000000000000#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [sx_toNatD, ite_eq_left hs]; rfl
    rw [show (if val x < 0 ∧ n.toInt % 2 = 1 then (-1 : ℝ) else 1) = 1 from
        ite_eq_right_iff.2 (fun h => absurd h.1 hxp), one_mul, hsx]
    simp only [ite_self, BitVec.or_zero]
    exact hQ
  · have hxn : val x < 0 := lt_of_le_of_ne ((val_word_sign x hxf).2.1 (by omega)) hx0
    have hsx : word64 x &&& 0x8000000000000000#64 = 0x8000000000000000#64 := by
      apply BitVec.eq_of_toNat_eq; rw [sx_toNatD, ite_eq_right hs]; rfl
    rw [hsx]
    by_cases ho : n.toInt % 2 = 1
    · rw [show (if val x < 0 ∧ n.toInt % 2 = 1 then (-1 : ℝ) else 1) = -1 from
        ite_eq_left_iff.2 (fun h => absurd ⟨hxn, ho⟩ h), neg_one_mul]
      simp only [ho, decide_true, ite_true]
      exact hQneg _ _ _ hm₁ hm₂ hQ
    · rw [show (if val x < 0 ∧ n.toInt % 2 = 1 then (-1 : ℝ) else 1) = 1 from
        ite_eq_right_iff.2 (fun h => absurd h.2 ho), one_mul]
      simp only [ho, decide_false, Bool.false_eq_true, ite_false, BitVec.or_zero]
      exact hQ

/-- **The shell on finite `x ≠ 0`**, for a property `Q` that holds of `1` and the core's word at
`(|x|, n)` and passes to the negation. -/
theorem pownG_dom_at (Q : Binary64 → ℝ → Prop) (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1)
    (hQneg : ∀ m r, m.toNat < 2 ^ 63 → Q (ofW64 m) r → Q (ofW64 (m ||| 0x8000000000000000#64)) (-r))
    {n : BitVec 64} {x : Binary64}
    (hmag : n ≠ 0 → Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
        0 < val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
        (mag (word64 x &&& 0x7fffffffffffffff#64) n).toNat < 2 ^ 63 ∧
          Q (ofW64 (mag (word64 x &&& 0x7fffffffffffffff#64) n))
            (val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) ^ n.toInt))
    (hxf : Fin64 x) (hx0 : val x ≠ 0) : Q (pownG mag x n) (val x ^ n.toInt) :=
  pownG_dom2_at mag mag (fun z _ r => Q z r) hQ1 (fun m₁ _ r h1 _ h => hQneg m₁ r h1 h)
    (fun a b c => ⟨(hmag a b c).1, (hmag a b c).1, (hmag a b c).2⟩) hxf hx0

/-- **The shell on finite `x ≠ 0`, around two cores.** -/
theorem pownG_dom2 (mag₁ mag₂ : BitVec 64 → BitVec 64 → BitVec 64) (Q : Binary64 → Binary64 → ℝ → Prop)
    (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1)
    (hQneg : ∀ m₁ m₂ r, m₁.toNat < 2 ^ 63 → m₂.toNat < 2 ^ 63 → Q (ofW64 m₁) (ofW64 m₂) r →
      Q (ofW64 (m₁ ||| 0x8000000000000000#64)) (ofW64 (m₂ ||| 0x8000000000000000#64)) (-r))
    {n : BitVec 64}
    (hmag : n ≠ 0 → ∀ ax, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) →
        (mag₁ ax n).toNat < 2 ^ 63 ∧ (mag₂ ax n).toNat < 2 ^ 63 ∧
        Q (ofW64 (mag₁ ax n)) (ofW64 (mag₂ ax n)) (val (ofW64 ax) ^ n.toInt))
    {x : Binary64} (hxf : Fin64 x) (hx0 : val x ≠ 0) : Q (pownG mag₁ x n) (pownG mag₂ x n) (val x ^ n.toInt) :=
  pownG_dom2_at mag₁ mag₂ Q hQ1 hQneg (fun hn => hmag hn _) hxf hx0

open Classical in
/-- **The shell on finite `x ≠ 0`**, for a property `Q` that holds of `1` and the core's words and
passes to the negation. -/
theorem pownG_dom (Q : Binary64 → ℝ → Prop) (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1)
    (hQneg : ∀ m r, m.toNat < 2 ^ 63 → Q (ofW64 m) r → Q (ofW64 (m ||| 0x8000000000000000#64)) (-r))
    {n : BitVec 64}
    (hmag : n ≠ 0 → ∀ ax, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) →
        (mag ax n).toNat < 2 ^ 63 ∧ Q (ofW64 (mag ax n)) (val (ofW64 ax) ^ n.toInt))
    {x : Binary64} (hxf : Fin64 x) (hx0 : val x ≠ 0) : Q (pownG mag x n) (val x ^ n.toInt) :=
  pownG_dom_at mag Q hQ1 hQneg (fun hn => hmag hn _) hxf hx0

end

end Mathri.Pow
