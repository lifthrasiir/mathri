/-
The shells of `pow_in`, `pown_in` and `powr_in` keep their promises around any core whose word
encloses `X^y` (`Mathri.Pow.InN64`).

Each program computes the two shells of the correctly rounded programs (`powG`, …) around the lower
and the upper end of the core's word (`decLo64`, `decHi64`), swapped when the first is negative
(`powGIW_eq`, …): one result per end. So the special values of Annex F hold at both ends
(`powEnds_sel`), and on the domain the two ends enclose `x^y` strictly (`powGI_dom`, from
`powG_dom2`): the ends of `|x|^y`, negated and swapped for a negative `x^y`. As for `powf_in`
(`Mathri.Pow.F32.IN.Shell`).
-/
module

public import Mathri.Pow.F64.IN.Fn
public import Mathri.Pow.F64.Shell
public import Mathri.Pow.F64.ShellN
public import Mathri.Pow.F64.ShellR
import Mathri.Pow.IN.Sel
import Mathri.Pow.F64.P0.Spec
import Mathri.F64.EndsS
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option maxRecDepth 8000

/-! ## The models as two shells -/

/-- The two results, swapped when the first is negative. -/
def swapE64 (r₁ r₂ : Binary64) : Ends64 := if signBit r₁ then (r₂, r₁, ()) else (r₁, r₂, ())

/-- The core's lower and upper ends. -/
def magLo64 {α : Type} (mag : BitVec 64 → α → BitVec 64) (ax : BitVec 64) (a : α) : BitVec 64 :=
  decLo64 (mag ax a)

def magHi64 {α : Type} (mag : BitVec 64 → α → BitVec 64) (ax : BitVec 64) (a : α) : BitVec 64 :=
  decHi64 (mag ax a)

/-- `pow_in` as two shells. -/
def powGI (mag : BitVec 64 → Binary64 → BitVec 64) (x y : Binary64) : Ends64 :=
  swapE64 (powG (magLo64 mag) x y) (powG (magHi64 mag) x y)

def pownGI (mag : BitVec 64 → BitVec 64 → BitVec 64) (x : Binary64) (n : BitVec 64) : Ends64 :=
  swapE64 (pownG (magLo64 mag) x n) (pownG (magHi64 mag) x n)

def powrGI (mag : BitVec 64 → Binary64 → BitVec 64) (x y : Binary64) : Ends64 :=
  swapE64 (powrG (magLo64 mag) x y) (powrG (magHi64 mag) x y)

/-- The sign bit set on a magnitude word. -/
private theorem or_sign_toNat64 (w : BitVec 64) (hw : w.toNat < 2 ^ 63) :
    (w ||| 0x8000000000000000#64).toNat = w.toNat + 2 ^ 63 := by
  rw [BitVec.toNat_or, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.or_comm,
    show w.toNat + 2 ^ 63 = 2 ^ 63 * 1 + w.toNat by ring, Nat.two_pow_add_eq_or_of_lt hw 1, Nat.mul_one]

private theorem sb_or64 (w s : BitVec 64) (hw : w.toNat < 2 ^ 63)
    (hs : s = 0#64 ∨ s = 0x8000000000000000#64) :
    signBit (ofW64 (w ||| s)) = decide (s = 0x8000000000000000#64) := by
  unfold signBit
  rw [toNatBits_ofW64]
  rcases hs with rfl | rfl
  · rw [BitVec.or_zero]
    simp only [decide_eq_decide]
    constructor
    · intro h; omega
    · intro h; exact absurd h (by decide)
  · simp only [decide_true, decide_eq_true_eq]
    rw [or_sign_toNat64 w hw]
    omega

private theorem sb_plain64 (w : BitVec 64) (hw : w.toNat < 2 ^ 63) : signBit (ofW64 w) = false := by
  have := sb_or64 w 0#64 hw (.inl rfl)
  rwa [BitVec.or_zero, show decide ((0#64) = 0x8000000000000000#64) = false by decide] at this

private theorem swap_ite {c : Prop} [Decidable c] (a b a' b' : Binary64) :
    swapE64 (if c then a else b) (if c then a' else b') = if c then swapE64 a a' else swapE64 b b' := by
  split_ifs <;> rfl

private theorem swap_self (z : Binary64) : swapE64 z z = dupE64 z := by
  unfold swapE64 dupE64; split_ifs <;> rfl

private theorem dupE_ite {c : Prop} [Decidable c] (a b : Binary64) :
    dupE64 (if c then a else b) = if c then dupE64 a else dupE64 b := by
  split_ifs <;> rfl

/-- The core's ends, with the sign `s` (`0` or `0x8000000000000000`) when `c`. -/
private theorem swap_core (m s : BitVec 64) (hs : s = 0#64 ∨ s = 0x8000000000000000#64) (c : Bool) :
    swapE64 (ofW64 (decLo64 m ||| if c then s else 0#64)) (ofW64 (decHi64 m ||| if c then s else 0#64)) =
      magE64 m (if c then decide (s = 0x8000000000000000#64) else c) := by
  have h := sb_or64 (decLo64 m) _ (decLo64_lt m)
    (show (if c then s else 0#64) = 0#64 ∨ _ = 0x8000000000000000#64 by cases c <;> simp [hs])
  unfold swapE64 magE64
  rw [h]
  cases c <;> rcases hs with rfl | rfl <;> simp

private theorem swap_core1 (m : BitVec 64) (c : Bool) :
    swapE64 (ofW64 (decLo64 m ||| if c then 0x8000000000000000#64 else 0#64))
      (ofW64 (decHi64 m ||| if c then 0x8000000000000000#64 else 0#64)) = magE64 m c := by
  rw [swap_core m _ (.inr rfl) c]; cases c <;> simp

private theorem swap_core0 (m : BitVec 64) :
    swapE64 (ofW64 (decLo64 m)) (ofW64 (decHi64 m)) = magE64 m false := by
  have := swap_core1 m false; simpa using this

theorem powGIW_eq (mag : BitVec 64 → Binary64 → BitVec 64) (x y : Binary64) :
    powGIW mag x y = powGI mag x y := by
  unfold powGIW powGI powG magLo64 magHi64
  simp only [swap_ite, swap_self, dupE_ite, swap_core1]

private theorem sx_cases64 (x : Binary64) :
    (word64 x &&& 0x8000000000000000#64) = 0#64 ∨
      (word64 x &&& 0x8000000000000000#64) = 0x8000000000000000#64 := by
  generalize word64 x = w
  have h : (w &&& 0x8000000000000000#64).toNat = (w.toNat.testBit 63).toNat * 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.and_two_pow]
  cases hb : w.toNat.testBit 63
  · left; apply BitVec.eq_of_toNat_eq; rw [h, hb]; rfl
  · right; apply BitVec.eq_of_toNat_eq; rw [h, hb]; rfl

theorem pownGIW_eq (mag : BitVec 64 → BitVec 64 → BitVec 64) (x : Binary64) (n : BitVec 64) :
    pownGIW mag x n = pownGI mag x n := by
  unfold pownGIW pownGI pownG magLo64 magHi64
  simp only [swap_ite, swap_self, dupE_ite, swap_core _ _ (sx_cases64 x)]

theorem powrGIW_eq (mag : BitVec 64 → Binary64 → BitVec 64) (x y : Binary64) :
    powrGIW mag x y = powrGI mag x y := by
  unfold powrGIW powrGI powrG magLo64 magHi64
  simp only [swap_ite, swap_self, dupE_ite, swap_core0]

/-! ## The special values at both ends -/

private theorem swap_sel (r₁ r₂ : Binary64) :
    ((swapE64 r₁ r₂).1 = r₁ ∨ (swapE64 r₁ r₂).1 = r₂) ∧
      ((swapE64 r₁ r₂).2.1 = r₁ ∨ (swapE64 r₁ r₂).2.1 = r₂) := by
  unfold swapE64; split_ifs <;> simp

theorem powGI_ends (mag : BitVec 64 → Binary64 → BitVec 64) :
    PowEnds64 (fun x y => (powGI mag x y).1) ∧ PowEnds64 (fun x y => (powGI mag x y).2.1) :=
  ⟨powEnds_sel (powG_endsD _) (powG_endsD _) fun _ _ => (swap_sel _ _).1,
    powEnds_sel (powG_endsD _) (powG_endsD _) fun _ _ => (swap_sel _ _).2⟩

theorem pownGI_ends (mag : BitVec 64 → BitVec 64 → BitVec 64) :
    PownEnds64 (fun x n => (pownGI mag x n).1) ∧ PownEnds64 (fun x n => (pownGI mag x n).2.1) :=
  ⟨pownEnds_sel (pownG_ends _) (pownG_ends _) fun _ _ => (swap_sel _ _).1,
    pownEnds_sel (pownG_ends _) (pownG_ends _) fun _ _ => (swap_sel _ _).2⟩

theorem powrGI_ends (mag : BitVec 64 → Binary64 → BitVec 64) :
    PowrEnds64 (fun x y => (powrGI mag x y).1) ∧ PowrEnds64 (fun x y => (powrGI mag x y).2.1) :=
  ⟨powrEnds_sel (powrG_endsD _) (powrG_endsD _) fun _ _ => (swap_sel _ _).1,
    powrEnds_sel (powrG_endsD _) (powrG_endsD _) fun _ _ => (swap_sel _ _).2⟩

/-! ## The domain -/

/-- The ends of `-v` for `v > 0`: negated and swapped, word by word. -/
private theorem enclX_neg64 {a b : ℕ} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) {v : ℝ}
    (h : EnclX (ExecFloat.Binary.ofNatBits a) (ExecFloat.Binary.ofNatBits b) v) (hv : 0 < v) :
    EnclX (ExecFloat.Binary.ofNatBits (b + 2 ^ 63)) (ExecFloat.Binary.ofNatBits (a + 2 ^ 63)) (-v) := by
  obtain ⟨he, hs, -, -⟩ := h
  refine ⟨encl_neg_word (v := -v) ha hb (by rwa [neg_neg]), fun hne z fz e => ?_,
    fun h => absurd h (by linarith only [h, hv]), fun _ _ _ => ?_⟩
  · have hab : a ≠ b := fun h' => hne (by rw [h'])
    refine hs (fun e' => hab ?_) (-z) (neg_fin fz) (by rw [val_neg fz, e, neg_neg])
    have := congrArg ExecFloat.Binary.toNatBits e'
    rwa [toNatBits_ofNatBits_lt _ (by omega), toNatBits_ofNatBits_lt _ (by omega)] at this
  · unfold signBit
    rw [toNatBits_ofNatBits_lt _ (by omega)]
    simp

/-- The property of the two results that `powG_dom2` carries. -/
private def QI64 (z₁ z₂ : Binary64) (r : ℝ) : Prop :=
  if signBit z₁ then r < 0 ∧ EnclX z₂ z₁ r else 0 < r ∧ EnclX z₁ z₂ r

private theorem qi_swap {z₁ z₂ : Binary64} {r : ℝ} (h : QI64 z₁ z₂ r) :
    EnclX (swapE64 z₁ z₂).1 (swapE64 z₁ z₂).2.1 r := by
  unfold QI64 at h; unfold swapE64; split_ifs at h ⊢ <;> exact h.2

set_option maxRecDepth 100000 in
private theorem qi_one :
    QI64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1 := by
  have h := of_toRat64' (v := (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64)) (q := 1)
    (by decide +kernel)
  have hs : signBit (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = false := by
    unfold signBit; rw [toNatBits_ofNatBits_lt _ (by norm_num)]; decide
  unfold QI64
  rw [hs]
  refine ⟨one_pos, ?_⟩
  have := enclX_self h.1
  rwa [h.2, Rat.cast_one] at this

private theorem ofW64_or_toNat (m : BitVec 64) (hm : m.toNat < 2 ^ 63) :
    ofW64 (m ||| 0x8000000000000000#64) = ExecFloat.Binary.ofNatBits (m.toNat + 2 ^ 63) := by
  show ExecFloat.Binary.ofNatBits (m ||| 0x8000000000000000#64).toNat = _
  rw [or_sign_toNat64 m hm]

private theorem qi_neg (m₁ m₂ : BitVec 64) (r : ℝ) (h1 : m₁.toNat < 2 ^ 63) (h2 : m₂.toNat < 2 ^ 63)
    (h : QI64 (ofW64 m₁) (ofW64 m₂) r) :
    QI64 (ofW64 (m₁ ||| 0x8000000000000000#64)) (ofW64 (m₂ ||| 0x8000000000000000#64)) (-r) := by
  unfold QI64 at h ⊢
  rw [sb_plain64 _ h1] at h
  rw [show signBit (ofW64 (m₁ ||| 0x8000000000000000#64)) = true by
    have := sb_or64 m₁ 0x8000000000000000#64 h1 (.inr rfl); simpa using this]
  simp only [ite_false, Bool.false_eq_true] at h
  simp only [ite_true]
  refine ⟨by linarith only [h.1], ?_⟩
  rw [ofW64_or_toNat _ h1, ofW64_or_toNat _ h2]
  exact enclX_neg64 h1 h2 h.2 h.1

private theorem qi_mag {m : BitVec 64} {v : ℝ} (hv : 0 < v) (h : InN64 m.toNat v) :
    QI64 (ofW64 (decLo64 m)) (ofW64 (decHi64 m)) v := by
  unfold QI64
  rw [sb_plain64 _ (decLo64_lt m)]
  exact ⟨hv, dec_enclX64 h⟩

/-- **`pow_in` on the domain**, around a core whose word encloses `X^y`. -/
theorem powGI_dom (mag : BitVec 64 → Binary64 → BitVec 64)
    (hmag : ∀ ax (y : Binary64), Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
      val y ≠ 0 → InN64 (mag ax y).toNat (val (ofW64 ax) ^ val y))
    {x y : Binary64} (hd : PowDom64 x y) :
    EnclX (powGI mag x y).1 (powGI mag x y).2.1 (powR (val x) (val y)) := by
  unfold powGI
  apply qi_swap
  refine powG_dom2 (magLo64 mag) (magHi64 mag) QI64 qi_one qi_neg (fun ax y a b c d => ?_) hd
  exact ⟨decLo64_lt _, decHi64_lt _, qi_mag (Real.rpow_pos_of_pos b _) (hmag ax y a b c d)⟩

/-- **`pow_in` on the domain**, around a core whose word at `(|x|, y)` encloses `|x|^y`. -/
theorem powGI_dom_at (mag : BitVec 64 → Binary64 → BitVec 64) {x y : Binary64}
    (hmag : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
      0 < val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) → Fin64 y → val y ≠ 0 →
      ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 →
      InN64 (mag (word64 x &&& 0x7fffffffffffffff#64) y).toNat
        (val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) ^ val y))
    (hd : PowDom64 x y) :
    EnclX (powGI mag x y).1 (powGI mag x y).2.1 (powR (val x) (val y)) := by
  unfold powGI
  apply qi_swap
  refine powG_dom2_at (magLo64 mag) (magHi64 mag) QI64 qi_one qi_neg (fun a b c d e => ?_) hd
  exact ⟨decLo64_lt _, decHi64_lt _, qi_mag (Real.rpow_pos_of_pos b _) (hmag a b c d e)⟩

/-- **`powr_in` on finite `x > 0` and finite `y`**, around a core whose word at `(|x|, y)`
encloses `|x|^y`. -/
theorem powrGI_dom_at (mag : BitVec 64 → Binary64 → BitVec 64) {x y : Binary64}
    (hmag : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
      0 < val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) → Fin64 y → val y ≠ 0 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0x3ff0000000000000 →
      InN64 (mag (word64 x &&& 0x7fffffffffffffff#64) y).toNat
        (val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) ^ val y))
    (hd : PowrDom64 x y) :
    EnclX (powrGI mag x y).1 (powrGI mag x y).2.1 (powR (val x) (val y)) := by
  unfold powrGI
  apply qi_swap
  exact powrG_dom2_at (magLo64 mag) (magHi64 mag) QI64 qi_one
    (fun a b c d e => qi_mag (Real.rpow_pos_of_pos b _) (hmag a b c d e)) hd

/-- **`pown_in` on finite `x ≠ 0`**, around a core whose word at `(|x|, n)` encloses `|x|^n`. -/
theorem pownGI_dom_at (mag : BitVec 64 → BitVec 64 → BitVec 64) {n : BitVec 64} {x : Binary64}
    (hmag : n ≠ 0 → Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
      0 < val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
      InN64 (mag (word64 x &&& 0x7fffffffffffffff#64) n).toNat
        (val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) ^ n.toInt))
    (hxf : Fin64 x) (hx0 : val x ≠ 0) :
    EnclX (pownGI mag x n).1 (pownGI mag x n).2.1 (val x ^ n.toInt) := by
  unfold pownGI
  apply qi_swap
  refine pownG_dom2_at (magLo64 mag) (magHi64 mag) QI64 qi_one qi_neg (fun hn a b => ?_) hxf hx0
  exact ⟨decLo64_lt _, decHi64_lt _, qi_mag (zpow_pos b _) (hmag hn a b)⟩

/-- **`powr_in` on finite `x > 0` and finite `y`.** -/
theorem powrGI_dom (mag : BitVec 64 → Binary64 → BitVec 64)
    (hmag : ∀ ax (y : Binary64), Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
      val y ≠ 0 → InN64 (mag ax y).toNat (val (ofW64 ax) ^ val y))
    {x y : Binary64} (hd : PowrDom64 x y) :
    EnclX (powrGI mag x y).1 (powrGI mag x y).2.1 (powR (val x) (val y)) := by
  unfold powrGI
  apply qi_swap
  exact powrG_dom2 (magLo64 mag) (magHi64 mag) QI64 qi_one
    (fun ax y a b c d => qi_mag (Real.rpow_pos_of_pos b _) (hmag ax y a b c d)) hd

end Mathri.Pow
