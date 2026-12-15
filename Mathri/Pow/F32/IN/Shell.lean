/-
The shells of `powf_in`, `pownf_in` and `powrf_in` keep their promises around any core whose word
encloses `X^y` (`Mathri.Pow.InN`).

Each program computes the two shells of the correctly rounded programs (`powfG`, …) around the
lower and the upper end of the core's word (`decLo`, `decHi`), swapped when the first is negative
(`powfGIW_eq`, …): one result per end. So the special values of Annex F hold at both ends
(`powEnds_sel`), and on the domain the two ends enclose `x^y` strictly (`powfGI_dom`, from
`powfG_dom2`): the ends of `|x|^y`, negated and swapped for a negative `x^y`.
-/
module

public import Mathri.Pow.F32.IN.Fn
public import Mathri.Pow.F32.IN.Ends
public import Mathri.Pow.F32.ShellR
public import Mathri.Pow.F32.ShellN
import Mathri.Pow.F32.P0.Spec
import Mathri.Pow.F32.CR.Spec
import Mathri.F32.EndsX
import Mathri.F32.InShellSpec

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf Ends32 EnclX)

set_option maxRecDepth 8000

/-! ## The models as two shells -/

/-- The two results, swapped when the first is negative. -/
def swapE (r₁ r₂ : Binary32) : Ends32 := if F32.signBit r₁ then (r₂, r₁, ()) else (r₁, r₂, ())

/-- The core's lower and upper ends. -/
def magLo (mag : BitVec 32 → Binary64 → BitVec 32) (ax : BitVec 32) (yd : Binary64) : BitVec 32 :=
  decLo (mag ax yd)

def magHi (mag : BitVec 32 → Binary64 → BitVec 32) (ax : BitVec 32) (yd : Binary64) : BitVec 32 :=
  decHi (mag ax yd)

/-- `powf_in` as two shells. -/
def powfGI (mag : BitVec 32 → Binary64 → BitVec 32) (x y : Binary32) : Ends32 :=
  swapE (powfG (magLo mag) x y) (powfG (magHi mag) x y)

def pownfGI (mag : BitVec 32 → Binary64 → BitVec 32) (x : Binary32) (n : BitVec 64) : Ends32 :=
  swapE (pownfG (magLo mag) x n) (pownfG (magHi mag) x n)

def powrfGI (mag : BitVec 32 → Binary64 → BitVec 32) (x y : Binary32) : Ends32 :=
  swapE (powrfG (magLo mag) x y) (powrfG (magHi mag) x y)

private theorem and_lo (m : BitVec 32) : (m &&& 0x7fffffff#32).toNat = m.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl]
  exact Nat.and_two_pow_sub_one_eq_mod _ 31

private theorem shr_31 (m : BitVec 32) : (m >>> 31).toNat = m.toNat / 2 ^ 31 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem decLo_le (m : BitVec 32) : (decLo m).toNat ≤ 0x7f7fffff := by
  unfold decLo
  have e : (0x7f7fffff#32).toNat = 2139095039 := rfl
  split_ifs with h
  · simp only [decide_eq_true_eq, e] at h; omega
  · rfl

theorem decLo_lt (m : BitVec 32) : (decLo m).toNat < 2 ^ 31 := by
  have := decLo_le m; omega

/-- The upper end, in numbers. -/
theorem decHi_toNat (m : BitVec 32) : (decHi m).toNat = (decLo m).toNat + 1 - m.toNat / 2 ^ 31 := by
  have h1 := decLo_le m
  have h2 := m.isLt
  unfold decHi
  rw [BitVec.toNat_sub, BitVec.toNat_add, shr_31]
  simp only [BitVec.toNat_ofNat]
  omega

theorem decHi_lt (m : BitVec 32) : (decHi m).toNat < 2 ^ 31 := by
  have := decLo_le m; rw [decHi_toNat]; omega

/-- The sign bit set on a magnitude word. -/
private theorem or_sign_toNat (w : BitVec 32) (hw : w.toNat < 2 ^ 31) :
    (w ||| 0x80000000#32).toNat = w.toNat + 2 ^ 31 := by
  have hm : w &&& 0x7fffffff#32 = w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hw]
  have h := Mathri.F32.magAnd_or_sign w
  rw [hm, Mathri.F32.xor_sign_eq_add w hw] at h
  rw [h, BitVec.toNat_add, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  omega

private theorem sb_or (w s : BitVec 32) (hw : w.toNat < 2 ^ 31) (hs : s = 0#32 ∨ s = 0x80000000#32) :
    F32.signBit (ofW32 (w ||| s)) = decide (s = 0x80000000#32) := by
  unfold F32.signBit
  rw [toNatBits_ofW32]
  rcases hs with rfl | rfl
  · simp only [BitVec.or_zero, decide_eq_decide]; constructor
    · intro h; omega
    · intro h; exact absurd h (by decide)
  · simp only [decide_true, decide_eq_true_eq]
    rw [or_sign_toNat w hw]
    omega

private theorem sb_plain (w : BitVec 32) (hw : w.toNat < 2 ^ 31) : F32.signBit (ofW32 w) = false := by
  have := sb_or w 0#32 hw (.inl rfl)
  rwa [BitVec.or_zero, show decide ((0#32) = 0x80000000#32) = false by decide] at this

private theorem swap_ite {c : Prop} [Decidable c] (a b a' b' : Binary32) :
    swapE (if c then a else b) (if c then a' else b') = if c then swapE a a' else swapE b b' := by
  split_ifs <;> rfl

private theorem swap_self (z : Binary32) : swapE z z = dupE z := by
  unfold swapE dupE; split_ifs <;> rfl

private theorem dupE_ite {c : Prop} [Decidable c] (a b : Binary32) :
    dupE (if c then a else b) = if c then dupE a else dupE b := by
  split_ifs <;> rfl

/-- The core's ends, with the sign `s` (`0` or `0x80000000`) when `c`. -/
private theorem swap_core (m s : BitVec 32) (hs : s = 0#32 ∨ s = 0x80000000#32) (c : Bool) :
    swapE (ofW32 (decLo m ||| if c then s else 0#32)) (ofW32 (decHi m ||| if c then s else 0#32)) =
      magE m (if c then decide (s = 0x80000000#32) else c) := by
  have h := sb_or (decLo m) _ (decLo_lt m) (show (if c then s else 0#32) = 0#32 ∨ _ = 0x80000000#32 by
    cases c <;> simp [hs])
  unfold swapE magE
  rw [h]
  cases c <;> rcases hs with rfl | rfl <;> simp

private theorem swap_core1 (m : BitVec 32) (c : Bool) :
    swapE (ofW32 (decLo m ||| if c then 0x80000000#32 else 0#32))
      (ofW32 (decHi m ||| if c then 0x80000000#32 else 0#32)) = magE m c := by
  rw [swap_core m _ (.inr rfl) c]; cases c <;> simp

private theorem swap_core0 (m : BitVec 32) :
    swapE (ofW32 (decLo m)) (ofW32 (decHi m)) = magE m false := by
  have := swap_core1 m false; simpa using this

theorem powfGIW_eq (mag : BitVec 32 → Binary64 → BitVec 32) (x y : Binary32) :
    powfGIW mag x y = powfGI mag x y := by
  unfold powfGIW powfGI powfG magLo magHi
  simp only [swap_ite, swap_self, dupE_ite, swap_core1]

private theorem sx_cases (x : Binary32) :
    (wordOf x &&& 0x80000000#32) = 0#32 ∨ (wordOf x &&& 0x80000000#32) = 0x80000000#32 := by
  generalize wordOf x = w
  have h : (w &&& 0x80000000#32).toNat = (w.toNat.testBit 31).toNat * 2 ^ 31 := by
    rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow]
  cases hb : w.toNat.testBit 31
  · left; apply BitVec.eq_of_toNat_eq; rw [h, hb]; rfl
  · right; apply BitVec.eq_of_toNat_eq; rw [h, hb]; rfl

theorem pownfGIW_eq (mag : BitVec 32 → Binary64 → BitVec 32) (x : Binary32) (n : BitVec 64) :
    pownfGIW mag x n = pownfGI mag x n := by
  unfold pownfGIW pownfGI pownfG magLo magHi
  simp only [swap_ite, swap_self, dupE_ite, swap_core _ _ (sx_cases x)]

theorem powrfGIW_eq (mag : BitVec 32 → Binary64 → BitVec 32) (x y : Binary32) :
    powrfGIW mag x y = powrfGI mag x y := by
  unfold powrfGIW powrfGI powrfG magLo magHi
  simp only [swap_ite, swap_self, dupE_ite, swap_core0]

/-! ## The special values at both ends -/

section Ends
variable {B : Type} {nan fin : B → Bool} {v : B → ℝ} {bits : B → ℕ} {ofW : ℕ → B} {K : PWords}

/-- `PowEnds` holds of a choice, at each pair, of two functions that keep it. -/
theorem powEnds_sel {f g₁ g₂ : B → B → B} (h₁ : PowEnds nan fin v bits ofW K g₁)
    (h₂ : PowEnds nan fin v bits ofW K g₂) (hs : ∀ x y, f x y = g₁ x y ∨ f x y = g₂ x y) :
    PowEnds nan fin v bits ofW K f := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h₂
  refine ⟨fun x y h => ?_, fun y => ?_, fun x y h h' h'' => ?_, fun x y h h' h'' => ?_,
    fun x y h h' h'' => ?_, fun x y h h' h'' => ?_, fun x y h h' h'' h''' => ?_⟩ <;>
  first
  | (rcases hs x y with e | e <;> rw [e])
  | (rcases hs (ofW K.one) y with e | e <;> rw [e])
  all_goals first
    | exact a1 x y h | exact b1 x y h | exact a2 y | exact b2 y | exact a3 x y h h' h''
    | exact b3 x y h h' h'' | exact a4 x y h h' h'' | exact b4 x y h h' h''
    | exact a5 x y h h' h'' | exact b5 x y h h' h'' | exact a6 x y h h' h'' | exact b6 x y h h' h''
    | exact a7 x y h h' h'' h''' | exact b7 x y h h' h'' h'''

theorem pownEnds_sel {f g₁ g₂ : B → BitVec 64 → B} (h₁ : PownEnds nan fin v bits ofW K g₁)
    (h₂ : PownEnds nan fin v bits ofW K g₂) (hs : ∀ x n, f x n = g₁ x n ∨ f x n = g₂ x n) :
    PownEnds nan fin v bits ofW K f := by
  obtain ⟨a1, a2, a3, a4⟩ := h₁
  obtain ⟨b1, b2, b3, b4⟩ := h₂
  refine ⟨fun x => ?_, fun x n h h' => ?_, fun x n h h' => ?_, fun x n h h' => ?_⟩
  · rcases hs x 0 with e | e <;> rw [e]
    · exact a1 x
    · exact b1 x
  all_goals rcases hs x n with e | e <;> rw [e]
  · exact a2 x n h h'
  · exact b2 x n h h'
  · exact a3 x n h h'
  · exact b3 x n h h'
  · exact a4 x n h h'
  · exact b4 x n h h'

theorem powrEnds_sel {f g₁ g₂ : B → B → B} (h₁ : PowrEnds nan fin v bits ofW K g₁)
    (h₂ : PowrEnds nan fin v bits ofW K g₂) (hs : ∀ x y, f x y = g₁ x y ∨ f x y = g₂ x y) :
    PowrEnds nan fin v bits ofW K f := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h₂
  refine ⟨fun x y h => ?_, fun x y h h' => ?_, fun x y h h' => ?_, fun x y h h' h'' => ?_,
    fun x y h h' h'' => ?_, fun x y h h' h'' h''' => ?_, fun y h => ?_, fun y h => ?_,
    fun x y h h' h'' h''' => ?_⟩
  all_goals first
    | (rcases hs x y with e | e <;> rw [e])
    | (rcases hs (ofW K.one) y with e | e <;> rw [e])
  all_goals first
    | exact a1 x y h | exact b1 x y h | exact a2 x y h h' | exact b2 x y h h'
    | exact a3 x y h h' | exact b3 x y h h' | exact a4 x y h h' h'' | exact b4 x y h h' h''
    | exact a5 x y h h' h'' | exact b5 x y h h' h'' | exact a6 x y h h' h'' h'''
    | exact b6 x y h h' h'' h''' | exact a7 y h | exact b7 y h | exact a8 y h | exact b8 y h
    | exact a9 x y h h' h'' h''' | exact b9 x y h h' h'' h'''

end Ends

private theorem swap_sel (r₁ r₂ : Binary32) :
    ((swapE r₁ r₂).1 = r₁ ∨ (swapE r₁ r₂).1 = r₂) ∧ ((swapE r₁ r₂).2.1 = r₁ ∨ (swapE r₁ r₂).2.1 = r₂) := by
  unfold swapE; split_ifs <;> simp

theorem powfGI_ends (mag : BitVec 32 → Binary64 → BitVec 32) :
    PowEnds32 (fun x y => (powfGI mag x y).1) ∧ PowEnds32 (fun x y => (powfGI mag x y).2.1) :=
  ⟨powEnds_sel (powfG_ends _) (powfG_ends _) fun _ _ => (swap_sel _ _).1,
    powEnds_sel (powfG_ends _) (powfG_ends _) fun _ _ => (swap_sel _ _).2⟩

theorem pownfGI_ends (mag : BitVec 32 → Binary64 → BitVec 32) :
    PownEnds32 (fun x n => (pownfGI mag x n).1) ∧ PownEnds32 (fun x n => (pownfGI mag x n).2.1) :=
  ⟨pownEnds_sel (pownfG_ends _) (pownfG_ends _) fun _ _ => (swap_sel _ _).1,
    pownEnds_sel (pownfG_ends _) (pownfG_ends _) fun _ _ => (swap_sel _ _).2⟩

theorem powrfGI_ends (mag : BitVec 32 → Binary64 → BitVec 32) :
    PowrEnds32 (fun x y => (powrfGI mag x y).1) ∧ PowrEnds32 (fun x y => (powrfGI mag x y).2.1) :=
  ⟨powrEnds_sel (powrfG_ends _) (powrfG_ends _) fun _ _ => (swap_sel _ _).1,
    powrEnds_sel (powrfG_ends _) (powrfG_ends _) fun _ _ => (swap_sel _ _).2⟩

/-! ## The domain -/

private theorem signBit_neg {z : Binary32} (h : F32.signBit z = false) : F32.signBit (-z) = true := by
  have hw := F32.bits32_lt z
  have h31 : ExecFloat.Binary.toNatBits z < 2 ^ 31 := by
    unfold F32.signBit at h; simpa using h
  rw [← F32.ofNatBits_xor_sign z]
  unfold F32.signBit
  rw [F32.toNatBits_ofNatBits32 _ (by rw [Mathri.F32.toNat_xor_sign h31]; omega),
    Mathri.F32.toNat_xor_sign h31]
  simp

/-- The ends of `-v` for `v > 0`: negated and swapped. -/
private theorem enclX_neg {lo hi : Binary32} {v : ℝ} (h : EnclX lo hi v) (hv : 0 < v) :
    EnclX (-hi) (-lo) (-v) := by
  obtain ⟨he, hs, hz, -⟩ := h
  refine ⟨F32.encl_neg he, fun hne z fz e => ?_, fun h => absurd h (by linarith),
    fun _ hf h0 => ?_⟩
  · refine hs (fun e' => hne (by rw [e'])) (-z) (F32.neg_fin fz) ?_
    rw [F32.val_neg fz, e, neg_neg]
  · have fl : F32.Fin32 lo := by
      have := hf; unfold F32.Fin32 at this ⊢; rwa [ExecFloat.Binary.isFinite_neg] at this
    have hl0 : F32.val lo = 0 := by rw [F32.val_neg fl] at h0; linarith
    exact signBit_neg (hz hv fl hl0)

/-- The decoded ends of a word that encloses `v > 0`. -/
theorem dec_enclX {m : BitVec 32} {v : ℝ} (h : InN m.toNat v) :
    EnclX (ofW32 (decLo m)) (ofW32 (decHi m)) v := by
  obtain ⟨L, H, hL, hc, hE⟩ := h
  have hA := and_lo m
  have e : (0x7f7fffff#32).toNat = 2139095039 := rfl
  have hlo : (decLo m).toNat = L := by
    unfold decLo
    split_ifs with h
    · simp only [decide_eq_true_eq, hA, e] at h; rw [hA]; omega
    · simp only [decide_eq_true_eq, hA, e] at h; rw [e]; omega
  have hhi : (decHi m).toNat = H := by
    rw [decHi_toNat, hlo]
    have := m.isLt
    rcases hc with ⟨h1, h2 | ⟨h2, h3⟩⟩ | ⟨h1, h2⟩ <;> omega
  show F32.EnclX (ExecFloat.Binary.ofNatBits (decLo m).toNat) (ExecFloat.Binary.ofNatBits (decHi m).toNat) v
  rw [hlo, hhi]; exact hE

/-- The property of the two results that `powfG_dom2` carries. -/
private def QI (z₁ z₂ : Binary32) (r : ℝ) : Prop :=
  if F32.signBit z₁ then r < 0 ∧ EnclX z₂ z₁ r else 0 < r ∧ EnclX z₁ z₂ r

private theorem qi_swap {z₁ z₂ : Binary32} {r : ℝ} (h : QI z₁ z₂ r) :
    EnclX (swapE z₁ z₂).1 (swapE z₁ z₂).2.1 r := by
  unfold QI at h; unfold swapE; split_ifs at h ⊢ <;> exact h.2

private theorem qi_one : QI (ExecFloat.Binary.ofNatBits 0x3f800000) (ExecFloat.Binary.ofNatBits 0x3f800000) 1 := by
  have h := of_toRat32' (v := (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32)) (q := 1)
    (by decide +kernel)
  have hs : F32.signBit (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = false := by decide
  unfold QI
  rw [hs]
  refine ⟨one_pos, ?_⟩
  have := F32.enclX_self h.1
  rwa [h.2, Rat.cast_one] at this

private theorem qi_neg (m₁ m₂ : BitVec 32) (r : ℝ) (h1 : m₁.toNat < 2 ^ 31) (h2 : m₂.toNat < 2 ^ 31)
    (h : QI (ofW32 m₁) (ofW32 m₂) r) :
    QI (ofW32 (m₁ ||| 0x80000000#32)) (ofW32 (m₂ ||| 0x80000000#32)) (-r) := by
  unfold QI at h ⊢
  rw [sb_plain _ h1] at h
  rw [show F32.signBit (ofW32 (m₁ ||| 0x80000000#32)) = true by
    have := sb_or m₁ 0x80000000#32 h1 (.inr rfl); simpa using this]
  simp only [ite_false, Bool.false_eq_true] at h
  simp only [ite_true]
  refine ⟨by linarith [h.1], ?_⟩
  rw [ofW32_or_sign h1, ofW32_or_sign h2]
  exact enclX_neg h.2 h.1

private theorem qi_mag {m : BitVec 32} {v : ℝ} (hv : 0 < v) (h : InN m.toNat v) :
    QI (ofW32 (decLo m)) (ofW32 (decHi m)) v := by
  unfold QI
  rw [sb_plain _ (decLo_lt m)]
  exact ⟨hv, dec_enclX h⟩

/-- **`powf_in` on the domain**, around a core whose word encloses `X^y`. -/
theorem powfGI_dom (mag : BitVec 32 → Binary64 → BitVec 32)
    (hmag : ∀ ax (y : Binary32), F32.Fin32 (ofW32 ax) → 0 < F32.val (ofW32 ax) → F32.Fin32 y →
      F32.val y ≠ 0 → InN (mag ax (extF y)).toNat (F32.val (ofW32 ax) ^ F32.val y))
    {x y : Binary32} (hd : PowDom32 x y) :
    EnclX (powfGI mag x y).1 (powfGI mag x y).2.1 (powR (F32.val x) (F32.val y)) := by
  unfold powfGI
  apply qi_swap
  refine powfG_dom2 (magLo mag) (magHi mag) QI qi_one qi_neg (fun ax y a b c d => ?_) hd
  exact ⟨decLo_lt _, decHi_lt _, qi_mag (Real.rpow_pos_of_pos b _) (hmag ax y a b c d)⟩

/-- **`pownf_in` on finite `x ≠ 0`.** -/
theorem pownfGI_dom (mag : BitVec 32 → Binary64 → BitVec 32) {n : BitVec 64}
    (hmag : n ≠ 0 → ∀ ax, F32.Fin32 (ofW32 ax) → 0 < F32.val (ofW32 ax) →
      InN (mag ax (cvt64F n)).toNat (F32.val (ofW32 ax) ^ n.toInt))
    {x : Binary32} (hxf : F32.Fin32 x) (hx0 : F32.val x ≠ 0) :
    EnclX (pownfGI mag x n).1 (pownfGI mag x n).2.1 (F32.val x ^ n.toInt) := by
  unfold pownfGI
  apply qi_swap
  refine pownfG_dom2 (magLo mag) (magHi mag) QI qi_one qi_neg (fun hn ax a b => ?_) hxf hx0
  exact ⟨decLo_lt _, decHi_lt _, qi_mag (zpow_pos b _) (hmag hn ax a b)⟩

/-- **`powrf_in` on finite `x > 0` and finite `y`.** -/
theorem powrfGI_dom (mag : BitVec 32 → Binary64 → BitVec 32)
    (hmag : ∀ ax (y : Binary32), F32.Fin32 (ofW32 ax) → 0 < F32.val (ofW32 ax) → F32.Fin32 y →
      F32.val y ≠ 0 → InN (mag ax (extF y)).toNat (F32.val (ofW32 ax) ^ F32.val y))
    {x y : Binary32} (hd : PowrDom32 x y) :
    EnclX (powrfGI mag x y).1 (powrfGI mag x y).2.1 (powR (F32.val x) (F32.val y)) :=
  by
  unfold powrfGI
  apply qi_swap
  exact powrfG_dom2 (magLo mag) (magHi mag) QI qi_one
    (fun ax y a b c d => qi_mag (Real.rpow_pos_of_pos b _) (hmag ax y a b c d)) hd

end Mathri.Pow
