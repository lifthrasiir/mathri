/-
The shell of `rootnf_in` keeps its promises around any core whose word encloses `|x|^(1/n)`
(`Mathri.Pow.InN`).

The program computes the two shells of `rootnf` (`rootnfGN`) around the lower and the upper end of
the core's word (`decLo`, `decHi`), swapped when the first is negative (`rootnfGIW_eq`). So the
special values of Annex F hold at both ends (`rootnfGI_ends`), and on the domain the two ends
enclose the root strictly (`rootnfGI_dom`, from `rootnfGN_dom2`).
-/
module

public import Mathri.Rootn.F32.IN.Fn
public import Mathri.Rootn.F32.Shell
public import Mathri.Pow.F32.IN.Ends
import Mathri.Pow.F32.IN.Shell
import Mathri.Pow.F32.P0.Spec
import Mathri.Pow.F32.Shell
import Mathri.F32.EndsX
import Mathri.F32.InShellSpec

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats
open Mathri.F32 (wordOf Ends32 EnclX)

/-! ## The model as two shells -/

/-- `rootnf_in` as two shells. -/
def rootnfGI (mag : BitVec 32 → BitVec 64 → BitVec 32) (x : Binary32) (n : BitVec 64) : Ends32 :=
  swapE (rootnfGN (fun ax n => decLo (mag ax n)) x n) (rootnfGN (fun ax n => decHi (mag ax n)) x n)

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

private theorem swap_core (m s : BitVec 32) (hs : s = 0#32 ∨ s = 0x80000000#32) :
    swapE (ofW32 (decLo m ||| s)) (ofW32 (decHi m ||| s)) = magE m (decide (s = 0x80000000#32)) := by
  have h := sb_or (decLo m) _ (decLo_lt m) hs
  unfold swapE magE
  rw [h]
  rcases hs with rfl | rfl <;> simp

private theorem sx_cases (x : Binary32) :
    (wordOf x &&& 0x80000000#32) = 0#32 ∨ (wordOf x &&& 0x80000000#32) = 0x80000000#32 := by
  generalize wordOf x = w
  have h : (w &&& 0x80000000#32).toNat = (w.toNat.testBit 31).toNat * 2 ^ 31 := by
    rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow]
  cases hb : w.toNat.testBit 31
  · left; apply BitVec.eq_of_toNat_eq; rw [h, hb]; rfl
  · right; apply BitVec.eq_of_toNat_eq; rw [h, hb]; rfl

theorem rootnfGIW_eq (mag : BitVec 32 → BitVec 64 → BitVec 32) (x : Binary32) (n : BitVec 64) :
    rootnfGIW mag x n = rootnfGI mag x n := by
  unfold rootnfGIW rootnfGI rootnfGN
  simp only [swap_ite, swap_self, dupE_ite, swap_core _ _ (sx_cases x)]

private theorem and_low {a : BitVec 32} (h : a.toNat < 2139095040) : a &&& 0x7fffffff#32 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem rootnfQGIW_eq (mag : BitVec 32 → BitVec 64 → BitVec 32) :
    rootnfQGIW mag = rootnfGIW mag := by
  funext x n
  unfold rootnfQGIW
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := pqFastNW_bits h
    by_cases h3 : n = 0#64
    · unfold rootnfGIW; simp [h3]
    have hA := and_low h2
    have e2 : ¬ (0x7f800000#32).toNat < (wordOf x).toNat := by show ¬ 2139095040 < _; omega
    have e4 : ¬ (wordOf x).toNat < (1#32).toNat := by show ¬ _ < 1; omega
    have e5 : wordOf x ≠ 0x7f800000#32 := fun e => by rw [e] at h2; simp at h2
    have e6 : wordOf x &&& 0x80000000#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow,
        Nat.testBit_lt_two_pow (by omega)]
      rfl
    unfold rootnfGIW
    simp only [hA, e2, e4, e5, e6, h3, decide_false, Bool.false_eq_true, ite_false, ite_self,
      show (0#32 : BitVec 32) ≠ 0x80000000#32 by decide]
  · rfl

/-! ## The special values at both ends -/

private theorem swap_sel (r₁ r₂ : Binary32) :
    ((swapE r₁ r₂).1 = r₁ ∨ (swapE r₁ r₂).1 = r₂) ∧ ((swapE r₁ r₂).2.1 = r₁ ∨ (swapE r₁ r₂).2.1 = r₂) := by
  unfold swapE; split_ifs <;> simp

private theorem rootnEnds_sel {f g₁ g₂ : Binary32 → BitVec 64 → Binary32} (h₁ : RootnEnds32 g₁)
    (h₂ : RootnEnds32 g₂) (hs : ∀ x n, f x n = g₁ x n ∨ f x n = g₂ x n) : RootnEnds32 f := by
  unfold RootnEnds32 RootnEnds at *
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h₂
  refine ⟨fun x => ?_, fun x n h => ?_, fun x n h h' => ?_, fun x n h1 h2 h3 h4 => ?_,
    fun x n h1 h2 h3 => ?_, fun x n h1 h2 h3 h4 => ?_⟩
  · rcases hs x 0 with e | e <;> rw [e]
    · exact a1 x
    · exact b1 x
  all_goals rcases hs x n with e | e <;> rw [e]
  · exact a2 x n h
  · exact b2 x n h
  · exact a3 x n h h'
  · exact b3 x n h h'
  · exact a4 x n h1 h2 h3 h4
  · exact b4 x n h1 h2 h3 h4
  · exact a5 x n h1 h2 h3
  · exact b5 x n h1 h2 h3
  · exact a6 x n h1 h2 h3 h4
  · exact b6 x n h1 h2 h3 h4

/-- **The special values of `rootnf_in`** at both ends, around any core. -/
theorem rootnfGI_ends (mag : BitVec 32 → BitVec 64 → BitVec 32) :
    RootnEnds32 (fun x n => (rootnfGI mag x n).1) ∧ RootnEnds32 (fun x n => (rootnfGI mag x n).2.1) :=
  ⟨rootnEnds_sel (rootnfGN_ends _) (rootnfGN_ends _) fun _ _ => (swap_sel _ _).1,
    rootnEnds_sel (rootnfGN_ends _) (rootnfGN_ends _) fun _ _ => (swap_sel _ _).2⟩

/-! ## The domain -/

private theorem signBit_neg {z : Binary32} (h : F32.signBit z = false) : F32.signBit (-z) = true := by
  have h31 : ExecFloat.Binary.toNatBits z < 2 ^ 31 := by
    unfold F32.signBit at h; simpa using h
  rw [← F32.ofNatBits_xor_sign z]
  unfold F32.signBit
  rw [F32.toNatBits_ofNatBits32 _ (by rw [Mathri.F32.toNat_xor_sign h31]; omega),
    Mathri.F32.toNat_xor_sign h31]
  simp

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

/-- The property of the two results that `rootnfGN_dom2` carries. -/
private def QI (z₁ z₂ : Binary32) (r : ℝ) : Prop :=
  if F32.signBit z₁ then r < 0 ∧ EnclX z₂ z₁ r else 0 < r ∧ EnclX z₁ z₂ r

private theorem qi_swap {z₁ z₂ : Binary32} {r : ℝ} (h : QI z₁ z₂ r) :
    EnclX (swapE z₁ z₂).1 (swapE z₁ z₂).2.1 r := by
  unfold QI at h; unfold swapE; split_ifs at h ⊢ <;> exact h.2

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

/-- **`rootnf_in` on the domain**, around a core whose word encloses `|x|^(1/n)`. -/
theorem rootnfGI_dom (mag : BitVec 32 → BitVec 64 → BitVec 32) {n : BitVec 64}
    (hmag : n ≠ 0 → ∀ ax, F32.Fin32 (ofW32 ax) → 0 < F32.val (ofW32 ax) →
      InN (mag ax n).toNat (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)))
    {x : Binary32} (hd : RootnDom32 x n) :
    EnclX (rootnfGI mag x n).1 (rootnfGI mag x n).2.1 (rootR (F32.val x) n.toInt) := by
  unfold rootnfGI
  apply qi_swap
  refine rootnfGN_dom2 _ _ QI qi_neg (fun hn ax a b => ?_) hd
  exact ⟨decLo_lt _, decHi_lt _, qi_mag (Real.rpow_pos_of_pos b _) (hmag hn ax a b)⟩

end Mathri.Rootn
