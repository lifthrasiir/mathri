/-
The rare path of the inverse: where the sign of `aboveT` is right but for a relative error `κ` of its argument (`AbvOk`), the bisection and the check of two
neighbours give the root (`bisT_ok`, `coldT_ok`), and with a step that is right where its check passes, so does the whole path after a start (`chkT_ok`).
-/
module

public import Mathri.Special.BetaincInv.F64.Bis
public import Mathri.Special.BetaincInv.F64.Goal
import Mathri.F64.EnclNeg
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.Special.GammaIncInv.F64.Bis
import Mathri.Special.GammaIncInv.F64.Word
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64 Mathri.Special.BetaincInv
open Mathri.Special.GammaIncInv.F64 (wordVal_zero wordVal_pos wordVal_nonneg)

/-- A result on the side of the root `Y`. -/
structure SideOk (o : Binary64) (Y : ℝ) : Prop where
  fo : Fin64 o
  sb : signBit o = false
  le : val o ≤ 3 / 4
  er : |val o - Y| ≤ 8 * ulp Y
  lo : val o < Y → |val o - Y| ≤ 15 / 2 * ulp Y

/-- The root on the side `s`. -/
def onS (s : Bool) (Y : ℝ) : ℝ := if s = true then 1 - Y else Y

theorem sgn_ok (f : Bool) {o : Binary64} {Y : ℝ} (s : Bool) (Y0 : 0 < Y) (Y1 : Y ≤ 5 / 8) (h : SideOk o Y)
    (hf : s = true → 1 / 2 ≤ Y → |val o - Y| ≤ 7 / 2 ^ 54) : EncI (sgnT f o s) (onS s Y) := by
  have o0 := sb_nn h.fo h.sb
  cases s with
  | false => exact ⟨h.fo, by change |val o| ≤ _; rw [abs_of_nonneg o0]; exact h.le, .inl ⟨h.sb, o0, h.er, h.lo⟩⟩
  | true =>
    have e : sgnT f o true = -o := rfl
    have v := val_neg h.fo
    have e1 : 1 + -val o - (1 - Y) = -(val o - Y) := by ring
    rw [e]
    refine ⟨neg_fin h.fo, by rw [v, abs_neg, abs_of_nonneg o0]; exact h.le, .inr ⟨by rw [signBit_neg, h.sb]; rfl, by rw [v]; linarith only [o0], ?_⟩⟩
    change |1 + val (-o) - (1 - Y)| ≤ 15 / 2 * ulp (1 - Y) ∧ (1 - Y < 1 / 2 → |1 + val (-o) - (1 - Y)| ≤ 7 * ulp (1 - Y))
    rw [v, e1, abs_neg]
    rcases lt_or_ge Y (1 / 2) with c | c
    · have u1 := ulp_le_of_lt (v := Y) (E := -1) Y0.ne' (by norm_num) (by rw [abs_of_pos Y0]; norm_num; linarith only [c])
      have u2 := ulp_ge_pow (v := 1 - Y) (E := -1) (by rw [abs_of_pos (by linarith only [c])]; norm_num; linarith only [c])
      have := h.er
      norm_num at u1 u2 ⊢
      exact ⟨by linarith only [this, u1, u2], fun k => by linarith only [k, c]⟩
    · have u2 := ulp_ge_pow (v := 1 - Y) (E := -2) (by rw [abs_of_pos (by linarith only [Y1])]; norm_num; linarith only [Y1])
      have := hf rfl c
      norm_num at this u2 ⊢
      exact ⟨by linarith only [this, u2], fun _ => by linarith only [this, u2]⟩

/-- **The comparison** with the root `Y`: right but for `κ`. -/
def AbvOk (f : Bool) (a b ph pl qh ql : Binary64) (Y : ℝ) : Prop := ∀ z : Binary64, Fin64 z → 0 < val z → val z ≤ 1 / 2 →
  Fin64 (aboveT f a b z ph pl qh ql) ∧ (0 ≤ val (aboveT f a b z ph pl qh ql) → val z * (1 - κ) ≤ Y) ∧ (val (aboveT f a b z ph pl qh ql) ≤ 0 → Y ≤ val z * (1 + κ))

theorem word_num {w : ℕ} (h : w ≤ cap) : Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧ val (ExecFloat.Binary.ofNatBits w : Binary64) = wordVal w := by
  unfold cap at h
  have b : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w := bits_lt64 _ (by omega)
  have fi : Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) := fin_of_word (by omega)
  exact ⟨fi, by rw [val_eq_wordVal fi (by omega), b]⟩

theorem cap_val : wordVal cap = 1 / 2 := by unfold wordVal wordAbs cap; norm_num

/-- The word picked, as a result. -/
theorem pick_side (f : Bool) {n : BitVec 64} {Y : ℝ} (Y0 : 0 < Y) (h : Inv Y n.toNat 1) : SideOk (pickT f n) Y ∧ (1 / 2 ≤ Y → |val (pickT f n) - Y| ≤ 7 / 2 ^ 54) := by
  obtain ⟨w, e, w1, e1, e2, e3⟩ := pick_ok f Y0 h
  obtain ⟨g1, g2⟩ := word_num w1
  have w2 := wordVal_le w1
  rw [cap_val] at w2
  rw [e]
  refine ⟨⟨g1, ?_, by rw [g2]; linarith only [w2], by rw [g2]; exact e1, by rw [g2]; exact e2⟩, by rw [g2]; exact e3⟩
  unfold signBit
  unfold cap at w1
  rw [decide_eq_false_iff_not, show ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w from bits_lt64 _ (by omega)]
  omega

theorem zero_num : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by push_cast at v; exact v⟩

theorem half_num : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by push_cast at v; exact v⟩

variable {f : Bool} {a b ph pl qh ql : Binary64} {Y : ℝ}

/-- What the test of `0 < aboveT` says. -/
theorem AbvOk.t (H : AbvOk f a b ph pl qh ql Y) {z : Binary64} (fz : Fin64 z) (z0 : 0 < val z) (z1 : val z ≤ 1 / 2) :
    (decide (d64 0 < aboveT f a b z ph pl qh ql) = true → val z * (1 - κ) ≤ Y) ∧ (decide (d64 0 < aboveT f a b z ph pl qh ql) = false → Y ≤ val z * (1 + κ)) := by
  obtain ⟨g, g1, g2⟩ := H z fz z0 z1
  rw [decide_eq_true_eq, decide_eq_false_iff_not, lt_iff zero_num.1 g, zero_num.2]
  exact ⟨fun h => g1 h.le, fun h => g2 (not_lt.1 h)⟩

/-- And of `aboveT < 0`. -/
theorem AbvOk.t' (H : AbvOk f a b ph pl qh ql Y) {z : Binary64} (fz : Fin64 z) (z0 : 0 < val z) (z1 : val z ≤ 1 / 2)
    (h : decide (aboveT f a b z ph pl qh ql < d64 0) = false) : val z * (1 - κ) ≤ Y := by
  obtain ⟨g, g1, g2⟩ := H z fz z0 z1
  rw [decide_eq_false_iff_not, lt_iff g zero_num.1, zero_num.2] at h
  exact g1 (not_lt.1 h)

theorem bs64T_ok (H : AbvOk f a b ph pl qh ql Y) (Y0 : 0 < Y) (Y1 : Y ≤ 1 / 2 * (1 + κ)) : Inv Y (bs64T f a b ph pl qh ql).toNat 1 := by
  refine bs64_ok Y0.le (by rw [cap_val]; exact Y1) fun m m1 m2 => ?_
  obtain ⟨g1, g2⟩ := word_num m2.le
  have w2 := wordVal_le m2.le
  rw [cap_val] at w2
  have := H.t g1 (by rw [g2]; exact wordVal_pos (by omega)) (by rw [g2]; exact w2)
  rw [g2] at this
  exact this

/-- **The bisection.** -/
theorem bisT_ok (H : AbvOk f a b ph pl qh ql Y) (H' : AbvOk f b a qh ql ph pl (1 - Y)) (Y0 : 0 < Y) (Y1 : Y < 1) (s : Bool) :
    EncI (bisT f a b ph pl qh ql s) (onS s Y) := by
  have k0 := κ_pos
  have k1 := κ_small.trans (by norm_num : (1 : ℝ) / 2 ^ 50 ≤ 1 / 8)
  have E : ∀ t : Bool, decide (d64 0 < aboveT f a b (d64 0x3fe0000000000000) ph pl qh ql) = t → bisT f a b ph pl qh ql s =
      sgnT f (pickT f (bs64T f (if t = true then b else a) (if t = true then a else b) (swpT f t ph pl qh ql).1 (swpT f t ph pl qh ql).2.1
        (swpT f t ph pl qh ql).2.2.1 (swpT f t ph pl qh ql).2.2.2.1)) (if t = true then (if s = true then false else true) else s) := by
    rintro _ rfl; rfl
  obtain ⟨g1, g2⟩ := H.t half_num.1 (by rw [half_num.2]; norm_num) (by rw [half_num.2])
  rw [half_num.2] at g1 g2
  cases c : decide (d64 0 < aboveT f a b (d64 0x3fe0000000000000) ph pl qh ql) with
  | false =>
    have y1 := g2 c
    rw [E false c]
    obtain ⟨p1, p2⟩ := pick_side f Y0 (bs64T_ok H Y0 y1)
    exact sgn_ok f s Y0 (by linarith only [y1, k1]) p1 fun _ => p2
  | true =>
    have y1 : 1 - Y ≤ 1 / 2 * (1 + κ) := by linarith only [g1 c]
    have y0 : 0 < 1 - Y := by linarith only [Y1]
    rw [E true c]
    obtain ⟨p1, p2⟩ := pick_side f y0 (bs64T_ok H' y0 y1)
    have := sgn_ok f (!s) y0 (by linarith only [y1, k1]) p1 fun _ => p2
    have e : onS (!s) (1 - Y) = onS s Y := by cases s <;> simp [onS]
    rw [e] at this
    cases s <;> exact this

/-- The words of a range. -/
theorem range_word {z : Binary64} {hi : BitVec 64} (h : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)) - (0x170000000000000#64)).toNat < hi.toNat)
    (h1 : hi.toNat ≤ 0x3e70080000000000) : 0x170000000000000 ≤ ExecFloat.Binary.toNatBits z ∧ ExecFloat.Binary.toNatBits z < 0x170000000000000 + hi.toNat := by
  have hw := toNatBits_lt64 z
  generalize ExecFloat.Binary.toNatBits z = w at *
  have e : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  rw [BitVec.toNat_sub, e, show (0x170000000000000#64).toNat = 0x170000000000000 from rfl] at h
  omega

/-- Whether the rare path looks at the neighbours. -/
def inR (z : Binary64) : Bool := decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)) - (0x170000000000000#64)).toNat < (0x3e70000000000000#64).toNat)

private theorem cold_far (z : Binary64) (s : Bool) (h : inR z = false) : coldT f a b ph pl qh ql z s = bisT f a b ph pl qh ql s := by
  unfold inR at h
  unfold coldT
  dsimp only [Mathri.Special.GammaInc.F64.bnd]
  rw [h]
  simp only [Bool.false_eq_true, ite_false]

/-- The test of the neighbour. -/
noncomputable def nbT (f : Bool) (a b ph pl qh ql : Binary64) (u : BitVec 64) (t : Bool) : Bool :=
  if t = true then (if decide (d64 0 < aboveT f a b (ExecFloat.Binary.ofNatBits (u + 0x1#64).toNat) ph pl qh ql) = true then false else true)
  else (if decide (aboveT f a b (ExecFloat.Binary.ofNatBits (u - 0x1#64).toNat) ph pl qh ql < d64 0) = true then false else true)

private theorem cold_in (z : Binary64) (s : Bool) (h : inR z = true) (t : Bool) (ht : decide (d64 0 < aboveT f a b z ph pl qh ql) = t) :
    coldT f a b ph pl qh ql z s = if nbT f a b ph pl qh ql (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)) t = true
      then sgnT f (pickT f (if t = true then BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) else BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) - 0x1#64)) s
      else bisT f a b ph pl qh ql s := by
  unfold inR at h
  unfold coldT nbT
  dsimp only [Mathri.Special.GammaInc.F64.bnd]
  rw [h]
  simp only [ite_true]
  rw [ht]
  cases t <;> simp only [Bool.false_eq_true, ite_true, ite_false]

/-- **The rare path.** -/
theorem coldT_ok (H : AbvOk f a b ph pl qh ql Y) (H' : AbvOk f b a qh ql ph pl (1 - Y)) (Y0 : 0 < Y) (Y1 : Y < 1) (z : Binary64) (s : Bool) :
    EncI (coldT f a b ph pl qh ql z s) (onS s Y) := by
  have B := bisT_ok H H' Y0 Y1 s
  have k0 := κ_pos
  have k1 := κ_small.trans (by norm_num : (1 : ℝ) / 2 ^ 50 ≤ 1 / 8)
  cases c : inR z with
  | false => rw [cold_far z s c]; exact B
  | true =>
    obtain ⟨u, hu⟩ : ∃ u, u = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) := ⟨_, rfl⟩
    have E := cold_in (f := f) (a := a) (b := b) (ph := ph) (pl := pl) (qh := qh) (ql := ql) z s c
    rw [← hu] at E
    unfold inR at c
    obtain ⟨l1, l2⟩ := range_word (of_decide_eq_true c) (by decide)
    rw [show (0x3e70000000000000#64).toNat = 0x3e70000000000000 from rfl] at l2
    have hw := toNatBits_lt64 z
    have u1 : u.toNat = ExecFloat.Binary.toNatBits z := by rw [hu, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
    rw [← u1] at l1 l2
    have ez : z = ExecFloat.Binary.ofNatBits u.toNat := by rw [u1, ExecFloat.Binary.ofNatBits_toNatBits]
    have up : (u + 0x1#64).toNat = u.toNat + 1 := by rw [BitVec.toNat_add, show (0x1#64).toNat = 1 from rfl]; omega
    have um : (u - 0x1#64).toNat = u.toNat - 1 := by rw [BitVec.toNat_sub, show (0x1#64).toNat = 1 from rfl]; omega
    have num : ∀ w : ℕ, 1 ≤ w → w ≤ cap → Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧ val (ExecFloat.Binary.ofNatBits w : Binary64) = wordVal w ∧
        0 < val (ExecFloat.Binary.ofNatBits w : Binary64) ∧ val (ExecFloat.Binary.ofNatBits w : Binary64) ≤ 1 / 2 := fun w w0 w1 => by
      obtain ⟨g1, g2⟩ := word_num w1
      exact ⟨g1, g2, by rw [g2]; exact wordVal_pos (by omega), by rw [g2, ← cap_val]; exact wordVal_le w1⟩
    have c0 : u.toNat < cap := by unfold cap; omega
    obtain ⟨g1, g2, g3, g4⟩ := num u.toNat (by omega) c0.le
    have T := H.t g1 g3 g4
    rw [← ez] at T g2
    rw [g2] at T
    -- a pair of words that passes
    have fin : ∀ n : BitVec 64, Inv Y n.toNat 1 → EncI (sgnT f (pickT f n) s) (onS s Y) := fun n h => by
      obtain ⟨p1, p2⟩ := pick_side f Y0 h
      refine sgn_ok f s Y0 ?_ p1 fun _ => p2
      have := wordVal_le (show n.toNat + 1 ≤ cap from h.1)
      rw [cap_val] at this
      have := mul_le_mul_of_nonneg_right this (by linarith only [k0] : 0 ≤ 1 + κ)
      linarith only [h.2.2, this, k1]
    cases t : decide (d64 0 < aboveT f a b z ph pl qh ql) with
    | true =>
      rw [E true t]
      unfold nbT
      simp only [ite_true]
      cases t2 : decide (d64 0 < aboveT f a b (ExecFloat.Binary.ofNatBits (u + 0x1#64).toNat) ph pl qh ql) with
      | true => exact B
      | false =>
        obtain ⟨m1, m2, m3, m4⟩ := num (u.toNat + 1) (by omega) (by unfold cap at *; omega)
        rw [up] at t2
        have := (H.t m1 m3 m4).2 t2
        rw [m2] at this
        exact fin u ⟨c0, T.1 t, this⟩
    | false =>
      rw [E false t]
      unfold nbT
      simp only [Bool.false_eq_true, ite_false]
      cases t2 : decide (aboveT f a b (ExecFloat.Binary.ofNatBits (u - 0x1#64).toNat) ph pl qh ql < d64 0) with
      | true => exact B
      | false =>
        obtain ⟨m1, m2, m3, m4⟩ := num (u.toNat - 1) (by omega) (by unfold cap at *; omega)
        rw [um] at t2
        have := H.t' m1 m3 m4 t2
        rw [m2] at this
        exact fin (u - 0x1#64) ⟨by rw [um]; omega, by rw [um]; exact this, by rw [um, show u.toNat - 1 + 1 = u.toNat by omega]; exact T.2 t⟩

/-- The choice after a step from `z` with the result `o` and the check `u`, whatever `C` is done where the check fails. -/
theorem chk_of {C : Binary64} (Y0 : 0 < Y) (z o : Binary64) (s u : Bool) (hC : EncI C (onS s Y))
    (S : u = true → Fin64 z → 1 / 2 ^ 1000 ≤ val z → val z < 1 / 2 + 1 / 2 ^ 10 → SideOk o Y ∧ Y ≤ 5 / 8 ∧ (s = true → Y < 1 / 2)) :
    EncI (if (if decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)) - (0x170000000000000#64)).toNat < (0x3e70080000000000#64).toNat) = true
      then u else false) = true then sgnT f o s else C) (onS s Y) := by
  cases c : decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)) - (0x170000000000000#64)).toNat < (0x3e70080000000000#64).toNat) with
  | false => exact hC
  | true =>
    cases u with
    | false => exact hC
    | true =>
      obtain ⟨l1, l2⟩ := range_word (of_decide_eq_true c) (by decide)
      rw [show (0x3e70080000000000#64).toNat = 0x3e70080000000000 from rfl] at l2
      have p := Mathri.Special.GammaIncInv.F64.pos_of_word (x := z) (by omega) (by omega)
      have w1 := (Mathri.Special.GammaIncInv.F64.wT (w := 0x170000000000000) (q := 1 / 2 ^ 1000) (by decide +kernel) (by norm_num) p).2.1 l1
      have w2 := (Mathri.Special.GammaIncInv.F64.wT (w := 0x3fe0080000000000) (q := 1 / 2 + 1 / 2 ^ 10) (by decide +kernel) (by norm_num) p).1 (by omega)
      push_cast at w1 w2
      obtain ⟨g1, g2, g3⟩ := S rfl p.1 w1 w2
      exact sgn_ok f s Y0 g2 g1 fun h k => absurd (g3 h) (not_lt.2 k)

/-- **After a step** from `z` with the result `o` and the check `u`. -/
theorem chkT_ok (H : AbvOk f a b ph pl qh ql Y) (H' : AbvOk f b a qh ql ph pl (1 - Y)) (Y0 : 0 < Y) (Y1 : Y < 1) (z o : Binary64) (s u : Bool)
    (S : u = true → Fin64 z → 1 / 2 ^ 1000 ≤ val z → val z < 1 / 2 + 1 / 2 ^ 10 → SideOk o Y ∧ Y ≤ 5 / 8 ∧ (s = true → Y < 1 / 2)) :
    EncI (chkT f a b ph pl qh ql z s o u) (onS s Y) :=
  chk_of Y0 z o s u (coldT_ok H H' Y0 Y1 z s) S

end Mathri.Special.BetaincInv.F64
