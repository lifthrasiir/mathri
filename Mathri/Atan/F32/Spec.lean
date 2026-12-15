/-
The shared parts of the binary32 `atan`, `asin` and `acos` programs on the kernels of
`Mathri.Atan.F32.Fn`, for their `p0` and interval versions and for `sinhf`, `asinhf` and their kin:
the exceptions of a list of hard cases (`exOf`, `HardOK`), the sign of the odd functions
(`odd_sign`), the zeros (`zeros_of_ok`), and the domain of `asinf` and `acosf` (`dom_ax`, `arcNaN`).
-/
module

public import Mathri.Atan.Spec
public import Mathri.Atan.F32.AtanKer
import Mathri.Atan.F32.AsinKer
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.Sin.F32.CR.Spec
import Mathri.Sin.F32.P0.Faithful
import Mathri.Sin.F32.P0.CW
import Mathri.F32.Hard

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (lookup_mem round_eq_of_tmd32)
open Mathri.F32 (ax_toNat bits32_lt fin_ax nan32 nan32_isNaN nan_ax sgnOr sgnOr_eq toNatBits_abs
  wordOf wordOf_toNat)

/-! ## The exceptions -/

/-- The exceptions of a list of hard cases. -/
def exOf (hard : List (ℕ × ℕ)) : List (BitVec 32 × BitVec 32) :=
  hard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2)

/-- What the shells need of the hard cases: words, and finite results. -/
def HardOK (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p => decide (p.1 < 2 ^ 32) && decide (p.2 < 2 ^ 32) &&
    ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits p.2 : Binary32)

theorem atExF_exOf (hard : List (ℕ × ℕ)) (hok : HardOK hard = true) (k : BitVec 32)
    (d : Binary32) :
    atExF (exOf hard) k d = match hard.lookup k.toNat with
      | some y => ExecFloat.Binary.ofNatBits y
      | none => d := by
  induction hard with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w, y⟩ := p
    simp only [HardOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hw, hy⟩, -⟩, hl⟩ := hok
    simp only [exOf, List.map_cons, atExF]
    have e : k = BitVec.ofNat 32 w ↔ k.toNat = w := by
      constructor
      · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
      · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    by_cases hk : k.toNat = w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (e.2 hk))]
      simp only [List.lookup_cons, hk, beq_self_eq_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy]
    · have hb : (k.toNat == w) = false := by simpa using hk
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hk (e.1 h)))]
      simp only [List.lookup_cons, hb]
      exact ih hl

theorem hard_fin {hard : List (ℕ × ℕ)} (hok : HardOK hard = true) {w y : ℕ}
    (h : hard.lookup w = some y) : F32.Fin32 (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have := List.all_eq_true.1 hok _ (lookup_mem h)
  simp only [Bool.and_eq_true] at this
  exact this.2

/-! ## The odd shells -/

/-- Putting the sign back on `RN(F(|x|))` or a value within an ulp of `F(|x|)`. -/
theorem odd_sign {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x r : Binary32} (hx : F32.Fin32 x)
    (hr : F32.Fin32 r) :
    F32.Fin32 (sgnOr r (wordOf x)) ∧
      F32.val (sgnOr r (wordOf x)) - g (F32.val x) = (if ExecFloat.Binary.toNatBits x < 2 ^ 31
        then 1 else -1) * (F32.val r - g (|F32.val x|)) := by
  obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
  rw [sgnOr_eq]
  split_ifs with h
  · refine ⟨hr, ?_⟩; rw [abs_of_nonneg (hs0 h)]; ring
  · refine ⟨F32.neg_fin hr, ?_⟩
    rw [F32.val_neg hr, abs_of_nonpos (hs1 (by omega)), hodd]; ring

/-! ## Bounds and zeros -/

theorem atan_bnd (t : ℝ) (h : 0 ≤ t) : 0 ≤ Real.arctan t ∧ Real.arctan t ≤ 4 :=
  ⟨Real.arctan_nonneg.2 h, (Real.arctan_lt_pi_div_two t).le.trans
    (by linarith [Real.pi_lt_four])⟩

/-- `±0` give `±0`, given that they do on the two words. -/
theorem zeros_of {f : Binary32 → Binary32}
    (h0 : f (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0)
    (h1 : f (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0x80000000) :
    ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x := by
  intro x hx hv
  obtain ⟨-, -, hnz, -⟩ := F32.val_word_sign x hx
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra h; exact hnz h hv
  have := bits32_lt x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000)
    with h | h
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; exact h0
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; exact h1

/-- The zeros, checked on an instance. -/
def ZeroOK (f : Binary32 → Binary32) : Bool :=
  ExecFloat.Binary.toNatBits (f (ExecFloat.Binary.ofNatBits 0)) == 0 &&
    ExecFloat.Binary.toNatBits (f (ExecFloat.Binary.ofNatBits 0x80000000)) == 0x80000000

theorem zeros_of_ok {f : Binary32 → Binary32} (h : ZeroOK f = true) :
    ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x := by
  simp only [ZeroOK, Bool.and_eq_true, beq_iff_eq] at h
  apply zeros_of
  · have e := congrArg (fun n => (ExecFloat.Binary.ofNatBits n : Binary32)) h.1
    rwa [ExecFloat.Binary.ofNatBits_toNatBits] at e
  · have e := congrArg (fun n => (ExecFloat.Binary.ofNatBits n : Binary32)) h.2
    rwa [ExecFloat.Binary.ofNatBits_toNatBits] at e

/-! ## asinf and acosf -/

/-- The domain test of `asinf` and `acosf`. -/
theorem dom_ax {x : Binary32} :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat ↔ F32.Fin32 x ∧ |F32.val x| ≤ 1 := by
  constructor
  · intro h
    have hx : F32.Fin32 x := by
      apply (F32.fin_iff_word x).2
      rw [ax_toNat, show (0x3f800001#32).toNat = 0x3f800001 from rfl] at h
      have := bits32_lt x; omega
    exact ⟨hx, (word_lt_one_iff hx).1 h⟩
  · rintro ⟨hx, h⟩; exact (word_lt_one_iff hx).2 h

/-- `asinf` and `acosf` off their domain. -/
theorem arcNaN {f : Binary32 → Binary32}
    (h : ∀ x, ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat → f x = nan32) :
    ArcNaN32 f := fun x hx => by rw [h x (fun h' => hx (dom_ax.1 h'))]; exact nan32_isNaN

theorem asin_bnd (t : ℝ) (h : 0 ≤ t) : 0 ≤ Real.arcsin t ∧ Real.arcsin t ≤ 4 :=
  ⟨Real.arcsin_nonneg.2 h, (Real.arcsin_le_pi_div_two t).trans (by linarith [Real.pi_lt_four])⟩

theorem acos_bnd (t : ℝ) : 0 ≤ Real.arccos t ∧ Real.arccos t ≤ 4 :=
  ⟨Real.arccos_nonneg t, (Real.arccos_le_pi t).trans Real.pi_lt_four.le⟩

end Mathri.Atan
