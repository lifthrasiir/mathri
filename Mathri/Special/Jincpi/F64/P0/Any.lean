/-
`jincpi` in binary64 within one ulp in every rounding mode (`Mathri.TryMode`): outside round-to-nearest `mathri_jincpi_p0` tries `jDFn`, in
the caller's mode, with no change of it. It decides below `2^-28`, where the value is 1, from `2^55` to `2^678` (`bigD`) and from `2^715`
on, where 0 is next to it, and gives NaN elsewhere.
-/
module

public import Mathri.Special.Jincpi.F64.P0.Gen
public import Mathri.Special.Jincpi.F64.Promise
public import Mathri.Promise.Try
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Exact
import Mathri.Special.Jincpi.Real

@[expose] public section

namespace Mathri.Special.Jincpi.F64.P0.Any

open Mathri.IR Mathri.F64 Mathri.F64.Pair Mathri.Special.F64 Mathri.Special.BesselJ.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `2^678`, `2^715`. -/
def w678 : BitVec 64 := 0x6a50000000000000#64
def w715 : BitVec 64 := 0x6ca0000000000000#64

/-- NaN, 1 and 0. -/
def nan : Binary64 := ExecFloat.Binary.ofNatBits 0x7ff8000000000000
def one : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000
def zero : Binary64 := ExecFloat.Binary.ofNatBits 0

/-- The model. -/
noncomputable def jDM (m : Mode) (x : Binary64) : Binary64 :=
  if (wAbs x - wBig).toNat < (w678 - wBig).toNat then bigD m (ExecFloat.Binary.ofNatBits (wAbs x).toNat)
  else if (wAbs x).toNat < w28.toNat then one
  else if (wAbs x - w715).toNat < (wInfJ + 1#64 - w715).toNat then zero else nan

/-- The program. -/
def jDFn (name : String) : Fn1D := ⟨name,
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (.isub (v# 0) (.word wBig)) (.word (w678 - wBig))) (callA "jincpi_huge_dir" .hot (bigIRm) (.ofBits64 (v# 0))) <|
  .note (.rem "1 below 2^-28, 0 next to the value from 2^715 on, and NaN where this program does not decide.") <|
  .ite (.ult (v# 0) (.word w28)) (.f64 nOne) <|
  .ite (.ult (.isub (v# 0) (.word w715)) (.word (wInfJ + 1#64 - w715))) (.f64 0) (.ofBits64 (.word 0x7ff8000000000000#64))⟩
where
  /-- `bigD`. -/
  bigIRm : Exp [.f64] .f64 := bigIR true

private theorem iteP {c : Prop} [Decidable c] {t : Ty} (a b : t.denote) : (if decide c = true then a else b) = if c then a else b := by
  by_cases h : c <;> simp [h]

theorem jDFn_runM (m : Mode) (name : String) (x : Binary64) : (jDFn name).runM m x = jDM m x := by
  show (jDFn name).body.evalM m rw32 (.cons x .nil) = _
  unfold jDFn jDM
  dsimp only
  rw [let_evM]
  refine (iteP _ _).trans (if_congr Iff.rfl ?_ ?_)
  · exact bigIR_dir m _
  · rw [note_evM]
    exact (iteP _ _).trans (if_congr Iff.rfl rfl ((iteP _ _).trans rfl))

private theorem e28 : wordAbs w28.toNat = 1 / 2 ^ 28 := by unfold wordAbs w28; norm_num
private theorem eBig : wordAbs wBig.toNat = 2 ^ 55 := by unfold wordAbs wBig; norm_num
private theorem e678 : wordAbs w678.toNat = 2 ^ 678 := by
  unfold wordAbs w678; rw [show (2 : ℝ) ^ 678 = 2 ^ (678 : ℤ) by norm_cast]; norm_num
private theorem e715 : wordAbs w715.toNat = 2 ^ 715 := by
  unfold wordAbs w715; rw [show (2 : ℝ) ^ 715 = 2 ^ (715 : ℤ) by norm_cast]; norm_num

private theorem even (v : ℝ) : jincpiR |v| = jincpiR v := by
  rcases eq_or_ne v 0 with rfl | h
  · rw [abs_zero]
  · rw [jincpiR_abs h, jincpiR_abs (abs_ne_zero.2 h), abs_abs]

/-- A word in `[a, b)`. -/
private theorem btw {u a b : BitVec 64} (hab : a.toNat ≤ b.toNat) (h : (u - a).toNat < (b - a).toNat) : a.toNat ≤ u.toNat ∧ u.toNat < b.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub] at h
  have := u.isLt; have := a.isLt; have := b.isLt
  omega

/-- **Where it decides, it is within an ulp.** -/
theorem jDM_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (fx : Fin64 x) (h : ExecFloat.Binary.isNaN (jDM m x) = false) :
    Fin64 (jDM m x) ∧ |val (jDM m x) - jincpiR (val x)| ≤ ulp (jincpiR (val x)) := by
  have fa := abs_fin fx
  have va := val_abs fx
  have w := wAbs_toNat x
  have hi := (fin_iff_wAbs x).1 fx
  unfold jDM at h ⊢
  rw [wAbs_toNat, ← abs_eq_word, ← wAbs_toNat] at h ⊢
  split_ifs at h ⊢ with h1 h2 h3
  · obtain ⟨b1, b2⟩ := btw (by decide) h1
    have x1 := word_ge fx (c := wBig.toNat) (by decide) (w ▸ not_lt.2 b1)
    have x2 := (word_cmp fx (c := w678.toNat) (by decide)).1 (w ▸ b2)
    rw [eBig, ← va] at x1
    rw [e678, ← va] at x2
    have := bigD_spec hm fa x1 x2
    rwa [va, even] at this
  · have x2 := (word_cmp fx (c := w28.toNat) (by decide)).1 (w ▸ h2)
    rw [e28] at x2
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) - _| ≤ _
    rw [v, Rat.cast_one]; exact tiny_spec x2.le
  · obtain ⟨b1, -⟩ := btw (by decide) h3
    have x1 := word_ge fx (c := w715.toNat) (by decide) (w ▸ not_lt.2 b1)
    rw [e715, ← va] at x1
    have := zero_spec fa x1
    rw [va, even] at this
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.ofNatBits 0 : Binary64) - _| ≤ _
    rw [v, Rat.cast_zero]; exact this
  · exact absurd h (by decide +kernel)

theorem jincpi_try (m : Mode) (hm : m.InC) : Spec64 (Kind.f64.runTry Gen.jincpi_p0.fn (jDFn "mathri_jincpi_p0_any") m) 0 := by
  obtain ⟨hf, e1, e2, e3, e4⟩ := Gen.jincpi_p0.sound
  have K : ∀ x : Binary64, Kind.f64.runTry Gen.jincpi_p0.fn (jDFn "mathri_jincpi_p0_any") m x = Gen.jincpi_p0.fn.run x ∨
      ((m = .down ∨ m = .up ∨ m = .towardZero) ∧ ExecFloat.Binary.isNaN (jDM m x) = false ∧
        Kind.f64.runTry Gen.jincpi_p0.fn (jDFn "mathri_jincpi_p0_any") m x = jDM m x) := fun x => by
    unfold Kind.runTry
    split_ifs with h
    · obtain ⟨h0, h1⟩ := h
      right
      change ExecFloat.Binary.isNaN ((jDFn "mathri_jincpi_p0_any").runM m x) = false at h1
      change _ ∧ _ ∧ (jDFn "mathri_jincpi_p0_any").runM m x = _
      rw [jDFn_runM] at h1 ⊢
      exact ⟨hm.resolve_left h0, h1, rfl⟩
    · exact .inl rfl
  have I : ∀ x : Binary64, wAbs x = wInfJ → jDM m x = zero := fun x hx => by
    unfold jDM
    rw [hx, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  refine ⟨fun x fx => ?_, fun x fx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · rcases K x with h | ⟨hd, h1, h2⟩
    · rw [h]; exact hf x fx
    · rw [h2, zpow_zero, one_mul]; exact jDM_spec hd fx h1
  · rcases K x with h | ⟨-, -, h⟩
    · rw [h]; exact e1 x fx h0
    · rw [h]
      have z : wAbs x = 0#64 := BitVec.eq_of_toNat_eq (by rw [wAbs_toNat]; exact sp64_zero fx h0)
      unfold jDM
      rw [z, ite_eq_right (by decide), ite_eq_left (by decide)]; rfl
  · rcases K inf64 with h | ⟨-, -, h⟩
    · rw [h]; exact e2
    · rw [h, I _ (by decide +kernel)]; rfl
  · rcases K ninf64 with h | ⟨-, -, h⟩
    · rw [h]; exact e3
    · rw [h, I _ (by decide +kernel)]; rfl
  · rcases K x with h | ⟨-, h1, -⟩
    · rw [h]; exact e4 x hx
    · exfalso
      have n := (nan_iff_wAbs x).1 hx
      have l := wAbs_toNat x
      have k1 : ¬ (wAbs x - wBig).toNat < (w678 - wBig).toNat := fun h => by
        have := (btw (by decide) h).2
        rw [show w678.toNat = 0x6a50000000000000 from rfl] at this; omega
      have k2 : ¬ (wAbs x).toNat < w28.toNat := by rw [show w28.toNat = 0x3e30000000000000 from rfl]; omega
      have k3 : ¬ (wAbs x - w715).toNat < (wInfJ + 1#64 - w715).toNat := fun h => by
        have := (btw (by decide) h).2
        rw [show (wInfJ + 1#64).toNat = 0x7ff0000000000001 from rfl] at this; omega
      unfold jDM at h1
      rw [ite_eq_right k1, ite_eq_right k2, ite_eq_right k3] at h1
      exact absurd h1 (by decide +kernel)

/-- What `mathri_jincpi_p0` tries outside round-to-nearest. -/
def jincpi : TryMode where
  F := F64.jincpi
  onRun f _ a := match a with
    | .cr => False
    | .p k => Spec64 f k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofJincpi Gen.jincpi_p0
  alt := jDFn "mathri_jincpi_p0_any"
  anyMode := jincpi_try
  theorem_ := "Mathri.Special.Jincpi.F64.P0.Any.jincpi_try"

end Mathri.Special.Jincpi.F64.P0.Any
