/-
`log1pf` for `0 < |x| < 2^-25` in the lanes of `mathri_log1pf_cr_v`, in front of its slow program: the product
of `x` by `1 ∓ 2^-26`, rounded to binary32 in the caller's mode, is the rounding of `log(1 + x)`
(`Mathri.Log1p.lpTiny_pos`, `lpTiny_neg`). Outside round-to-nearest the bracket of
`Mathri.Log1p.F32.CR.LK.Arms` cannot tell `log(1 + x)` from `x` for most of these inputs, and the slow program
runs lane by lane.
-/
module

public import Mathri.Log1p.F32.CR.Tiny
public import Mathri.Log1p.F32.CR.Spec
public import Mathri.Log.F32.CR.LK.Fn
import Mathri.F32.Word
import Mathri.F32.Decode
import Mathri.F32.Sign
import Mathri.Log1p.F32.Word

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Asinh Mathri.Log.LK FloatLib.Floats

/-- `0 < |x| < 2^-25`. -/
def tinyArm (x : Binary32) : Prop :=
  ((wordF x &&& 0x7fffffff#32) - 1#32).toNat < (0x32ffffff#32).toNat

instance (x : Binary32) : Decidable (tinyArm x) := by unfold tinyArm; infer_instance

/-- The product on the tiny inputs, `f` on the others. -/
def tinyArmF (m : Mode) (f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if tinyArm x then
    rndM m (mul64M m (extM m x)
      (if (wordF x).toNat < (0x80000000#32).toNat then f64w wTp else f64w wTinyAt))
  else f x

/-- The program, `slow` on the inputs that are not tiny. -/
def tinyArmIR {Γ : List Ty} (x : Exp Γ .f32) (slow : Exp Γ .f32) : Exp Γ .f32 :=
  .note (.rem "0 < |x| < 2^-25: x*(1 -+ 2^-26) rounds as log(1 + x) in every mode") <|
  .ite (.ult (.isub (.and (.bits x) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x32ffffff#32))
    (.rnd (.mul64 (.ext x) (.ite (.ult (.bits x) (.word 0x80000000#32)) (.f64 wTp) (.f64 wTinyAt)))) slow

theorem tinyArmIR_evalM (m : Mode) {Γ : List Ty} {x slow : Exp Γ .f32} {ρ : Env Γ} {X : Binary32}
    {f : Binary32 → Binary32} (hx : x.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = X)
    (hs : slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = f X) :
    (tinyArmIR x slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = tinyArmF m f X := by
  simp only [tinyArmIR, Exp.evalM, hx, hs, decide_eq_true_eq]
  unfold tinyArmF
  by_cases h : tinyArm X
  · rw [ite_eq_left h]
    unfold tinyArm at h
    refine (ite_eq_left h).trans ?_
    by_cases hp : (wordF X).toNat < (0x80000000#32).toNat
    · rw [ite_eq_left hp, ite_eq_left (by exact hp)]; rfl
    · rw [ite_eq_right hp, ite_eq_right (by exact hp)]; rfl
  · rw [ite_eq_right h]
    unfold tinyArm at h
    exact ite_eq_right h

/-- What the test says. -/
private theorem tinyArm_spec {x : Binary32} (h : tinyArm x) : F32.Fin32 x ∧ F32.val x ≠ 0 ∧
    |F32.val x| < 1 / 2 ^ 25 ∧ ((wordF x).toNat < (0x80000000#32).toNat ↔ 0 < F32.val x) := by
  have hw := F32.bits32_lt x
  have hu : (wordF x).toNat = ExecFloat.Binary.toNatBits x := by
    unfold wordF; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have ha : (wordF x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.word_abs_toNat _ hw
  unfold tinyArm at h
  rw [BitVec.toNat_sub, ha, show (0x32ffffff#32).toNat = 0x32ffffff from rfl,
    show (1#32).toNat = 1 from rfl] at h
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  obtain ⟨s1, s2, s3, -⟩ := F32.val_word_sign x hx
  have h0 := s3 (by omega)
  refine ⟨hx, h0, ?_, ?_⟩
  · have := (ax_lt_iff hx (c := 0x33000000) (by norm_num)).1 (by omega)
    rwa [show F32.wordAbs32 0x33000000 = 1 / 2 ^ 25 by unfold F32.wordAbs32; norm_num] at this
  · rw [hu, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
    refine ⟨fun h => lt_of_le_of_ne (s1 h) (Ne.symm h0), fun h => ?_⟩
    by_contra hc
    exact absurd (s2 (by omega)) (not_le.2 h)

/-- **It keeps the correct rounding of `f`.** -/
theorem tinyArmF_spec (m : Mode) {f : Binary32 → Binary32} (hf : Log1pSpec32RM m f) :
    Log1pSpec32RM m (tinyArmF m f) := by
  have off : ∀ x, ¬ (F32.Fin32 x ∧ -1 < F32.val x ∧ F32.val x ≠ 0) → tinyArmF m f x = f x := fun x h => by
    unfold tinyArmF
    rw [ite_eq_right fun ht => h ?_]
    obtain ⟨hx, h0, h1, -⟩ := tinyArm_spec ht
    exact ⟨hx, by linarith only [(abs_lt.1 h1).1], h0⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have hm : F32.val (ExecFloat.Binary.ofNatBits 0xbf800000) = -1 := by
    have := (F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)).2
    rw [this]; norm_num
  refine ⟨fun x hx hd h0 => ?_, (off _ fun h => absurd h.1 (by decide)).trans h2,
    (off _ fun h => absurd h.2.1 (by rw [hm]; exact lt_irrefl _)).trans h3, fun x hx hi => ?_, fun x hx h0 => ?_⟩
  · unfold tinyArmF
    split_ifs with ht hs
    · obtain ⟨-, -, h7, hsg⟩ := tinyArm_spec ht
      exact lpTiny_pos m hx (hsg.1 hs) h7
    · obtain ⟨-, -, h7, hsg⟩ := tinyArm_spec ht
      exact lpTiny_neg m hx (lt_of_le_of_ne (not_lt.1 fun h => hs (hsg.2 h)) h0) h7
    · exact h1 x hx hd h0
  · rw [off x fun h => hx ⟨h.1, h.2.1.le⟩]; exact h4 x hx hi
  · rw [off x fun h => h.2.2 h0]; exact h5 x hx h0

end Mathri.Log1p
