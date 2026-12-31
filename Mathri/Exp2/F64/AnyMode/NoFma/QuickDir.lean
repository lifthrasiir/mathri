/-
One range check for the directed exponential programs, with or without FMA. Outside the
kernel's range return the small step or an end product. Zero and nonfinite arguments
get the same undecided word as the rounding test, so the SPMD caller need only test NaN.
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.Alt
public import Mathri.Exp2.F64.AnyMode.NoFma.Ends
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2.QuickDir

open Mathri.IR Mathri.F64 Mathri.Exp2.NoFmaAlt Mathri.Exp2.NoFmaEnds FloatLib.Floats

/-- Drop the sign bit and compare the doubled words in one unsigned range test. -/
def band (T B : BitVec 64) : Exp [.f64] .bool :=
  .ult (.isub (.shl (.bits64 (v# 0)) 1) (.word (T <<< 1))) (.word ((B - T) <<< 1))

theorem band_eval (T B : BitVec 64) (hT : T.toNat < B.toNat) (hB : B.toNat < 2^63)
    (m : Mode) (pool : ℕ → Binary32) (x : Binary64) :
    (band T B).evalM m pool (.cons x .nil) = true ↔ ¬ alt64Cond T x ∧ alt64Cond B x := by
  refine decide_eq_true_iff.trans ?_
  change ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) <<< 1) - (T <<< 1)).toNat <
    ((B - T) <<< 1).toNat ↔ _
  unfold alt64Cond
  rw [word64_abs_toNat, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft, BitVec.toNat_sub, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq, word64_toNat]
  omega

def valid : Exp [.f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
    (.word 0x7fefffffffffffff#64)

theorem valid_eval (m : Mode) (pool : ℕ → Binary32) (x : Binary64) :
    valid.evalM m pool (.cons x .nil) = true ↔ ¬ alt64Cond 1#64 x ∧ alt64Cond wInf x := by
  refine decide_eq_true_iff.trans ?_
  change ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - 1#64).toNat <
    (0x7fefffffffffffff#64).toNat ↔ _
  unfold alt64Cond wInf
  bv_omega

/-- The two outer arms are identical for the FMA and FMA-free kernels. -/
def quickFn (T B : BitVec 64) (e : Ends) (f : Fn1D) : Fn1D :=
  ⟨f.name, .ite (.expect (band T B) true) f.body <|
    .ite valid
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word T))
        tinyIR (endsIR e))
      (.ofBits64 (.word 0x7ff8000000000000#64))⟩

theorem quickFn_runM (T B : BitVec 64) (hTB : T.toNat < B.toNat)
    (hB : B.toNat ≤ wInf.toNat) (e : Ends) (f : Fn1D) (k : KerIR) (m : Mode) (x : Binary64) :
    (quickFn T B e f).runM m x =
      if ¬ alt64Cond T x ∧ alt64Cond B x then f.runM m x
      else if ¬ alt64Cond 1#64 x ∧ alt64Cond wInf x then
        (withEnds B e (altFn k T f.name)).runM m x
      else altNaN64 := by
  unfold quickFn Fn1D.runM
  rw [Exp.evalM, Exp.evalM]
  simp only [band_eval T B hTB (hB.trans_lt (by decide))]
  refine ite_congr rfl (fun _ => rfl) (fun ho => ?_)
  rw [Exp.evalM]
  refine ite_congr (propext (valid_eval m _ x)) (fun _ => ?_) (fun _ => rfl)
  unfold withEnds altFn altIR
  by_cases h : alt64Cond T x
  · have hb : alt64Cond B x := lt_trans h hTB
    unfold alt64Cond at h hb
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, h, hb, ite_true]
  · have hb : ¬ alt64Cond B x := fun ht => ho ⟨h, ht⟩
    unfold alt64Cond at h hb
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, h, hb, ite_false]

/-- Agreement on the central interval allows the FMA implementation to plug in its
own kernel. The other arms use the same proof for both builds. -/
def Compatible (d : AltDir64) (T B : BitVec 64) (a : AltDir64) : Prop :=
  a.lo = T ∧ a.bound = B ∧ a.F = d.F ∧ a.special = d.special

/-- Fuse the two outer tests. For nonfinite inputs the explicit test in `quickFn`
returns the undecided word as well. -/
def quick (d : AltDir64) (T B : BitVec 64) (e : Ends) (k : KerIR)
    (name proof : String) (hT : 0 < T.toNat) (hTB : T.toNat < B.toNat)
    (hB : B.toNat ≤ wInf.toNat) (hl : d.lo = 1#64) (hb : d.bound = wInf)
    (hd : d.alt = withEnds B e (altFn k T name))
    (fma : Option AltDir64) (hf : ∀ a, fma = some a → Compatible d T B a) : AltDir64 :=
  let f : Fn1D := ⟨name, match (generalizing := false) fma with
    | some a => a.alt.body
    | none => mainIR k⟩
  { func := d.func
    F := d.F
    special := d.special
    worth := d.worth
    alt := quickFn T B e f
    lo := 0#64
    bound := 0x8000000000000000#64
    theorem_ := proof
    anyMode := fun m hm x hx _ _ => by
      rw [quickFn_runM T B hTB hB e f k m x]
      have base := d.anyMode m hm x hx
      rw [hl, hb, hd] at base
      split
      · next h =>
        cases hfma : fma with
        | none =>
          have hn : ¬ alt64Cond 1#64 x := fun ht => h.1 (lt_of_lt_of_le ht hT)
          have hv := base hn (lt_of_lt_of_le h.2 hB)
          have eq : (withEnds B e (altFn k T name)).runM m x = f.runM m x := by
            obtain ⟨hn, hb⟩ := h
            unfold alt64Cond at hn hb
            simp only [withEnds, altFn, altIR, Fn1D.runM, Exp.evalM, Env.get,
              decide_eq_true_eq, hn, hb, ite_true, ite_false, f, hfma]
          rwa [eq] at hv
        | some a =>
          obtain ⟨hal, hab, haF, has⟩ := hf a hfma
          have ha := a.anyMode m hm x hx (hal.symm ▸ h.1) (hab.symm ▸ h.2)
          rw [haF, has] at ha
          simpa only [f, hfma, Fn1D.runM] using ha
      · split
        · next h => exact base h.1 h.2
        · exact .inl rfl }

/-- All bit patterns excluded by the original outer test return the undecided word. -/
theorem undecided (T B : BitVec 64) (ht : 0 < T.toNat) (hTB : T.toNat < B.toNat)
    (hB : B.toNat ≤ wInf.toNat) (e : Ends) (f : Fn1D) (k : KerIR) (m : Mode) (x : Binary64)
    (h : alt64Cond 1#64 x ∨ ¬ alt64Cond wInf x) :
    (quickFn T B e f).runM m x = altNaN64 := by
  rw [quickFn_runM T B hTB hB e f k m x]
  split_ifs with h1 h2
  · exact (h.elim (fun hz => h1.1 (lt_of_lt_of_le hz ht)) (fun hi => hi (lt_of_lt_of_le h1.2 hB))).elim
  · exact (h.elim h2.1 (fun hi => hi h2.2)).elim
  · rfl

end Mathri.Exp2.QuickDir
