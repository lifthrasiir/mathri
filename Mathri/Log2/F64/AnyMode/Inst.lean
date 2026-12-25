/-
`mathri_log2_p0`, `p1`, `p2`, `p3`, `p20` and `p26` outside round-to-nearest (`Mathri.AltMode64`): the
faithful program of every mode (`Mathri.Log2.l2mFn`, printed as `mathri_log2_<acc>_any`) runs on
every input in the directed modes, the ends included, with no change of mode; round-to-nearest
keeps each name's program. The kernel checks the extra obligation of the tables
(`Mathri.Log2.l2mLhOK`). No FMA-free variant: TwoProd without FMA is not exact in the directed
modes.
-/
module

public import Mathri.Log2.F64.AnyMode.Fn
public import Mathri.Log2.F64.Inst
public import Mathri.Log2.F64.P0.Gen
public import Mathri.Log2.F64.P2.Gen
public import Mathri.Log2.F64.P20.Gen
public import Mathri.Log2.F64.P1.Gen
public import Mathri.Log2.F64.P3.Gen
public import Mathri.Log2.F64.P26.Gen
public import Mathri.Log2.Promise
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Log2.F64.AnyMode.Inst

open Mathri.Log2 Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode Fn1D)

set_option maxRecDepth 100000 in
theorem lhOK : l2mLhOK Data.W.R Data.W.Lh Data.W.Ll = true := by decide +kernel

/-- The program of every mode, printed as `name`. -/
def any (name : String) : Fn1D := l2mFn Data.W name

theorem any_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Log2Spec64 ((any name).runM m) 0 :=
  l2mFn_spec F64.Inst.inst F64.Inst.pinst lhOK name hm

/-- The promise of `mathri_log2_<acc>`, of the function a program computes. -/
def log2On64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Log2Spec64CR g
  | .p n => Log2Spec64 g n

/-- The word of every `|x|`: `MATHRI_RM_ALT64` runs `g` on every input. -/
def wAll : BitVec 64 := 0xffffffffffffffff#64

theorem alt64Cond_all (x : Binary64) : alt64Cond wAll x := by
  unfold alt64Cond wAll
  have : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      2 ^ 63 := by
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  exact lt_of_lt_of_le this (by decide)

/-- **Every mode of C** with the bound `wAll`: `f` in round-to-nearest, `g` in the directed modes,
for any property `P` of the function run. -/
theorem alt64_all {P : (Binary64 → Binary64) → Prop} {f g : Fn1D} (hf : P f.run)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → P (g.runM m))
    (m : Mode) (hm : m.InC) : P (f.runAlt64 g wAll m) := by
  rcases hm with h | hd
  · have e : f.runAlt64 g wAll m = f.run := by
      funext x; unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun hc => absurd h hc.1)]
    rw [e]; exact hf
  · have hn : m ≠ .nearest := by rcases hd with h | h | h <;> rw [h] <;> decide
    have e : f.runAlt64 g wAll m = g.runM m := by
      funext x; unfold Fn1D.runAlt64
      rw [ite_eq_left_iff.2 (fun hc => absurd ⟨hn, alt64Cond_all x⟩ hc)]
    rw [e]; exact hg m hd

/-- A program of `log2` within `2^p` ulp, `p ≥ 0`, run as the faithful `g` outside
round-to-nearest (`Mathri.AltMode64`). -/
def altLog2 (c : CertifiedLog2) (hp : 0 ≤ c.p) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → Log2Spec64 (g.runM m) 0)
    (thm : String) : AltMode64 :=
  ⟨log2, log2On64, fun _ a => by cases a <;> exact Iff.rfl, ofLog2 c, g, wAll,
    fun m hm => alt64_all (P := (Log2Spec64 · c.p)) c.sound
      (fun m hm => ⟨fun x hx hl => F64.close_mono ((hg m hm).1 x hx hl) hp, (hg m hm).2⟩) m hm,
    thm⟩

/-- `mathri_log2_p0`, `any` (as `mathri_log2_p0_any`) outside round-to-nearest. -/
def p0 : AltMode64 :=
  altLog2 F64.P0.Gen.certified le_rfl (any "mathri_log2_p0_any") (fun _ hm => any_spec _ hm)
    "Mathri.Log2.F64.AnyMode.Inst.p0"

/-- `mathri_log2_p1`, `any` (as `mathri_log2_p1_any`) outside round-to-nearest. -/
def p1 : AltMode64 :=
  altLog2 F64.P1.Gen.p1 (by decide) (any "mathri_log2_p1_any") (fun _ hm => any_spec _ hm)
    "Mathri.Log2.F64.AnyMode.Inst.p1"

/-- `mathri_log2_p3`, `any` (as `mathri_log2_p3_any`) outside round-to-nearest. -/
def p3 : AltMode64 :=
  altLog2 F64.P3.Gen.p3 (by decide) (any "mathri_log2_p3_any") (fun _ hm => any_spec _ hm)
    "Mathri.Log2.F64.AnyMode.Inst.p3"

/-- `mathri_log2_p26`, `any` (as `mathri_log2_p26_any`) outside round-to-nearest. -/
def p26 : AltMode64 :=
  altLog2 F64.P26.Gen.p26 (by decide) (any "mathri_log2_p26_any") (fun _ hm => any_spec _ hm)
    "Mathri.Log2.F64.AnyMode.Inst.p26"

/-- `mathri_log2_p2`, `any` (as `mathri_log2_p2_any`) outside round-to-nearest. -/
def p2 : AltMode64 :=
  altLog2 F64.P2.Gen.certified (by decide) (any "mathri_log2_p2_any") (fun _ hm => any_spec _ hm)
    "Mathri.Log2.F64.AnyMode.Inst.p2"

/-- `mathri_log2_p20`, `any` (as `mathri_log2_p20_any`) outside round-to-nearest. -/
def p20 : AltMode64 :=
  altLog2 F64.P20.Gen.certified (by decide) (any "mathri_log2_p20_any") (fun _ hm => any_spec _ hm)
    "Mathri.Log2.F64.AnyMode.Inst.p20"

end Mathri.Log2.F64.AnyMode.Inst
