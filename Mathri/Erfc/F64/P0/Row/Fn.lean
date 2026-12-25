/-
The faithful binary64 `erfc` (`p0`) with FMA on the rows of `erfc_cr`'s first stage (docs/erfc.md),
without its rounding test:

    if 2^-30 ≤ |x| and -95.5/16 < x < 32.5/16:  s, l  with s + l within 2^-56·erfc x of erfc x;  s + l
    else                                        `Mathri.Erfc.erfcTail0`

No axiom.
-/
module

public import Mathri.Erfc.F64.Row.Head
public import Mathri.Erfc.F64.Row.Spec
public import Mathri.Erfc.F64.Row.Tail
public import Mathri.Erfc.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats
open FloatLib.Numerics (erfc)

/-- The word of `32.5/16` less that of `2^-30`. -/
def rtP : ℕ := 0x4000400000000000 - 0x3e10000000000000

/-- The Lean model. -/
noncomputable def erfcRowP0F (f : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 rtLo).toNat < (BitVec.ofNat 64 rtP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat then
    ztY (erfcRowK f T x (f64w (absW x).toNat)).1 (erfcRowK f T x (f64w (absW x).toNat)).2
  else erfcTail0 x

/-- The program. -/
def erfcRowP0Fn (f : Bool) (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, erfcHeadIR f rtLo rtP T (.add64 (v# 1) (v# 0)) erfcTail0IR⟩

theorem erfcRowP0Fn_run (f : Bool) (T : List (BitVec 64)) (name : String) (x : Binary64) :
    (erfcRowP0Fn f T name).run x = erfcRowP0F f T x :=
  erfcHeadIR_eval f rtLo rtP T rfl (erfcTail0IR_eval x)

/-- The range, on the word: within that of the rows; and what is outside it. -/
private theorem range0 (x : Binary64) :
    ((absW x - BitVec.ofNat 64 rtLo).toNat < (BitVec.ofNat 64 rtP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat →
      (absW x - BitVec.ofNat 64 rcLo).toNat < (BitVec.ofNat 64 rcP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat) ∧
    (¬ (absW x - BitVec.ofNat 64 rtLo).toNat < (BitVec.ofNat 64 rtP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < rtLo ∨
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ w716 ≤ ExecFloat.Binary.toNatBits x) ∨
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ wBig64 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
  have h3 := ExecFloat.Binary.toNatBits x |>.mod_lt (show 0 < 2 ^ 63 by norm_num)
  rw [BitVec.toNat_sub, BitVec.toNat_sub, sp64_absW, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rcases ec_sign x with ⟨hs, hm, -⟩ | ⟨hs, hm, -⟩ <;> rw [hm]
  · rw [show (BitVec.ofNat 64 rtP + (0#64 &&& BitVec.ofNat 64 rcD)).toNat = rtP by decide,
      show (BitVec.ofNat 64 rcP + (0#64 &&& BitVec.ofNat 64 rcD)).toNat = rcP by decide]
    unfold rtLo rcLo rtP rcP w716; omega
  · rw [show (BitVec.ofNat 64 rtP + (0xffffffffffffffff#64 &&& BitVec.ofNat 64 rcD)).toNat = rtP + rcD by decide,
      show (BitVec.ofNat 64 rcP + (0xffffffffffffffff#64 &&& BitVec.ofNat 64 rcD)).toNat = rcP + rcD by decide]
    unfold rtLo rcLo rtP rcP rcD wBig64; omega

/-- **The program is faithful.** -/
theorem erfcRowP0Fn_spec (f : Bool) {T : List (BitVec 64)} (hT : ErfcRowOK T) (name : String) :
    ErfcSpec64 (erfcRowP0Fn f T name).run 0 := by
  rw [show (erfcRowP0Fn f T name).run = erfcRowP0F f T from funext (erfcRowP0Fn_run f T name)]
  refine erfcSpec64_tail (p := 0) erfcTail0_ends (fun x => ?_) fun x hx => ?_
  · by_cases hr : (absW x - BitVec.ofNat 64 rtLo).toNat <
        (BitVec.ofNat 64 rtP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat
    · have := erfcRow_val f hT ((range0 x).1 hr)
      exact .inr ⟨this.1, this.2.1⟩
    · exact .inl (ite_eq_right hr)
  · rw [Nat.cast_zero, zpow_zero, one_mul]
    unfold erfcRowP0F
    split_ifs with hr
    · exact (erfcRow_val f hT ((range0 x).1 hr)).2.2.faithful
    · exact erfcTail0_fin hx ((range0 x).2 hr)

end Mathri.Erfc
