/-
**The binary64 `atan2pi_in` encloses `atan2pi` strictly** (`atan2piIn_sound`, axiom
`Mathri.TMD.atan2pi_in_tmd`): each end of `atan2pGIn` is `atan2pG` around an end of the general
case, so both keep `atan2pG`'s special values (`atan2pG_ends`, pointwise in the sign of `y`); on
finite nonzero `y`, `x` the general case encloses `a2F/π` (`a2pGenIn_enclX`), and the sign of `y`
negates and swaps the ends word by word (`Mathri.Atan2.enclX_neg64`).
-/
module

public import Mathri.Atanpi.F64.IN.Atan2GenSpec
public import Mathri.Atanpi.Atan2Spec64
import Mathri.Atanpi.F64.Atan2ShellSpec
import Mathri.Atan2.F64.IN.GenSpec
import Mathri.Atan2.F64.Spec
import Mathri.Atan2.F64.Word
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Atanpi

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (A64CRWords A64K2OK a64Pool)
open Mathri.Atan2 (A2Ends A2AccData A2AccInst A2LinOK a2WordF a2AccM a2F a2F_nonneg atan2R_sgn64
  ends_words enclX_neg64)

set_option exponentiation.threshold 2000

/-- `atan2pi`'s special values hold pointwise: for `H b` with them for each `b`, so has
`H (s y) y x`. -/
theorem atan2piEnds_pw {β : Type} (H : β → Binary64 → Binary64 → Binary64) (s : Binary64 → β)
    (h : ∀ b, Atan2piEnds64 (H b)) : Atan2piEnds64 (fun y x => H (s y) y x) := by
  unfold Atan2piEnds64 A2Ends at h ⊢
  exact ⟨fun y x h1 => (h (s y)).1 y x h1, fun y x h1 h2 h3 => (h (s y)).2.1 y x h1 h2 h3,
    fun y x h1 h2 h3 h4 => (h (s y)).2.2.1 y x h1 h2 h3 h4,
    fun y x h1 h2 h3 => (h (s y)).2.2.2.1 y x h1 h2 h3, fun y x h1 h2 => (h (s y)).2.2.2.2 y x h1 h2⟩

/-- **Negation** of a word with a clear sign bit sets it. -/
theorem neg_d64w {w : ℕ} (hw : w < 2 ^ 63) : -(d64 w) = d64 (w + 2 ^ 63) := by
  have h := Mathri.Atan2.w64_cs (d64 w) (d64 (2 ^ 63))
  have t1 : ExecFloat.Binary.toNatBits (d64 w : Binary64) = w := toNatBits_ofNatBits_lt _ (by omega)
  have t2 : ExecFloat.Binary.toNatBits (d64 (2 ^ 63) : Binary64) = 2 ^ 63 :=
    toNatBits_ofNatBits_lt _ (by norm_num)
  rw [t2, t1, Nat.mod_eq_of_lt hw, ite_eq_right (by norm_num)] at h
  rw [← h]
  congr 1
  rw [BitVec.toNat_or, sp64_absW, t1, Nat.mod_eq_of_lt hw,
    show bits64 (d64 (2 ^ 63)) = BitVec.ofNat 64 (2 ^ 63) by rw [bits64, t2],
    sp64_sign_mask _ (by norm_num), ite_eq_right (by norm_num),
    show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 from rfl]
  exact Nat.or_two_pow_eq_add_of_lt hw

/-- Each end of `atan2pi_in` keeps `atan2pi`'s special values. -/
theorem atan2pGIn_ends (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64) :
    Atan2piEnds64 (fun y x => (atan2pGIn gen y x).1) ∧
      Atan2piEnds64 (fun y x => (atan2pGIn gen y x).2) := by
  constructor
  · simp only [atan2pGIn]
    have h := atan2piEnds_pw (fun b => atan2pG (fun u a c => if b then (gen u a c).1 else (gen u a c).2))
      (fun y => a2pXp (bits64 y)) (fun _ => atan2pG_ends _)
    beta_reduce at h
    exact h
  · simp only [atan2pGIn]
    have h := atan2piEnds_pw (fun b => atan2pG (fun u a c => if b then (gen u a c).2 else (gen u a c).1))
      (fun y => a2pXp (bits64 y)) (fun _ => atan2pG_ends _)
    beta_reduce at h
    exact h

/-- **`atan2pi_in` encloses strictly**, around a general case `gen` that encloses `a2F/π`
strictly. -/
theorem atan2pGIn_spec (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64)
    (hgen : ∀ y x : Binary64, Fin64 y → Fin64 x → val y ≠ 0 → val x ≠ 0 →
      EnclX (gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64)).1
        (gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64)).2
        (a2F (val y) (val x) / Real.pi)) :
    Atan2piSpec64In (atan2pGIn gen) := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2pGIn_ends gen⟩
  set g := gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64)
    with hg
  have hE := hgen y x hy hx hy0 hx0
  rw [← hg] at hE
  have hF0 : 0 < a2F (val y) (val x) / Real.pi := by
    refine div_pos ?_ Real.pi_pos
    have hq : 0 < |val y| / |val x| := div_pos (abs_pos.2 hy0) (abs_pos.2 hx0)
    have h0 := Real.arctan_pos.2 hq
    have h1 := Real.arctan_lt_pi_div_two (|val y| / |val x|)
    have hp := Real.pi_pos
    unfold a2F; split_ifs <;> linarith
  obtain ⟨wl, wh⟩ := ends_words hE hF0
  have d1 : d64 (ExecFloat.Binary.toNatBits g.1) = g.1 := ExecFloat.Binary.ofNatBits_toNatBits _
  have d2 : d64 (ExecFloat.Binary.toNatBits g.2) = g.2 := ExecFloat.Binary.ofNatBits_toNatBits _
  have hp : a2pXp (bits64 y) = decide (ExecFloat.Binary.toNatBits y < 2 ^ 63) := by
    simp only [a2pXp, sp64_bits]; rfl
  simp only [atan2pGIn]
  rw [atan2pG_gen _ hy hx hy0 hx0 rfl, atan2pG_gen _ hy hx hy0 hx0 rfl, hp]
  unfold atan2piR
  rw [atan2R_sgn64 hy hy0 hx0]
  by_cases hs : ExecFloat.Binary.toNatBits y < 2 ^ 63
  · simp only [hs, decide_true, ite_true, one_mul]
    rw [← hg, Nat.mod_eq_of_lt wl, Nat.mod_eq_of_lt wh, d1, d2]
    exact hE
  · simp only [hs, decide_false, Bool.false_eq_true, ite_false]
    rw [← hg, Nat.mod_eq_of_lt wl, Nat.mod_eq_of_lt wh, neg_d64w wl, neg_d64w wh, neg_one_mul,
      neg_div]
    refine enclX_neg64 wl wh ?_ hF0
    rw [d1, d2]; exact hE

section
variable {W : A64CRWords} (hK : A64K2OK W) {D : A2AccData} (hI : A2AccInst D) (hL : A2LinOK D = true)
include hK hI hL

/-- **`atan2pi_in` encloses `atan2pi` strictly**, on the axiom `Mathri.TMD.atan2pi_in_tmd`. -/
theorem atan2piIn_sound :
    Atan2piSpec64In (atan2pGIn (a2pGenIn (a2pTinyIn fm (a2WordF a64Pool (a2tWIR gTOutIn D)))
      (a2pTail64In fm W (a2AccM (a2WordF a64Pool (a2pAccInWIR D)))))) :=
  atan2pGIn_spec _ fun _ _ hy hx hy0 hx0 => a2pGenIn_enclX hK hI hL hy hx hy0 hx0

end

end Mathri.Atanpi
