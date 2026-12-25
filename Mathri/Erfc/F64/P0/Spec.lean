/-
The binary64 `erfc_p0` (`Mathri.Erfc.c64Fn`): its programs compute the models of
`Mathri.Erfc.F64.Fn`, and those are within an ulp of `erfc x`: in round-to-nearest on every finite
input, in the directed modes below `|x| = 26` (`MATHRI_RM_ALT64` runs the program of
round-to-nearest from there, where the result can be subnormal).
-/
module

public import Mathri.Erfc.Spec
public import Mathri.Erfc.F64.Fn
public import Mathri.Erfc.F64.Data
public import Mathri.Promise.Alt64
import Mathri.Erfc.F64.Big
import Mathri.Erfc.F64.Small
import Mathri.Erfc.F64.Range
import Mathri.Erf.F64.P0.Spec
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Erf (E64Words e64KerM e64KerIR e64FinIR e64Fin e64KerIR_evalM e64FinIR_evalM)
open Mathri.Exp10m1 (hornerIR_evalM)
open Mathri.Erfc.F64.Data (words)

/-! ## The programs compute the models -/

theorem c64BigIR_evalM {Γ : List Ty} (dir : Bool) (m : Mode) (pool : Nat → Binary32) (W : C64Words)
    (ax ux : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (c64BigIR dir W).evalM m pool (.cons ax (.cons ux (.cons x ρ))) =
      c64BigF dir m W x ax := by
  unfold c64BigIR c64BigF c64BigM c64BigFinIR c64BigFin c64Scale c64Comb c64U c64W c64Z c64Sh c64Sq
    c64J
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, c64CellIR_evalM, hornerIR_evalM,
    e64FinIR_evalM]
  rfl

theorem c64SmallIR_evalM (dir : Bool) (m : Mode) (pool : Nat → Binary32) (Wf : E64Words)
    (x : Binary64) :
    (c64SmallIR (Γ := []) dir Wf).evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      c64SmallF dir m Wf x (bits64 x &&& 0x7fffffffffffffff#64) := by
  unfold c64SmallIR c64SmallF c64Small c64Tiny
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, e64KerIR_evalM, e64FinIR_evalM,
    decide_eq_true_eq, show (BitVec.ofNat 64 Erf.wTiny64).toNat = Erf.wTiny64 from rfl]

/-- The program of `dir`, named `name`. -/
def c64Fn (dir : Bool) (Wf : E64Words) (W : C64Words) (name : String) : Fn1D := ⟨name, c64IR dir Wf W⟩

theorem c64Fn_runM (dir : Bool) (Wf : E64Words) (W : C64Words) (name : String) (m : Mode)
    (x : Binary64) : (c64Fn dir Wf W name).runM m x = c64F dir m Wf W x := by
  unfold c64Fn Fn1D.runM c64IR c64F
  simp only [Exp.evalM, Env.get, c64SmallIR_evalM, c64BigIR_evalM,
    decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    show (BitVec.ofNat 64 w716).toNat = w716 from rfl, show (BitVec.ofNat 64 wZero).toNat = wZero from rfl,
    show (BitVec.ofNat 64 Erf.wBig64).toNat = Erf.wBig64 from rfl, Erf.eNaN64]

/-! ## Finite inputs -/

private theorem wa (w : ℕ) (q : ℝ) (h : wordAbs w = q) {x : Binary64} (hx : Fin64 x)
    (hw : 2 ^ 52 ≤ w) (hl : ExecFloat.Binary.toNatBits x % 2 ^ 63 < w) : |val x| < q :=
  h ▸ (word_cmp hx hw).1 hl

/-- **Every finite input**: in round-to-nearest, and in the directed modes below `|x| = 26`. -/
theorem c64F_fin (dir : Bool) {m : Mode} (hm : dir = false ∧ m = .nearest ∨
      dir = true ∧ (m = .down ∨ m = .up ∨ m = .towardZero))
    {x : Binary64} (hx : Fin64 x) (halt : dir = true → ExecFloat.Binary.toNatBits x % 2 ^ 63 < wAlt) :
    Fin64 (c64F dir m Erf.F64.Data.words words x) ∧
      |val (c64F dir m Erf.F64.Data.words words x) - erfc (val x)| ≤ ulp (erfc (val x)) := by
  have hlt := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hA
  have hB : (bits64 x &&& 0x7fffffffffffffff#64) = BitVec.ofNat 64 A :=
    BitVec.eq_of_toNat_eq (by rw [word64_abs_toNat, BitVec.toNat_ofNat]; omega)
  have hAn : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  have hsg := val_word_sign x hx
  unfold c64F
  dsimp only
  rw [hB, hAn, sp64_bits, ite_eq_left (by omega : A < 0x7ff0000000000000)]
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x8000000000000000
  · rw [ite_eq_left hs]
    by_cases h1 : A < w716
    · rw [ite_eq_left h1]
      have := wa w716 (7 / 16) (by unfold wordAbs w716; norm_num) hx (by unfold w716; norm_num) h1
      exact c64SmallF_spec dir hm hx hAn (by unfold w716 Erf.wBig64 at *; omega) (abs_lt.1 this).2
    · rw [ite_eq_right h1]
      by_cases h2 : A < wZero
      · rw [ite_eq_left h2]
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, hm⟩
        · exact c64BigF_rn hx rfl hs (not_lt.1 h1) h2
        · exact c64BigF_dir hm hx rfl hs (not_lt.1 h1) (halt rfl)
      · rw [ite_eq_right h2]
        have := word_ge hx (c := wZero) (by unfold wZero; norm_num) h2
        rw [show wordAbs wZero = 109 / 4 by unfold wordAbs wZero; norm_num,
          abs_of_nonneg (hsg.1 hs)] at this
        exact c64_zero this
  · rw [ite_eq_right hs]
    have hx0 : val x ≤ 0 := hsg.2.1 (by omega)
    by_cases hb : A < Erf.wBig64
    · rw [ite_eq_left hb]
      exact c64SmallF_spec dir hm hx hAn hb (by linarith only [hx0])
    · rw [ite_eq_right hb]
      have := word_ge hx (c := Erf.wBig64) (by unfold Erf.wBig64; norm_num) hb
      rw [show wordAbs Erf.wBig64 = 95 / 16 by unfold wordAbs Erf.wBig64; norm_num,
        abs_of_nonpos hx0] at this
      exact c64_two (by linarith only [this])

/-! ## The ends -/

theorem c64F_nan (dir : Bool) (m : Mode) {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (c64F dir m Erf.F64.Data.words words x) = true := by
  have h := sp64_nan_word hx
  unfold c64F
  dsimp only
  rw [word64_abs_toNat, ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000),
    ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000)]
  decide

theorem c64F_inf (dir : Bool) (m : Mode) :
    c64F dir m Erf.F64.Data.words words (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
      ExecFloat.Binary.ofNatBits 0 := by
  unfold c64F
  dsimp only
  rw [word64_abs_toNat, sp64_bits, sp64_inf_val]
  rfl

theorem c64F_ninf (dir : Bool) (m : Mode) :
    c64F dir m Erf.F64.Data.words words (ExecFloat.Binary.ofNatBits 0xfff0000000000000) =
      ExecFloat.Binary.ofNatBits 0x4000000000000000 := by
  unfold c64F
  dsimp only
  rw [word64_abs_toNat, sp64_bits, sp64_ninf_val]
  rfl

theorem c64F_zero (dir : Bool) (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    c64F dir m Erf.F64.Data.words words x = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
  have hz := sp64_zero hx h0
  have hw := toNatBits_lt64 x
  have hx' : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases (show ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 by omega)
    with h | h <;> rw [hx', h] <;> cases dir <;> cases m <;> rfl

theorem c64F_ends (dir : Bool) (m : Mode) : ErfcEnds64 (c64F dir m Erf.F64.Data.words words) :=
  ⟨fun _ hx => c64F_nan dir m hx, c64F_inf dir m, c64F_ninf dir m,
    fun _ hx h0 => c64F_zero dir m hx h0⟩

/-! ## The programs -/

/-- **Round-to-nearest**: within an ulp of `erfc x`. -/
theorem c64_rn_spec (name : String) :
    ErfcSpec64 (c64Fn false Erf.F64.Data.words words name).run 0 := by
  have h : (c64Fn false Erf.F64.Data.words words name).run =
      c64F false .nearest Erf.F64.Data.words words := by
    funext x; rw [← Fn1D.runM_nearest, c64Fn_runM]
  rw [h]
  refine ⟨fun x hx => ?_, c64F_ends _ _⟩
  rw [zpow_zero, one_mul]
  exact c64F_fin false (Or.inl ⟨rfl, rfl⟩) hx (fun h => absurd h (by decide))

private theorem alt_cond {x : Binary64} :
    alt64Cond (BitVec.ofNat 64 wAlt) x ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wAlt := by
  unfold alt64Cond
  rw [word64_abs_toNat, show (BitVec.ofNat 64 wAlt).toNat = wAlt from rfl]

/-- **Within an ulp in every mode of C**, as `Mathri.AltMode64`: the program of round-to-nearest,
and below `|x| = 26` in the directed modes the program of `fixDD`. -/
theorem erfc_alt64_spec (f g : String) (m : Mode) (hm : m.InC) :
    ErfcSpec64 ((c64Fn false Erf.F64.Data.words words f).runAlt64
      (c64Fn true Erf.F64.Data.words words g) (BitVec.ofNat 64 wAlt) m) 0 := by
  obtain ⟨hf, hends⟩ := c64_rn_spec f
  by_cases hn : m = .nearest
  · have : (c64Fn false Erf.F64.Data.words words f).runAlt64 (c64Fn true Erf.F64.Data.words words g)
        (BitVec.ofNat 64 wAlt) m = (c64Fn false Erf.F64.Data.words words f).run := by
      funext x; unfold Fn1D.runAlt64; rw [ite_eq_right (fun h => absurd hn h.1)]
    rw [this]; exact ⟨hf, hends⟩
  have hd : m = .down ∨ m = .up ∨ m = .towardZero := by
    rcases hm with h | h
    · exact absurd h hn
    · exact h
  have hin : ∀ x, ExecFloat.Binary.toNatBits x % 2 ^ 63 < wAlt →
      (c64Fn false Erf.F64.Data.words words f).runAlt64 (c64Fn true Erf.F64.Data.words words g)
        (BitVec.ofNat 64 wAlt) m x = c64F true m Erf.F64.Data.words words x := fun x hx => by
    unfold Fn1D.runAlt64; rw [ite_eq_left ⟨hn, alt_cond.2 hx⟩, c64Fn_runM]
  have hout : ∀ x, ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wAlt →
      (c64Fn false Erf.F64.Data.words words f).runAlt64 (c64Fn true Erf.F64.Data.words words g)
        (BitVec.ofNat 64 wAlt) m x = (c64Fn false Erf.F64.Data.words words f).run x := fun x hx => by
    unfold Fn1D.runAlt64; rw [ite_eq_right fun h => hx (alt_cond.1 h.2)]
  obtain ⟨hnan, hinf, hninf, hz⟩ := hends
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wAlt
    · rw [hin x hc, zpow_zero, one_mul]
      exact c64F_fin true (Or.inr ⟨rfl, hd⟩) hx (fun _ => hc)
    · rw [hout x hc]; exact hf x hx
  · have := sp64_nan_word hx
    rw [hout x (by unfold wAlt; omega)]; exact hnan x hx
  · rw [hout _ (by rw [sp64_inf_val]; unfold wAlt; omega)]; exact hinf
  · rw [hout _ (by rw [sp64_ninf_val]; unfold wAlt; omega)]; exact hninf
  · rw [hin x (by rw [sp64_zero hx h0]; unfold wAlt; omega)]; exact c64F_zero true m hx h0

end Mathri.Erfc
