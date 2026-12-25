/-
The word tests of the complex functions, as expressions with their meaning: finite, zero, infinite,
NaN, the sign bit; and the signed zeros and infinities their special values are made of.
-/
module

public import Mathri.Complex.Basic
public import Mathri.F32.Class
public import Mathri.F64.Class
import Mathri.F32.Word
import Mathri.F64.Word

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

variable {Γ : List Ty}

/-- The word without the sign bit. -/
def mag32 (a : Exp Γ .f32) : Exp Γ .u32 := .and (.bits a) (.word 0x7fffffff#32)
def mag64 (a : Exp Γ .f64) : Exp Γ .u64 := .and (.bits64 a) (.word 0x7fffffffffffffff#64)

def isFinE (a : Exp Γ .f32) : Exp Γ .bool := .ult (mag32 a) (.word 0x7f800000#32)
def isFin64E (a : Exp Γ .f64) : Exp Γ .bool := .ult (mag64 a) (.word 0x7ff0000000000000#64)
def isZeroE (a : Exp Γ .f32) : Exp Γ .bool := .eq (mag32 a) (.word 0#32)
def isZero64E (a : Exp Γ .f64) : Exp Γ .bool := .eq (mag64 a) (.word 0#64)
/-- `a = +∞`, `a = -∞`, by the word. -/
def isPInfE (a : Exp Γ .f32) : Exp Γ .bool := .eq (.bits a) (.word 0x7f800000#32)
def isNInfE (a : Exp Γ .f32) : Exp Γ .bool := .eq (.bits a) (.word 0xff800000#32)
def isPInf64E (a : Exp Γ .f64) : Exp Γ .bool := .eq (.bits64 a) (.word 0x7ff0000000000000#64)
def isNInf64E (a : Exp Γ .f64) : Exp Γ .bool := .eq (.bits64 a) (.word 0xfff0000000000000#64)
/-- `|a| = ∞`, by the word. -/
def isInfE (a : Exp Γ .f32) : Exp Γ .bool := .eq (mag32 a) (.word 0x7f800000#32)
def isInf64E (a : Exp Γ .f64) : Exp Γ .bool := .eq (mag64 a) (.word 0x7ff0000000000000#64)
/-- The sign bit. -/
def isNegE (a : Exp Γ .f32) : Exp Γ .bool := .ult (.word 0x7fffffff#32) (.bits a)
def isNeg64E (a : Exp Γ .f64) : Exp Γ .bool := .ult (.word 0x7fffffffffffffff#64) (.bits64 a)

/-- NaN, with *invalid* raised unless `a` is a NaN: the result of an operation on `a = ±∞`. -/
def nanE (a : Exp Γ .f32) : Exp Γ .f32 := .flag .invalid a (.f32 0x7fc00000)
def nan64E (a : Exp Γ .f64) : Exp Γ .f64 := .flag .invalid a (.f64 0x7ff8000000000000)

private theorem mag32_toNat (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have h := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have h' : ExecFloat.Binary.toNatBits x < 2 ^ 32 := h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h']
  exact Nat.and_two_pow_sub_one_eq_mod _ 31

private theorem mag64_toNat (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have h := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have h' : ExecFloat.Binary.toNatBits x < 2 ^ 64 := h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h']
  exact Nat.and_two_pow_sub_one_eq_mod _ 63

/-! Each test on the word of `x`, then of an expression. -/

private theorem fin_test32 (x : Binary32) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 < 0x7f800000#32 ↔ F32.Fin32 x := by
  rw [BitVec.lt_def, mag32_toNat]
  exact ⟨F32.fin_of_magword, F32.word_fin⟩

private theorem zero_test32 (x : Binary32) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 ↔ F32.Fin32 x ∧ F32.val x = 0 := by
  rw [← BitVec.toNat_inj, mag32_toNat]
  exact ⟨F32.zero_of_magword, fun h => F32.word_zero h.1 h.2⟩

private theorem word_test32 (x : Binary32) (w : ℕ) (hw : w < 2 ^ 32)
    (hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 32 w ↔ x = ExecFloat.Binary.ofNatBits w := by
  have h' : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h',
    Nat.mod_eq_of_lt hw]
  constructor
  · intro h; rw [← h, ExecFloat.Binary.ofNatBits_toNatBits]
  · intro h; rw [h]; exact hb

private theorem inf_test32 (x : Binary32) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0x7f800000#32 ↔ x = F32.inf32 ∨ x = F32.ninf32 := by
  rw [← BitVec.toNat_inj, mag32_toNat]
  have h' : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  constructor
  · intro h
    have h : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 := h
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7f800000 ∨
        ExecFloat.Binary.toNatBits x = 0xff800000) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
  · rintro (h | h) <;> rw [h] <;> decide

private theorem fin_test64 (x : Binary64) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 < 0x7ff0000000000000#64 ↔ F64.Fin64 x := by
  rw [BitVec.lt_def, mag64_toNat]
  exact ⟨F64.fin_of_magword, F64.word_fin⟩

private theorem zero_test64 (x : Binary64) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = 0#64 ↔ F64.Fin64 x ∧ F64.val x = 0 := by
  rw [← BitVec.toNat_inj, mag64_toNat]
  exact ⟨F64.zero_of_magword, fun h => F64.word_zero h.1 h.2⟩

private theorem word_test64 (x : Binary64) (w : ℕ) (hw : w < 2 ^ 64)
    (hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 64 w ↔ x = ExecFloat.Binary.ofNatBits w := by
  have h' : ExecFloat.Binary.toNatBits x < 2 ^ 64 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h',
    Nat.mod_eq_of_lt hw]
  constructor
  · intro h; rw [← h, ExecFloat.Binary.ofNatBits_toNatBits]
  · intro h; rw [h]; exact hb

private theorem inf_test64 (x : Binary64) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64 ↔ x = F64.inf64 ∨ x = F64.ninf64 := by
  rw [← BitVec.toNat_inj, mag64_toNat]
  have h' : ExecFloat.Binary.toNatBits x < 2 ^ 64 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  constructor
  · intro h
    have h : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 := h
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
        ExecFloat.Binary.toNatBits x = 0xfff0000000000000) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
  · rintro (h | h) <;> rw [h] <;> decide

variable (ρ : Env Γ)

theorem isFinE_iff (a : Exp Γ .f32) :
    (isFinE a).eval ρ = true ↔ F32.Fin32 (a.eval ρ) :=
  decide_eq_true_iff.trans (fin_test32 (a.eval ρ))

theorem isZeroE_iff (a : Exp Γ .f32) :
    (isZeroE a).eval ρ = true ↔ F32.Fin32 (a.eval ρ) ∧ F32.val (a.eval ρ) = 0 :=
  decide_eq_true_iff.trans (zero_test32 (a.eval ρ))

theorem isPInfE_iff (a : Exp Γ .f32) :
    (isPInfE a).eval ρ = true ↔ a.eval ρ = F32.inf32 :=
  decide_eq_true_iff.trans (word_test32 (a.eval ρ) 0x7f800000 (by norm_num) (by decide))

theorem isNInfE_iff (a : Exp Γ .f32) :
    (isNInfE a).eval ρ = true ↔ a.eval ρ = F32.ninf32 :=
  decide_eq_true_iff.trans (word_test32 (a.eval ρ) 0xff800000 (by norm_num) (by decide))

theorem isInfE_iff (a : Exp Γ .f32) :
    (isInfE a).eval ρ = true ↔ a.eval ρ = F32.inf32 ∨ a.eval ρ = F32.ninf32 :=
  decide_eq_true_iff.trans (inf_test32 (a.eval ρ))

/-- The sign bit of the word. -/
theorem isNegE_iff (a : Exp Γ .f32) :
    (isNegE a).eval ρ = true ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits (a.eval ρ) := by
  refine decide_eq_true_iff.trans ?_
  have h' : ExecFloat.Binary.toNatBits (a.eval ρ) < 2 ^ 32 :=
    (ExecFloat.Binary.toModel (a.eval ρ)).toNatBits_lt_two_pow
  have h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (a.eval ρ))).toNat =
      ExecFloat.Binary.toNatBits (a.eval ρ) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h']
  constructor
  · intro hlt
    have hlt : 2 ^ 31 - 1 < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (a.eval ρ))).toNat := hlt
    omega
  · intro hle
    change 2 ^ 31 - 1 < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (a.eval ρ))).toNat
    omega

theorem nanE_isNaN (a : Exp Γ .f32) : ExecFloat.Binary.isNaN ((nanE a).eval ρ) = true := by
  change ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7fc00000 : Binary32) = true
  decide

/-- A value is finite, `+∞`, `-∞` or a NaN. -/
theorem class32 (x : Binary32) :
    F32.Fin32 x ∨ x = F32.inf32 ∨ x = F32.ninf32 ∨ ExecFloat.Binary.isNaN x = true := by
  cases hf : ExecFloat.Binary.isFinite x
  · cases hn : ExecFloat.Binary.isNaN x
    · have := F32.word_inf hf hn
      have := (inf_test32 x).1 (by rw [← BitVec.toNat_inj, mag32_toNat]; exact this)
      tauto
    · tauto
  · exact .inl hf

theorem isFin64E_iff (a : Exp Γ .f64) :
    (isFin64E a).eval ρ = true ↔ F64.Fin64 (a.eval ρ) :=
  decide_eq_true_iff.trans (fin_test64 (a.eval ρ))

theorem isZero64E_iff (a : Exp Γ .f64) :
    (isZero64E a).eval ρ = true ↔ F64.Fin64 (a.eval ρ) ∧ F64.val (a.eval ρ) = 0 :=
  decide_eq_true_iff.trans (zero_test64 (a.eval ρ))

theorem isPInf64E_iff (a : Exp Γ .f64) :
    (isPInf64E a).eval ρ = true ↔ a.eval ρ = F64.inf64 :=
  decide_eq_true_iff.trans (word_test64 (a.eval ρ) 0x7ff0000000000000 (by norm_num) (by decide))

theorem isNInf64E_iff (a : Exp Γ .f64) :
    (isNInf64E a).eval ρ = true ↔ a.eval ρ = F64.ninf64 :=
  decide_eq_true_iff.trans (word_test64 (a.eval ρ) 0xfff0000000000000 (by norm_num) (by decide))

theorem isInf64E_iff (a : Exp Γ .f64) :
    (isInf64E a).eval ρ = true ↔ a.eval ρ = F64.inf64 ∨ a.eval ρ = F64.ninf64 :=
  decide_eq_true_iff.trans (inf_test64 (a.eval ρ))

/-- The sign bit of the word. -/
theorem isNeg64E_iff (a : Exp Γ .f64) :
    (isNeg64E a).eval ρ = true ↔ 2 ^ 63 ≤ ExecFloat.Binary.toNatBits (a.eval ρ) := by
  refine decide_eq_true_iff.trans ?_
  have h' : ExecFloat.Binary.toNatBits (a.eval ρ) < 2 ^ 64 :=
    (ExecFloat.Binary.toModel (a.eval ρ)).toNatBits_lt_two_pow
  have h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a.eval ρ))).toNat =
      ExecFloat.Binary.toNatBits (a.eval ρ) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h']
  constructor
  · intro hlt
    have hlt : 2 ^ 63 - 1 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a.eval ρ))).toNat := hlt
    omega
  · intro hle
    change 2 ^ 63 - 1 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a.eval ρ))).toNat
    omega

theorem nan64E_isNaN (a : Exp Γ .f64) : ExecFloat.Binary.isNaN ((nan64E a).eval ρ) = true := by
  change ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7ff8000000000000 : Binary64) = true
  decide

/-- A value is finite, `+∞`, `-∞` or a NaN. -/
theorem class64 (x : Binary64) :
    F64.Fin64 x ∨ x = F64.inf64 ∨ x = F64.ninf64 ∨ ExecFloat.Binary.isNaN x = true := by
  cases hf : ExecFloat.Binary.isFinite x
  · cases hn : ExecFloat.Binary.isNaN x
    · have := F64.word_inf hf hn
      have := (inf_test64 x).1 (by rw [← BitVec.toNat_inj, mag64_toNat]; exact this)
      tauto
    · tauto
  · exact .inl hf

end Mathri.IR

namespace Mathri.Complex

open FloatLib.Floats Mathri.IR

/-- The zero with the sign of `r` (`+0` at 0). -/
noncomputable def zeroOf32 (r : ℝ) : Binary32 :=
  ExecFloat.Binary.ofNatBits (if r < 0 then 0x80000000 else 0)
noncomputable def zeroOf64 (r : ℝ) : Binary64 :=
  ExecFloat.Binary.ofNatBits (if r < 0 then 0x8000000000000000 else 0)

/-- `±∞` with the sign of `c`, a binary64 that is not a NaN; and `±0`. -/
def infOf32E {Γ : List Ty} (c : Exp Γ .f64) : Exp Γ .f32 :=
  .ite (.lt64 c (.f64 0)) (.f32 0xff800000) (.f32 0x7f800000)
def infOf64E {Γ : List Ty} (c : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.lt64 c (.f64 0)) (.f64 0xfff0000000000000) (.f64 0x7ff0000000000000)
def zeroOf32E {Γ : List Ty} (c : Exp Γ .f64) : Exp Γ .f32 :=
  .ite (.lt64 c (.f64 0)) (.f32 0x80000000) (.f32 0)
def zeroOf64E {Γ : List Ty} (c : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.lt64 c (.f64 0)) (.f64 0x8000000000000000) (.f64 0)

private theorem sel_sign {α : Type} {c : Binary64} {r : ℝ} (hc : F64.Fin64 c)
    (hs : F64.val c < 0 ↔ r < 0) (g : Nat → α) (m n : Nat) :
    (if decide (c < F64.zero64) = true then g m else g n) = g (if r < 0 then m else n) := by
  have h : c < F64.zero64 ↔ r < 0 := by
    rw [F64.lt_iff hc F64.zero64_spec.1, F64.zero64_spec.2, hs]
  by_cases hr : r < 0
  · rw [ite_eq_left (decide_eq_true (h.2 hr)), ite_eq_left hr]
  · rw [ite_eq_right (by simpa using fun h' => hr (h.1 h')), ite_eq_right hr]

variable {Γ : List Ty} (ρ : Env Γ) (c : Exp Γ .f64) {r : ℝ}

theorem infOf32E_eval (hc : F64.Fin64 (c.eval ρ)) (hs : F64.val (c.eval ρ) < 0 ↔ r < 0) :
    (infOf32E c).eval ρ = infOf32 r := sel_sign hc hs (fun w => ExecFloat.Binary.ofNatBits w) _ _

theorem infOf64E_eval (hc : F64.Fin64 (c.eval ρ)) (hs : F64.val (c.eval ρ) < 0 ↔ r < 0) :
    (infOf64E c).eval ρ = F64.infOf64 r :=
  sel_sign hc hs (fun w => ExecFloat.Binary.ofNatBits w) _ _

theorem zeroOf32E_eval (hc : F64.Fin64 (c.eval ρ)) (hs : F64.val (c.eval ρ) < 0 ↔ r < 0) :
    (zeroOf32E c).eval ρ = zeroOf32 r := sel_sign hc hs (fun w => ExecFloat.Binary.ofNatBits w) _ _

theorem zeroOf64E_eval (hc : F64.Fin64 (c.eval ρ)) (hs : F64.val (c.eval ρ) < 0 ↔ r < 0) :
    (zeroOf64E c).eval ρ = zeroOf64 r := sel_sign hc hs (fun w => ExecFloat.Binary.ofNatBits w) _ _

end Mathri.Complex
