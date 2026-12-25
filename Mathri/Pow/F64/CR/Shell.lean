/-
Where a run of the binary64 `pow` shell fails: only in the core's branch, where the core fails
(`powGF`, `powIR_fails`), which a finite `x ≠ 0`, `±1` and a finite `y ≠ 0` in `pow`'s domain reach
(`powGF_mag`).
-/
module

import Mathri.Pow.F64.Shell
public import Mathri.Pow.F64.Fn
public import Mathri.F64.Class

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- Where `powG`'s run fails, around the core's failures `magF ax y`: only in the core's branch. -/
def powGF (magF : BitVec 64 → Binary64 → Bool) (x y : Binary64) : Bool :=
  let ux := word64 x
  let uy := word64 y
  let ax := ux &&& 0x7fffffffffffffff#64
  let ay := uy &&& 0x7fffffffffffffff#64
  if decide (ay.toNat < (1#64).toNat) then false
  else if decide (ux = 0x3ff0000000000000#64) then false
  else if decide ((0x7ff0000000000000#64).toNat < ax.toNat) then false
  else if decide ((0x7ff0000000000000#64).toNat < ay.toNat) then false
  else
    let xneg := decide ((0x7fffffffffffffff#64).toNat < ux.toNat)
    let fy := decide (ay.toNat < (0x7ff0000000000000#64).toNat)
    if decide (ax.toNat < (1#64).toNat) then false
    else if decide (ax = 0x7ff0000000000000#64) then false
    else if fy then (if (if xneg then yNotIntD ay else xneg) then false else magF ax y)
    else false

/-- The core's failures, for the shells. -/
abbrev PdMagFOK (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64)
    (magF : BitVec 64 → Binary64 → Bool) : Prop :=
  ∀ {Γ' : List Ty} (ax : Exp Γ' .u64) (y : Exp Γ' .f64) (ρ : Env Γ'),
    (mag ax y).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (ax.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
        y.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
        magF (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ))

/-- The core's call, for any body. -/
theorem pdCall_fails (name : String) (B : Exp [.f64, .u64] .u64)
    {Γ : List Ty} {params : List String}
    (ax : Exp Γ .u64) (y : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.u64, .f64]) name .hot B (.tcons ax (.tcons y .tnil)) params).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (ax.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
        y.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
        B.failsP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
            (.cons (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil))) := by
  simp only [Exp.failsP, Bool.or_false, Bool.or_assoc]
  rfl

private theorem yOddDIR_nf {Γ : List Ty} (ay : Exp Γ .u64) (h : ay.hasFail = false) (ρ : Env Γ) :
    (yOddDIR ay).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  Exp.failsP_of_hasFail _ _ (by simp only [yOddDIR, yFracZeroDIR, Exp.hasFail, h]; rfl) ρ

private theorem yNotIntDIR_nf {Γ : List Ty} (ay : Exp Γ .u64) (h : ay.hasFail = false) (ρ : Env Γ) :
    (yNotIntDIR ay).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  Exp.failsP_of_hasFail _ _ (by simp only [yNotIntDIR, Exp.hasFail, h]; rfl) ρ

theorem yOddDIR_nfv {Γ : List Ty} (v : Var Γ .u64) (ρ : Env Γ) :
    (yOddDIR (.var v)).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  yOddDIR_nf _ rfl ρ

theorem yNotIntDIR_nfv {Γ : List Ty} (v : Var Γ .u64) (ρ : Env Γ) :
    (yNotIntDIR (.var v)).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  yNotIntDIR_nf _ rfl ρ

/-- **`pow`'s run fails only where the core does, in its branch.** -/
theorem powIR_fails {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64}
    {magFl : BitVec 64 → Binary64 → Bool} (hf : PdMagFOK mag magFl) (x y : Binary64) :
    (powIR mag).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powGF magFl x y := by
  simp only [powIR, Exp.failsP, Exp.evalP, Env.get, hf, yOddDIR_eval, yNotIntDIR_eval,
    yOddDIR_nfv, yNotIntDIR_nfv, Bool.false_or, Bool.or_false, ite_self]
  simp only [powGF, word64]

/-- **The core's branch**: on a finite `x ≠ 0`, `1` and a finite `y ≠ 0` in `pow`'s domain, a run
that does not fail has the core not fail on `(|x|, y)`. -/
theorem powGF_mag {magFl : BitVec 64 → Binary64 → Bool} {x y : Binary64}
    (hf : powGF magFl x y = false) (hxf : Fin64 x) (hx0 : val x ≠ 0) (hyf : Fin64 y)
    (hy0 : val y ≠ 0) (hx1 : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000)
    (hdom : 0 < val x ∨ IsInt (val y)) :
    magFl (word64 x &&& 0x7fffffffffffffff#64) y = false := by
  have hB : ExecFloat.Binary.toNatBits x % 18446744073709551616 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (toNatBits_lt64 x)
  obtain ⟨hz', hYn, hfy⟩ := y_fin_wordsD hyf hy0
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  have hXn : ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 := by omega
  have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 := by omega
  have hint := isInt_valD_iff hyf hy0 _ (ax_toNatD y)
  unfold powGF at hf
  simp only [ax_toNatD, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    bv64_eq_dec _ _ (by norm_num : 0x3ff0000000000000 < 2 ^ 64),
    bv64_eq_dec _ _ (by norm_num : 0x7ff0000000000000 < 2 ^ 64), hB, yNotIntD_eq] at hf
  rw [show (9223372036854775808 : ℕ) = 2 ^ 63 by norm_num] at hf
  simp only [hz', hx1, hXn, hYn, hX0, hXi, hfy, decide_false, decide_true, Bool.false_eq_true,
    ite_false, ite_true] at hf
  by_cases hs : 9223372036854775807 < ExecFloat.Binary.toNatBits x
  · have hxn : val x < 0 := lt_of_le_of_ne ((val_word_sign x hxf).2.1 (by omega)) hx0
    have hi : yIntD (word64 y &&& 0x7fffffffffffffff#64) = true :=
      hint.2 (hdom.resolve_left (not_lt.2 hxn.le))
    simpa only [hs, decide_true, ite_true, hi, Bool.false_eq_true, ite_false] using hf
  · simpa only [hs, decide_false, Bool.false_eq_true, ite_false] using hf

end Mathri.Pow
