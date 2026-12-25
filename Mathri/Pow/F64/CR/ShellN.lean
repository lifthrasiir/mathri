/-
Where a run of the binary64 `pown` shell fails: only in the core's branch, where the core fails
(`pownGF`, `pownIR_fails`), which every finite `x ≠ 0` and `n ≠ 0` reach (`pownGF_mag`).
-/
module

public import Mathri.Pow.F64.FnN
import Mathri.Pow.F64.ShellN
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- Where `pownG`'s run fails, around the core's failures `magF ax n`: only in the core's branch. -/
def pownGF (magF : BitVec 64 → BitVec 64 → Bool) (x : Binary64) (n : BitVec 64) : Bool :=
  let ax := word64 x &&& 0x7fffffffffffffff#64
  if decide (n = 0#64) then false
  else if decide ((0x7ff0000000000000#64).toNat < ax.toNat) then false
  else if decide (ax.toNat < (1#64).toNat) then false
  else if decide (ax = 0x7ff0000000000000#64) then false
  else magF ax n

/-- The core's failures, for the shell. -/
abbrev PnMagFOK (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64)
    (magF : BitVec 64 → BitVec 64 → Bool) : Prop :=
  ∀ {Γ' : List Ty} (ax : Exp Γ' .u64) (n : Exp Γ' .u64) (ρ : Env Γ'),
    (mag ax n).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (ax.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
        n.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
        magF (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ))

/-- The core's call, for any body. -/
theorem pnCall_fails (name : String) (B : Exp [.u64, .u64] .u64)
    {Γ : List Ty} {params : List String}
    (ax : Exp Γ .u64) (n : Exp Γ .u64) (ρ : Env Γ) :
    (Exp.call (ps := [.u64, .u64]) name .hot B (.tcons ax (.tcons n .tnil)) params).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (ax.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
        n.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
        B.failsP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
            (.cons (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil))) := by
  simp only [Exp.failsP, Bool.or_false, Bool.or_assoc]
  rfl

/-- **`pown`'s run fails only where the core does, in its branch.** -/
theorem pownIR_fails {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64}
    {magFl : BitVec 64 → BitVec 64 → Bool} (hf : PnMagFOK mag magFl) (x : Binary64) (n : BitVec 64) :
    (pownIR mag).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pownGF magFl x n := by
  simp only [pownIR, Exp.failsP, Exp.evalP, Env.get, hf, Bool.false_or, Bool.or_false, ite_self]
  simp only [pownGF, word64]

/-- **The core's branch**: on a finite `x ≠ 0` and `n ≠ 0`, a run that does not fail has the core
not fail on `(|x|, n)`. -/
theorem pownGF_mag {magFl : BitVec 64 → BitVec 64 → Bool} {x : Binary64} {n : BitVec 64}
    (hf : pownGF magFl x n = false) (hxf : Fin64 x) (hx0 : val x ≠ 0) (hn : n ≠ 0) :
    magFl (word64 x &&& 0x7fffffffffffffff#64) n = false := by
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  have hXn : ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 := by omega
  have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 := by omega
  unfold pownGF at hf
  simp only [ax_toNatD, n_ne_dec n hn, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    bv64_eq_dec _ _ (by norm_num : 0x7ff0000000000000 < 2 ^ 64)] at hf
  rw [show (9223372036854775808 : ℕ) = 2 ^ 63 by norm_num] at hf
  simpa only [hXn, hX0, hXi, decide_false, Bool.false_eq_true, ite_false] using hf

set_option maxRecDepth 100000 in
/-- **The shell does not fail** where the core does not on finite `x > 0`. -/
theorem pownGF_nf {magF : BitVec 64 → BitVec 64 → Bool} {n : BitVec 64}
    (h : ∀ ax, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → magF ax n = false)
    (x : Binary64) : pownGF magF x n = false := by
  have key : ¬ 9218868437227405312 < ExecFloat.Binary.toNatBits x % 9223372036854775808 →
      ¬ ExecFloat.Binary.toNatBits x % 9223372036854775808 < 1 →
      ¬ word64 x &&& 9223372036854775807#64 = 9218868437227405312#64 →
      magF (word64 x &&& 0x7fffffffffffffff#64) n = false := by
    intro h3 h5 h6
    have hax : (word64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      ax_toNatD x
    have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
      have : ¬ (word64 x &&& 0x7fffffffffffffff#64).toNat = 0x7ff0000000000000 :=
        fun e => h6 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      omega
    have hw : ExecFloat.Binary.toNatBits (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [toNatBits_ofW64, hax]
    have hfx : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) :=
      fin_of_magword (by rw [hw, Nat.mod_mod]; exact hlt)
    obtain ⟨hs1, -, hs3, -⟩ := val_word_sign _ hfx
    refine h _ hfx (lt_of_le_of_ne (hs1 (by rw [hw]; omega)) (Ne.symm (hs3 ?_)))
    rw [hw]; omega
  unfold pownGF
  simp only [ax_toNatD, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  split_ifs <;> try rfl
  simp only [decide_eq_true_eq] at *
  exact key ‹_› ‹_› ‹_›

end Mathri.Pow
