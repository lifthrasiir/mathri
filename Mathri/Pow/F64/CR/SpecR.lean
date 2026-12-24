/-
The correctly rounded binary64 `powr`: `powr`'s shell (`powrIR`) around the core of `pow_cr`. A run
fails only in the core's branch (`powrGF`, `powrIR_fails`), so the core's theorems carry over: a
run that does not fail rounds correctly with no axiom (`powrCR_exact`), and no run with `y` an
integer from `-180` to `13113` fails, by the axiom `Mathri.TMD.pow_tmd` (`powrCR_noFail`).
-/
module

public import Mathri.Pow.F64.CR.NoFail
public import Mathri.Pow.F64.ShellR
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

variable {nf : Bool}

/-- Where `powrG`'s run fails, around the core's failures `magF ax y`: only in the core's
branch. -/
def powrGF (magF : BitVec 64 → Binary64 → Bool) (x y : Binary64) : Bool :=
  let ux := word64 x
  let uy := word64 y
  let ax := ux &&& 0x7fffffffffffffff#64
  let ay := uy &&& 0x7fffffffffffffff#64
  if decide ((0x7ff0000000000000#64).toNat < ax.toNat) then false
  else if decide ((0x7ff0000000000000#64).toNat < ay.toNat) then false
  else if decide ((0x8000000000000000#64).toNat < ux.toNat) then false
  else if decide (ax.toNat < (1#64).toNat) then false
  else if decide (ax = 0x7ff0000000000000#64) then false
  else if decide (ay.toNat < (1#64).toNat) then false
  else if decide (ay.toNat < (0x7ff0000000000000#64).toNat) then
    (if decide (ax = 0x3ff0000000000000#64) then false else magF ax y)
  else false

/-- **`powr`'s run fails only where the core does, in its branch.** -/
private theorem powrIR_fails {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64}
    {magFl : BitVec 64 → Binary64 → Bool} (hf : PdMagFOK mag magFl) (x y : Binary64) :
    (powrIR mag).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powrGF magFl x y := by
  simp only [powrIR, Exp.failsP, Exp.evalP, Env.get, hf, Bool.false_or, Bool.or_false, ite_self]
  simp only [powrGF, word64]

/-- **The core's branch**: on finite `x > 0`, `x ≠ 1` and finite `y ≠ 0`, a run that does not
fail has the core not fail on `(x, y)`. -/
theorem powrGF_mag {magFl : BitVec 64 → Binary64 → Bool} {x y : Binary64}
    (hf : powrGF magFl x y = false) (hxf : Fin64 x) (hx0 : 0 < val x) (hyf : Fin64 y)
    (hy0 : val y ≠ 0) (hx1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0x3ff0000000000000) :
    magFl (word64 x &&& 0x7fffffffffffffff#64) y = false := by
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0.ne'
  have hs := pos_wordD hxf hx0
  have hY1 := word_fin hyf
  have hY2 := word_nonzero hyf hy0
  have hB : ExecFloat.Binary.toNatBits x % 18446744073709551616 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (toNatBits_lt64 x)
  unfold powrGF at hf
  simp only [ax_toNatD, hB, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    bv64_eq_dec _ _ (by norm_num : 0x3ff0000000000000 < 2 ^ 64),
    bv64_eq_dec _ _ (by norm_num : 0x7ff0000000000000 < 2 ^ 64)] at hf
  rw [show (9223372036854775808 : ℕ) = 2 ^ 63 by norm_num] at hf
  simp only [show ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega,
    show ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits y % 2 ^ 63 by omega,
    show ¬ 2 ^ 63 < ExecFloat.Binary.toNatBits x by omega,
    show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 by omega,
    show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 by omega,
    show ¬ ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1 by omega, hY1, hx1, decide_false,
    decide_true, Bool.false_eq_true, ite_false, ite_true] at hf
  exact hf

set_option maxRecDepth 100000 in
/-- **The shell does not fail** where the core does not on finite `x > 0` and finite `y`. -/
theorem powrGF_nf {magF : BitVec 64 → Binary64 → Bool} {x y : Binary64}
    (h : Fin64 y → ∀ ax, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → magF ax y = false) :
    powrGF magF x y = false := by
  have key : ¬ 9218868437227405312 < ExecFloat.Binary.toNatBits x % 9223372036854775808 →
      ¬ ExecFloat.Binary.toNatBits x % 9223372036854775808 < 1 →
      ¬ word64 x &&& 9223372036854775807#64 = 9218868437227405312#64 →
      ExecFloat.Binary.toNatBits y % 9223372036854775808 < 9218868437227405312 →
      magF (word64 x &&& 0x7fffffffffffffff#64) y = false := by
    intro h3 h5 h6 h7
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
    refine h (fin_of_magword h7) _ hfx (lt_of_le_of_ne (hs1 (by rw [hw]; omega)) (Ne.symm (hs3 ?_)))
    rw [hw]; omega
  unfold powrGF
  simp only [ax_toNatD, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  split_ifs <;> try rfl
  simp only [decide_eq_true_eq] at *
  exact key ‹_› ‹_› ‹_› ‹_›

/-- **A run of `powr` that does not fail rounds correctly**, with no axiom. -/
private theorem powr_cr_exact {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {acW : BitVec 64 → Binary64 → BitVec 64} {acF : BitVec 64 → Binary64 → Bool}
    (hAc : PcAcOK acW acF) {x y : Binary64} (hf : powrGF (pcMagFails nf L E acF) x y = false)
    (hd : PowrDom64 x y) : RN64 (powrG (pcMagW nf L E acW) x y) (powR (val x) (val y)) := by
  obtain ⟨hxf, hyf, hx0⟩ := hd
  exact powrG_domD_at _ RN64 rn64_one (fun h1 h2 h3 h4 h5 =>
    (pcMagW_cr hL hE hAc h1 h2 h3 (powrGF_mag hf hxf hx0 hyf h4 h5)).2) ⟨hxf, hyf, hx0⟩

/-- **A run of the program that does not fail rounds correctly**, with no axiom: `powr`'s shell
around the core's call with an accurate path of `PaRef` and the exact path `pxIR`. -/
theorem powrCR_exact {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : Mathri.Log2.L64AccData}
    (hDL : Mathri.Log2.L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) (name : String) {acc : Mathri.IR.Exp [.u64, .u64, .u64] .u64}
    (href : PaRef (fun w => ExecFloat.Binary.ofNatBits w) D acc)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    {x y : Binary64}
    (hf : (powrIR (fun ax y => pcCallIR nf name acc pxIR L E ax y)).failsP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = false)
    (hd : PowrDom64 x y) :
    RN64 ((powrIR (fun ax y => pcCallIR nf name acc pxIR L E ax y)).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))) (powR (val x) (val y)) := by
  rw [powrIR_fails (pcCallIR_fok name hacc _ L E)] at hf
  rw [powrIR_eval (pcCallIR_ok name _ _ L E)]
  exact powr_cr_exact hI hE (pcAc_ok_ref _ hI hDL hD hRn hLin (fun ax y => px_ex _ ax y) href) hf hd

/-- **No run of the program with `y` in `PowNFy` fails**, by the axiom `Mathri.TMD.pow_tmd`:
`powr`'s shell around the core's call with an accurate path of `PaRef` and the exact path
`pxIR`. -/
theorem powrCR_noFail {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words)
    {DL : Mathri.Log2.L64AccData} (hDL : Mathri.Log2.L64AccOK L DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (name : String)
    {acc : Mathri.IR.Exp [.u64, .u64, .u64] .u64}
    (href : PaRef (fun w => ExecFloat.Binary.ofNatBits w) D acc)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (x y : Binary64) (hyN : PowNFy (val y)) :
    (powrIR (fun ax y => pcCallIR nf name acc pxIR L E ax y)).failsP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = false := by
  rw [powrIR_fails (pcCallIR_fok name hacc _ L E)]
  exact powrGF_nf fun fy ax hx hpos => pcMag_nf hI E
    (pcAc_nf_ref _ hI hDL hD hRn hLin
      (fun ax y hx hpos fy hy0 hm => pxIR_nf _ ax y hx hpos fy hy0 hm) href)
    hx hpos fy hyN

end Mathri.Pow
