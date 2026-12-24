/-
**`pow_in` and `powr_in` enclose `x^y` strictly** where a run does not fail, with no axiom, and no
run with `y` an integer from `-180` to `13113` fails (axiom `Mathri.TMD.pow_in_tmd`), in the model:
the shells around the core's ends (`Mathri.Pow.powGI_dom_at`, `Mathri.Pow.powGI_ends`), the core's
word an enclosure of `|x|^y` where it does not fail (`Mathri.Pow.pcMagInW_in`), with the interval
accurate path and its exact check (`Mathri.Pow.pcAcIn_in`, `Mathri.Pow.pcAcIn_nf`).
-/
module

public import Mathri.Pow.F64.IN.Shell
public import Mathri.Pow.F64.IN.Core
public import Mathri.Pow.Spec
public import Mathri.Pow.F64.CR.NoFail
public import Mathri.Pow.F64.CR.SpecR
import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words E64Inst)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK)

variable {nf : Bool}

/-- The interval accurate path never fails. -/
theorem paAccInIR_nf (D : PAccData) (ρ : Mathri.IR.Env [.u64, .u64, .u64]) :
    (paAccInIR D [.u64, .u64, .u64]).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  Mathri.IR.Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

/-- The core of `pow_in`, `powr_in` (and of `pown_in` for `|n| ≤ 2^53`) as a model. -/
abbrev pcMagInM (nf : Bool) (L : L64Words) (E : E64Words) (acc : Exp [.u64, .u64, .u64] .u64) :
    BitVec 64 → Binary64 → BitVec 64 :=
  pcMagInW nf L E (pcAcInW (fun w => ExecFloat.Binary.ofNatBits w) acc)

/-- Where the core fails. -/
abbrev pcMagInF (nf : Bool) (L : L64Words) (E : E64Words) (acc : Exp [.u64, .u64, .u64] .u64) :
    BitVec 64 → Binary64 → Bool :=
  pcMagInFails nf L E (pcAcInFails (fun w => ExecFloat.Binary.ofNatBits w) acc)

/-- **The core encloses `|x|^y`**, on finite `y ≠ 0` where it does not fail, with no axiom. -/
theorem pcMagInM_in {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {acc : Exp [.u64, .u64, .u64] .u64}
    (href : PaInRef (fun w => ExecFloat.Binary.ofNatBits w) D acc) :
    ∀ ax (y : Binary64), Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y → val y ≠ 0 →
      pcMagInF nf L E acc ax y = false →
      InN64 (pcMagInM nf L E acc ax y).toNat (val (ofW64 ax) ^ val y) :=
  fun _ _ h1 h2 h3 h4 hf =>
    pcMagInW_in hL hE (pcAcIn_in_ref _ hL hDL hD hRn hLin href) h1 h2 h3 h4 hf

set_option maxRecDepth 100000 in
/-- **The core does not fail** on finite `x > 0` and finite `y` in `PowNFy` (axiom
`Mathri.TMD.pow_in_tmd`). -/
theorem pcMagInM_nf {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {acc : Exp [.u64, .u64, .u64] .u64}
    (href : PaInRef (fun w => ExecFloat.Binary.ofNatBits w) D acc) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hyN : PowNFy (val y)) :
    pcMagInF nf L E acc ax y = false := by
  have hAc : PcAcNF (pcAcInFails (fun w => ExecFloat.Binary.ofNatBits w) acc) :=
    fun ax y hx hpos fy hyN hbe1 hbe2 hyL =>
      pcAcIn_nf_ref _ hL hDL hD hRn hLin href hx hpos fy hyN hbe1 hbe2 hyL
  unfold pcMagInF pcMagInFails
  split_ifs with h1 hs
  · rfl
  · unfold pcCoreInFails
    by_cases ht : pcTiny y = true
    · rw [ite_eq_left ht]
    rw [ite_eq_right ht]
    have hyw : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x43f0000000000000 := by
      rw [ax_toNatD] at hs; exact of_decide_eq_true hs
    have hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 :=
      not_lt.1 fun h => ht ((pcTiny_iff y).2 h)
    have hbe2 := be_le_1086 hyw
    have hy : |val y| ≤ 2 ^ 64 := by
      have h1 := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 hyw
      have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
      rw [h2] at h1; exact h1.le
    obtain ⟨fth, hcr⟩ := pd_crude hL hx hpos fy hy
    obtain ⟨⟨fa, va⟩, ⟨fb, vb⟩, -, -⟩ := pcConst_spec
    unfold pcBodyInFails
    by_cases c1 : val (pdTh nf L ax y) < 1025
    · rw [ite_eq_left ((lt_dec fth fa).2 (by rw [va]; exact c1))]
      by_cases c2 : -1076 < val (pdTh nf L ax y)
      · rw [ite_eq_left ((lt_dec fb fth).2 (by rw [vb]; exact c2))]
        have hF : pcAcInFails (fun w => ExecFloat.Binary.ofNatBits w) acc ax y = false := by
          refine hAc ax y hx hpos fy hyN hbe1 hbe2 ?_
          have h3 : |val (pdTh nf L ax y)| ≤ 1076 :=
            abs_le.2 ⟨by linarith only [c2], by linarith only [c1]⟩
          obtain ⟨h4, h5⟩ := abs_le.1 hcr
          rw [abs_le]; constructor <;> linarith only [c1, c2, h3, h4, h5]
        simp only [hF, ite_self]
      · rw [ite_eq_right fun h => c2 (by have := (lt_dec fb fth).1 h; rwa [vb] at this)]
    · rw [ite_eq_right fun h => c1 (by have := (lt_dec fth fa).1 h; rwa [va] at this)]
  · rfl

/-- **`pow_in`'s model encloses `x^y` strictly** where it does not fail; no run with `y` in
`PowNFy` fails. -/
theorem powGI_in {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {acc : Exp [.u64, .u64, .u64] .u64}
    (href : PaInRef (fun w => ExecFloat.Binary.ofNatBits w) D acc) :
    PowSpec64In (fun x y => ((powGI (pcMagInM nf L E acc) x y).1,
      (powGI (pcMagInM nf L E acc) x y).2.1))
      (powGF (pcMagInF nf L E acc)) := by
  refine ⟨fun x y hd hf => ?_, (powGI_ends _).1, (powGI_ends _).2, fun x y hyN => ?_⟩
  · obtain ⟨hxf, hyf, hx0, hdom⟩ := hd
    exact powGI_dom_at _ (fun h1 h2 h3 h4 h5 => pcMagInM_in hL hE hDL hD hRn hLin href _ y h1 h2
      h3 h4
      (powGF_mag hf hxf hx0 hyf h4 h5 hdom)) ⟨hxf, hyf, hx0, hdom⟩
  · exact powGF_nf fun fy ax hx hpos => pcMagInM_nf hL E hDL hD hRn hLin href hx hpos fy hyN

/-- **`powr_in`'s model encloses `x^y` strictly** where it does not fail; no run with `y` in
`PowNFy` fails. -/
theorem powrGI_in {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {acc : Exp [.u64, .u64, .u64] .u64}
    (href : PaInRef (fun w => ExecFloat.Binary.ofNatBits w) D acc) :
    PowrSpec64In (fun x y => ((powrGI (pcMagInM nf L E acc) x y).1,
      (powrGI (pcMagInM nf L E acc) x y).2.1))
      (powrGF (pcMagInF nf L E acc)) := by
  refine ⟨fun x y hd hf => ?_, (powrGI_ends _).1, (powrGI_ends _).2, fun x y hyN => ?_⟩
  · obtain ⟨hxf, hyf, hx0⟩ := hd
    exact powrGI_dom_at _ (fun h1 h2 h3 h4 h5 => pcMagInM_in hL hE hDL hD hRn hLin href _ y h1 h2
      h3 h4
      (powrGF_mag hf hxf hx0 hyf h4 h5)) ⟨hxf, hyf, hx0⟩
  · exact powrGF_nf fun fy ax hx hpos => pcMagInM_nf hL E hDL hD hRn hLin href hx hpos fy hyN

/-! ## The program -/

/-- **`pow_in`'s run fails only where the core does, in its branch.** -/
theorem powIRI_fails {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64}
    {magFl : BitVec 64 → Binary64 → Bool} (hf : PdMagFOK mag magFl) (x y : Binary64) :
    (powIRI mag).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powGF magFl x y := by
  simp only [powIRI, dupIR64, magIR64, Exp.failsP, Exp.evalP, Env.get, hf, yOddDIR_eval,
    yNotIntDIR_eval, yOddDIR_nfv, yNotIntDIR_nfv, Bool.false_or, Bool.or_false, ite_self]
  simp only [powGF, word64]

/-- **`powr_in`'s run fails only where the core does, in its branch.** -/
theorem powrIRI_fails {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64}
    {magFl : BitVec 64 → Binary64 → Bool} (hf : PdMagFOK mag magFl) (x y : Binary64) :
    (powrIRI mag).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powrGF magFl x y := by
  simp only [powrIRI, dupIR64, magIR64, Exp.failsP, Exp.evalP, Env.get, hf, Bool.false_or,
    Bool.or_false, ite_self]
  simp only [powrGF, word64]

end Mathri.Pow
