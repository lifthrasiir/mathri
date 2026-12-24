/-
**`pown_in` encloses `x^n` strictly** where a run does not fail, with no axiom, and no run with
`-180 ≤ n ≤ 13113` fails (axiom `Mathri.TMD.pow_in_tmd`), in the model:

* `|n| ≤ 2^53`: `pow_in`'s core on the exact `RN(n)` (`Mathri.Pow.pcMagInM_in`, and
  `Mathri.Pow.pcMagInM_nf` for no failure);
* otherwise `pown_cr`'s `th`, `tl` from the split `n = nh + nl` (`pn_crude`, `pn_t`) meet the bounds
  of `pow_in`'s steps from `th`, `tl` on (`Mathri.Pow.pcBodyIn_in`), and the interval accurate path
  on `Y = |n|`, `E = 1075 (+ 2048)` encloses `x^n` where it does not fail (`paOutIn_spec`, with no
  axiom).
-/
module

public import Mathri.Pow.F64.IN.FnN
public import Mathri.Pow.F64.IN.Spec
public import Mathri.Pow.F64.CR.ShellN
import Mathri.Pow.F64.CR.SpecN
public import Mathri.Pow.F64.Split
import Mathri.Pow.F64.ShellN
import Mathri.Pow.F64.CR.AccSpec
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Exp2 (E64Words E64Inst)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK l64AccW l64AccLin_pre)

variable {nf : Bool}

set_option exponentiation.threshold 2000

/-! ## `n` -/

private theorem n_abs64 (n : BitVec 64) : |(n.toInt : ℝ)| < 2 ^ 64 := by
  have h1 := BitVec.toInt_lt (x := n)
  have h2 := BitVec.le_toInt (x := n)
  have : |n.toInt| < 2 ^ 64 := by rw [abs_lt]; constructor <;> push_cast at h1 h2 <;> omega
  rw [← Int.cast_abs]; exact_mod_cast this

/-! ## The accurate path for `|n| > 2^53` -/

set_option maxRecDepth 100000 in
private theorem pncAccInF_eq (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax : BitVec 64} (n : BitVec 64) (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (hyL : |(n.toInt : ℝ) * Real.logb 2 (val (ofW64 ax))| ≤ 1100) :
    pncAccF pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) n =
      ow (paAccInYE D (l64AccW (ofW64 ax)) (pncY n).toNat (pncE n).toNat) := by
  have hW : (pcWW ax).toNat = l64AccW (ofW64 ax) := pcWW_toNat ax
  obtain ⟨e1, e2, e3, e4⟩ := pncYE n
  have hP : PPre D (pcWW ax).toNat (pncY n).toNat (pncE n).toNat := by
    rw [hW]
    exact ⟨by rw [hRn]; exact (l64AccLin_pre hI hDL hx hpos).1, e3, e2, e1,
      (paToff_err e1 e4 (n_abs64 n) hyL (paLog_err hI hDL hD hRn hx hpos)).2⟩
  have h := paAccInIR_eval pool hLin (Γ := [.u64, .u64, .u64])
    (.cons (pcWW ax) (.cons (pncY n) (.cons (pncE n) .nil)))
    (Lin.word_cons_zero _ _) (by rw [Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero]) hP
  unfold pncAccF
  rw [h, hW]

set_option maxRecDepth 100000 in
/-- **`pown_in`'s accurate path encloses `x^n`** where it does not fail, with no axiom. -/
private theorem pncAcIn_in (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax : BitVec 64} (n : BitVec 64) (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (hyL : |(n.toInt : ℝ) * Real.logb 2 (val (ofW64 ax))| ≤ 1100)
    (hf : pncAcInFails pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) n = false) :
    InN64 (pncAcInW pool (paAccInIR D [.u64, .u64, .u64]) (pcWW ax) n).toNat
      ((2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (val (ofW64 ax)))) := by
  have hA := pncAccInF_eq pool hI hDL hD hRn hLin n hx hpos hyL
  unfold pncAcInFails at hf
  unfold pncAcInW
  rw [hf]
  simp only [Bool.false_eq_true, ite_false]
  rw [hA] at hf ⊢
  obtain ⟨e1, -, e3, e4⟩ := pncYE n
  obtain ⟨hR, hs⟩ := paAccYE_near hI hDL hD hRn hx hpos e1 e4 (n_abs64 n) hyL
  set R := paAccInYE D (l64AccW (ofW64 ax)) (pncY n).toNat (pncE n).toNat with hRd
  have hlt : R < 2 ^ 64 := by
    rw [hRd]
    unfold paAccInYE
    simp only
    by_cases hc : 3072 ≤ paT D (l64AccW (ofW64 ax)) (pncY n).toNat (pncE n).toNat / 2 ^ 256
    · unfold paOutIn; rw [ite_eq_left hc]; norm_num
    · exact paOutIn_lt64 (by omega) (by omega)
  rw [ow_toNat hlt] at hf ⊢
  have h63 : R < 2 ^ 63 := by
    have := of_decide_eq_false hf
    rw [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl] at this
    omega
  rw [← pd_rpow hpos]
  exact (paOutIn_spec hR hs).1 h63

/-! ## The core -/

set_option maxRecDepth 100000 in
/-- **The core's word encloses `|x|^n`** unless it fails: `pow_in`'s core for `|n| ≤ 2^53`, else
`pow_in`'s steps from the split exponent's `th`, `tl` on. -/
theorem pncMagInW_in {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {accP : Exp [.u64, .u64, .u64] .u64}
    (href : PaInRef (fun w => ExecFloat.Binary.ofNatBits w) D accP) {ax n : BitVec 64}
    (hn : n ≠ 0) (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax))
    (hf : pncMagInFails nf L E (pcMagInF nf L E accP)
      (pncAcInFails (fun w => ExecFloat.Binary.ofNatBits w)
      (paAccInIR D [.u64, .u64, .u64])) ax n = false) :
    InN64 (pncMagInW nf L E (pcMagInM nf L E accP)
        (pncAcInW (fun w => ExecFloat.Binary.ofNatBits w) (paAccInIR D [.u64, .u64, .u64]))
          ax n).toNat
      (val (ofW64 ax) ^ n.toInt) := by
  unfold pncMagInW
  unfold pncMagInFails at hf
  by_cases hs : pncSmall n = true
  · rw [ite_eq_left hs] at hf ⊢
    obtain ⟨fy, vy⟩ := cvt64_small ((pncSmall_iff n).1 hs)
    have hy0 : val (cvt64F n) ≠ 0 := by
      rw [vy]; exact_mod_cast fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
    have h := pcMagInM_in (nf := nf) hL hE hDL hD hRn hLin href ax (cvt64F n) hx hpos fy hy0 hf
    rwa [vy, Real.rpow_intCast] at h
  rw [ite_eq_right hs] at hf ⊢
  by_cases h1 : ax = 0x3ff0000000000000#64
  · subst h1
    rw [ite_eq_left (decide_eq_true rfl)]
    obtain ⟨⟨-, v1⟩, -, -⟩ := one_words
    rw [show (0xbff0000000000000#64).toNat = 0x3ff0000000000000 + 2 ^ 63 from rfl]
    exact inN_exact (by norm_num) (by
      rw [show ofW64 0x3ff0000000000000#64 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 from rfl,
        v1, one_zpow])
  rw [ite_eq_right (by simpa using h1)] at hf ⊢
  obtain ⟨fh, fl, hsum, hnl, hrel, hnh⟩ := pn_split n
  have hX : val (ofW64 ax) ^ n.toInt =
      (2 : ℝ) ^ ((val (cvt64F n) + val (pnNl n)) * Real.logb 2 (val (ofW64 ax))) := by
    rw [hsum, ← Real.rpow_intCast, pd_rpow hpos]
  rw [hX]
  obtain ⟨fth, hcr⟩ := pn_crude hL hx hpos fh fl hnh hnl hrel
  unfold pncBigInW
  unfold pncBigInFails at hf
  refine pcBodyIn_in hE fth hcr (fun hth => ?_) (fun h1 h2 hF => ?_) hf
  · obtain ⟨-, ftl, htl, het⟩ := pn_t hL hx hpos fh fl hnh hnl hrel (hth.trans (by norm_num))
    exact ⟨ftl, htl, het⟩
  · rw [hsum] at hcr ⊢
    refine pncAcIn_in _ hL hDL hD hRn hLin n hx hpos ?_ hF
    set th := val (pnTh nf L ax (cvt64F n) (pnNl n))
    have h3 : |th| ≤ 1076 := abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩
    have h4 : 1 / 2 ^ 40 * |th| ≤ 1 / 2 ^ 40 * 1076 := mul_le_mul_of_nonneg_left h3 (by norm_num)
    obtain ⟨h5, h6⟩ := abs_le.1 hcr
    rw [abs_le]; constructor <;> linarith only [h1, h2, h4, h5, h6]

/-- The core of `pown_in` as a model, and where it fails. -/
abbrev pncMagInM (nf : Bool) (L : L64Words) (E : E64Words) (accP : Exp [.u64, .u64, .u64] .u64)
    (D : PAccData) :
    BitVec 64 → BitVec 64 → BitVec 64 :=
  pncMagInW nf L E (pcMagInM nf L E accP)
    (pncAcInW (fun w => ExecFloat.Binary.ofNatBits w) (paAccInIR D [.u64, .u64, .u64]))

abbrev pncMagInF (nf : Bool) (L : L64Words) (E : E64Words) (accP : Exp [.u64, .u64, .u64] .u64)
    (D : PAccData) :
    BitVec 64 → BitVec 64 → Bool :=
  pncMagInFails nf L E (pcMagInF nf L E accP)
    (pncAcInFails (fun w => ExecFloat.Binary.ofNatBits w) (paAccInIR D [.u64, .u64, .u64]))

/-- **`pown_in`'s model encloses `x^n` strictly** where it does not fail; no run with
`-180 ≤ n ≤ 13113` fails. -/
theorem pownGI_in {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {accP : Exp [.u64, .u64, .u64] .u64}
    (href : PaInRef (fun w => ExecFloat.Binary.ofNatBits w) D accP) :
    PownSpec64In (fun x n => ((pownGI (pncMagInM nf L E accP D) x n).1,
      (pownGI (pncMagInM nf L E accP D) x n).2.1))
      (pownGF (pncMagInF nf L E accP D)) := by
  refine ⟨fun x n hxf hx0 hf => ?_, (pownGI_ends _).1, (pownGI_ends _).2, fun x n hn1 hn2 => ?_⟩
  · exact pownGI_dom_at _ (fun hn h1 h2 =>
      pncMagInW_in hL hE hDL hD hRn hLin href hn h1 h2 (pownGF_mag hf hxf hx0 hn)) hxf hx0
  · refine pownGF_nf (fun ax hx hpos => ?_) x
    show pncMagInFails _ _ _ _ _ _ _ = false
    have hs : |n.toInt| ≤ 2 ^ 53 := abs_le.2 ⟨by omega, by omega⟩
    unfold pncMagInFails
    rw [ite_eq_left ((pncSmall_iff n).2 hs)]
    obtain ⟨fy, vy⟩ := cvt64_small hs
    exact pcMagInM_nf hL E hDL hD hRn hLin href hx hpos fy ⟨n.toInt, vy, hn1, hn2⟩

/-! ## The program -/

set_option maxRecDepth 100000 in
private theorem pncMagInWIR_eval (powName : String) (accP acc : Exp [.u64, .u64, .u64] .u64)
    (L : L64Words)
    (E : E64Words) (ax n : BitVec 64) :
    (pncMagInWIR nf powName accP acc L E).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons ax .nil)) =
      pncMagInW nf L E (pcMagInW nf L E (pcAcInW (fun w => ExecFloat.Binary.ofNatBits w) accP))
        (pncAcInW (fun w => ExecFloat.Binary.ofNatBits w) acc) ax n := by
  simp only [pncMagInWIR, Exp.evalP, Env.get, pcInCallIR_ok powName accP L E, pncBigInIR_eval]
  rfl

set_option maxRecDepth 100000 in
private theorem pncMagInWIR_fails (powName : String) {accP acc : Exp [.u64, .u64, .u64] .u64}
    (haccP : ∀ ρ, accP.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false) (L : L64Words)
    (E : E64Words) (ax n : BitVec 64) :
    (pncMagInWIR nf powName accP acc L E).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons ax .nil)) =
      pncMagInFails nf L E (pcMagInFails nf L E
        (pcAcInFails (fun w => ExecFloat.Binary.ofNatBits w) accP))
        (pncAcInFails (fun w => ExecFloat.Binary.ofNatBits w) acc) ax n := by
  simp only [pncMagInWIR, Exp.failsP, Exp.evalP, Env.get, pcInCallIR_fok powName haccP L E,
    pncBigInIR_fails _ hacc, Bool.false_or, Bool.or_false]
  rfl

theorem pncInCallIR_ok (name powName : String) (accP acc : Exp [.u64, .u64, .u64] .u64)
    (L : L64Words)
    (E : E64Words) :
    PnMagOK (fun ax n => pncInCallIR nf name powName accP acc L E ax n)
      (pncMagInW nf L E (pcMagInW nf L E (pcAcInW (fun w => ExecFloat.Binary.ofNatBits w) accP))
        (pncAcInW (fun w => ExecFloat.Binary.ofNatBits w) acc)) := by
  intro Γ' ax n ρ
  unfold pncInCallIR
  exact pncMagInWIR_eval powName accP acc L E _ _

theorem pncInCallIR_fok (name powName : String) {accP acc : Exp [.u64, .u64, .u64] .u64}
    (haccP : ∀ ρ, accP.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false) (L : L64Words)
    (E : E64Words) :
    PnMagFOK (fun ax n => pncInCallIR nf name powName accP acc L E ax n)
      (pncMagInFails nf L E (pcMagInFails nf L E
        (pcAcInFails (fun w => ExecFloat.Binary.ofNatBits w) accP))
        (pncAcInFails (fun w => ExecFloat.Binary.ofNatBits w) acc)) := by
  intro Γ' ax n ρ
  unfold pncInCallIR
  rw [pnCall_fails, pncMagInWIR_fails powName haccP hacc]

/-- **`pown_in`'s run fails only where the core does, in its branch.** -/
theorem pownIRI_fails {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64}
    {magFl : BitVec 64 → BitVec 64 → Bool} (hf : PnMagFOK mag magFl)
        (x : Binary64) (n : BitVec 64) :
    (pownIRI mag).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pownGF magFl x n := by
  simp only [pownIRI, dupIR64, magIR64, Exp.failsP, Exp.evalP, Env.get, hf, Bool.false_or,
    Bool.or_false, ite_self]
  simp only [pownGF, word64]

end Mathri.Pow
