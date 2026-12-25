/-
The accurate path of the correctly rounded binary64 `log` as one straight-line word program
(`gLnAcc`): from the word `W` that `cr` passes it, the word `lnAcc D W`. It runs the reduction, the
kernel and the sign and magnitude of the binary64 `log2` (`gRed`, `gKer`, `gDiff`), the product of
`T` by the 8 limbs of `C = ⌊log 2·2^256⌋` (`mulLimbs`), of which it drops the 8 low limbs, and the
output (`gOutT`). It is printed as the cold C function `log_accurate` (`lnAccCall`). With the data
checked, it keeps the promise of the accurate path (`lnAccCall_spec`).
-/
module

public import Mathri.IR.LinInline
public import Mathri.Log.F64.CR.Acc
public import Mathri.Log.F64.CR.Spec
public import Mathri.Log2.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Log2 FloatLib.Floats

set_option maxRecDepth 20000

/-- The accurate path, from the word `xb` of `W`. -/
def gLnAcc (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Accurate path of ln x in multi-word integer" <|
    Gen.noted "arithmetic, on W: the bits of x" <|
    Gen.noted "(of x * 2^52 with the sign bit set, for a" <|
    Gen.noted "subnormal x). Table reduction first." <|
    gRed xb
  let k ⇐ Gen.noted "\nKernel: two fixed-point sums whose difference is log2(x)" <|
    gKer D r.1 r.2.1 r.2.2
  let d ⇐ Gen.noted "|difference| and its sign" <|
    gDiff k.2.2.1 k.2.2.2 k.1 k.2.1
  let C ⇐ Gen.noted "\nnatural log: times ln 2 as a 256-bit fraction," <|
    Gen.noted "dropping 8 limbs. Round to nearest." <|
    constLimbs Mathri.Real.ln2N256 8
  let P ⇐ mulLimbs k.2.2.1 d.2 C
  gOutT k.2.2.1 k.2.2.2 d.1 (P.drop 8)

/-- What the word program needs of `W`: `|w|·2^128 ≤ 2^120`, and `T' = 0` or `T' ≥ 2^194`. -/
def LnPre (D : L64AccData) (W : ℕ) : Prop :=
  (l64W ((l64AccRed W).2.2 * D.Rn.getD (l64AccRed W).2.1 0)).1 ≤ 2 ^ 120 ∧
    (lnT (l64AccKer D W).1 (l64AccKer D W).2 = 0 ∨ 2 ^ 194 ≤ lnT (l64AccKer D W).1 (l64AccKer D W).2)

theorem ln2N256_lt : Mathri.Real.ln2N256 < 2 ^ (32 * 8) := by unfold Mathri.Real.ln2N256; norm_num

/-- **The accurate path as a word program.** -/
private theorem gLnAcc_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {xb Wn : ℕ} (hW : Wn < 2 ^ 64) (hP : LnPre D Wn) :
    Spec ρ₀ (gLnAcc D xb) (fun vs => Has vs xb (ow Wn))
      (fun o vs => Has vs o (ow (lnAcc D Wn)) ∧ lnAcc D Wn < 2 ^ 64) := by
  obtain ⟨ha, hT⟩ := hP
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds Wn
  rw [l64AccKer_S] at hT
  set S := l64S D (l64AccRed Wn).1 (l64AccRed Wn).2.1 (l64AccRed Wn).2.2 with hS
  have hA : lnAcc D Wn = l64OutT (lnT S.1 S.2) (decide (S.1 < S.2)) := rfl
  rw [hA]
  unfold gLnAcc
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hW) (fun vs hv => hx.mono hv) fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hH hK hJ hZ ha)
    (fun vs hv => ⟨hr1.mono hv, hr2.mono hv, hr3.mono hv⟩)
    fun k vs2 e2 ⟨hk1, hk2, hk3, hk4, hk5, hk6, hm, hone⟩ => ?_
  refine Spec.gen_step (gDiff_spec ρ₀ (mask := k.2.2.1) (one := k.2.2.2) (S1v := S.1) (S2v := S.2)
      hk2 hk5)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, Limbs.mono hk1 hv, by rw [lval_mono hk1 hv, hk3],
      Limbs.mono hk4 hv, by rw [lval_mono hk4 hv, hk6]⟩)
    fun d vs3 e3 ⟨hd1, hd2, hd3, hd4⟩ => ?_
  refine Spec.gen_step (constLimbs_spec ρ₀ Mathri.Real.ln2N256 8) (fun _ _ => trivial)
    fun C vs4 e4 ⟨hC1, hC2, hC3⟩ => ?_
  rw [Nat.mod_eq_of_lt ln2N256_lt] at hC3
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := k.2.2.1) d.2 C (by rw [hd3, hC2]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hd2 (by ext_tac), Limbs.mono hC1 hv⟩)
    fun P vs5 e5 ⟨hP1, hP2, hP3⟩ => ?_
  rw [lval_mono hd2 (by ext_tac), hd4, lval_mono hC1 e5, hC3] at hP3
  have hPl : (P.drop 8).length = 9 := by simp [hP2, hd3, hC2]
  have hPv : lval vs5 (P.drop 8) = lnT S.1 S.2 := by
    rw [lval_drop hP1, hP3]; rfl
  have hTlt : lnT S.1 S.2 < 2 ^ (32 * 9) := by
    have := lval_lt (Limbs.drop hP1 8); rwa [hPl, hPv] at this
  exact Spec.last (gOutT_spec ρ₀ (decide (S.1 < S.2)) hPl hT)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hd1.mono (by ext_tac),
      Limbs.mono (Limbs.drop hP1 8) hv, by rw [lval_mono (Limbs.drop hP1 8) hv, hPv]⟩)
    fun o vs hv h => ⟨h, l64OutT_lt hTlt hT _⟩

/-- The accurate path on the input word `inp 0`. -/
def gLnAccX (D : L64AccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gLnAcc D x

/-- The accurate path as MathriIR, on the word on top of the context. -/
def lnAccIR (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gLnAccX D 0).1 (gLnAccX D 0).2

/-- **The accurate path in MathriIR**: with a word `W` on top of the context that meets `LnPre`,
the chain evaluates to the binary64 of word `lnAcc D W`. -/
private theorem lnAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W)
    (hP : LnPre D W.toNat) :
    (lnAccIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lnAcc D W.toNat) := by
  have hS : Spec ρ (gLnAccX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lnAcc D W.toNat)) ∧ lnAcc D W.toNat < 2 ^ 64) := by
    unfold gLnAccX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (gLnAcc_spec ρ hD hH W.isLt hP) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold lnAccIR
  generalize hG : gLnAccX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lnAcc D W.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

set_option compiler.extract_closed false in
/-- The accurate path as the cold C function `log_accurate`, on the word on top of the context. -/
def lnAccCall (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["w"]) "log_accurate" .cold
    (lnAccIR D [.u64]) (.tcons (v# 0) .tnil)

/-- What `lnAccCall` computes, as a function of the word. -/
def lnAccF (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (lnAccCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem lnAccCall_ir (D : L64AccData) : AccIR64 (lnAccCall D) (lnAccF D) := by
  intro Γ ρ w
  simp only [lnAccF, lnAccCall, call_top]

private theorem lnAccF_eq {D : L64AccData} (hD : L64LinOK D = true) (hH : l64HorOK D.C = true)
    {w : BitVec 64} (hP : LnPre D w.toNat) :
    lnAccF D w = ExecFloat.Binary.ofNatBits (lnAcc D w.toNat) := by
  rw [lnAccF, lnAccCall, call_top]
  exact lnAccIR_eval _ hD hH _ (word_cons_zero .nil w) hP

/-- **The accurate path as a program keeps its promise** (axiom `Mathri.TMD.log_tmd`), for checked
data. -/
theorem lnAccCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) : LnAccSpec (lnAccF D) := by
  intro x hx hpos
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2).toNat =
    l64AccW x := rfl
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  rw [lnAccF_eq hL hH (by
    rw [hw]; exact ⟨(l64AccKer_err hI hD hx hpos).1, lnAccLin_pre hI hD hx hpos⟩), hw]
  exact lnAcc_spec hI hD hx hpos

end Mathri.Log
