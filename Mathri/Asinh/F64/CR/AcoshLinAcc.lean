/-
The accurate path of the correctly rounded binary64 `acosh` as one straight-line word program
(`gAcCRAcc`): from the word `w` of `x`, the word `acCRAcc DA D w`. As `asinh`'s
(`Mathri.Asinh.gAsAcc`), with `W = A² - P2` and `V = 2·A·(A + S) - P2` (`gAcCRW`, `gAcCRV`). It is
printed as the cold C function `acosh_accurate` (`acCRAccCall`), and keeps the promise of the
accurate path (`acCRAccCall_spec`, axiom `Mathri.TMD.acosh_tmd`).
-/
module

public import Mathri.Asinh.F64.CR.AcoshLinW
public import Mathri.Asinh.F64.CR.AcoshLinPre
public import Mathri.Asinh.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Atan FloatLib.Floats
open Mathri.Log2 (L64AccData L64LinOK l64HorOK gDiff gDiff_spec gOutT gOutT_spec l64OutT_lt
  L64Words L64Inst L64AccOK L64AccOK_spec AccIR64 call_top)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The accurate path, from the word `xb` of `x`. -/
def gAcCRAcc (DA : ArcAccData) (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path: the word of RN(acosh x) from the word of x, in integer \
      arithmetic.\nacosh(x) = log(u)/2 for u = (x + sqrt(x^2 - 1))^2"
      (gCst)
  let a ⇐ Gen.noted "\nDecode x: sign, 2*ea, A (x scaled), P2 = 2^(376 - 2*ea) and W = A^2 - P2"
      (gAcCRW c xb)
  let V ⇐ Gen.noted "\nV = 2*A*(A + sqrt(W)) - P2 = (A + sqrt(W))^2 ~= u*2^(376 - 2*ea)"
      (gAcCRV DA c a.2.2.1 a.2.2.2.1 a.2.2.2.2)
  let r ⇐ Gen.noted "\nlog2 of v = V/2^376: table reduction, then a polynomial kernel"
      (gAsRed D c V)
  let k ⇐ gAsKer D c a.2.1 r.1 r.2.1 r.2.2
  let d ⇐ Gen.noted "\nS1 - S2 ~= log2(u) = log2(V/2^376) + 2*ea in units of 2^-256: take its \
      magnitude and sign"
      (gDiff c.1 c.2.1 k.1 k.2)
  let C ⇐ Gen.noted "\nNatural log and halved: T = |S1 - S2|*floor(log(2)*2^256) / 2^257, about \
      |acosh x|*2^256"
      (constLimbs Mathri.Real.ln2N256 8)
  let P ⇐ mulLimbs c.1 d.2 C
  let T ⇐ gShr c P 8 1 9
  gOutT c.1 c.2.1 a.1 T

/-- **The accurate path as a word program.** -/
private theorem gAcCRAcc_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {DA : ArcAccData} {D : L64AccData}
    (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : AcCRPre DA D w) :
    Spec ρ₀ (gAcCRAcc DA D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (acCRAcc DA D w)) ∧ acCRAcc DA D w < 2 ^ 64) := by
  obtain ⟨hE, hW1, hW2, hV0, hV1, hwf, hS21, hT194⟩ := hP
  obtain ⟨-, hP2, -⟩ := asP2_facts w
  have hV2 : 2 * asA w * (asA w + asSqrt DA (asA w * asA w - asP2 w)) < 2 ^ 382 := by
    have : acCRV DA w = 2 * asA w * (asA w + asSqrt DA (asA w * asA w - asP2 w)) - asP2 w := rfl
    omega
  set V := acCRV DA w with hVd
  obtain ⟨-, hq2, hj, -⟩ := asRed_spec hV0 hV1
  have hea : asEa w ≤ 1024 := by have := arcE_lt w; unfold asEa; omega
  have hKQ : 2 * asEa w + asQ V + 1024 < 2 ^ 13 := by omega
  set S := asLogV D (2 * asEa w) V with hSd
  unfold gAcCRAcc
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gAcCRW_spec ρ₀ (c := c) hw (by omega)) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun a vs2 e2 ⟨hsg, hea2, hA, hP2l, hW⟩ => ?_
  refine Spec.gen_step (gAcCRV_spec ρ₀ (c := c) hDA hW1 hW2 hV2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono hv, hP2l.mono hv, hW.mono hv⟩) fun Vl vs3 e3 hVl => ?_
  refine Spec.gen_step (gAsRed_spec ρ₀ (c := c) hD hV0 hV1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv⟩) fun r vs4 e4 ⟨hq, hjw, hPl⟩ => ?_
  refine Spec.gen_step (gAsKer_spec ρ₀ (c := c) hD hH hKQ hj hwf)
    (fun vs hv => ⟨hc.mono (by ext_tac), hea2.mono (by ext_tac), hq.mono hv, hjw.mono hv, hPl.mono hv⟩)
    fun k vs5 e5 ⟨hS1, hS2⟩ => ?_
  rw [← asLogV_eq, ← hSd] at hS1 hS2
  refine Spec.gen_step (gDiff_spec ρ₀ (mask := c.1) (one := c.2.1) (S1v := S.1) (S2v := S.2) hS1.2.1 hS2.2.1)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hS1.1 hv,
      by rw [lval_mono hS1.1 hv, hS1.2.2], Limbs.mono hS2.1 hv, by rw [lval_mono hS2.1 hv, hS2.2.2]⟩)
    fun d vs6 e6 ⟨_, hd2, hd3, hd4⟩ => ?_
  rw [Mathri.IR.Lin.ite_f (by omega)] at hd4
  have hdL : LV vs6 d.2 9 (S.1 - S.2) := ⟨hd2, hd3, hd4⟩
  refine Spec.gen_step (gConst_spec ρ₀ (c := Mathri.Real.ln2N256) (n := 8) asLn2_lt) (fun _ _ => trivial)
    fun C vs7 e7 hC => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hdL.mono (by ext_tac), hC.mono hv⟩) fun P vs8 e8 hPm => ?_
  have hTo : (S.1 - S.2) * Mathri.Real.ln2N256 / 2 ^ (32 * 8 + 1) = acCRTo DA D w := rfl
  have hTlt : acCRTo DA D w < 2 ^ (32 * 9) := by
    rw [← hTo, Nat.div_lt_iff_lt_mul (by positivity)]
    have h1 := hdL.lt
    have h2 := Nat.mul_lt_mul'' h1 asLn2_lt
    rw [← pow_add] at h2
    calc _ < 2 ^ (32 * 9 + 32 * 8) := h2
      _ ≤ 2 ^ (32 * 9) * 2 ^ (32 * 8 + 1) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 8 (by norm_num) 9 (by rw [hTo]; exact hTlt))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPm.mono hv⟩) fun T vs9 e9 hT => ?_
  rw [hTo] at hT
  exact Spec.last (gOutT_spec ρ₀ (arcS w) hT.2.1 (Or.inr hT194))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), hsg.mono (by ext_tac),
      Limbs.mono hT.1 hv, by rw [lval_mono hT.1 hv, hT.2.2]⟩)
    fun o vs hv h => ⟨h, l64OutT_lt hTlt (Or.inr hT194) _⟩

/-- The accurate path on the input word `inp 0`. -/
def gAcCRAccX (DA : ArcAccData) (D : L64AccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAcCRAcc DA D x

/-- The accurate path as MathriIR, on the word on top of the context. -/
def acCRAccIR (DA : ArcAccData) (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAcCRAccX DA D 0).1 (gAcCRAccX DA D 0).2

/-- **The accurate path in MathriIR**: with a word `w` on top of the context that meets `AcCRPre`, the
chain evaluates to the binary64 of word `acCRAcc DA D w`. -/
private theorem acCRAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {DA : ArcAccData} {D : L64AccData}
    (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {Γ : List Ty}
    (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W) (hP : AcCRPre DA D W.toNat) :
    (acCRAccIR DA D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (acCRAcc DA D W.toNat) := by
  have hS : Spec ρ (gAcCRAccX DA D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (acCRAcc DA D W.toNat)) ∧ acCRAcc DA D W.toNat < 2 ^ 64) := by
    unfold gAcCRAccX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (gAcCRAcc_spec ρ hDA hD hH W.isLt hP) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold acCRAccIR
  generalize hG : gAcCRAccX DA D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (acCRAcc DA D W.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

set_option compiler.extract_closed false in
/-- The accurate path as the cold C function `acosh_accurate`, on the word on top of the context. -/
def acCRAccCall (DA : ArcAccData) (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "acosh_accurate" .cold (acCRAccIR DA D [.u64]) (.tcons (.var .zero) .tnil)

/-- What `acCRAccCall` computes, as a function of the word. -/
def acCRAccF (DA : ArcAccData) (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (acCRAccCall DA D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem acCRAccCall_ir (DA : ArcAccData) (D : L64AccData) : AccIR64 (acCRAccCall DA D) (acCRAccF DA D) := by
  intro Γ ρ w
  rw [acCRAccF, acCRAccCall]
  exact (call_top _ _ _ _ w ρ).trans (call_top _ _ _ _ w .nil).symm

private theorem acCRAccF_eq {DA : ArcAccData} {D : L64AccData} (hDA : ArcLinOK DA = true) (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {w : BitVec 64} (hP : AcCRPre DA D w.toNat) :
    acCRAccF DA D w = ExecFloat.Binary.ofNatBits (acCRAcc DA D w.toNat) := by
  rw [acCRAccF, acCRAccCall, call_top]
  exact acCRAccIR_eval _ hDA hD hH _ (word_cons_zero .nil w) hP

/-- **The accurate path as a program keeps its promise** (axiom `Mathri.TMD.acosh_tmd`), for checked
data. -/
theorem acCRAccCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) {DA : ArcAccData} (hDA : ArcAccInst DA)
    (hDL : ArcLinOK DA = true) : AcCRAccSpec (acCRAccF DA D) := by
  intro x hx hlo
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  rw [acCRAccF_eq hDL hL hH (by rw [sp64_bits]; exact acCRPre_of hI hD hDA hx hlo), sp64_bits]
  exact acCRAcc_spec hI hD hDA hx hlo

end Mathri.Asinh
