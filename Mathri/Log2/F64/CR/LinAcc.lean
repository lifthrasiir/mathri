/-
The accurate path of the correctly rounded binary64 `log2` as one straight-line word program
(`gAcc`): from the word `W` that `cr` passes it, the word `l64Acc D W`. It runs the reduction
(`gRed`), the kernel (`gKer`) and the output (`gFin`), and is printed as the cold C function
`log2_accurate` (`accCall`). With the data checked, it keeps the promise of the accurate path
(`accCall_spec`): what the word program needs of `W` (`L64Pre`) holds on every word `cr` passes it
(`l64AccLin_pre`), and there the word is `RN(log2 x)` (`l64Acc_spec`).
-/
module

public import Mathri.IR.LinInline
public import Mathri.Log2.F64.CR.LinOut
public import Mathri.Log2.F64.CR.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Exp2 FloatLib.Floats

/-- The accurate path, from the word `xb` of `W`. -/
def gAcc (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Accurate path of log2(x) in multi-word integer"
      <| Gen.noted "arithmetic (32-bit limbs), on W: the bits of x"
      <| Gen.noted "(of x * 2^52 with the sign bit set, for a subnormal x)."
      (gRed xb)
  let k ⇐ gKer D r.1 r.2.1 r.2.2
  gFin k.2.2.1 k.2.2.2 k.1 k.2.1

/-- What the word program needs of `W`: `|w|·2^128 ≤ 2^120`, and `S1 = S2` or `|S1 - S2| ≥ 2^194`. -/
def L64Pre (D : L64AccData) (W : ℕ) : Prop :=
  (l64W ((l64AccRed W).2.2 * D.Rn.getD (l64AccRed W).2.1 0)).1 ≤ 2 ^ 120 ∧
    ((l64AccKer D W).1 = (l64AccKer D W).2 ∨ 2 ^ 194 + (l64AccKer D W).2 ≤ (l64AccKer D W).1 ∨
      2 ^ 194 + (l64AccKer D W).1 ≤ (l64AccKer D W).2)

/-- **The accurate path as a word program.** -/
private theorem gAcc_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {xb Wn : ℕ} (hW : Wn < 2 ^ 64) (hP : L64Pre D Wn) :
    Spec ρ₀ (gAcc D xb) (fun vs => Has vs xb (ow Wn))
      (fun o vs => Has vs o (ow (l64Acc D Wn)) ∧ l64Acc D Wn < 2 ^ 64) := by
  obtain ⟨ha, hT⟩ := hP
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds Wn
  rw [l64AccKer_S] at hT
  have hA : l64Acc D Wn = l64Out (l64S D (l64AccRed Wn).1 (l64AccRed Wn).2.1 (l64AccRed Wn).2.2).1
      (l64S D (l64AccRed Wn).1 (l64AccRed Wn).2.1 (l64AccRed Wn).2.2).2 := rfl
  rw [hA]
  unfold gAcc
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hW) (fun vs hv => hx.mono hv) fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hH hK hJ hZ ha)
    (fun vs hv => ⟨hr1.mono hv, hr2.mono hv, hr3.mono hv⟩)
    fun k vs2 e2 ⟨hk1, hk2, hk3, hk4, hk5, hk6, hm, hone⟩ => ?_
  have hlt := l64Out_lt (by have h1 := lval_lt hk1; rwa [hk2, hk3] at h1)
    (by have h2 := lval_lt hk4; rwa [hk5, hk6] at h2) hT
  refine Spec.last (gFin_spec ρ₀ hk2 hk5 hT)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, Limbs.mono hk1 hv, by rw [lval_mono hk1 hv, hk3],
      Limbs.mono hk4 hv, by rw [lval_mono hk4 hv, hk6]⟩)
    fun o vs hv h => ⟨h, hlt⟩

/-- The accurate path on the input word `inp 0`. -/
def gAccX (D : L64AccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAcc D x

/-- The accurate path as MathriIR, on the word on top of the context. -/
def accIR (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccX D 0).1 (gAccX D 0).2

/-- **The accurate path in MathriIR**: with a word `W` on top of the context that meets `L64Pre`,
the chain evaluates to the binary64 of word `l64Acc D W`. -/
private theorem accIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W)
    (hP : L64Pre D W.toNat) :
    (accIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (l64Acc D W.toNat) := by
  have hS : Spec ρ (gAccX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (l64Acc D W.toNat)) ∧ l64Acc D W.toNat < 2 ^ 64) := by
    unfold gAccX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (gAcc_spec ρ hD hH W.isLt hP) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold accIR
  generalize hG : gAccX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (l64Acc D W.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- A call on the word on top of the context runs its body on that word alone. Stated for any body:
on `accIR` itself the kernel would unfold the whole program to check it. -/
theorem call_top (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} {t : Ty} (name : String) (h : Inline)
    (body : Exp [.u64] t) (w : BitVec 64) (ρ : Env Γ) {names : List String} :
    (Exp.call (ps := [.u64]) name h body (.tcons (v# 0) .tnil) names).evalP pool (.cons w ρ) =
      body.evalP pool (.cons w .nil) := rfl

set_option compiler.extract_closed false in
/-- The accurate path as the cold C function `log2_accurate`, on the word on top of the context. -/
def accCall (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["w"]) "log2_accurate" .cold
    (accIR D [.u64]) (.tcons (v# 0) .tnil)

/-- What `accCall` computes, as a function of the word. -/
def accF (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (accCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem accCall_ir (D : L64AccData) : AccIR64 (accCall D) (accF D) := by
  intro Γ ρ w
  simp only [accF, accCall, call_top]

private theorem accF_eq {D : L64AccData} (hD : L64LinOK D = true) (hH : l64HorOK D.C = true) {w : BitVec 64}
    (hP : L64Pre D w.toNat) : accF D w = ExecFloat.Binary.ofNatBits (l64Acc D w.toNat) := by
  rw [accF, accCall, call_top]
  exact accIR_eval _ hD hH _ (word_cons_zero .nil w) hP

/-- **The accurate path as a program keeps its promise** (axiom `Mathri.TMD.log2_tmd`), for checked
data. -/
theorem accCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) : L64AccSpec (accF D) := by
  intro x hx hpos
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2).toNat =
    l64AccW x := rfl
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  rw [accF_eq hL hH (by rw [hw]; exact l64AccLin_pre hI hD hx hpos), hw]
  exact l64Acc_spec hI hD hx hpos

end Mathri.Log2
