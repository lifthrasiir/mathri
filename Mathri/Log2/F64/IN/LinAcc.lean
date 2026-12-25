/-
The accurate path of the binary64 `log2_in` as one straight-line word program (`gAccIn`): `cr`'s
reduction (`gRed`) and kernel (`gKer`), then the truncating output (`gFinZ`), printed as the cold C
function `log2_accurate_in` (`accInCall`). On every word `log2_in` passes it, it gives the word
`l64AccIn D W`, whose ends enclose `log2 x` (`accInCall_spec`).
-/
module

public import Mathri.Log2.F64.CR.LinAcc
public import Mathri.Log2.F64.IN.LinOut
public import Mathri.Log2.F64.IN.AccOut

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.Exp2 FloatLib.Floats

/-- The accurate path of `log2_in`, from the word `xb` of `W`. -/
def gAccIn (D : L64AccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Accurate path: reduce the argument (as in the _cr function)."
    (gRed xb)
  let k ⇐ Gen.noted "\nKernel: two fixed-point values that bracket log2(x)."
    (gKer D r.1 r.2.1 r.2.2)
  gFinZ k.2.2.1 k.2.2.2 k.1 k.2.1

/-- **The accurate path of `log2_in` as a word program.** -/
private theorem gAccIn_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {xb Wn : ℕ} (hW : Wn < 2 ^ 64) (hP : L64Pre D Wn) :
    Spec ρ₀ (gAccIn D xb) (fun vs => Has vs xb (ow Wn))
      (fun o vs => Has vs o (ow (l64AccIn D Wn))) := by
  obtain ⟨ha, hT⟩ := hP
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds Wn
  rw [l64AccKer_S] at hT
  have hA : l64AccIn D Wn = l64OutZ (l64S D (l64AccRed Wn).1 (l64AccRed Wn).2.1 (l64AccRed Wn).2.2).1
      (l64S D (l64AccRed Wn).1 (l64AccRed Wn).2.1 (l64AccRed Wn).2.2).2 := rfl
  rw [hA]
  unfold gAccIn
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hW) (fun vs hv => hx.mono hv) fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hH hK hJ hZ ha)
    (fun vs hv => ⟨hr1.mono hv, hr2.mono hv, hr3.mono hv⟩)
    fun k vs2 e2 ⟨hk1, hk2, hk3, hk4, hk5, hk6, hm, hone⟩ => ?_
  exact Spec.last (gFinZ_spec ρ₀ hk2 hk5 hT)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, Limbs.mono hk1 hv, by rw [lval_mono hk1 hv, hk3],
      Limbs.mono hk4 hv, by rw [lval_mono hk4 hv, hk6]⟩)
    fun o vs hv h => h

/-- The accurate path of `log2_in` on the input word `inp 0`. -/
def gAccInX (D : L64AccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAccIn D x

/-- The accurate path of `log2_in` as MathriIR, on the word on top of the context. -/
def accInIR (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccInX D 0).1 (gAccInX D 0).2

private theorem accInIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W)
    (hP : L64Pre D W.toNat) (hlt : l64AccIn D W.toNat < 2 ^ 64) :
    (accInIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (l64AccIn D W.toNat) := by
  have hS : Spec ρ (gAccInX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (l64AccIn D W.toNat))) := by
    unfold gAccInX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (gAccIn_spec ρ hD hH W.isLt hP) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold accInIR
  generalize hG : gAccInX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (l64AccIn D W.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

set_option compiler.extract_closed false in
/-- The accurate path of `log2_in` as the cold C function `log2_accurate_in`. -/
def accInCall (D : L64AccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "log2_accurate_in" .cold (accInIR D [.u64]) (.tcons (v# 0) .tnil)

/-- What `accInCall` computes, as a function of the word. -/
def accInF (D : L64AccData) (w : BitVec 64) : Binary64 :=
  (accInCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem accInCall_ir (D : L64AccData) : AccIR64 (accInCall D) (accInF D) := by
  intro Γ ρ w
  simp only [accInF, accInCall, call_top]

set_option maxRecDepth 8000 in
/-- **The accurate path of `log2_in` as a program encloses `log2 x`** (axiom
`Mathri.TMD.log2_in_tmd`), for checked data, off the powers of two. -/
theorem accInCall_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) (htmd : Mathri.TMD.Log2InTMD) {x : Binary64}
    (hx : Fin64 x) (hpos : 0 < val x) (hp2 : ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n) :
    Fin64 (accInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2)) ∧
      Encl (endsSF (accInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (accInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))))).1
        (endsSF (accInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
            (accInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2))))).2
        (Real.logb 2 (val x)) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2).toNat =
    l64AccW x := rfl
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  obtain ⟨hlt, hf, he⟩ := l64AccIn_encl hI hD htmd hx hpos hp2
  have hF : accInF D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2) =
      ExecFloat.Binary.ofNatBits (l64AccIn D (l64AccW x)) := by
    rw [accInF, accInCall, call_top]
    rw [accInIR_eval _ hL hH _ (word_cons_zero .nil _) (by rw [hw]; exact l64AccLin_pre hI hD hx hpos)
      (by rw [hw]; exact hlt), hw]
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (l64AccIn D (l64AccW x)) : Binary64) =
      l64AccIn D (l64AccW x) := ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact hlt)
  rw [hF, hb]
  exact ⟨hf, he⟩

end Mathri.Log2
