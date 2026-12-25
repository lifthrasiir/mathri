/-
The accurate path of the correctly rounded binary64 `exp2` as one straight-line word program
(`gAccG`): from the word `w` of `x`, a reduction computes the limbs of some `Y` (`RedOK`), and the
program computes the word `a64AccY D Y`. It splits `Y` (`gSplit`), runs the kernel (`gKer`) and the
output (`gOut`), and is printed as a cold C function (`accCallG`). The binary64 `exp2` runs it on
`Y = (x + 2048)·2^128` (`gRedY`, `accCall`: `exp2_accurate`); the binary64 `exp` on its own `Y`.
-/
module

public import Mathri.IR.LinInline
public import Mathri.Exp2.F64.CR.LinKernel
public import Mathri.Exp2.F64.CR.LinOut
public import Mathri.Exp2.F64.Fn

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.IR.Lin FloatLib.Floats

/-- A reduction `red`: from the word of `W`, it computes the 5 limbs of `YV`. -/
def RedOK (red : ℕ → Gen (List ℕ)) (W : BitVec 64) (YV : ℕ) : Prop :=
  ∀ {Γ₀ : List Ty} (ρ₀ : Env Γ₀) (xb : ℕ), Spec ρ₀ (red xb) (fun vs => Has vs xb W)
    (fun Y vs => Limbs vs Y ∧ Y.length = 5 ∧ lval vs Y = YV)

/-- The accurate path, from the word `xb` of `x`, after the reduction `red`. -/
def gAccG (red : ℕ → Gen (List ℕ)) (D : A64Data) (xb : ℕ) : Gen ℕ := do
  let Y ⇐ Gen.noted "Accurate path of exp2 in integer arithmetic:" <|
      Gen.noted "reduction, then kernel, then output word." <|
      (red xb)
  let o ⇐ gSplit Y
  let R ⇐ gKer D o.1 o.2.1
  gOut R o.2.2

/-- **The accurate path as a word program**: with `ie' = ⌊Y/2^128⌋` in `[973, 3071]`, `gAccG`
computes `a64AccY D Y`. -/
private theorem gAccG_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {red : ℕ → Gen (List ℕ)} {D : A64Data}
    (hD : A64LinOK D = true) {xb : ℕ} {W : BitVec 64} {YV : ℕ} (hred : RedOK red W YV)
    (hie : 973 ≤ YV / 2 ^ 128) (hie' : YV / 2 ^ 128 ≤ 3071) :
    Spec ρ₀ (gAccG red D xb) (fun vs => Has vs xb W)
      (fun o vs => Has vs o (BitVec.ofNat 64 (a64AccY D YV)) ∧ a64AccY D YV < 2 ^ 64) := by
  have hYle : YV ≤ 2 ^ 140 := by
    have : YV < (YV / 2 ^ 128 + 1) * 2 ^ 128 := by
      have := Nat.lt_div_mul_add (a := YV) (show 0 < 2 ^ 128 by positivity); linarith
    have h2 : (YV / 2 ^ 128 + 1) * 2 ^ 128 ≤ 3072 * 2 ^ 128 := Nat.mul_le_mul_right _ (by omega)
    norm_num at h2 ⊢; omega
  have hA : a64AccY D YV = a64Out (a64R D (YV / 2 ^ 122 % 64) (YV % 2 ^ 122)) (YV / 2 ^ 128) := rfl
  rw [hA]
  unfold gAccG
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (hred ρ₀ xb) (fun vs hv => hx.mono hv) fun Y vs1 _ hY => ?_
  refine Spec.gen_step (gSplit_spec ρ₀ Y hYle) (fun vs hv => ⟨Limbs.mono hY.1 hv, hY.2.1,
    by rw [lval_mono hY.1 hv]; exact hY.2.2⟩)
    fun o vs1 e1 ⟨hU1, hU2, hU3, hi0, hie0⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hU2 (Nat.mod_lt _ (by norm_num)))
    (fun vs hv => ⟨Limbs.mono hU1 hv, by rw [lval_mono hU1 hv, hU3]; exact Nat.mod_lt _ (by positivity),
      hi0.mono hv⟩)
    fun R vs2 e2 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hU1 e2, hU3] at hR3
  refine Spec.last (gOut_spec ρ₀ hR2 hie hie')
    (fun vs hv => ⟨Limbs.mono hR1 hv, by rw [lval_mono hR1 hv]; exact hR4, hie0.mono (by ext_tac)⟩)
    fun r vs hv h => ?_
  rw [lval_mono hR1 hv, hR3] at h
  exact h

/-- The accurate path on the input word `inp 0`. -/
def gAccXG (red : ℕ → Gen (List ℕ)) (D : A64Data) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAccG red D x

/-- The accurate path as MathriIR, on the word on top of the context. -/
def accIRG (red : ℕ → Gen (List ℕ)) (D : A64Data) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccXG red D 0).1 (gAccXG red D 0).2

/-- **The accurate path in MathriIR**: with the word `W` on top of the context, the chain evaluates
to the binary64 of word `a64AccY D YV`. -/
private theorem accIRG_eval (pool : ℕ → FloatLib.Floats.Binary32) {red : ℕ → Gen (List ℕ)} {D : A64Data}
    (hD : A64LinOK D = true) {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W) {YV : ℕ}
    (hred : RedOK red W YV) (hie : 973 ≤ YV / 2 ^ 128) (hie' : YV / 2 ^ 128 ≤ 3071) :
    (accIRG red D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (a64AccY D YV) := by
  have hS : Spec ρ (gAccXG red D) (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64 (a64AccY D YV)) ∧ a64AccY D YV < 2 ^ 64) := by
    unfold gAccXG
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAccG_spec ρ hD hred hie hie') (fun vs hv => hxb.mono hv) fun _ _ _ h => h
  unfold accIRG
  generalize hG : gAccXG red D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (a64AccY D YV))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- A call on the word on top of the context runs its body on that word alone. Stated for any body:
on `accIRG` itself the kernel would unfold the whole program to check it. -/
theorem call_top {prm : List String} (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} {t : Ty} (name : String) (h : Inline)
    (body : Exp [.u64] t) (w : BitVec 64) (ρ : Env Γ) :
    (Exp.call (ps := [.u64]) (params := prm) name h body (.tcons (v# 0) .tnil)).evalP pool (.cons w ρ) =
      body.evalP pool (.cons w .nil) := rfl

set_option compiler.extract_closed false in
/-- The accurate path as a cold C function `name` on the word on top of the context. -/
def accCallG (name : String) (red : ℕ → Gen (List ℕ)) (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) name .cold (accIRG red D [.u64]) (.tcons (v# 0) .tnil)

theorem accCallG_ir (name : String) (red : ℕ → Gen (List ℕ)) (D : A64Data) :
    AccIR (accCallG name red D)
      (fun w => (accCallG name red D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)) := by
  intro Γ ρ w
  simp only [accCallG, call_top]

theorem accCallG_model (name : String) {red : ℕ → Gen (List ℕ)} {D : A64Data} (hD : A64LinOK D = true)
    (w : BitVec 64) {YV : ℕ} (hred : RedOK red w YV) (hie : 973 ≤ YV / 2 ^ 128) (hie' : YV / 2 ^ 128 ≤ 3071) :
    (accCallG name red D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil) =
      ExecFloat.Binary.ofNatBits (a64AccY D YV) := by
  rw [accCallG, call_top]
  exact accIRG_eval _ hD _ (word_cons_zero .nil w) hred hie hie'

/-! ## The binary64 `exp2` -/

/-- The accurate path of `exp2` as a cold C function. -/
abbrev accCall (D : A64Data) : (Γ : List Ty) → Exp (.u64 :: Γ) .f64 := accCallG "exp2_accurate" gRedY D

theorem accCall_ir (D : A64Data) :
    AccIR (accCall D) (fun w => (accCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)) :=
  accCallG_ir _ _ D

theorem accCall_model {D : A64Data} (hD : A64LinOK D = true) (w : BitVec 64)
    (hE : 967 ≤ w.toNat / 2 ^ 52 % 2048) (hE' : w.toNat / 2 ^ 52 % 2048 ≤ 1033)
    (hie : 973 ≤ (a64Ker D w.toNat).2) (hie' : (a64Ker D w.toNat).2 ≤ 3071) :
    (accCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil) =
      ExecFloat.Binary.ofNatBits (a64Acc D w.toNat) :=
  accCallG_model _ hD w (fun ρ₀ _ => gRedY_spec ρ₀ hE hE') hie hie'

end Mathri.Exp2
