/-
The accurate paths of the correctly rounded binary64 `asin` and `acos` as straight-line word
programs (`gAsin`, `gAcos`), proved to compute the words `asinAcc D w` and `acosAcc D w`, and as
the cold C functions `asin_accurate` and `acos_accurate` (`asinAccCall`, `acosAccCall`). Both
share `gSinTh` (the calls of `arc_sqrt` and `arc_theta`); every difference is `0` below zero, as
on naturals, so the programs need of `w` only `ArcPreAsin` or `ArcPreAcos`.
-/
module

import Mathri.IR.LinInline
public import Mathri.Atan.F64.CR.LinSin

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin FloatLib.Floats

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

theorem sel01' {α : Type} (b : Bool) (x y : α) :
    (if 0 < ((if b then 1 else 0 : BitVec 64)).toNat then x else y) = if b then x else y := by
  cases b <;> rfl

/-! ## `asin` -/

/-- The accurate path of `asin`, from the word `xb` of `w`. -/
def gAsin (D : ArcAccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Slow path of asin: theta = asin |x| below 1/sqrt 2, else pi/2 - asin |x|."
    (gSinTh D xb)
  let P ⇐ Gen.noted
      "Take theta or PI2 - theta, PI2 about (pi/2)*F, F = 2^190; round with the sign of x."
    (constLimbs D.PI2 7)
  let Vi ⇐ gSubSat r.1 P r.2.2.2
  let V ⇐ selLimbs r.2.1 r.2.2.2 Vi
  gArcOut r.1 (V.take 6) r.2.2.1

private theorem gAsin_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ} (hw : w < 2 ^ 64)
    (hP : ArcPreAsin D w) :
    Spec ρ₀ (gAsin D xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (asinAcc D w))) := by
  unfold gAsin
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gSinTh_spec ρ₀ hD hw hP.1) (fun vs hv => hx.mono hv)
    fun r vs1 e1 ⟨hc, hlt, hsg, hth⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := D.PI2) (n := 7)
      (lt_of_lt_of_le (ArcLinOK.pi hD) (by norm_num))) (fun _ _ => trivial) fun P vs2 e2 hPI => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := r.1))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPI.mono hv, hth.mono (by ext_tac)⟩) fun Vi vs3 e3 hVi => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := r.2.1))
    (fun vs hv => ⟨hlt.mono (by ext_tac), hth.mono (by ext_tac), hVi.mono hv⟩) fun V vs4 e4 hV => ?_
  rw [sel01, show (if decide (w % 2 ^ 63 < wISq2N) then arcSinTheta D w else D.PI2 - arcSinTheta D w)
    = asinV D w by unfold asinV; by_cases h : w % 2 ^ 63 < wISq2N <;> simp only [h, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte]] at hV
  have hV6 := hV.take 6 (by norm_num) (lt_of_lt_of_le hP.2.2 (by norm_num))
  refine Spec.last (gArcOut_spec ρ₀ (c := r.1) (arcS w) hP.2.1 hP.2.2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV6.mono hv, hsg.mono (by ext_tac)⟩) fun o vs _ h => ?_
  rw [asinAcc_eq]; exact h

/-! ## `acos` -/

/-- The accurate path of `acos`, from the word `xb` of `w`. -/
def gAcos (D : ArcAccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Slow path of acos: theta = asin |x| below 1/sqrt 2, else pi/2 - asin |x|."
    (gSinTh D xb)
  let c := r.1
  let P ⇐ Gen.noted
      "The four cases of acos: pi/2 -+ theta below 1/sqrt 2, theta or pi - theta above."
    (constLimbs D.PI2 7)
  let P2 ⇐ constLimbs (2 * D.PI2) 7
  let a ⇐ gAdd c P r.2.2.2
  let b ⇐ gSubSat c P2 r.2.2.2
  let d ⇐ gSubSat c P r.2.2.2
  let ng ⇐ Gen.noted "Pick by the side (|x| < 1/sqrt 2) and then by the sign of x."
    (selLimbs r.2.1 a (b ++ [c.2.2]))
  let ps ⇐ selLimbs r.2.1 (d ++ [c.2.2]) (r.2.2.2 ++ [c.2.2])
  let V ⇐ selLimbs r.2.2.1 ng ps
  gArcOut c (V.take 6) c.2.2

private theorem gAcos_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ} (hw : w < 2 ^ 64)
    (hP : ArcPreAcos D w) :
    Spec ρ₀ (gAcos D xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (acosAcc D w))) := by
  unfold gAcos
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gSinTh_spec ρ₀ hD hw hP.1) (fun vs hv => hx.mono hv)
    fun r vs1 e1 ⟨hc, hlt, hsg, hth⟩ => ?_
  have hpi := ArcLinOK.pi hD
  refine Spec.gen_step (gConst_spec ρ₀ (c := D.PI2) (n := 7) (lt_of_lt_of_le hpi (by norm_num)))
    (fun _ _ => trivial) fun P vs2 e2 hPI => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 * D.PI2) (n := 7) (by norm_num at hpi ⊢; omega))
    (fun _ _ => trivial) fun P2 vs3 e3 hP2 => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := r.1))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPI.mono (by ext_tac), hth.mono (by ext_tac)⟩) fun a vs4 e4 ha => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := r.1))
    (fun vs hv => ⟨hc.mono (by ext_tac), hP2.mono (by ext_tac), hth.mono (by ext_tac)⟩) fun b vs5 e5 hb => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := r.1))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPI.mono (by ext_tac), hth.mono (by ext_tac)⟩) fun d vs6 e6 hd => ?_
  have hz := hc.2.2.mono (show Ext vs1 vs6 by ext_tac)
  refine Spec.gen_step (gSel_spec ρ₀ (s := r.2.1))
    (fun vs hv => ⟨hlt.mono (by ext_tac), ha.mono (by ext_tac), ((hb.mono (by ext_tac)).pad hz 1).mono hv⟩)
    fun ng vs7 e7 hng => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := r.2.1))
    (fun vs hv => ⟨hlt.mono (by ext_tac), (hd.pad hz 1).mono (by ext_tac),
      ((hth.mono (by ext_tac)).pad hz 1).mono (by ext_tac)⟩) fun ps vs8 e8 hps => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := r.2.2.1))
    (fun vs hv => ⟨hsg.mono (by ext_tac), hng.mono (by ext_tac), hps.mono hv⟩) fun V vs9 e9 hV => ?_
  rw [sel01, sel01, sel01'] at hV
  rw [show (if arcS w then (if decide (w % 2 ^ 63 < wISq2N) then D.PI2 + arcSinTheta D w
      else 2 * D.PI2 - arcSinTheta D w) else (if decide (w % 2 ^ 63 < wISq2N) then
      D.PI2 - arcSinTheta D w else arcSinTheta D w)) = acosV D w by
    unfold acosV; by_cases h : w % 2 ^ 63 < wISq2N <;> simp only [h, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte]] at hV
  have hV6 := hV.take 6 (by norm_num) (lt_of_lt_of_le hP.2.2 (by norm_num))
  refine Spec.last (gArcOut_spec ρ₀ (c := r.1) false hP.2.1 hP.2.2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV6.mono hv, hc.2.2.mono (by ext_tac)⟩) fun o vs _ h => ?_
  rw [acosAcc_eq]; exact h

/-! ## MathriIR -/

/-- The accurate path of `asin` on the input word `inp 0`. -/
def gAsinX (D : ArcAccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAsin D x

/-- The accurate path of `acos` on the input word `inp 0`. -/
def gAcosX (D : ArcAccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAcos D x

/-- The accurate path of `asin` as MathriIR, on the word on top of the context. -/
def asinAccIR (D : ArcAccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAsinX D 0).1 (gAsinX D 0).2

/-- The accurate path of `acos` as MathriIR, on the word on top of the context. -/
def acosAccIR (D : ArcAccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAcosX D 0).1 (gAcosX D 0).2

/-- **The accurate path of `asin` in MathriIR**: with a word `w` on top of the context that meets
`ArcPreAsin`, the chain evaluates to the binary64 of word `asinAcc D w`. -/
theorem asinAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hw : ρ.word 0 = w) (hP : ArcPreAsin D w.toNat) :
    (asinAccIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (asinAcc D w.toNat) := by
  have hv : asinAcc D w.toNat < 2 ^ 64 := by rw [asinAcc_eq]; exact arcOut_lt hP.2.1 hP.2.2 _
  exact prog_eval pool ρ hw hv fun xb => gAsin_spec ρ hD w.isLt hP

/-- **The accurate path of `acos` in MathriIR**: with a word `w` on top of the context that meets
`ArcPreAcos`, the chain evaluates to the binary64 of word `acosAcc D w`. -/
theorem acosAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hw : ρ.word 0 = w) (hP : ArcPreAcos D w.toNat) :
    (acosAccIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (acosAcc D w.toNat) := by
  have hv : acosAcc D w.toNat < 2 ^ 64 := by rw [acosAcc_eq]; exact arcOut_lt hP.2.1 hP.2.2 _
  exact prog_eval pool ρ hw hv fun xb => gAcos_spec ρ hD w.isLt hP

set_option compiler.extract_closed false in
/-- The accurate path of `asin` as the cold C function `asin_accurate`. -/
def asinAccCall (D : ArcAccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "asin_accurate" .cold (asinAccIR D [.u64])
    (.tcons (v# 0) .tnil)

set_option compiler.extract_closed false in
/-- The accurate path of `acos` as the cold C function `acos_accurate`. -/
def acosAccCall (D : ArcAccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "acos_accurate" .cold (acosAccIR D [.u64])
    (.tcons (v# 0) .tnil)

private theorem asinAccCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hP : ArcPreAsin D w.toNat) :
    (asinAccCall D Γ).evalP pool (.cons w ρ) = ExecFloat.Binary.ofNatBits (asinAcc D w.toNat) := by
  rw [asinAccCall, arc_call_top]
  exact asinAccIR_eval pool hD _ (word_cons_zero .nil w) hP

private theorem acosAccCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hP : ArcPreAcos D w.toNat) :
    (acosAccCall D Γ).evalP pool (.cons w ρ) = ExecFloat.Binary.ofNatBits (acosAcc D w.toNat) := by
  rw [acosAccCall, arc_call_top]
  exact acosAccIR_eval pool hD _ (word_cons_zero .nil w) hP

end Mathri.Atan
