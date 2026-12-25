/-
The accurate path of the binary64 `tanh_in` in MathriIR: that of `mathri_tanh_cr`
(`Mathri.Sinh.thAccIR`) with `atan`'s truncating output (`Mathri.Atan.gArcOutZ`) and without its
listed input, as the cold C function `tanh_accurate_in` on one word `w` (`thAccInCall`):

    w < 2^63   → the series on the word of a              (`gThSer`, then `gThDivIn`)
    otherwise  → the exponential on the word of m = -2a    (`gThExp`, then `gThDivIn`)

with its value on each branch (`thAccInCall_ser`, `thAccInCall_exp`). The proofs follow
`Mathri.Sinh.gThDiv_spec`, `gThSerW_spec` and `gThExpW_spec`.
-/
module

public import Mathri.Sinh.F64.CR.TanhLinAcc
public import Mathri.Atan.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.Atan (aF arcOutZ arcRecStep ArcAccData ArcLinOK gSeed gSeed_spec gRecIter gRecIter_spec
  gArcOutZ gArcOutZ_spec arcOutZ_lt rec_lt rec_fine rec_r_lt prog_eval)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The quotient and the truncating output, from the 7 limbs of `X1` and `Y1`. -/
def gThDivIn (D : ArcAccData) (c : ℕ × ℕ × ℕ) (X1 Y1 : List ℕ) : Gen ℕ := do
  let Dd ⇐ Gen.noted
    "Y1/X1 by Newton's iteration on the reciprocal of X1, from a table seed"
    (gShr c X1 0 9 6)
  let R0 ⇐ gSeed c D.RD Dd 7
  let R ⇐ gRecIter c Dd 4 R0
  let V ⇐ Gen.noted
    "\nQuotient V = Y1*R, then convert to binary64, truncating"
    (gMulShr c Y1 R 6 7 6)
  gArcOutZ c V c.2.2

private theorem gThDivIn_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true)
    {c : ℕ × ℕ × ℕ} {X1 Y1 : List ℕ} {Xv Yv : ℕ} (h1 : 2 ^ 197 ≤ Xv) (h2 : Xv < 2 ^ 199)
    (hYX : Yv ≤ Xv) (hV : 2 ^ 134 ≤ thCRDiv D Xv Yv) :
    Spec ρ₀ (gThDivIn D c X1 Y1) (fun vs => Cst vs c ∧ LV vs X1 7 Xv ∧ LV vs Y1 7 Yv)
      (fun o vs => Has vs o (ow (arcOutZ (thCRDiv D Xv Yv) false))) := by
  unfold gThDivIn
  refine Spec.start fun vs0 ⟨hc, hX, hY⟩ => ?_
  set Dv := Xv / 2 ^ 9 with hDv
  have hD188 : 2 ^ 188 ≤ Dv := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) (X := X1) (nx := 7) (vx := Xv) 0 (r := 9) (by norm_num) 6
      (by rw [show 32 * 0 + 9 = 9 by norm_num]; omega))
    (fun vs hv => ⟨hc.mono hv, hX.mono hv⟩) fun Dd vs1 e1 hDd => ?_
  rw [show 32 * 0 + 9 = 9 by norm_num, ← hDv] at hDd
  refine Spec.gen_step (gSeed_spec ρ₀ (c := c) (A := D.RD) 7 (by norm_num)
      (fun i hi => Mathri.Atan.ArcLinOK.rd hD hi))
    (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono hv⟩) fun R0 vs2 e2 hR0 => ?_
  set I := Dv / 2 ^ 180 % 1024
  have hR0b : D.RD.getD I 0 * 2 ^ 178 < 2 ^ 194 := by
    have := Mathri.Atan.ArcLinOK.rd hD (i := I) (Nat.mod_lt _ (by norm_num)); omega
  refine Spec.gen_step (gRecIter_spec ρ₀ (c := c) hD188 4 R0 _ hR0b)
    (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono (by ext_tac), hR0.mono hv⟩) fun R vs3 e3 hR => ?_
  set Rv := (arcRecStep Dv)^[4] (D.RD.getD I 0 * 2 ^ 178) with hRv
  have hRs : Rv = arcRecStep Dv ((arcRecStep Dv)^[3] (D.RD.getD I 0 * 2 ^ 178)) :=
    Function.iterate_succ_apply' _ _ _
  have hRlt : Rv < 2 ^ 193 := hRs ▸ rec_lt hD188
  have hRf : 4 * Dv * Rv ≤ (2 * aF + 1) ^ 2 := hRs ▸ rec_fine _ _
  have hr : Yv * Rv / 2 ^ (32 * 6 + 7) < 2 ^ 191 := rec_r_lt hYX hRf hRlt
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 6 (by norm_num) 6
      (lt_of_lt_of_le hr (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hY.mono (by ext_tac), hR.mono hv⟩) fun V vs4 e4 hVl => ?_
  have hVe : Yv * Rv / 2 ^ (32 * 6 + 7) = thCRDiv D Xv Yv := rfl
  rw [hVe] at hVl hr
  refine Spec.last (gArcOutZ_spec ρ₀ (c := c) false hV (lt_trans hr (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv, by simpa using hc.2.2.mono (by ext_tac)⟩)
    fun o vs _ h => h

/-- The series and the truncating quotient, from the word `xb`. -/
def gThSerWIn (D : ArcAccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ gCst
  let o ⇐ Gen.noted
    "tanh a by series: numerator and denominator as fixed-point X1, Y1"
    (gThSer c xb)
  gThDivIn D c o.1 o.2

/-- The exponential and the truncating quotient, from the word `xb`. -/
def gThExpWIn (I : ℕ) (E : A64Data) (D : ArcAccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ gCst
  let o ⇐ Gen.noted
    "tanh a by the exponential of -2a: (1 - e^-2a)/(1 + e^-2a)"
    (gThExp I E c xb)
  gThDivIn D c o.1 o.2

private theorem gThSerWIn_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hok : ThSerOK D w) :
    Spec ρ₀ (gThSerWIn D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (arcOutZ (thCRDiv D (thSerXY w).1 (thSerXY w).2) false))) := by
  unfold gThSerWIn
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gThSer_spec ρ₀ (c := c) hw hok.a8) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun o vs2 e2 ⟨hX, hY⟩ => ?_
  exact Spec.last (gThDivIn_spec ρ₀ hD hok.x1 hok.x2 hok.yx hok.v1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hX.mono hv, hY.mono hv⟩) fun _ _ _ h => h

private theorem gThExpWIn_spec (ρ₀ : Env Γ₀) {I : ℕ} {E : A64Data} (hI : AE64Inst I)
    (hE : A64LinOK E = true) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ} (hw : w < 2 ^ 64)
    (hok : ThExpOK I E D w) :
    Spec ρ₀ (gThExpWIn I E D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (arcOutZ (thCRDiv D (thExpXY E (ae64Red I w)).1
        (thExpXY E (ae64Red I w)).2) false))) := by
  unfold gThExpWIn
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gThExp_spec ρ₀ (c := c) hI hE hw hok.e1 hok.e2 hok.y hok.ie1 hok.ie2 hok.r hok.p)
    (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩) fun o vs2 e2 ⟨hX, hY⟩ => ?_
  exact Spec.last (gThDivIn_spec ρ₀ hD hok.x1 hok.x2 hok.yx hok.v1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hX.mono hv, hY.mono hv⟩) fun _ _ _ h => h

/-! ## MathriIR -/

/-- The series branch as MathriIR, on the word on top of the context. -/
def thSerInIR (D : ArcAccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ
    ((do let x ⇐ Gen.emit (.inp 0); gThSerWIn D x : Gen ℕ) 0).1
    ((do let x ⇐ Gen.emit (.inp 0); gThSerWIn D x : Gen ℕ) 0).2

/-- The exponential branch as MathriIR, on the word on top of the context. -/
def thExpInIR (I : ℕ) (E : A64Data) (D : ArcAccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ
    ((do let x ⇐ Gen.emit (.inp 0); gThExpWIn I E D x : Gen ℕ) 0).1
    ((do let x ⇐ Gen.emit (.inp 0); gThExpWIn I E D x : Gen ℕ) 0).2

/-- The body of `tanh_accurate_in` around its two branches. -/
def thAccInIRG (ser ex : Exp [.u64] .f64) : Exp [.u64] .f64 :=
  .ite (.ult (.var .zero) (.word 0x8000000000000000#64)) ser ex

private theorem thAccInIRG_eval (pool : ℕ → FloatLib.Floats.Binary32) (ser ex : Exp [.u64] .f64)
    (w : BitVec 64) :
    (thAccInIRG ser ex).evalP pool (.cons w .nil) =
      if decide (w.toNat < (0x8000000000000000#64).toNat) then ser.evalP pool (.cons w .nil)
      else ex.evalP pool (.cons w .nil) := rfl

set_option compiler.extract_closed false in
/-- The accurate path as the cold C function `tanh_accurate_in` on the word on top of the
context. -/
def thAccInCall (I : ℕ) (E : A64Data) (D : ArcAccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["w"]) "tanh_accurate_in" .cold (thAccInIRG (thSerInIR D [.u64])
      (thExpInIR I E D [.u64]))
    (.tcons (.var .zero) .tnil)

/-- **The series branch**, on a word `w < 2^63`. -/
theorem thAccInCall_ser (pool : ℕ → FloatLib.Floats.Binary32) (I : ℕ) (E : A64Data) {D : ArcAccData}
    (hD : ArcLinOK D = true) {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hw : w.toNat < 2 ^ 63)
    (hok : ThSerOK D w.toNat) :
    (thAccInCall I E D Γ).evalP pool (.cons w ρ) =
      ExecFloat.Binary.ofNatBits (arcOutZ (thCRDiv D (thSerXY w.toNat).1 (thSerXY w.toNat).2) false) := by
  rw [thAccInCall, Mathri.Atan.arc_call_top, thAccInIRG_eval]
  have h2 : decide (w.toNat < (0x8000000000000000#64).toNat) = true := by
    rw [decide_eq_true_eq]; exact hw
  rw [h2]
  simp only [↓reduceIte]
  exact prog_eval _ (Env.cons (t := .u64) w .nil) (word_cons_zero .nil w)
    (arcOutZ_lt hok.v1 hok.v2 false) fun xb => gThSerWIn_spec _ hD w.isLt hok

/-- **The exponential branch**, on a word `w ≥ 2^63`. -/
theorem thAccInCall_exp (pool : ℕ → FloatLib.Floats.Binary32) {I : ℕ} {E : A64Data} {D : ArcAccData}
    (hI : AE64Inst I) (hE : A64LinOK E = true) (hD : ArcLinOK D = true) {Γ : List Ty} (ρ : Env Γ)
    {w : BitVec 64} (hw : 2 ^ 63 ≤ w.toNat) (hok : ThExpOK I E D w.toNat) :
    (thAccInCall I E D Γ).evalP pool (.cons w ρ) =
      ExecFloat.Binary.ofNatBits (arcOutZ (thCRDiv D (thExpXY E (ae64Red I w.toNat)).1
        (thExpXY E (ae64Red I w.toNat)).2) false) := by
  rw [thAccInCall, Mathri.Atan.arc_call_top, thAccInIRG_eval]
  have h2 : decide (w.toNat < (0x8000000000000000#64).toNat) = false := by
    rw [decide_eq_false_iff_not]; show ¬ w.toNat < 2 ^ 63; omega
  rw [h2]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact prog_eval _ (Env.cons (t := .u64) w .nil) (word_cons_zero .nil w)
    (arcOutZ_lt hok.v1 hok.v2 false) fun xb => gThExpWIn_spec _ hI hE hD w.isLt hok

end Mathri.Sinh
