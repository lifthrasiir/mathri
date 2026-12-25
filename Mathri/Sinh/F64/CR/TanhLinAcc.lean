/-
The accurate path of the correctly rounded binary64 `tanh` in MathriIR: the cold C function
`tanh_accurate` on one word `w` (`thAccCall`),

    w = 0x3e9e0000000000e1  → the word 0x3e9dfffffffffeaf   (the listed input of the axiom)
    w < 2^63                → the series on the word of a   (`gThSer`, then `gThDiv`)
    otherwise               → the exponential on the word of m = -2a  (`gThExp`, then `gThDiv`)

with its value on each branch (`thAccF_hard`, `thAccF_ser`, `thAccF_exp`).
-/
module

public import Mathri.Sinh.F64.CR.TanhLinSer
public import Mathri.Sinh.F64.CR.TanhLinExp
public import Mathri.Atan.F64.CR.LinAtan
import Mathri.Exp2.F64.Fn
public import Mathri.Sinh.F64.CR.TanhLinDiv

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.Atan (aF arcA arcOut ArcAccData ArcLinOK arcOut_lt prog_eval)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The series and the quotient, from the word `xb`. -/
def gThSerW (D : ArcAccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ gCst
  let o ⇐ gThSer c xb
  gThDiv D c o.1 o.2

/-- The exponential and the quotient, from the word `xb`. -/
def gThExpW (I : ℕ) (E : A64Data) (D : ArcAccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ gCst
  let o ⇐ gThExp I E c xb
  gThDiv D c o.1 o.2

/-- What the series needs of the word `w`, from the analysis. -/
structure ThSerOK (D : ArcAccData) (w : ℕ) : Prop where
  a8 : arcA w * 8 ≤ aF
  x1 : 2 ^ 197 ≤ (thSerXY w).1
  x2 : (thSerXY w).1 < 2 ^ 199
  yx : (thSerXY w).2 ≤ (thSerXY w).1
  v1 : 2 ^ 134 ≤ thCRDiv D (thSerXY w).1 (thSerXY w).2
  v2 : thCRDiv D (thSerXY w).1 (thSerXY w).2 < 2 ^ 192

/-- What the exponential needs of the word `w`, from the analysis. -/
structure ThExpOK (I : ℕ) (E : A64Data) (D : ArcAccData) (w : ℕ) : Prop where
  e1 : 967 ≤ w / 2 ^ 52 % 2048
  e2 : w / 2 ^ 52 % 2048 ≤ 1032
  y : ae64Red I w < 2 ^ 140
  ie1 : 1979 ≤ ae64Red I w / 2 ^ 128
  ie2 : ae64Red I w / 2 ^ 128 ≤ 2047
  r : (a64KerY E (ae64Red I w)).1 < 2 ^ 128
  p : thExpP E (ae64Red I w) < 2 ^ 197
  x1 : 2 ^ 197 ≤ (thExpXY E (ae64Red I w)).1
  x2 : (thExpXY E (ae64Red I w)).1 < 2 ^ 199
  yx : (thExpXY E (ae64Red I w)).2 ≤ (thExpXY E (ae64Red I w)).1
  v1 : 2 ^ 134 ≤ thCRDiv D (thExpXY E (ae64Red I w)).1 (thExpXY E (ae64Red I w)).2
  v2 : thCRDiv D (thExpXY E (ae64Red I w)).1 (thExpXY E (ae64Red I w)).2 < 2 ^ 192

private theorem gThSerW_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hok : ThSerOK D w) :
    Spec ρ₀ (gThSerW D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (arcOut (thCRDiv D (thSerXY w).1 (thSerXY w).2) false))) := by
  unfold gThSerW
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gThSer_spec ρ₀ (c := c) hw hok.a8) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun o vs2 e2 ⟨hX, hY⟩ => ?_
  exact Spec.last (gThDiv_spec ρ₀ hD hok.x1 hok.x2 hok.yx hok.v1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hX.mono hv, hY.mono hv⟩) fun _ _ _ h => h

private theorem gThExpW_spec (ρ₀ : Env Γ₀) {I : ℕ} {E : A64Data} (hI : AE64Inst I) (hE : A64LinOK E = true)
    {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ} (hw : w < 2 ^ 64) (hok : ThExpOK I E D w) :
    Spec ρ₀ (gThExpW I E D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (arcOut (thCRDiv D (thExpXY E (ae64Red I w)).1
        (thExpXY E (ae64Red I w)).2) false))) := by
  unfold gThExpW
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gThExp_spec ρ₀ (c := c) hI hE hw hok.e1 hok.e2 hok.y hok.ie1 hok.ie2 hok.r hok.p)
    (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩) fun o vs2 e2 ⟨hX, hY⟩ => ?_
  exact Spec.last (gThDiv_spec ρ₀ hD hok.x1 hok.x2 hok.yx hok.v1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hX.mono hv, hY.mono hv⟩) fun _ _ _ h => h

/-! ## MathriIR -/

/-- The series branch as MathriIR, on the word on top of the context. -/
def thSerIR (D : ArcAccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ
    ((do let x ⇐ Gen.emit (.inp 0); gThSerW D x : Gen ℕ) 0).1
    ((do let x ⇐ Gen.emit (.inp 0); gThSerW D x : Gen ℕ) 0).2

/-- The exponential branch as MathriIR, on the word on top of the context. -/
def thExpIRA (I : ℕ) (E : A64Data) (D : ArcAccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ
    ((do let x ⇐ Gen.emit (.inp 0); gThExpW I E D x : Gen ℕ) 0).1
    ((do let x ⇐ Gen.emit (.inp 0); gThExpW I E D x : Gen ℕ) 0).2

/-- The body of `tanh_accurate` around its two branches. -/
def thAccIRG (ser ex : Exp [.u64] .f64) : Exp [.u64] .f64 :=
  .note (.rem "Accurate tanh: one listed hard case; else w < 2^63 is a (series), else -2a (exp)") <|
  .ite (.ult (.word 0#64) (.xor (.var .zero) (.word (BitVec.ofNat 64 wThHard))))
    (.ite (.ult (.var .zero) (.word 0x8000000000000000#64)) ser ex)
    (.ofBits64 (.word (BitVec.ofNat 64 wThHardR)))

private theorem thAccIRG_eval (ser ex : Exp [.u64] .f64) (w : BitVec 64) :
    (thAccIRG ser ex).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil) =
      if decide (0 < (w ^^^ BitVec.ofNat 64 wThHard).toNat) then
        (if decide (w.toNat < (0x8000000000000000#64).toNat) then
          ser.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)
        else ex.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil))
      else ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 wThHardR).toNat := rfl

/-- The body of `tanh_accurate`. -/
def thAccIR (I : ℕ) (E : A64Data) (D : ArcAccData) : Exp [.u64] .f64 :=
  thAccIRG (thSerIR D [.u64]) (thExpIRA I E D [.u64])

set_option compiler.extract_closed false in
/-- The accurate path as the cold C function `tanh_accurate` on the word on top of the context. -/
def thAccCall (I : ℕ) (E : A64Data) (D : ArcAccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["w"]) "tanh_accurate" .cold (thAccIR I E D) (.tcons (.var .zero) .tnil)

/-- The accurate path, as a function of the word. -/
def thAccF (I : ℕ) (E : A64Data) (D : ArcAccData) (w : BitVec 64) : Binary64 :=
  (thAccCall I E D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem thAccCall_ir (I : ℕ) (E : A64Data) (D : ArcAccData) : AccIR (thAccCall I E D) (thAccF I E D) := by
  intro Γ ρ w
  unfold thAccF thAccCall
  exact (call_top _ _ _ _ _ _).trans (call_top _ _ _ _ _ _).symm

private theorem thAccF_eq (I : ℕ) (E : A64Data) (D : ArcAccData) (w : BitVec 64) :
    thAccF I E D w = (thAccIR I E D).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil) := by
  unfold thAccF thAccCall
  exact call_top _ _ _ _ _ _

/-- **The listed input.** -/
theorem thAccF_hard (I : ℕ) (E : A64Data) (D : ArcAccData) :
    thAccF I E D (BitVec.ofNat 64 wThHard) = ExecFloat.Binary.ofNatBits wThHardR := by
  rw [thAccF_eq, thAccIR, thAccIRG_eval, BitVec.xor_self]
  rfl

private theorem thCR_xor_pos {w : BitVec 64} (hh : w.toNat ≠ wThHard) :
    decide (0 < (w ^^^ BitVec.ofNat 64 wThHard).toNat) = true := by
  rw [decide_eq_true_eq, Nat.pos_iff_ne_zero]; intro h
  have h0 : w ^^^ BitVec.ofNat 64 wThHard = 0 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  have : w = BitVec.ofNat 64 wThHard := by
    have := congrArg (· ^^^ BitVec.ofNat 64 wThHard) h0
    simpa [BitVec.xor_assoc] using this
  exact hh (by rw [this]; rfl)

/-- **The series branch**, on a word `w < 2^63` other than the listed one. -/
theorem thAccF_ser (I : ℕ) (E : A64Data) {D : ArcAccData} (hD : ArcLinOK D = true) {w : BitVec 64}
    (hw : w.toNat < 2 ^ 63) (hh : w.toNat ≠ wThHard) (hok : ThSerOK D w.toNat) :
    thAccF I E D w =
      ExecFloat.Binary.ofNatBits (arcOut (thCRDiv D (thSerXY w.toNat).1 (thSerXY w.toNat).2) false) := by
  have h2 : decide (w.toNat < (0x8000000000000000#64).toNat) = true := by
    rw [decide_eq_true_eq]; exact hw
  rw [thAccF_eq, thAccIR, thAccIRG_eval, thCR_xor_pos hh, h2]
  simp only [↓reduceIte]
  exact prog_eval _ (Env.cons (t := .u64) w .nil) (word_cons_zero .nil w)
    (arcOut_lt hok.v1 hok.v2 false) fun xb => gThSerW_spec _ hD w.isLt hok

/-- **The exponential branch**, on a word `w ≥ 2^63`. -/
theorem thAccF_exp {I : ℕ} {E : A64Data} {D : ArcAccData} (hI : AE64Inst I) (hE : A64LinOK E = true)
    (hD : ArcLinOK D = true) {w : BitVec 64} (hw : 2 ^ 63 ≤ w.toNat) (hok : ThExpOK I E D w.toNat) :
    thAccF I E D w = ExecFloat.Binary.ofNatBits (arcOut (thCRDiv D (thExpXY E (ae64Red I w.toNat)).1
      (thExpXY E (ae64Red I w.toNat)).2) false) := by
  have h2 : decide (w.toNat < (0x8000000000000000#64).toNat) = false := by
    rw [decide_eq_false_iff_not]; show ¬ w.toNat < 2 ^ 63; omega
  rw [thAccF_eq, thAccIR, thAccIRG_eval, thCR_xor_pos (by unfold wThHard; omega), h2]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact prog_eval _ (Env.cons (t := .u64) w .nil) (word_cons_zero .nil w)
    (arcOut_lt hok.v1 hok.v2 false) fun xb => gThExpW_spec _ hI hE hD w.isLt hok

end Mathri.Sinh
