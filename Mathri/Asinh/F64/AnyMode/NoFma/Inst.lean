/-
Binary64 `asinh`, `acosh` and `atanh` without FMA outside round-to-nearest, in the caller's mode: every
`mathri_<f>_pN` runs the faithful program on the FMA-free log kernel (`Mathri.AltMode64`), `mathri_<f>_in`
the interval version `<f>In` (`Mathri.AnyModeIn`), and `mathri_<f>_cr` first tries `<f>Dir`
(`Mathri.AltDir64`).
-/
module

public import Mathri.Asinh.F64.AnyMode.NoFma.In
public import Mathri.Asinh.F64.P0.NoFma
public import Mathri.Asinh.F64.P1.NoFma
public import Mathri.Asinh.F64.P26.NoFma
public import Mathri.Promise.AnyModeIn
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Asinh.F64.AnyMode.NoFma.Inst

open Mathri.Asinh Mathri.Asinh.NF Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Fn1D Fn1DI)

/-! ## The promises across the two programs -/

/-- The C runs `g` below `b` in the directed modes, `f` elsewhere. -/
private theorem cases_alt {f g : Fn1D} {b : BitVec 64} {m : Mode} (hm : m.InC) (x : Binary64) :
    ((m = .down ∨ m = .up ∨ m = .towardZero) ∧ alt64Cond b x ∧ f.runAlt64 g b m x = g.runM m x) ∨
      ((m = .nearest ∨ ¬ alt64Cond b x) ∧ f.runAlt64 g b m x = f.run x) := by
  by_cases hc : m ≠ .nearest ∧ alt64Cond b x
  · refine .inl ⟨?_, hc.2, ite_eq_left hc⟩
    rcases hm with h | h
    exacts [absurd h hc.1, h]
  · refine .inr ⟨?_, ite_eq_right hc⟩
    by_cases h : m = .nearest
    exacts [.inl h, .inr fun h' => hc ⟨h, h'⟩]

private theorem weaken {p : ℤ} (hp : 0 ≤ p) {e v : ℝ} (h : e ≤ ulp v) : e ≤ 2 ^ p * ulp v := by
  have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have h0 : 0 ≤ ulp v := le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge v)
  exact h.trans (le_mul_of_one_le_left h0 h1)

private theorem not_fin_cond {x : Binary64} (hx : ¬ Fin64 x) {b : BitVec 64}
    (hb : b.toNat ≤ 0x7ff0000000000000) : ¬ alt64Cond b x := fun h => by
  change (axw x).toNat < b.toNat at h
  exact hx ((fin_axw x).2 (by omega))

private theorem nan_not_fin {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) : ¬ Fin64 x :=
  fun h => by
    have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
    exact Bool.false_ne_true (this.symm.trans h)

theorem asinh_alt {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AsinhSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) :
    AsinhSpec64 (f.runAlt64 (asnNfPNFn KP name) 0x7fe0000000000000#64 m) p := by
  obtain ⟨hp0, hinf, hninf, hnan, hzero⟩ := hf
  have big : (0x7fe0000000000000#64 : BitVec 64).toNat = 0x7fe0000000000000 := rfl
  have out : ∀ x, ¬ Fin64 x →
      f.runAlt64 (asnNfPNFn KP name) 0x7fe0000000000000#64 m x = f.run x := by
    intro x hx
    exact ite_eq_right fun h => not_fin_cond hx (by rw [big]; norm_num) h.2
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases cases_alt (f := f) (g := asnNfPNFn KP name) (b := 0x7fe0000000000000#64) hm x with
      ⟨hd, hc, e⟩ | ⟨-, e⟩
    · obtain ⟨f1, e1, -⟩ := asinh_nfPN name hd hx hc
      rw [e]; exact ⟨f1, weaken hp e1⟩
    · rw [e]; exact hp0 x hx
  · rw [out inf64 (by decide)]; exact hinf
  · rw [out ninf64 (by decide)]; exact hninf
  · rw [out x (nan_not_fin hx)]; exact hnan x hx
  · rcases cases_alt (f := f) (g := asnNfPNFn KP name) (b := 0x7fe0000000000000#64) hm x with
      ⟨hd, hc, e⟩ | ⟨-, e⟩
    · rw [e]; exact (asinh_nfPN name hd hx hc).2.2 h0
    · rw [e]; exact hzero x hx h0

theorem acosh_alt {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AcoshSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) :
    AcoshSpec64 (f.runAlt64 (acnNfPNFn KP name) 0x7fe0000000000000#64 m) p := by
  obtain ⟨hp0, hinf, hnan⟩ := hf
  refine ⟨fun x hx h1 => ?_, ?_, fun x hx hi => ?_⟩
  · rcases cases_alt (f := f) (g := acnNfPNFn KP name) (b := 0x7fe0000000000000#64) hm x with
      ⟨hd, hc, e⟩ | ⟨-, e⟩
    · obtain ⟨f1, e1⟩ := acosh_nfPN name hd hx h1 hc
      rw [e]; exact ⟨f1, weaken hp e1⟩
    · rw [e]; exact hp0 x hx h1
  · have e : f.runAlt64 (acnNfPNFn KP name) 0x7fe0000000000000#64 m inf64 = f.run inf64 :=
      ite_eq_right fun h => not_fin_cond (x := inf64) (by decide)
        (by rw [show (0x7fe0000000000000#64 : BitVec 64).toNat = 0x7fe0000000000000 from rfl]; norm_num)
        h.2
    rw [e]; exact hinf
  · rcases cases_alt (f := f) (g := acnNfPNFn KP name) (b := 0x7fe0000000000000#64) hm x with
      ⟨-, hc, e⟩ | ⟨-, e⟩
    · have fx : Fin64 x := (fin_axw x).2 (by
        change (axw x).toNat < 0x7fe0000000000000 at hc; omega)
      rw [e]; exact acosh_nfPN_nan name m fx (not_le.1 fun h => hx ⟨fx, h⟩)
    · rw [e]; exact hnan x hx hi

theorem atanh_alt {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AtanhSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) :
    AtanhSpec64 (f.runAlt64 (atnNfPNFn KP name) 0x7ff0000000000000#64 m) p := by
  obtain ⟨hp0, hone, hnone, hnan, hzero⟩ := hf
  have big : (0x7ff0000000000000#64 : BitVec 64).toNat = 0x7ff0000000000000 := rfl
  have below : ∀ x : Binary64, Fin64 x → |val x| < 1 → (axw x).toNat < 0x3ff0000000000000 := by
    intro x hx h1
    by_contra h
    have := le_abs hx (not_lt.1 h)
    rw [wv_one] at this
    linarith only [this, h1]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases cases_alt (f := f) (g := atnNfPNFn KP name) (b := 0x7ff0000000000000#64) hm x with
      ⟨hd, -, e⟩ | ⟨-, e⟩
    · obtain ⟨f1, e1, -⟩ := atanh_nfPN_in name hd hx (below x hx h1)
      rw [e]; exact ⟨f1, weaken hp e1⟩
    · rw [e]; exact hp0 x hx h1
  · rcases cases_alt (f := f) (g := atnNfPNFn KP name) (b := 0x7ff0000000000000#64) hm
      (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) with ⟨-, -, e⟩ | ⟨-, e⟩
    · have ew : axw (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = wOneW := by decide +kernel
      rw [e, atanh_nfPN_out name m (by rw [ew]; decide), ite_eq_left ew]
      decide +kernel
    · rw [e]; exact hone
  · rcases cases_alt (f := f) (g := atnNfPNFn KP name) (b := 0x7ff0000000000000#64) hm
      (ExecFloat.Binary.ofNatBits 0xbff0000000000000) with ⟨-, -, e⟩ | ⟨-, e⟩
    · have ew : axw (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = wOneW := by decide +kernel
      rw [e, atanh_nfPN_out name m (by rw [ew]; decide), ite_eq_left ew]
      decide +kernel
    · rw [e]; exact hnone
  · rcases cases_alt (f := f) (g := atnNfPNFn KP name) (b := 0x7ff0000000000000#64) hm x with
      ⟨-, hc, e⟩ | ⟨-, e⟩
    · change (axw x).toNat < 0x7ff0000000000000 at hc
      have fx : Fin64 x := (fin_axw x).2 hc
      have h1 : 1 < |val x| := not_le.1 fun h => hx ⟨fx, h⟩
      have gt : 0x3ff0000000000000 < (axw x).toNat := by
        by_contra h
        have := wordVal_le (not_lt.1 h)
        rw [wv_one, ← abs_axw fx] at this
        linarith only [this, h1]
      have ne : axw x ≠ wOneW := fun h => by
        rw [h, show wOneW.toNat = 0x3ff0000000000000 from rfl] at gt
        omega
      rw [e, atanh_nfPN_out name m (by omega), ite_eq_right ne]
      decide
    · rw [e]; exact hnan x hx
  · rcases cases_alt (f := f) (g := atnNfPNFn KP name) (b := 0x7ff0000000000000#64) hm x with
      ⟨hd, -, e⟩ | ⟨-, e⟩
    · rw [e]
      exact (atanh_nfPN_in name hd hx (below x hx (by rw [h0, abs_zero]; norm_num))).2.2 h0
    · rw [e]; exact hzero x hx h0

/-! ## `_pN` -/

def asinhOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => AsinhSpec64CR g
  | .p n => AsinhSpec64 g n

def acoshOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => AcoshSpec64CR g
  | .p n => AcoshSpec64 g n

def atanhOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => AtanhSpec64CR g
  | .p n => AtanhSpec64 g n

/-- `c` with `asnNfPNFn`, printed as `name`, outside round-to-nearest. -/
def asnAlt (c : CertifiedAsinh) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨asinh, asinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAsinh c, asnNfPNFn KP name,
    0x7fe0000000000000#64, fun m hm => asinh_alt hp c.sound name m hm, thm⟩

def acnAlt (c : CertifiedAcosh) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨acosh, acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh c, acnNfPNFn KP name,
    0x7fe0000000000000#64, fun m hm => acosh_alt hp c.sound name m hm, thm⟩

def atnAlt (c : CertifiedAtanh) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨atanh, atanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAtanh c, atnNfPNFn KP name,
    0x7ff0000000000000#64, fun m hm => atanh_alt hp c.sound name m hm, thm⟩

def asinh_p0 : AltMode64 :=
  asnAlt Asinh.F64.P0.NoFma.asinh_p0NoFma (by decide) "mathri_asinh_p0_any"
    "Mathri.Asinh.F64.AnyMode.NoFma.Inst.asinh_p0"
def asinh_p1 : AltMode64 :=
  asnAlt Asinh.F64.P1.NoFma.asinh_p1NoFma (by decide) "mathri_asinh_p1_any"
    "Mathri.Asinh.F64.AnyMode.NoFma.Inst.asinh_p1"
def asinh_p26 : AltMode64 :=
  asnAlt Asinh.F64.P26.NoFma.asinh_p26NoFma (by decide) "mathri_asinh_p26_any"
    "Mathri.Asinh.F64.AnyMode.NoFma.Inst.asinh_p26"
def acosh_p0 : AltMode64 :=
  acnAlt Asinh.F64.P0.NoFma.acosh_p0NoFma (by decide) "mathri_acosh_p0_any"
    "Mathri.Asinh.F64.AnyMode.NoFma.Inst.acosh_p0"
def acosh_p1 : AltMode64 :=
  acnAlt Asinh.F64.P1.NoFma.acosh_p1NoFma (by decide) "mathri_acosh_p1_any"
    "Mathri.Asinh.F64.AnyMode.NoFma.Inst.acosh_p1"
def acosh_p26 : AltMode64 :=
  acnAlt Asinh.F64.P26.NoFma.acosh_p26NoFma (by decide) "mathri_acosh_p26_any"
    "Mathri.Asinh.F64.AnyMode.NoFma.Inst.acosh_p26"
def atanh_p0 : AltMode64 :=
  atnAlt Asinh.F64.P0.NoFma.atanh_p0NoFma (by decide) "mathri_atanh_p0_any"
    "Mathri.Asinh.F64.AnyMode.NoFma.Inst.atanh_p0"
def atanh_base2 : AltMode64 :=
  atnAlt Asinh.F64.P0.NoFma.atanh_base2NoFma (by decide) "mathri_atanh_p0_base2_any"
    "Mathri.Asinh.F64.AnyMode.NoFma.Inst.atanh_base2"
def atanh_p1 : AltMode64 :=
  atnAlt Asinh.F64.P1.NoFma.atanh_p1NoFma (by decide) "mathri_atanh_p1_any"
    "Mathri.Asinh.F64.AnyMode.NoFma.Inst.atanh_p1"
def atanh_p26 : AltMode64 :=
  atnAlt Asinh.F64.P26.NoFma.atanh_p26NoFma (by decide) "mathri_atanh_p26_any"
    "Mathri.Asinh.F64.AnyMode.NoFma.Inst.atanh_p26"

/-! ## The fast paths of `_cr` -/

/-- From `¬ alt64Cond lo` with `lo = 2^-1020`. -/
private theorem lo1020 {x : Binary64} (hx : Fin64 x)
    (h : ¬ alt64Cond 0x0030000000000000#64 x) : 2 ^ (-1020 : ℤ) ≤ |val x| := by
  change ¬ (axw x).toNat < 0x0030000000000000 at h
  have := (le_abs_of_word hx (T := 3) (by norm_num) (by rw [axw_toNat] at h; omega)).1
  have e : (2 : ℝ) ^ ((3 : ℕ) - 1023 : ℤ) = 2 ^ (-1020 : ℤ) := by norm_num
  rwa [e] at this

/-- The fast path of `mathri_asinh_cr` without FMA in the directed modes, on `2^-1020 ≤ |x| < 2^1023`. -/
def asinhDir : AltDir64 where
  func := "asinh"
  F := .mk Real.arsinh
  alt := asnNfCRFn KP "mathri_asinh_cr_any"
  lo := 0x0030000000000000#64
  bound := 0x7fe0000000000000#64
  anyMode := fun m hm x hx hl hb => by
    rw [Erased.out_mk]
    exact asinh_nfCR _ hm hx (lo1020 hx hl) hb
  theorem_ := "Mathri.Asinh.F64.AnyMode.NoFma.Inst.asinhDir"

/-- The fast path of `mathri_acosh_cr`, on `1 < x < 2^1023`. -/
def acoshDir : AltDir64 where
  func := "acosh"
  F := .mk Real.arcosh
  alt := acnNfCRFn KP "mathri_acosh_cr_any"
  lo := 0x3ff0000000000001#64
  bound := 0x7fe0000000000000#64
  anyMode := fun m _ x _ hl hb => by
    rw [Erased.out_mk]
    change ¬ (axw x).toNat < 0x3ff0000000000001 at hl
    exact (acosh_nfCR _ m (not_lt.1 hl) hb).imp_right And.right
  theorem_ := "Mathri.Asinh.F64.AnyMode.NoFma.Inst.acoshDir"

/-- The fast path of `mathri_atanh_cr`, on `2^-1020 ≤ |x| < 1`. -/
def atanhDir : AltDir64 where
  func := "atanh"
  F := .mk Real.artanh
  alt := atnNfCRFn KP "mathri_atanh_cr_any"
  lo := 0x0030000000000000#64
  bound := 0x3ff0000000000000#64
  anyMode := fun m hm x hx hl hb => by
    rw [Erased.out_mk]
    exact atanh_nfCR _ hm hx (lo1020 hx hl) hb
  theorem_ := "Mathri.Asinh.F64.AnyMode.NoFma.Inst.atanhDir"

/-! ## `_in` -/

set_option compiler.extract_closed false in
def asinhInFn : Fn1DI := asnNfInFn KP (asInAccCall DA D2) "mathri_asinh_in"

set_option compiler.extract_closed false in
def acoshInFn : Fn1DI := acnNfInFn KP (acInAccCall DA D2) "mathri_acosh_in"

set_option compiler.extract_closed false in
def atanhInFn : Fn1DI := atnNfInFn KP (atInAccCall DA D2) "mathri_atanh_in"

theorem asinhInFn_spec (m : Mode) : AsinhSpec64In (asinhInFn.runM m) := asinh_nfIn _ m

theorem acoshInFn_spec (m : Mode) : AcoshSpec64In (acoshInFn.runM m) := acosh_nfIn _ m

theorem atanhInFn_spec (m : Mode) : AtanhSpec64In (atanhInFn.runM m) := atanh_nfIn _ m

/-- `mathri_asinh_in` without FMA in every rounding mode (axiom `Mathri.TMD.asinh_in_tmd`). -/
def asinhInAny : AnyModeIn where
  F := Asinh.asinhIn
  onRun f := AsinhSpec64In f
  promise_iff f := by
    show AsinhSpec64In f.run ↔ AsinhSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := asinhInFn
  implThm := "Mathri.Asinh.F64.AnyMode.NoFma.Inst.asinhInFn_spec"
  anyMode := asinhInFn_spec
  theorem_ := "Mathri.Asinh.F64.AnyMode.NoFma.Inst.asinhInFn_spec"

/-- `mathri_acosh_in` (axiom `Mathri.TMD.acosh_in_tmd`). -/
def acoshInAny : AnyModeIn where
  F := Asinh.acoshIn
  onRun f := AcoshSpec64In f
  promise_iff f := by
    show AcoshSpec64In f.run ↔ AcoshSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := acoshInFn
  implThm := "Mathri.Asinh.F64.AnyMode.NoFma.Inst.acoshInFn_spec"
  anyMode := acoshInFn_spec
  theorem_ := "Mathri.Asinh.F64.AnyMode.NoFma.Inst.acoshInFn_spec"

/-- `mathri_atanh_in` (axiom `Mathri.TMD.atanh_in_tmd`). -/
def atanhInAny : AnyModeIn where
  F := Asinh.atanhIn
  onRun f := AtanhSpec64In f
  promise_iff f := by
    show AtanhSpec64In f.run ↔ AtanhSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := atanhInFn
  implThm := "Mathri.Asinh.F64.AnyMode.NoFma.Inst.atanhInFn_spec"
  anyMode := atanhInFn_spec
  theorem_ := "Mathri.Asinh.F64.AnyMode.NoFma.Inst.atanhInFn_spec"

end Mathri.Asinh.F64.AnyMode.NoFma.Inst
