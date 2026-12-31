/-
The binary64 `cosh` and `sinh` without FMA outside round-to-nearest, in the caller's mode:
`mathri_cosh_cr` and `mathri_sinh_cr` try `chNfCRFn` and `shaNfCRFn` on `2^-1020 ≤ |x| < 690`, and
overflow from `711` up in magnitude (`Mathri.AltDir64`, `Mathri.Exp2.NoFmaEnds.widen`); `mathri_cosh_pN` and `mathri_sinh_pN` run
`Mathri.Sinh.chNfFn` and `shaNfFn` on every finite `x` (`Mathri.AltMode64`). No TMD axiom is used.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.Spec
public import Mathri.Sinh.F64.AnyMode.NoFma.SinhFn
public import Mathri.Sinh.F64.AnyMode.NoFma.CrFn
public import Mathri.Promise.AltDir64
public import Mathri.Exp2.F64.AnyMode.NoFma.Ends
public import Mathri.Sinh.F64.AnyMode.Inst
public import Mathri.Sinh.F64.QuickInst
public import Mathri.Sinh.F64.P2.NoFma
public import Mathri.Exp.F64.AnyMode.Spec
public import Mathri.Expm1.F64.AnyMode.NoFma.Inst
import Mathri.Sinh.F64.AnyMode.NoFma.Huge
import Mathri.Sinh.F64.AnyMode.NoFma.SinhSpec
import Mathri.Sinh.F64.AnyMode.NoFma.CrSpec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.Sinh.F64.IN.Tiny
import Mathri.F64.Abs
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Word
public import Mathri.Exp2.F64.AnyMode.Data

@[expose] public section

namespace Mathri.Sinh.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Sinh Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sinh.F64.AnyMode.Inst (coshOn64)
open Mathri.Exp (expAny_cond)
open Mathri.Exp2.NoFmaEnds
open Mathri.Exp2 (anyTabOK)
open Mathri.Expm1 (abs_cmp)
open Mathri.Expm1.F64.AnyMode.NoFma.Inst (wAll)

set_option exponentiation.threshold 2000

/-- `cosh t < 2^1024` for `|t| < 690`. -/
private theorem cosh_lt690 {t : ℝ} (ht : |t| < 690) : Real.cosh t < 2 ^ 1024 := by
  rw [← Real.cosh_abs]
  have h1 : Real.cosh |t| ≤ Real.exp |t| := by
    rw [Real.cosh_eq]
    have := Real.exp_le_exp.2 (show -|t| ≤ |t| by linarith only [abs_nonneg t])
    linarith only [this]
  have h2 : Real.exp |t| ≤ Real.exp ((1024 : ℕ) * Real.log 2) := Real.exp_le_exp.2 (by
    have := Real.log_two_gt_d9
    push_cast; linarith only [this, ht])
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at h2
  refine lt_of_le_of_ne (h1.trans h2) (fun h => ?_)
  have h3 : Real.exp |t| < Real.exp ((1024 : ℕ) * Real.log 2) := Real.exp_lt_exp.2 (by
    have := Real.log_two_gt_d9
    push_cast; linarith only [this, ht])
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at h3
  linarith only [h, h1, h3]

private theorem all_fin {x : Binary64} (h : alt64Cond wAll x) : Fin64 x := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAll.toNat = 0x7ff0000000000000 from rfl] at h
  have := toNatBits_lt64 x
  exact (fin_iff_word64 x).2 (by omega)

/-- **`cosh` on every finite `x`** in the directed modes: faithful below the overflow threshold,
`+∞` above. -/
theorem chNfAll_spec {T : List (BitVec 64)} (htab : anyTabOK T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    (Real.cosh (val x) < 2 ^ 1024 → Fin64 (chNfAll T m x) ∧
        |val (chNfAll T m x) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x))) ∧
      (2 ^ 1024 ≤ Real.cosh (val x) → chNfAll T m x = inf64) := by
  have habs : chNfAbs x = ExecFloat.Binary.abs x := by
    unfold chNfAbs
    rw [word64_abs_toNat, ← toNatBits_abs64, ExecFloat.Binary.ofNatBits_toNatBits]
  have fa : Fin64 (chNfAbs x) := habs ▸ abs_fin hx
  have va : val (chNfAbs x) = |val x| := habs ▸ val_abs hx
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (chNfAbs x))).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [habs, word64_toNat, toNatBits_abs64]
  dsimp only [chNfAll]
  split_ifs with hsmall h
  · rw [hw, show wChTiny.toNat = 0x3e50000000000000 from rfl] at hsmall
    have hxa : |val x| < 1 / 2 ^ 26 :=
      (abs_cmp hx (c := 0x3e50000000000000) (by norm_num) (by unfold wordAbs; norm_num)).1 hsmall
    have hlt := cosh_lt690 (hxa.trans (by norm_num))
    obtain ⟨f, v⟩ := of_decodes (w := wNfOne) (q := 1) (by decide +kernel)
    refine ⟨fun _ => ⟨f, ?_⟩, fun c => absurd c (not_le.2 hlt)⟩
    have h1 := Real.one_le_cosh (val x)
    have hu := ulp_ge_pow (v := Real.cosh (val x)) (E := 0)
      (by rw [zpow_zero]; exact h1.trans (le_abs_self _))
    rw [v, Rat.cast_one, abs_of_nonpos (sub_nonpos.2 h1)]
    norm_num at hu
    linarith only [hu, cosh_lt_succ hxa]
  · have hxa : |val x| < 690 := by
      rw [hw, ← word64_abs_toNat] at h
      exact (expAny_cond h).2
    have hlt := cosh_lt690 hxa
    exact ⟨fun _ => chNf_spec htab hm hx hxa, fun c => absurd c (not_le.2 hlt)⟩
  · have h690 : 690 ≤ val (chNfAbs x) := by
      rw [va]
      by_contra c
      apply h
      have : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4085900000000000 := by
        by_contra d
        have e : wordAbs 0x4085900000000000 = 690 := by unfold wordAbs; norm_num
        have := (abs_cmp hx (c := 0x4085900000000000) (by norm_num) e).2 d
        exact c this
      rw [hw]
      exact this
    have hcosh : Real.cosh (val x) =
        (Real.exp (val (chNfAbs x)) + Real.exp (-val (chNfAbs x))) / 2 := by
      rw [va, ← Real.cosh_abs, Real.cosh_eq]
    have he1 : Real.exp (-val (chNfAbs x)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith only [h690])
    have he0 := Real.exp_pos (-val (chNfAbs x))
    have e2 : (2 : ℝ) ^ (1025 : ℤ) = 2 * 2 ^ 1024 := by
      rw [show (1025 : ℤ) = ((1025 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_succ']
    rcases shNfHuge_spec hm fa h690 with ⟨hlt, H⟩ | ⟨hge, H⟩
    · have hc : Real.cosh (val x) < 2 ^ 1024 := by
        rw [e2] at hlt
        rw [hcosh]
        generalize (2 : ℝ) ^ 1024 = P at hlt ⊢
        linarith only [hlt, he1]
      refine ⟨fun _ => ?_, fun c => absurd c (not_le.2 hc)⟩
      rw [hcosh]
      exact H _ (by rw [abs_of_pos he0]; exact he1)
    · have hc : (2 : ℝ) ^ 1024 ≤ Real.cosh (val x) := by
        rw [e2] at hge
        rw [hcosh]
        generalize (2 : ℝ) ^ 1024 = P at hge ⊢
        linarith only [hge, he0]
      exact ⟨fun c => absurd c (not_lt.2 hc), fun _ => H⟩

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
is faithful in the directed modes on every finite `x` below the overflow threshold, `+∞` above. -/
theorem cosh_alt64_nf {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : CoshSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      (Real.cosh (val x) < 2 ^ 1024 → Fin64 (g.runM m x) ∧
        |val (g.runM m x) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x))) ∧
      (2 ^ 1024 ≤ Real.cosh (val x) → g.runM m x = inf64))
    (m : Mode) (hm : m.InC) : CoshSpec64 (f.runAlt64 g wAll m) p := by
  obtain ⟨hp0, hbig, hnan, hinf, hninf⟩ := hf
  have hdir : ∀ x, m ≠ .nearest ∧ alt64Cond wAll x →
      (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g wAll m x = g.runM m x :=
    fun x hc => ⟨by rcases hm with h | h; exact absurd h hc.1; exact h,
      by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]⟩
  have hrn : ∀ x, ¬ (m ≠ .nearest ∧ alt64Cond wAll x) → f.runAlt64 g wAll m x = f.run x :=
    fun x hc => by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
  have hslow : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 g wAll m x = f.run x :=
    fun x hx => hrn x (fun h => absurd (all_fin h.2) hx)
  refine ⟨fun x hx hc => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]
      obtain ⟨f1, e1⟩ := (hg m hd x hx).1 hc
      refine ⟨f1, e1.trans ?_⟩
      have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
      have h0 : 0 ≤ ulp (Real.cosh (val x)) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
      exact le_mul_of_one_le_left h0 h1
    · rw [hrn x hc']; exact hp0 x hx hc
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact (hg m hd x hx).2 h
    · rw [hrn x hc']; exact hbig x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc))]
    exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf

/-- The program of every mode, printed as `name`. -/
def anyCosh (name : String) : Fn1D := chNfFn Exp2.F64.AnyMode.Data.T512 name

/-- `c` with `anyCosh`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedCosh) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨cosh, coshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofCosh c, anyCosh name, wAll,
    fun m hm => cosh_alt64_nf hp c.sound (fun m hm x hx => by
      unfold anyCosh; rw [chNfFn_runM]; exact chNfAll_spec Exp2.F64.AnyMode.Data.tab512OK hm hx)
      m hm, thm⟩

def p0 : AltMode64 := alt Sinh.F64.QuickInst.coshP0NoFma (by decide) "mathri_cosh_p0_any"
  "Mathri.Sinh.F64.AnyMode.NoFma.Inst.p0"
def p2 : AltMode64 := alt Sinh.F64.QuickInst.coshP2NoFma (by decide) "mathri_cosh_p2_any"
  "Mathri.Sinh.F64.AnyMode.NoFma.Inst.p2"

/-- The promise of `mathri_sinh_<acc>`, of the function a program computes. -/
def sinhOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => SinhSpec64CR g
  | .p n => SinhSpec64 g n

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: as `cosh_alt64_nf`, for `sinh`. -/
theorem sinh_alt64_nf {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : SinhSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      (|Real.sinh (val x)| < 2 ^ 1024 → Fin64 (g.runM m x) ∧
        |val (g.runM m x) - Real.sinh (val x)| ≤ ulp (Real.sinh (val x))) ∧
      (2 ^ 1024 ≤ Real.sinh (val x) → g.runM m x = inf64) ∧
      (Real.sinh (val x) ≤ -2 ^ 1024 → g.runM m x = ninf64) ∧
      (val x = 0 → g.runM m x = x))
    (m : Mode) (hm : m.InC) : SinhSpec64 (f.runAlt64 g wAll m) p := by
  obtain ⟨hp0, hpos, hneg, hinf, hninf, hnan, hzero⟩ := hf
  have hdir : ∀ x, m ≠ .nearest ∧ alt64Cond wAll x →
      (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g wAll m x = g.runM m x :=
    fun x hc => ⟨by rcases hm with h | h; exact absurd h hc.1; exact h,
      by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]⟩
  have hrn : ∀ x, ¬ (m ≠ .nearest ∧ alt64Cond wAll x) → f.runAlt64 g wAll m x = f.run x :=
    fun x hc => by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
  have hslow : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 g wAll m x = f.run x :=
    fun x hx => hrn x (fun h => absurd (all_fin h.2) hx)
  refine ⟨fun x hx hc => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, fun x hx => ?_,
    fun x hx h0 => ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]
      obtain ⟨f1, e1⟩ := (hg m hd x hx).1 hc
      refine ⟨f1, e1.trans ?_⟩
      have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
      have h0 : 0 ≤ ulp (Real.sinh (val x)) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
      exact le_mul_of_one_le_left h0 h1
    · rw [hrn x hc']; exact hp0 x hx hc
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact (hg m hd x hx).2.1 h
    · rw [hrn x hc']; exact hpos x hx h
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact (hg m hd x hx).2.2.1 h
    · rw [hrn x hc']; exact hneg x hx h
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc))]
    exact hnan x hx
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact (hg m hd x hx).2.2.2 h0
    · rw [hrn x hc']; exact hzero x hx h0

/-- The program of every mode, printed as `name`. -/
def anySinh (name : String) : Fn1D := shaNfFn name

def sinh_p0 : AltMode64 :=
  ⟨sinh, sinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofSinh Sinh.F64.QuickInst.sinhP0NoFma,
    anySinh "mathri_sinh_p0_any", wAll,
    fun m hm => sinh_alt64_nf le_rfl Sinh.F64.QuickInst.sinhP0NoFma.sound (fun m hm x hx => by
      unfold anySinh; rw [shaNfFn_runM]; exact shaNf_spec hm hx) m hm,
    "Mathri.Sinh.F64.AnyMode.NoFma.Inst.sinh_p0"⟩

/-- `mathri_sinh_p2`, a name of x86, outside round-to-nearest. -/
def sinh_p2 : AltMode64 :=
  ⟨sinh, sinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofSinh Sinh.F64.P2.NoFma.sinh_p2NoFma,
    anySinh "mathri_sinh_p2_any", wAll,
    fun m hm => sinh_alt64_nf (by decide) Sinh.F64.P2.NoFma.sinh_p2NoFma.sound (fun m hm x hx => by
      unfold anySinh; rw [shaNfFn_runM]; exact shaNf_spec hm hx) m hm,
    "Mathri.Sinh.F64.AnyMode.NoFma.Inst.sinh_p2"⟩

/-- `2^-1020`: below it the test is not proved. -/
def wCrLo : BitVec 64 := 0x0030000000000000#64
/-- `690`: above it the program is not proved. -/
def wCrBnd : BitVec 64 := 0x4085900000000000#64

private theorem crCond {x : Binary64} (hl : ¬ alt64Cond wCrLo x) (hc : alt64Cond wCrBnd x)
    (hx : Fin64 x) : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x| ∧ |val x| < 690 := by
  unfold alt64Cond at hl hc
  rw [word64_abs_toNat, show wCrLo.toNat = 0x0030000000000000 from rfl] at hl
  rw [word64_abs_toNat, show wCrBnd.toNat = 0x4085900000000000 from rfl] at hc
  exact ⟨(Mathri.Expm1.abs_cmp hx (c := 0x0030000000000000) (by norm_num)
      (show wordAbs 0x0030000000000000 = 2 ^ (-1020 : ℤ) by unfold wordAbs; norm_num)).2 hl,
    (Mathri.Expm1.abs_cmp hx (c := 0x4085900000000000) (by norm_num)
      (show wordAbs 0x4085900000000000 = 690 by unfold wordAbs; norm_num)).1 hc⟩

/-- The program of `mathri_cosh_cr` below `690`. -/
def coshNear : AltDir64 where
  func := "cosh"
  F := .mk Real.cosh
  alt := chNfCRFn "mathri_cosh_cr_any"
  lo := wCrLo
  bound := wCrBnd
  anyMode := fun m hm x hx hl hc => by
    obtain ⟨h0, h1⟩ := crCond hl hc hx
    rw [chNfCRFn_runM, Erased.out_mk]
    exact chNfCR_spec hm hx h0 h1
  theorem_ := "Mathri.Sinh.F64.AnyMode.NoFma.Inst.cosh_cr"

/-- The program of `mathri_sinh_cr` below `690`. -/
def sinhNear : AltDir64 where
  func := "sinh"
  F := .mk Real.sinh
  alt := shaNfCRFn "mathri_sinh_cr_any"
  lo := wCrLo
  bound := wCrBnd
  anyMode := fun m hm x hx hl hc => by
    obtain ⟨h0, h1⟩ := crCond hl hc hx
    rw [shaNfCRFn_runM, Erased.out_mk]
    exact shaNfCR_spec hm hx h0 h1
  theorem_ := "Mathri.Sinh.F64.AnyMode.NoFma.Inst.sinh_cr"

/-- The ends of `cosh`: overflow from `711` up in magnitude. -/
def coshEnds : Ends :=
  ⟨0x4086380000000000#64, 0x4086380000000000#64, 0x7fe0000000000000#64, 0x7fe0000000000000#64, 0#64⟩

/-- Those of `sinh`: the same, with the sign of `x`. -/
def sinhEnds : Ends :=
  ⟨0x4086380000000000#64, 0x4086380000000000#64, 0x7fe0000000000000#64, 0x7fe0000000000000#64,
    0x8000000000000000#64⟩

private theorem word711 : wordAbs 0x4086380000000000 = 711 := by unfold wordAbs; norm_num

private theorem big_exp {t : ℝ} (h : 711 ≤ t) : (2 : ℝ) ^ 1025 ≤ Real.exp t := by
  refine two_pow_le_exp ?_
  have := Real.log_two_lt_d9
  push_cast; linarith only [this, h]

private theorem cosh_big {t : ℝ} (h : 711 ≤ |t|) : (2 : ℝ) ^ 1024 ≤ Real.cosh t := by
  have h1 := big_exp h
  have h0 := Real.exp_pos (-|t|)
  rw [← Real.cosh_abs, Real.cosh_eq]
  rw [pow_succ] at h1
  generalize (2 : ℝ) ^ 1024 = P at h1 ⊢
  linarith only [h1, h0]

private theorem sinh_big {t : ℝ} (h : 711 ≤ t) : (2 : ℝ) ^ 1024 ≤ Real.sinh t := by
  have h1 : (2 : ℝ) ^ 1025 ≤ Real.exp (t - 1 / 4) := by
    refine two_pow_le_exp ?_
    have := Real.log_two_lt_d9
    push_cast; linarith only [this, h]
  have h4 : (2 : ℝ) ^ 1025 * (5 / 4) ≤ Real.exp t := by
    rw [show t = (t - 1 / 4) + 1 / 4 by ring, Real.exp_add]
    exact mul_le_mul h1 (by
      have := Real.add_one_le_exp (1 / 4 : ℝ); linarith only [this])
      (by norm_num) (Real.exp_pos _).le
  have h2 : Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith only [h])
  have h3 : (2 : ℝ) ≤ 2 ^ 1024 := le_self_pow₀ (by norm_num) (by norm_num)
  rw [Real.sinh_eq]
  rw [pow_succ] at h4
  generalize (2 : ℝ) ^ 1024 = P at h3 h4 ⊢
  linarith only [h2, h3, h4]

private theorem sign_bit {bx : BitVec 64} :
    (bx.toNat < 2 ^ 63 → bx &&& 0x8000000000000000#64 = 0#64) ∧
      (2 ^ 63 ≤ bx.toNat → bx &&& 0x8000000000000000#64 = 0x8000000000000000#64) := by
  have h : (bx &&& 0x8000000000000000#64).toNat = 2 ^ 63 * (bx.toNat / 2 ^ 63 % 2) := by
    rw [BitVec.toNat_and, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 from rfl,
      Nat.and_two_pow, Nat.toNat_testBit, Nat.mul_comm]
  have := bx.isLt
  refine ⟨fun p => BitVec.eq_of_toNat_eq ?_, fun p => BitVec.eq_of_toNat_eq ?_⟩
  · rw [h, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
  · rw [h, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 from rfl]; omega

/-- `mathri_cosh_cr` in the directed modes, without FMA. -/
def cosh_cr : AltDir64 :=
  widen coshNear coshEnds (fun m hm x hx bx hbx hp ht => by
    have h := (side hx hbx (show 2 ^ 52 ≤ coshEnds.tp.toNat by decide)
      (show wordAbs coshEnds.tp.toNat = 711 from word711) ht).1 hp
    change F64.IsRound m ((Erased.mk Real.cosh).out (val x)) _
    rw [Erased.out_mk, endVal_pos coshEnds m hp (by simp [coshEnds])]
    exact isRound_over hm bx (cosh_big (h.trans (le_abs_self _)))) (fun m hm x hx bx hbx hp ht => by
    have h := (side hx hbx (show 2 ^ 52 ≤ coshEnds.tn.toNat by decide)
      (show wordAbs coshEnds.tn.toNat = 711 from word711) ht).2 hp
    change F64.IsRound m ((Erased.mk Real.cosh).out (val x)) _
    rw [Erased.out_mk, endVal_neg coshEnds m hp (s := 0#64) (by simp [coshEnds]), BitVec.or_zero]
    exact isRound_over hm bx (cosh_big (le_trans (by linarith only [h]) (neg_le_abs _))))

/-- `mathri_sinh_cr` in the directed modes, without FMA. -/
def sinh_cr : AltDir64 :=
  widen sinhNear sinhEnds (fun m hm x hx bx hbx hp ht => by
    have h := (side hx hbx (show 2 ^ 52 ≤ sinhEnds.tp.toNat by decide)
      (show wordAbs sinhEnds.tp.toNat = 711 from word711) ht).1 hp
    change F64.IsRound m ((Erased.mk Real.sinh).out (val x)) _
    rw [Erased.out_mk, endVal_pos sinhEnds m hp (sign_bit.1 hp)]
    exact isRound_over hm bx (sinh_big h)) (fun m hm x hx bx hbx hp ht => by
    have h := (side hx hbx (show 2 ^ 52 ≤ sinhEnds.tn.toNat by decide)
      (show wordAbs sinhEnds.tn.toNat = 711 from word711) ht).2 hp
    change F64.IsRound m ((Erased.mk Real.sinh).out (val x)) _
    rw [Erased.out_mk, endVal_neg sinhEnds m hp (sign_bit.2 hp)]
    have h' := isRound_overNeg hm bx (v := Real.sinh (-val x)) (sinh_big (by linarith only [h]))
    rwa [Real.sinh_neg, neg_neg] at h')

end Mathri.Sinh.F64.AnyMode.NoFma.Inst
