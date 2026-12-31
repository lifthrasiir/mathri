/-
The entries of the registry's lists for the FMA-free programs `Mathri.Sinh.thNfFn` of `tanh`:
`mathri_tanh_p0` and `p2` outside round-to-nearest (`Mathri.AltMode64`), and `mathri_tanh_cr` in the
directed modes (`Mathri.AltDir64`).
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.TanhFn
public import Mathri.Sinh.F64.AnyMode.TanhInst
public import Mathri.Sinh.F64.P2.NoFma
public import Mathri.Sinh.F64.QuickInst
public import Mathri.Promise.AltDir64
public import Mathri.Expm1.F64.AnyMode.NoFma.Inst
import Mathri.Sinh.F64.AnyMode.NoFma.TanhSpec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh.F64.AnyMode.NoFma.TanhInst

open Mathri.IR Mathri.Sinh Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sinh.F64.AnyMode.TanhInst (tanhOn64)
open Mathri.Expm1 (abs_cmp)
open Mathri.Expm1.F64.AnyMode.NoFma.Inst (wAll)

set_option exponentiation.threshold 2000

theorem all_fin {x : Binary64} (h : alt64Cond wAll x) : Fin64 x := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAll.toNat = 0x7ff0000000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  exact (fin_iff_word64 x).2 (by omega)

theorem tanh_alt64_nf {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : TanhSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.tanh (val x)| ≤ ulp (Real.tanh (val x)))
    (hz : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      val x = 0 → g.runM m x = x)
    (m : Mode) (hm : m.InC) : TanhSpec64 (f.runAlt64 g wAll m) p := by
  obtain ⟨hp0, hinf, hninf, hnan, hzero⟩ := hf
  have hdir : ∀ x, m ≠ .nearest ∧ alt64Cond wAll x →
      (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g wAll m x = g.runM m x :=
    fun x hc => ⟨by rcases hm with h | h; exact absurd h hc.1; exact h,
      by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]⟩
  have hrn : ∀ x, ¬ (m ≠ .nearest ∧ alt64Cond wAll x) → f.runAlt64 g wAll m x = f.run x :=
    fun x hc => by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
  have hslow : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 g wAll m x = f.run x :=
    fun x hx => hrn x (fun h => absurd (all_fin h.2) hx)
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]
      obtain ⟨f1, e1⟩ := hg m hd x hx
      refine ⟨f1, e1.trans ?_⟩
      have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
      have h0 : 0 ≤ ulp (Real.tanh (val x)) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
      exact le_mul_of_one_le_left h0 h1
    · rw [hrn x hc']; exact hp0 x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc))]
    exact hnan x hx
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact hz m hd x hx h0
    · rw [hrn x hc']; exact hzero x hx h0

/-- The program of every mode, printed as `name`. -/
def anyTanh (name : String) : Fn1D := thNfFn false name

theorem anyTanh_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) :
    Fin64 ((anyTanh name).runM m x) ∧
      |val ((anyTanh name).runM m x) - Real.tanh (val x)| ≤ ulp (Real.tanh (val x)) := by
  unfold anyTanh; rw [thNfFn_runM]; exact thNf_spec hm hx

theorem anyTanh_zero (name : String) (m : Mode) (_ : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h0 : val x = 0) : (anyTanh name).runM m x = x := by
  unfold anyTanh; rw [thNfFn_runM]
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    by_contra h; exact (val_word_sign x hx).2.2.1 h h0
  have h20 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wThAbs).toNat = 0 := by
    simp only [wThAbs]; rw [word64_abs_toNat, hw]
  unfold thNf
  dsimp only
  rw [ite_eq_left (by rw [h20]; decide), ite_eq_left (by rw [h20]; decide),
    ite_eq_left (by rw [h20]; decide)]
  rfl

/-- `mathri_tanh_p0` outside round-to-nearest, without FMA. -/
def tanh_p0 : AltMode64 :=
  ⟨tanh, tanhOn64, fun _ a => by cases a <;> exact Iff.rfl,
    ofTanh Sinh.F64.QuickInst.tanhP0NoFma, anyTanh "mathri_tanh_p0_any", wAll,
    fun m hm => tanh_alt64_nf le_rfl Sinh.F64.QuickInst.tanhP0NoFma.sound (anyTanh_spec _)
      (anyTanh_zero _) m hm,
    "Mathri.Sinh.F64.AnyMode.NoFma.TanhInst.tanh_p0"⟩

/-- `mathri_tanh_p2` outside round-to-nearest, without FMA. -/
def tanh_p2 : AltMode64 :=
  ⟨tanh, tanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofTanh Sinh.F64.P2.NoFma.tanh_p2NoFma,
    anyTanh "mathri_tanh_p2_any", wAll,
    fun m hm => tanh_alt64_nf (by decide) Sinh.F64.P2.NoFma.tanh_p2NoFma.sound (anyTanh_spec _)
      (anyTanh_zero _) m hm,
    "Mathri.Sinh.F64.AnyMode.NoFma.TanhInst.tanh_p2"⟩

/-- `2^-1020`: below it the step off `x` is not proved. -/
def wThCrLo : BitVec 64 := 0x0030000000000000#64

private theorem crCond {x : Binary64} (hl : ¬ alt64Cond wThCrLo x) (hc : alt64Cond wAll x) :
    Fin64 x ∧ (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x| := by
  have hx := all_fin hc
  refine ⟨hx, ?_⟩
  unfold alt64Cond at hl
  rw [word64_abs_toNat, show wThCrLo.toNat = 0x0030000000000000 from rfl] at hl
  exact (abs_cmp hx (c := 0x0030000000000000) (by norm_num)
    (show wordAbs 0x0030000000000000 = 2 ^ (-1020 : ℤ) by unfold wordAbs; norm_num)).2 hl

/-- `mathri_tanh_cr` in the directed modes, without FMA. -/
def tanh_cr : AltDir64 where
  func := "tanh"
  F := .mk Real.tanh
  alt := thNfFn true "mathri_tanh_cr_any"
  lo := wThCrLo
  bound := wAll
  anyMode := fun m hm x _ hl hc => by
    obtain ⟨hx, h0⟩ := crCond hl hc
    rw [thNfFn_runM, Erased.out_mk]
    exact thNf_cr_spec hm hx h0
  theorem_ := "Mathri.Sinh.F64.AnyMode.NoFma.TanhInst.tanh_cr"

end Mathri.Sinh.F64.AnyMode.NoFma.TanhInst
