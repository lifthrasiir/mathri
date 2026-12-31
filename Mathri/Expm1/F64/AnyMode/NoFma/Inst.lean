/-
The binary64 `expm1` outside round-to-nearest without FMA, on every finite `x`: every FMA-free
`mathri_expm1_pN` runs `emNfF` (`Mathri.AltMode64`), and `mathri_expm1_cr` first tries `emNfCRF`
(`Mathri.AltDir64`). No TMD axiom is used.
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.Ends
public import Mathri.Expm1.F64.AnyMode.NoFma.Fn
public import Mathri.Expm1.F64.QuickInst
public import Mathri.Expm1.F64.P17.Gen
public import Mathri.Expm1.Promise
public import Mathri.Promise.Alt64
public import Mathri.Promise.AltDir64
import Mathri.Expm1.F64.AnyMode.Spec
public import Mathri.Expm1.F64.AnyMode.Inst
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1.F64.AnyMode.NoFma.Inst

open Mathri.Exp2.NoFmaEnds
open Mathri.IR Mathri.Expm1 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Expm1.F64.AnyMode.Inst (emOn64)

set_option exponentiation.threshold 2000

/-- The word of `+∞`: every finite `x` runs the program. -/
def wAll : BitVec 64 := 0x7ff0000000000000#64

private theorem all_fin {x : Binary64} (h : alt64Cond wAll x) : Fin64 x := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAll.toNat = 0x7ff0000000000000 from rfl] at h
  have := toNatBits_lt64 x
  exact (fin_iff_word64 x).2 (by omega)

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
is faithful in the directed modes on every finite `x` below `1024·log 2`, `+∞` above, and keeps
`±0`. -/
theorem emAll_alt64_spec {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : Expm1Spec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      (val x < 1024 * Real.log 2 → Fin64 (g.runM m x) ∧
        |val (g.runM m x) - (Real.exp (val x) - 1)| ≤ ulp (Real.exp (val x) - 1)) ∧
      (1024 * Real.log 2 ≤ val x → g.runM m x = inf64))
    (hz : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      val x = 0 → g.runM m x = x)
    (m : Mode) (hm : m.InC) : Expm1Spec64 (f.runAlt64 g wAll m) p := by
  obtain ⟨hp0, hhi, hnan, hinf, hninf, hzero⟩ := hf
  have hdir : ∀ x, m ≠ .nearest ∧ alt64Cond wAll x →
      (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g wAll m x = g.runM m x :=
    fun x hc => ⟨by rcases hm with h | h; exact absurd h hc.1; exact h,
      by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]⟩
  have hrn : ∀ x, ¬ (m ≠ .nearest ∧ alt64Cond wAll x) → f.runAlt64 g wAll m x = f.run x :=
    fun x hc => by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
  have hslow : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 g wAll m x = f.run x :=
    fun x hx => hrn x (fun h => absurd (all_fin h.2) hx)
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]
      obtain ⟨f1, e1⟩ := (hg m hd x hx).1 hlt
      refine ⟨f1, e1.trans ?_⟩
      have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
      have h0 : 0 ≤ ulp (Real.exp (val x) - 1) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
      exact le_mul_of_one_le_left h0 h1
    · rw [hrn x hc']; exact hp0 x hx hlt
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact (hg m hd x hx).2 hge
    · rw [hrn x hc']; exact hhi x hx hge
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc))]
    exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact hz m hd x hx h0
    · rw [hrn x hc']; exact hzero x hx h0

/-- The faithful FMA-free program of every mode, printed as `name`. -/
def anyEm (name : String) : Fn1D := emNfFn name

/-- `c` with `anyEm`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedExpm1) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨expm1, emOn64, fun _ a => by cases a <;> exact Iff.rfl, ofExpm1 c, anyEm name, wAll,
    fun m hm => emAll_alt64_spec hp c.sound
      (fun m hm x hx => by unfold anyEm; rw [emNfFn_runM]; exact emNf_spec hm hx)
      (fun m _ x hx h0 => by unfold anyEm; rw [emNfFn_runM]; exact emNf_zero m hx h0)
      m hm, thm⟩

def p0 : AltMode64 := alt Expm1.F64.QuickInst.p0NoFma (by decide) "mathri_expm1_p0_any"
  "Mathri.Expm1.F64.AnyMode.NoFma.Inst.p0"

def p9 : AltMode64 := alt Expm1.F64.QuickInst.p9NoFma (by decide) "mathri_expm1_p9_any"
  "Mathri.Expm1.F64.AnyMode.NoFma.Inst.p9"

/-- The word of `2^-1020`. -/
def wLo : BitVec 64 := 0x0030000000000000#64

/-- `mathri_expm1_cr` without FMA in the directed modes on finite `x` with `2^-1020 ≤ |x|`. -/
def nearDir : AltDir64 where
  func := "expm1"
  F := .mk fun x => Real.exp x - 1
  alt := emNfCRFn "mathri_expm1_cr_any"
  -- below it the step off `x` is not a rounding of `e^x - 1`
  lo := wLo
  bound := wAll
  anyMode := fun m hm x _ hl hc => by
    have hf := all_fin hc
    have h0 : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x| := by
      unfold alt64Cond at hl
      rw [word64_abs_toNat, show wLo.toNat = 0x0030000000000000 from rfl] at hl
      refine (abs_cmp hf (c := 0x0030000000000000) (by norm_num) ?_).2 hl
      rw [show (2 : ℝ) ^ (-1020 : ℤ) = 1 / 2 ^ 1020 by norm_num]
      unfold wordAbs; norm_num
    rw [emNfCRFn_runM, Erased.out_mk]
    exact emNfCR_spec hm hf h0
  theorem_ := "Mathri.Expm1.F64.AnyMode.NoFma.Inst.altDir"

theorem over_big {t : ℝ} (h : 711 ≤ t) : (2 : ℝ) ^ 1024 ≤ Real.exp t - 1 := by
  have h1 : (2 : ℝ) ^ 1025 ≤ Real.exp t := by
    refine two_pow_le_exp ?_
    have := Real.log_two_lt_d9
    push_cast; linarith only [this, h]
  have h2 : (1 : ℝ) ≤ 2 ^ 1024 := one_le_pow₀ (by norm_num)
  rw [pow_succ] at h1
  generalize (2 : ℝ) ^ 1024 = P at h1 h2 ⊢
  linarith only [h1, h2]

theorem over_word : wordAbs 0x4086380000000000 = 711 := by unfold wordAbs; norm_num

/-- The same, with the overflow of the mode from `711` up, which the program leaves undecided. -/
def altDir : AltDir64 :=
  widenOver nearDir 0x4086380000000000#64 711 (by decide) (by decide) over_word
    (fun v h => by
      simp only [nearDir, Erased.out_mk]; exact over_big h)

end Mathri.Expm1.F64.AnyMode.NoFma.Inst
