/-
The binary64 `exp2m1` outside round-to-nearest without FMA, on every finite `x`: every FMA-free
`mathri_exp2m1_pN` runs `point` (`Mathri.AltMode64`), and `mathri_exp2m1_cr` first tries `crNf` for
`2^-1021 ≤ |x|` (`Mathri.AltDir64`). No TMD axiom is used.
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.Ends
public import Mathri.Exp2m1.F64.AnyMode.NoFma.Fn
public import Mathri.Exp2m1.F64.AnyMode.Inst
public import Mathri.Expm1.F64.AnyMode.NoFma.EndsSpec
public import Mathri.Exp2m1.F64.P0.Gen
public import Mathri.Exp2m1.F64.P9.Gen
public import Mathri.Exp2m1.F64.P10.Gen
public import Mathri.Exp2m1.Promise
public import Mathri.Promise.Alt64
public import Mathri.Promise.AltDir64
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1.F64.AnyMode.NoFma.Inst

open Mathri.Exp2.NoFmaEnds
open Mathri.IR Mathri.Exp2m1 Mathri.Exp2m1.F64.AnyMode.NoFma Mathri.Expm1 Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp2m1.F64.AnyMode.Inst (on64 value_eq)

set_option exponentiation.threshold 2000

/-- The word of `+∞`: every finite `x` runs the program. -/
def wAll : BitVec 64 := 0x7ff0000000000000#64

/-- `2^-1021`: below it `b^x - 1` can be subnormal. -/
def wCrLo : BitVec 64 := 0x0020000000000000#64

theorem all_fin {x : Binary64} (h : alt64Cond wAll x) : Fin64 x := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAll.toNat = 0x7ff0000000000000 from rfl] at h
  have := toNatBits_lt64 x
  exact (fin_iff_word64 x).2 (by omega)

theorem cr_lo {x : Binary64} (hx : Fin64 x) (h : ¬ alt64Cond wCrLo x) :
    (2 : ℝ) ^ (-1021 : ℤ) ≤ |val x| := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wCrLo.toNat = 0x0020000000000000 from rfl] at h
  exact (abs_cmp hx (c := 0x0020000000000000) (by norm_num)
    (show wordAbs 0x0020000000000000 = 2 ^ (-1021 : ℤ) by unfold wordAbs; norm_num)).2 h

theorem baseOKNf : BaseOK baseNf.toBaseW Mathri.Exp2.a2KerNf (Real.log 2) (11 / 128) 60 1021 :=
  { Mathri.Exp2m1.F64.AnyMode.baseOK with
    kerSpec := fun m x hx hxa => by
      obtain ⟨ie, i0, i1, hsc, fth, ffl, h1, h2, hfl, hv⟩ := Mathri.Exp2.a2KerNf_spec m hx hxa
      have e : Real.exp (val x * Real.log 2) * 2 ^ (-ie) = (2 : ℝ) ^ (val x - ie) := by
        rw [mul_comm (val x), ← Real.rpow_def_of_pos (by norm_num), sub_eq_add_neg,
          Real.rpow_add (by norm_num), ← Int.cast_neg, Real.rpow_intCast]
      exact ⟨ie, i0, i1, hsc, fth, ffl, h1, h2, hfl, by rw [e]; exact hv⟩ }

theorem sqOK : SqOK baseNf (Real.log 2) 60 1021 1000 (9007199254740991 / 8796093022208) (1024) where
  sq_word := by decide
  sq_lt := by decide
  sq_val := by
    rw [show baseNf.wSq.toNat = 0x408f400000000000 from rfl]; unfold wordAbs; norm_num
  sq_lam := by
    have h := Real.log_two_gt_d9
    linarith only [h]
  sq_bnd := by norm_num
  sq_far := by norm_num
  top_word := by decide
  top_lt := by decide
  top_val := by
    rw [show baseNf.wTop.toNat = 0x408fffffffffffff from rfl]; unfold wordAbs; norm_num
  top_lam := by
    have h := Real.log_two_gt_d9
    have e : (9007199254740991 / 8796093022208 : ℝ) = 1024 - 1 / 2 ^ 43 := by norm_num
    rw [e]
    have : (1 : ℝ) / 2 ^ 46 ≤ 1 / 2 ^ 43 * Real.log 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith only [h])
        (by positivity))
      norm_num
    linarith only [this]
  top_bnd := by norm_num
  next_val := by
    rw [show baseNf.wTop.toNat + 1 = 0x4090000000000000 from rfl]; unfold wordAbs; norm_num
  far40 := by
    have h := Real.log_two_gt_d9
    linarith only [h]
  sq_top := by norm_num
  top_next := by norm_num

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
meets the same bound in the directed modes on every finite `x` below `1024`, `+∞` above, and keeps `±0`. -/
theorem alt64_nf {f g : Fn1D} {p : ℤ} (hf : Exp2m1Spec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      (val x < 1024 → Fin64 (g.runM m x) ∧
        |val (g.runM m x) - ((2 : ℝ) ^ val x - 1)| ≤ 2 ^ p * ulp ((2 : ℝ) ^ val x - 1)) ∧
      (1024 ≤ val x → g.runM m x = inf64))
    (hz : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      val x = 0 → g.runM m x = x)
    (m : Mode) (hm : m.InC) : Exp2m1Spec64 (f.runAlt64 g wAll m) p := by
  obtain ⟨hp0, hhi, hnan, hinf, hninf, hzero, hnzero⟩ := hf
  have hdir : ∀ x, m ≠ .nearest ∧ alt64Cond wAll x →
      (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g wAll m x = g.runM m x :=
    fun x hc => ⟨by rcases hm with h | h; exact absurd h hc.1; exact h,
      by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]⟩
  have hrn : ∀ x, ¬ (m ≠ .nearest ∧ alt64Cond wAll x) → f.runAlt64 g wAll m x = f.run x :=
    fun x hc => by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
  have hslow : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 g wAll m x = f.run x :=
    fun x hx => hrn x (fun h => absurd (all_fin h.2) hx)
  have z : ∀ y : Binary64, Fin64 y → val y = 0 → f.run y = y → f.runAlt64 g wAll m y = y := by
    intro y hy h0 hf
    by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll y
    · obtain ⟨hd, he⟩ := hdir y hc'
      rw [he]; exact hz m hd y hy h0
    · rw [hrn y hc']; exact hf
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]
      exact (hg m hd x hx).1 hlt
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
  · exact z zero64 (by decide) ((val_word_sign zero64 (by decide)).2.2.2 (by decide)) hzero
  · exact z nzero64 (by decide) ((val_word_sign nzero64 (by decide)).2.2.2 (by decide)) hnzero

/-- Binary64 log 2, rounded toward zero. -/
def wSlope : ℕ := 0x3fe62e42fefa39ef

noncomputable def radius (_ : ℤ) : ℝ := 1 / 2^56

def wRadius (_ : ℤ) : ℕ := 0x3c70000000000000

theorem slope (p : ℤ) : BxSlope (d64 wSlope) (Real.log 2) (radius p) p := by
  obtain ⟨fc, vc⟩ := of_decodes (w := wSlope) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  obtain ⟨lo, hi⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at lo
  unfold Mathri.Real.ln2Hi at hi
  push_cast at lo hi vc
  have pl : 0 < Real.log 2 := by linarith only [lo]
  refine ⟨?_, fc, ?_, pl, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  · linarith only [vc]
  · have sq := pow_le_pow_left₀ pl.le hi 2
    linarith only [sq, lo, vc]
  · linarith only [hi, vc]
  · unfold radius
    norm_num
  · unfold radius
    split_ifs <;> linarith only [hi]

/-- Point program for the directed modes. -/
def point (p : ℤ) (name : String) : Fn1D :=
  bxWideFn baseNf Mathri.Exp2.a2KerNfIR wSlope (wRadius p) p name

theorem point_spec {p : ℤ} (hp : p = 0 ∨ 2 ≤ p) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (name : String) {x : Binary64} (hx : Fin64 x) :
    ((val x < 1024 → Fin64 ((point p name).runM m x) ∧
        |val ((point p name).runM m x) - ((2 : ℝ) ^ val x - 1)| ≤ 2 ^ p * ulp ((2 : ℝ) ^ val x - 1)) ∧
      (1024 ≤ val x → (point p name).runM m x = inf64)) ∧
    (val x = 0 → (point p name).runM m x = x) := by
  have h := bxWideFn_spec (s := wRadius p) baseOKNf sqOK kerNfIR_eval (slope p) hp
    (by unfold wRadius; decide) (by decide) (by decide)
    (by unfold wRadius; decide) (by unfold wRadius radius wordAbs; norm_num)
    (by norm_num) (by norm_num) name hm hx
  simp only [value_eq] at h
  exact h

/-- `c` with `point`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedExp2m1) (hp : c.p = 0 ∨ 2 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨exp2m1, on64, fun _ a => by cases a <;> exact Iff.rfl, ofExp2m1 c, point c.p name, wAll,
    fun m hm => alt64_nf c.sound (fun _ hm _ hx => (point_spec hp hm name hx).1)
      (fun _ hm _ hx => (point_spec hp hm name hx).2) m hm, thm⟩

def p0 : AltMode64 := alt Exp2m1.F64.P0.Gen.noFma (by decide) "mathri_exp2m1_p0_any"
  "Mathri.Exp2m1.F64.AnyMode.NoFma.Inst.p0"

def p9 : AltMode64 := alt Exp2m1.F64.P9.Gen.noFma (by decide) "mathri_exp2m1_p9_any"
  "Mathri.Exp2m1.F64.AnyMode.NoFma.Inst.p9"

def p10 : AltMode64 := alt Exp2m1.F64.P10.Gen.noFma (by decide) "mathri_exp2m1_p10_any"
  "Mathri.Exp2m1.F64.AnyMode.NoFma.Inst.p10"

/-- `mathri_exp2m1_cr` without FMA in the directed modes on finite `x` with `2^-1021 ≤ |x|`. -/
def nearDir : AltDir64 where
  func := "exp2m1"
  F := .mk fun x => (2 : ℝ) ^ x - 1
  alt := crNf "mathri_exp2m1_cr_any"
  -- below it the result can be subnormal
  lo := wCrLo
  bound := wAll
  anyMode := fun m _ x _ hl hc => by
    have hf := all_fin hc
    have h := bxNfCR_spec baseOKNf sqOK m hf (cr_lo hf hl)
    rw [value_eq] at h
    unfold crNf
    rw [bxNfCRFn_runM kerNfIR_eval, Erased.out_mk]
    exact h
  theorem_ := "Mathri.Exp2m1.F64.AnyMode.NoFma.Inst.altDir"

theorem over_big {t : ℝ} (h : 1025 ≤ t) : (2 : ℝ) ^ 1024 ≤ (2 : ℝ) ^ t - 1 := by
  have h1 : (2 : ℝ) ^ 1025 ≤ (2 : ℝ) ^ t := by
    rw [show (2 : ℝ) ^ 1025 = (2 : ℝ) ^ ((1025 : ℕ) : ℝ) from (Real.rpow_natCast _ _).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact h)
  have h2 : (1 : ℝ) ≤ 2 ^ 1024 := one_le_pow₀ (by norm_num)
  rw [pow_succ] at h1
  generalize (2 : ℝ) ^ 1024 = P at h1 h2 ⊢
  linarith only [h1, h2]

theorem over_word : wordAbs 0x4090040000000000 = 1025 := by unfold wordAbs; norm_num

/-- The same, with the overflow of the mode from `1025` up, which the program leaves undecided. -/
def altDir : AltDir64 :=
  widenOver nearDir 0x4090040000000000#64 1025 (by decide) (by decide) over_word
    (fun v h => by
      simp only [nearDir, Erased.out_mk]; exact over_big h)

end Mathri.Exp2m1.F64.AnyMode.NoFma.Inst
