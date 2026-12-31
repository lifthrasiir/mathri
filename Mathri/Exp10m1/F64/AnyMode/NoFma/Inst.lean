/-
The binary64 `exp10m1` outside round-to-nearest without FMA, on every finite `x`: every FMA-free
`mathri_exp10m1_pN` runs `point` (`Mathri.AltMode64`), and `mathri_exp10m1_cr` first tries `crNf` for
`2^-1021 ≤ |x|` (`Mathri.AltDir64`). No TMD axiom is used.
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.Ends
public import Mathri.Exp10m1.F64.AnyMode.NoFma.Fn
public import Mathri.Exp10m1.F64.AnyMode.Inst
public import Mathri.Expm1.F64.AnyMode.NoFma.EndsSpec
public import Mathri.Exp10m1.F64.P0.Gen
public import Mathri.Exp10m1.F64.P8.Gen
public import Mathri.Exp10m1.F64.P9.Gen
public import Mathri.Exp10m1.Promise
public import Mathri.Promise.Alt64
public import Mathri.Promise.AltDir64
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.Real.Exp2
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10m1.F64.AnyMode.NoFma.Inst

open Mathri.Exp2.NoFmaEnds
open Mathri.IR Mathri.Exp10m1 Mathri.Exp10m1.F64.AnyMode.NoFma Mathri.Expm1 Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp10m1.F64.AnyMode.Inst (on64 value_eq)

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

theorem baseOKNf : BaseOK baseNf.toBaseW Mathri.Exp10.a10KerNf (Real.log 10) (3 / 128) 18 307 :=
  { Mathri.Exp10m1.F64.AnyMode.baseOK with
    kerSpec := fun m x hx hxa => by
      obtain ⟨ie, i0, i1, hsc, fth, ffl, h1, h2, hfl, hv⟩ := Mathri.Exp10.a10KerNf_spec m hx hxa
      have e : Real.exp (val x * Real.log 10) * 2 ^ (-ie) =
          (2 : ℝ) ^ (val x * (Real.log 10 / Real.log 2) - ie) := by
        have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), ← Int.cast_neg, Real.rpow_intCast,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          show Real.log 2 * (val x * (Real.log 10 / Real.log 2)) = val x * Real.log 10 by
            field_simp]
      exact ⟨ie, i0, i1, hsc, fth, ffl, h1, h2, hfl, by rw [e]; exact hv⟩ }

theorem sqOK : SqOK baseNf (Real.log 10) 18 307 300 (2711437152599295 / 8796093022208) (5422874305198591 / 17592186044416) where
  sq_word := by decide
  sq_lt := by decide
  sq_val := by
    rw [show baseNf.wSq.toNat = 0x4072c00000000000 from rfl]; unfold wordAbs; norm_num
  sq_lam := by
    have h : (23 : ℝ) / 10 ≤ Real.log 10 := by
      have a := Mathri.Exp10.ln10_mem.1
      have b : (23 : ℝ) / 10 ≤ Mathri.Exp10.ln10Lo := by norm_num [Mathri.Exp10.ln10Lo]
      linarith only [a, b]
    linarith only [h]
  sq_bnd := by norm_num
  sq_far := by norm_num
  top_word := by decide
  top_lt := by decide
  top_val := by
    rw [show baseNf.wTop.toNat = 0x40734413509f79fe from rfl]; unfold wordAbs; norm_num
  top_lam := by
    have a := Mathri.Real.ln2_mem.1
    have b := Mathri.Exp10.ln10_mem.2
    have k : (2711437152599295 / 8796093022208 : ℝ) * Mathri.Exp10.ln10Hi + 1 / 2 ^ 46 ≤ 1024 * Mathri.Real.ln2Lo := by
      norm_num [Mathri.Exp10.ln10Hi, Mathri.Real.ln2Lo]
    have := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 2711437152599295 / 8796093022208 by norm_num)
    linarith only [a, k, this]
  top_bnd := by norm_num
  next_val := by
    rw [show baseNf.wTop.toNat + 1 = 0x40734413509f79ff from rfl]; unfold wordAbs; norm_num
  far40 := by
    have h : (23 : ℝ) / 10 ≤ Real.log 10 := by
      have a := Mathri.Exp10.ln10_mem.1
      have b : (23 : ℝ) / 10 ≤ Mathri.Exp10.ln10Lo := by norm_num [Mathri.Exp10.ln10Lo]
      linarith only [a, b]
    linarith only [h]
  sq_top := by norm_num
  top_next := by norm_num

/-- `10^x - 1` is below `2^1024` exactly for the `x` up to the last finite result. -/
theorem top_lt {t : ℝ} (ht : t ≤ 2711437152599295 / 8796093022208) : e10m1 t < 2 ^ 1024 := by
  have a : (10 : ℝ) ^ t ≤ Real.exp (1024 * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right ht
      (Real.log_nonneg (by norm_num))).trans ?_)
    linarith only [sqOK.top_lam, show (0 : ℝ) ≤ 1 / 2 ^ 46 by positivity]
  have b : Real.exp (1024 * Real.log 2) = 2 ^ 1024 := by
    rw [show (1024 : ℝ) * Real.log 2 = ((1024 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  rw [b] at a
  unfold e10m1
  generalize (2 : ℝ) ^ 1024 = P at a ⊢
  linarith only [a]

theorem next_ge {t : ℝ} (ht : 5422874305198591 / 17592186044416 ≤ t) : (2 : ℝ) ^ 1024 ≤ e10m1 t := by
  have k : (1024 : ℝ) * Mathri.Real.ln2Hi + 1 / 2 ^ 60 ≤ (5422874305198591 / 17592186044416) * Mathri.Exp10.ln10Lo := by
    norm_num [Mathri.Exp10.ln10Lo, Mathri.Real.ln2Hi]
  have l : 1024 * Real.log 2 + 1 / 2 ^ 60 ≤ t * Real.log 10 := by
    have a := Mathri.Real.ln2_mem.2
    have b := Mathri.Exp10.ln10_mem.1
    have c := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 5422874305198591 / 17592186044416 by norm_num)
    have d := mul_le_mul_of_nonneg_right ht (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10))
    linarith only [k, a, c, d]
  have b : Real.exp (1024 * Real.log 2) = 2 ^ 1024 := by
    rw [show (1024 : ℝ) * Real.log 2 = ((1024 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  have e : (2 : ℝ) ^ 1024 * (1 + 1 / 2 ^ 60) ≤ (10 : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 10), ← b]
    refine le_trans ?_ (Real.exp_le_exp.2 l)
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := Real.add_one_le_exp (1 / 2 ^ 60 : ℝ)
    linarith only [this]
  have big : (1 : ℝ) ≤ 2 ^ 1024 * (1 / 2 ^ 60) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [mul_add, mul_one] at e
  unfold e10m1
  generalize (2 : ℝ) ^ 1024 = P at e big ⊢
  linarith only [e, big]

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
meets the same bound in the directed modes wherever `10^x - 1` is below `2^1024`, `+∞` above, and keeps
`±0`. -/
theorem alt64_nf {f g : Fn1D} {p : ℤ} (hf : Exp10m1Spec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      (e10m1 (val x) < 2 ^ 1024 → Fin64 (g.runM m x) ∧
        |val (g.runM m x) - e10m1 (val x)| ≤ 2 ^ p * ulp (e10m1 (val x))) ∧
      (2 ^ 1024 ≤ e10m1 (val x) → g.runM m x = inf64))
    (hz : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      val x = 0 → g.runM m x = x)
    (m : Mode) (hm : m.InC) : Exp10m1Spec64 (f.runAlt64 g wAll m) p := by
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
  · rw [hslow F64.ninf64 (by decide)]; exact hninf
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAll x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact hz m hd x hx h0
    · rw [hrn x hc']; exact hzero x hx h0

/-- Binary64 log 10, rounded toward zero. -/
def wSlope : ℕ := 0x40026bb1bbb55515

noncomputable def radius (p : ℤ) : ℝ := if p = 0 then 1 / 2^58 else 1 / 2^56

def wRadius (p : ℤ) : ℕ := if p = 0 then 0x3c50000000000000 else 0x3c70000000000000

theorem slope (p : ℤ) : BxSlope (d64 wSlope) (Real.log 10) (radius p) p := by
  obtain ⟨fc, vc⟩ := of_decodes (w := wSlope) (q := 5184960683398421 / 2251799813685248) (by decide +kernel)
  obtain ⟨lo, hi⟩ := Mathri.Exp10.ln10_mem
  unfold Mathri.Exp10.ln10Lo at lo
  unfold Mathri.Exp10.ln10Hi at hi
  push_cast at lo hi vc
  have pl : 0 < Real.log 10 := by linarith only [lo]
  refine ⟨?_, fc, ?_, pl, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  · linarith only [vc]
  · have sq := pow_le_pow_left₀ pl.le hi 2
    linarith only [sq, lo, vc]
  · linarith only [hi, vc]
  · unfold radius
    split_ifs <;> norm_num
  · unfold radius
    split_ifs <;> linarith only [hi]

/-- Point program for the directed modes. -/
def point (p : ℤ) (name : String) : Fn1D :=
  bxWideFn baseNf Mathri.Exp10.a10KerNfIR wSlope (wRadius p) p name

theorem point_spec {p : ℤ} (hp : p = 0 ∨ 2 ≤ p) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (name : String) {x : Binary64} (hx : Fin64 x) :
    ((e10m1 (val x) < 2 ^ 1024 → Fin64 ((point p name).runM m x) ∧
        |val ((point p name).runM m x) - e10m1 (val x)| ≤ 2 ^ p * ulp (e10m1 (val x))) ∧
      (2 ^ 1024 ≤ e10m1 (val x) → (point p name).runM m x = inf64)) ∧
    (val x = 0 → (point p name).runM m x = x) := by
  have h := bxWideFn_spec (s := wRadius p) baseOKNf sqOK kerNfIR_eval (slope p) hp
    (by unfold wRadius; split_ifs <;> decide) (by decide) (by decide)
    (by unfold wRadius; split_ifs <;> decide) (by unfold wRadius radius wordAbs; split_ifs <;> norm_num)
    (by norm_num) (by norm_num) name hm hx
  simp only [value_eq] at h
  refine ⟨⟨fun hlt => h.1.1 (lt_of_not_ge fun c => absurd hlt (not_lt.2 (next_ge c))),
    fun hge => h.1.2 ?_⟩, h.2⟩
  rcases sqOK_cases sqOK hx with c | c
  · exact absurd hge (not_le.2 (top_lt c))
  · exact c

/-- `c` with `point`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedExp10m1) (hp : c.p = 0 ∨ 2 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨exp10m1, on64, fun _ a => by cases a <;> exact Iff.rfl, ofExp10m1 c, point c.p name, wAll,
    fun m hm => alt64_nf c.sound (fun _ hm _ hx => (point_spec hp hm name hx).1)
      (fun _ hm _ hx => (point_spec hp hm name hx).2) m hm, thm⟩

def p0 : AltMode64 := alt Exp10m1.F64.P0.Gen.noFma (by decide) "mathri_exp10m1_p0_any"
  "Mathri.Exp10m1.F64.AnyMode.NoFma.Inst.p0"

def p8 : AltMode64 := alt Exp10m1.F64.P8.Gen.noFma (by decide) "mathri_exp10m1_p8_any"
  "Mathri.Exp10m1.F64.AnyMode.NoFma.Inst.p8"

def p9 : AltMode64 := alt Exp10m1.F64.P9.Gen.noFma (by decide) "mathri_exp10m1_p9_any"
  "Mathri.Exp10m1.F64.AnyMode.NoFma.Inst.p9"

/-- `mathri_exp10m1_cr` without FMA in the directed modes on finite `x` with `2^-1021 ≤ |x|`. -/
def nearDir : AltDir64 where
  func := "exp10m1"
  F := .mk fun x => (10 : ℝ) ^ x - 1
  alt := crNf "mathri_exp10m1_cr_any"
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
  theorem_ := "Mathri.Exp10m1.F64.AnyMode.NoFma.Inst.altDir"

theorem over_big {t : ℝ} (h : 309 ≤ t) : (2 : ℝ) ^ 1024 ≤ (10 : ℝ) ^ t - 1 := by
  have h1 : (10 : ℝ) ^ 309 ≤ (10 : ℝ) ^ t := by
    rw [show (10 : ℝ) ^ 309 = (10 : ℝ) ^ ((309 : ℕ) : ℝ) from (Real.rpow_natCast _ _).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact h)
  exact le_trans (by norm_num) (sub_le_sub_right h1 1)

theorem over_word : wordAbs 0x4073500000000000 = 309 := by unfold wordAbs; norm_num

/-- The same, with the overflow of the mode from `309` up, which the program leaves undecided. -/
def altDir : AltDir64 :=
  widenOver nearDir 0x4073500000000000#64 309 (by decide) (by decide) over_word
    (fun v h => by
      simp only [nearDir, Erased.out_mk]; exact over_big h)

end Mathri.Exp10m1.F64.AnyMode.NoFma.Inst
