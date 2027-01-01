/-
`mathri_sincf_p0_any` (`anyFn`): `sincf` within an ulp in every rounding mode, with FMA and without, with no
axiom, which `mathri_sincf_p0` runs outside round-to-nearest. `1` below `|x| < 2^-12`, else
`sin x / x` in binary64 (`Mathri.Special.F32.SinAny`), rounded to 24 bits on its word and converted below `2^20` (`snapIR`), to
nearest on its words from there, where it can be subnormal.
-/
module

public import Mathri.Special.Sinc.Promise
public import Mathri.Special.Sinc.F32.P0.Gen
public import Mathri.Special.Sinc.F32.P0.NoFma
public import Mathri.Special.F32.SinAny
public import Mathri.Special.F32.AnyRnd
import Mathri.Special.Sinc.Real
import Mathri.F64.ModeDiv
import Mathri.F64.Snap
import Mathri.Sin.F32.NoFma
import Mathri.Sin.F32.CR.Tiny
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinc.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.F32 (SinAny rndW_faithful snapIR snapIR_evalM)
open Mathri.Sin (abs_sin_ge_of_dist)

/-! ## The program, over a sine of every mode -/

variable (S : SinAny)

/-- The program, `[x]`. -/
def anyIR : Exp [.f32] .f32 :=
  .let_ "ax" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x7f800000#32))
    (.note (.rem "|x| < 2^-12 gives 1, else sin(x)/x in binary64, rounded to nearest.") <|
    .ite (.ult (v# 0) (.word 0x39800000#32)) (.ofBits (.word 0x3f800000#32))
      (.let_ "q" (.div64 (S.call (v# 1)) (.ext (v# 1)))
        (.ite (.ult (v# 1) (.word 0x49800000#32)) (snapIR (v# 0)) (F32.rndWIR (v# 0)))))
    (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0#32))
      (.ofBits (.word 0x7fc00000#32))))

def anyFn : Fn1 := ⟨"mathri_sincf_p0_any", anyIR S⟩

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (x : Binary32) : Binary32 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then
      ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat
    else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x49800000#32).toNat then
      rndM m (Prim.snapdS (div64M m (S.K m x) (extM m x)))
    else F32.rndWF (div64M m (S.K m x) (extM m x))
  else if F32.wordOf x &&& 0x7fffffff#32 = 0x7f800000#32 then
    ExecFloat.Binary.ofNatBits (0#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

theorem anyFn_runM (m : Mode) (x : Binary32) : (anyFn S).runM m x = anyF S m x := by
  unfold anyFn Fn1.runM anyIR anyF F32.wordOf
  simp only [Exp.evalM, Env.get, S.evalM, snapIR_evalM, F32.rndWIR_evalM, decide_eq_true_eq]
  rfl

/-! ## The promise -/

/-- `|sin v| >= 2^-31` for the same. -/
private theorem sin_ge {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    1 / 2 ^ 31 ≤ |Real.sin (F32.val x)| := by
  have h := abs_sin_ge_of_dist (x := F32.val x) (δ := 1 / 2 ^ 29)
    (le_trans (by norm_num) hlo) (Mathri.NoFma.hdist32 x hx)
  have : (1 : ℝ) / 2 ^ 31 ≤ 2 / Real.pi * (1 / 2 ^ 29) := by
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    have := Real.pi_lt_d2
    norm_num at this ⊢; linarith only [this]
  linarith only [this, h]

/-- `|sinc v| >= 2^-160` for a finite binary32 `v` with `|v| >= 2^-12`. -/
private theorem sinc_ge {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    1 / 2 ^ 160 ≤ |Real.sinc (F32.val x)| := by
  have hX0 : F32.val x ≠ 0 := by
    intro h; rw [h, abs_zero] at hlo; norm_num at hlo
  have hb : |F32.val x| < 2 ^ 128 := by exact_mod_cast F32.abs_val_lt x hx
  rw [Real.sinc_of_ne_zero hX0, abs_div, le_div_iff₀ (abs_pos.2 hX0)]
  refine le_trans ?_ (sin_ge hx hlo)
  have := mul_le_mul_of_nonneg_left hb.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 160)
  exact this.trans (by norm_num)

/-- `|sinc v| >= 2^-90` below `2^20`. -/
private theorem sinc_ge_mid {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (h : (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x49800000#32).toNat) :
    1 / 2 ^ 90 ≤ |Real.sinc (F32.val x)| := by
  have hX0 : F32.val x ≠ 0 := by
    intro h; rw [h, abs_zero] at hlo; norm_num at hlo
  rw [F32.ax_toNat] at h
  have hb := (F32.word_cmp32 hx (c := (0x49800000#32).toNat) (by decide)).1 h
  rw [show (0x49800000#32).toNat = 0x49800000 from rfl, show F32.wordAbs32 0x49800000 = 2 ^ 20 by
    rw [F32.wordAbs32]; norm_num] at hb
  rw [Real.sinc_of_ne_zero hX0, abs_div, le_div_iff₀ (abs_pos.2 hX0)]
  refine le_trans ?_ (sin_ge hx hlo)
  have := mul_le_mul_of_nonneg_left hb.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 90)
  exact this.trans (by norm_num)

/-- The kernel. -/
private theorem any_core (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (div64M m (S.K m x) (extM m x)) ∧
      |val (div64M m (S.K m x) (extM m x)) - Real.sinc (F32.val x)| ≤ 1 / 2 ^ 26 * |Real.sinc (F32.val x)| := by
  have hX0 : F32.val x ≠ 0 := by
    intro h; rw [h, abs_zero] at hlo; norm_num at hlo
  obtain ⟨fk, hk⟩ := S.spec m hx hlo
  obtain ⟨fX, eX⟩ := extM_spec m hx
  have hv := sinc_ge hx hlo
  have hv1 := Real.abs_sinc_le_one (F32.val x)
  have hq : |val (S.K m x) / val (extM m x) - Real.sinc (F32.val x)| ≤
      1 / 2 ^ 28 * |Real.sinc (F32.val x)| := by
    rw [eX, Real.sinc_of_ne_zero hX0, ← sub_div, abs_div, abs_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hk (abs_nonneg _)
  set v := Real.sinc (F32.val x)
  have hqb : |val (S.K m x) / val (extM m x)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (S.K m x) / val (extM m x)) v
    have h0 := abs_nonneg v
    linarith only [this, hq, hv1, h0]
  obtain ⟨fy, hy⟩ := divM_err m fk fX (by rw [eX]; exact hX0)
    (hqb.trans (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  refine ⟨fy, ?_⟩
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 500 := by
    unfold η
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-501 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 500 = 2 * 2 ^ (-501 : ℤ) by norm_num]
    linarith only [this]
  have hη' : 2 * η ≤ 1 / 2 ^ 40 * |v| := by
    refine hη.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity)))
    norm_num
  have h3 := abs_sub_le (val (div64M m (S.K m x) (extM m x)))
    (val (S.K m x) / val (extM m x)) v
  rw [hu] at hy
  have h4 : |val (S.K m x) / val (extM m x)| ≤ 2 * |v| := by
    have := abs_sub_abs_le_abs_sub (val (S.K m x) / val (extM m x)) v
    have h0 := abs_nonneg v
    linarith only [this, hq, h0]
  have h0 := abs_nonneg v
  linarith only [h3, hy, hq, h4, hη', h0]

/-- `1` below `2^-12`. -/
private theorem one_small {x : Binary32} (h : |F32.val x| ≤ 1 / 4096) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat : Binary32) ∧
      |F32.val (ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat : Binary32) -
        Real.sinc (F32.val x)| ≤ F32.ulp (Real.sinc (F32.val x)) := by
  obtain ⟨f, e⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl, e]
  push_cast
  have h1 := sinc_small (v := F32.val x) (h.trans (by norm_num))
  have h2 : F32.val x ^ 2 ≤ (1 / 4096) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h3 : 1 - 1 / 2 ^ 26 ≤ Real.sinc (F32.val x) := by
    have := (abs_le.1 h1).2
    norm_num at h2 ⊢; linarith only [this, h2]
  have h4 := F32.ulp_ge (Real.sinc (F32.val x))
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num,
    abs_of_nonneg (by norm_num at h3 ⊢; linarith only [h3])] at h4
  refine h1.trans ?_
  norm_num at h2 h3 h4 ⊢; linarith only [h2, h3, h4]

/-- **`sincf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : SincSpec32 ((anyFn S).runM m) 0 := by
  rw [show (anyFn S).runM m = anyF S m from funext (anyFn_runM S m)]
  obtain ⟨htf, htv⟩ := F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  have hsmall : ∀ x : Binary32, F32.Fin32 x →
      ((F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat ↔
        |F32.val x| < 1 / 4096) := by
    intro x hx
    rw [F32.ax_toNat]
    obtain ⟨h1, h2, h3⟩ := F32.word_cmp32 hx (c := (0x39800000#32).toNat) (by decide)
    have e : F32.wordAbs32 (0x39800000#32).toNat = 1 / 4096 := by
      rw [show (0x39800000#32).toNat = 0x39800000 from rfl, F32.wordAbs32]; norm_num
    rw [e] at h1 h2 h3
    constructor
    · exact h1
    · intro h
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) (0x39800000#32).toNat
        with h' | h' | h'
      · exact h'
      · exact absurd (h2 h') h.ne
      · exact absurd (h3 h') (not_lt.2 h.le)
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]
    unfold anyF
    rw [ite_eq_left (F32.fin_ax hx)]
    split_ifs with h
    · exact one_small ((hsmall x hx).1 h).le
    · have hlo := not_lt.1 fun h' => h ((hsmall x hx).2 h')
      obtain ⟨f, e⟩ := any_core S m hx hlo
      exact snap_faithful m f (sinc_ge_mid hx hlo ‹_›) ((Real.abs_sinc_le_one _).trans (by norm_num)) e
    · obtain ⟨f, e⟩ := any_core S m hx (not_lt.1 fun h' => h ((hsmall x hx).2 h'))
      exact rndW_faithful f ((Real.abs_sinc_le_one _).trans (by norm_num))
        (e.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
  · unfold anyF
    rw [ite_eq_left (F32.fin_ax hx), ite_eq_left ((hsmall x hx).2 (by rw [h0]; norm_num))]
    rfl
  · have h : F32.wordOf F32.inf32 &&& 0x7fffffff#32 = 0x7f800000#32 := by decide
    unfold anyF
    rw [h, ite_eq_right (lt_irrefl _), ite_eq_left rfl]; rfl
  · have h : F32.wordOf F32.ninf32 &&& 0x7fffffff#32 = 0x7f800000#32 := by decide
    unfold anyF
    rw [h, ite_eq_right (lt_irrefl _), ite_eq_left rfl]; rfl
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    have e0 : (0x7f800000#32).toNat = 0x7f800000 := rfl
    unfold anyF
    rw [ite_eq_right (by rw [e0]; omega), ite_eq_right]
    · exact F32.nan32_isNaN
    · intro h'; rw [h', e0] at h; omega

/-! ## The registrations -/

/-- `anyFn` as a `p0` program, `thm` the name of this. -/
def cert (thm : String) : CertifiedSinc32 where
  fn := anyFn S
  p := 0
  theorem_ := thm
  sound := (funext (anyFn S).runM_nearest : (anyFn S).runM .nearest = (anyFn S).run) ▸ anyFn_spec S .nearest

/-- With FMA. -/
def certified : CertifiedSinc32 := cert .fma "Mathri.Special.Sinc.F32.P0.Any.certified"

/-- Without. -/
def noFma : CertifiedSinc32 := cert .plain "Mathri.Special.Sinc.F32.P0.Any.noFma"

/-- `cert` keeps its promise in every mode. -/
def any (thm thm' : String) : AnyMode32 where
  F := sincf
  onRun f a := match a with
    | .cr => False
    | .p n => SincSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofSincf (cert S thm)
  anyMode := anyFn_spec S
  theorem_ := thm'

theorem certified_any (m : Mode) : SincSpec32 (certified.fn.runM m) 0 := anyFn_spec .fma m

theorem noFma_any (m : Mode) : SincSpec32 (noFma.fn.runM m) 0 := anyFn_spec .plain m

/-- `mathri_sincf_p0_any` in every mode, with FMA. -/
def alt : AnyMode32 := any .fma certified.theorem_ "Mathri.Special.Sinc.F32.P0.Any.certified_any"

/-- The same without FMA. -/
def altNf : AnyMode32 := any .plain noFma.theorem_ "Mathri.Special.Sinc.F32.P0.Any.noFma_any"

/-- `mathri_sincf_p0`, `alt` outside round-to-nearest. -/
def altFma : AltMode32 :=
  alt.alt (ofSincf P0.Gen.certified) rfl "Mathri.Special.Sinc.F32.P0.Any.altFma"

/-- The same without FMA. -/
def altNoFma : AltMode32 :=
  altNf.alt (ofSincf P0.NoFma.certified) rfl "Mathri.Special.Sinc.F32.P0.Any.altNoFma"

end Mathri.Special.Sinc.F32.P0.Any
