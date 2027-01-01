/-
`mathri_i0ef_p0_any`, `mathri_i1ef_p0_any` and `mathri_i2f_p0_any`: `e^(-|x|)·I₀(x)`, `e^(-|x|)·I₁(x)` and `I₂(x)` within
an ulp in every rounding mode, with no axiom, which `mathri_i0ef_p0`, `mathri_i1ef_p0` and `mathri_i2f_p0` run outside
round-to-nearest: the kernels of the `p0` programs in binary64 in the caller's mode, times the factor of the mode that
makes the conversion to binary32 faithful (`Mathri.Special.F32.close_dir`, `close_sgn`). `i2f` is
`Mathri.Special.BesselIn.F32.i2IR`.
-/
module

public import Mathri.Special.BesselIn.Promise
public import Mathri.Special.BesselIn.F32.P0.Inst
public import Mathri.Special.BesselIn.F32.Spec
public import Mathri.Special.F32.DirRnd
public import Mathri.Special.BesselIn.F32.P0.Near2
public import Mathri.Registry.Base
public import Mathri.F64.Mode
import Mathri.Exp2.F64.AnyMode.Data
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F64.Exact
import Mathri.F64.Ops

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BesselIn.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselI Mathri.Special.BesselI.F32
open Mathri.Special.BesselIn Mathri.Special.BesselIn.F32
open Mathri.Special.F32 (dirIR dirIR_evalM dirM dirSIR dirSIR_evalM dirSM dirSM_zero close_sgn)
open Mathri.Special.BesselI.F32.P0.Any (sgIR sgW sgW_eq)

/-! ## The program -/

/-- The program for `n`, `0` or `1`. -/
def anyIR (fm : Bool) (n : ℕ) : Exp [.f32] .f32 :=
  .note (.rem "The kernel in binary64 in the current mode, times 1 + 2^-25 or 1 - 2^-25 against the last rounding.") <|
  .let_ "ux" (.bits (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .ite (.expect (.ult (v# 0) (.word (cut n))) true)
    (if n = 0 then .let_ "a" (.ext (.ofBits (v# 0))) (.rnd (.mul64 (kerIR fm 0) dirIR))
     else .ite (.eq (v# 0) (.word 0#32)) (v# 2)
      (.let_ "a" (.ext (.ofBits (v# 0))) <|
        .rnd (.mul64 (.mul64 (v# 0) (kerIR fm 1)) (dirSIR (sgIR (v# 2) (v# 1))))))
    (.ofBits (.ite (.ult (.word 0x7f800000#32) (v# 0)) (.word 0x7fc00000#32)
      (if n = 1 then .isub (v# 1) (v# 0) else .word 0#32)))

/-! ## The model in a mode -/

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (fm : Bool) (n : ℕ) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < (cut n).toNat then
    let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
    if n = 0 then rndM m (mul64M m (kerM m fm 0 a ax) (dirM m))
    else if ax = 0#32 then x
    else rndM m (mul64M m (mul64M m a (kerM m fm 1 a ax)) (dirSM m (sgW ux ax)))
  else ExecFloat.Binary.ofNatBits (coldI n ux ax).toNat

theorem anyIR_runM (m : Mode) (name : String) (fm : Bool) {n : ℕ} (hn : n ≤ 1) :
    (Fn1.mk name (anyIR fm n)).runM m = anyF m fm n := by
  funext x
  unfold anyIR Fn1.runM anyF coldI sgW
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  generalize BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = ux
  by_cases h : (ux &&& 0x7fffffff#32).toNat < (cut n).toNat
  · simp only [ite_eq_left h]
    by_cases h0 : n = 0
    · subst h0
      simp only [ite_true, Exp.evalM, Env.get, kerIR_evalM, dirIR_evalM]
      rfl
    simp only [ite_eq_right h0, Exp.evalM, Env.get, decide_eq_true_eq]
    by_cases hz : ux &&& 0x7fffffff#32 = 0#32
    · simp only [ite_eq_left hz]
    simp only [ite_eq_right hz, Exp.evalM, Env.get, kerIR_evalM, dirSIR_evalM, sgIR]
    rfl
  · simp only [ite_eq_right h, show n ≠ 2 by omega, ite_false]
    split_ifs <;> simp only [Exp.evalM, Env.get]

/-! ## The error -/

/-- `I₁(a)·e^(-a)/a` is at most `1/2`. -/
private theorem lap_one {a : ℝ} (h : 0 ≤ a) : lapI 1 0 a ≤ 1 / 2 := by
  have h0 : lapI 1 0 0 = 1 / 2 := by
    rw [lapI_zero_eq]
    have : E (ic 1) ((0 : ℝ) ^ 2 / 4) = 1 := by
      rw [show (0 : ℝ) ^ 2 / 4 = 0 by norm_num, E, tsum_eq_single 0 fun k hk => by rw [zero_pow hk, mul_zero]]
      norm_num [ic]
    rw [this, neg_zero, Real.exp_zero]; norm_num
  rw [← h0, lapI_eq, lapI_eq]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_
  have c : 0 ≤ 1 - Real.cos t := by linarith only [Real.cos_le_one t]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ?_
  · rw [neg_zero, zero_mul, neg_mul]; exact neg_nonpos.2 (mul_nonneg h c)
  · exact mul_nonneg (pow_nonneg c _) (mul_nonneg (cI_pos 1).le (by rw [pow_mul]; positivity))

theorem i0_near (m : Mode) (fm : Bool) : Near32 i0eR (anyF m fm 0) 0 := fun x hx => by
  obtain ⟨-, -, -, hax, -, -⟩ := abs_word hx
  obtain ⟨-, -, k, k1, k2⟩ := ker_at m fm (n := 0) (by norm_num) hx (by norm_num)
  unfold anyF
  dsimp only
  rw [show cut 0 = 0x7f800000#32 from rfl, ite_eq_left hax, i0eR_eq]
  simp only [ite_true]
  have c := close_sgn m k (by positivity) (by norm_num) (le_trans (by norm_num) k1) (k2.trans (by norm_num)) false
  simpa only [Bool.false_eq_true, ite_false, dirSM_zero] using c

theorem i1_near (m : Mode) (fm : Bool) : Near32 i1eR (anyF m fm 1) 0 := fun x hx => by
  obtain ⟨-, -, -, hax, -, -⟩ := abs_word hx
  unfold anyF
  dsimp only
  rw [show cut 1 = 0x7f800000#32 from rfl, ite_eq_left hax, i1eR_eq]
  simp only [one_ne_zero, ite_false]
  by_cases hz : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32
  · rw [ite_eq_left hz]
    have h0 : F32.val x = 0 := by
      refine (F32.val_word_sign x hx).2.2.2 ?_
      rw [← F32.ax_toNat, hz]; rfl
    left
    refine ⟨hx, ?_⟩
    rw [h0, zero_mul, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (le_trans (by positivity) (F32.ulp_ge _))
  rw [ite_eq_right hz]
  have h0 : F32.val x ≠ 0 := fun h => hz (by
    apply BitVec.eq_of_toNat_eq
    rw [F32.ax_toNat, F32.word_zero hx h]; rfl)
  obtain ⟨fa, va, k, k1, -⟩ := ker_at m fm (n := 1) (by norm_num) hx (by norm_num)
  have F1 : lapN 1 |F32.val x| ≤ 1 / 2 := by
    rw [lapN, ite_eq_right (by norm_num)]; exact lap_one (abs_nonneg _)
  have F0 : 0 < lapN 1 |F32.val x| := lt_of_lt_of_le (by positivity) k1
  have X0 : 1 / 2 ^ 149 ≤ |F32.val x| := least hx h0
  have X1 : |F32.val x| ≤ 2 ^ 128 := by exact_mod_cast (F32.abs_val_lt x hx).le
  have Xp : 0 < |F32.val x| := abs_pos.2 h0
  have ra := Rl.exact fa
  rw [va] at ra
  have lo : 1 / 2 ^ 549 ≤ |F32.val x| * lapN 1 |F32.val x| :=
    le_trans (by norm_num) (mul_le_mul X0 k1 (by positivity) Xp.le)
  have hi : |F32.val x| * lapN 1 |F32.val x| ≤ 2 ^ 127 := (mul_le_mul X1 F1 F0.le (by positivity)).trans (by norm_num)
  have y := ra.mulM m k le_rfl (by positivity) (by norm_num) (by norm_num) Xp F0 (le_trans (by norm_num) lo)
    (hi.trans (by norm_num))
  have c := close_sgn m y (by positivity) (by norm_num) (le_trans (by norm_num) lo) (hi.trans (by norm_num))
    (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x))
  rw [← sgW_eq] at c
  have e : (if decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) = true then -(|F32.val x| * lapN 1 |F32.val x|)
      else |F32.val x| * lapN 1 |F32.val x|) = F32.val x * lapN 1 |F32.val x| := by
    obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
    by_cases h : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
    · rw [ite_eq_left (by simpa using h)]; nth_rw 1 [abs_of_nonpos (s2 h)]; ring
    · rw [ite_eq_right (by simpa using h)]; nth_rw 1 [abs_of_nonneg (s1 (not_le.1 h))]
  rwa [e] at c

/-! ## The promises -/

theorem anyF_ends (m : Mode) (fm : Bool) (n : ℕ) :
    Ends32 (anyF m fm n) (ExecFloat.Binary.ofNatBits (coldI n 0x7f800000#32 0x7f800000#32).toNat)
      (ExecFloat.Binary.ofNatBits (coldI n 0xff800000#32 0x7f800000#32).toNat) := by
  have hcut : (cut n).toNat ≤ (0x7f800000#32).toNat := by unfold cut; split_ifs <;> decide
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have h : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat :=
      F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = (0x7f800000#32).toNat + 1 from rfl] at h
    unfold anyF
    dsimp only
    rw [ite_eq_right (by omega), coldI, ite_eq_left (by omega)]
    decide
  · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits F32.inf32) = 0x7f800000#32 := by decide +kernel
    unfold anyF
    dsimp only
    rw [e, show 0x7f800000#32 &&& 0x7fffffff#32 = 0x7f800000#32 from rfl, ite_eq_right (not_lt.2 hcut)]
  · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits F32.ninf32) = 0xff800000#32 := by decide +kernel
    unfold anyF
    dsimp only
    rw [e, show 0xff800000#32 &&& 0x7fffffff#32 = 0x7f800000#32 from rfl, ite_eq_right (not_lt.2 hcut)]

/-- `mathri_i0ef_p0_any` or `mathri_i1ef_p0_any`, with FMA or without. -/
def anyFn (fm : Bool) (n : ℕ) (name : String) : Fn1 := ⟨name, anyIR fm n⟩

theorem i0_specM (fm : Bool) (name : String) (m : Mode) : I0eSpec32 ((anyFn fm 0 name).runM m) 0 := by
  rw [show (anyFn fm 0 name).runM m = anyF m fm 0 from anyIR_runM m name fm (by norm_num)]
  exact ⟨i0_near m fm, anyF_ends m fm 0⟩

theorem i1_specM (fm : Bool) (name : String) (m : Mode) : I1eSpec32 ((anyFn fm 1 name).runM m) 0 := by
  rw [show (anyFn fm 1 name).runM m = anyF m fm 1 from anyIR_runM m name fm le_rfl]
  refine ⟨i1_near m fm, anyF_ends m fm 1, fun x hx h0 => ?_⟩
  have hz : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.ax_toNat, F32.word_zero hx h0]; rfl
  unfold anyF
  dsimp only
  rw [hz, show cut 1 = 0x7f800000#32 from rfl, ite_eq_left (by decide)]
  simp only [one_ne_zero, ite_false, ite_true]

theorem i2_specM (fm : Bool) (name : String) (m : Mode) : I2Spec32 ((Fn1.mk name (i2IR true fm)).runM m) 0 :=
  i2F_spec m name true fm (.inl rfl)

/-! ## The registrations -/

open Mathri.Registry Mathri.Special.BesselIn.F32.P0.Inst

def i0Fn (fm : Bool) : Fn1 := anyFn fm 0 "mathri_i0ef_p0_any"
def i1Fn (fm : Bool) : Fn1 := anyFn fm 1 "mathri_i1ef_p0_any"
def i2Fn (fm : Bool) : Fn1 := ⟨"mathri_i2f_p0_any", i2IR true fm⟩

def i0Cert (fm : Bool) : CertifiedI0ef where
  fn := i0Fn fm
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i0Cert"
  sound := (funext (i0Fn fm).runM_nearest : (i0Fn fm).runM .nearest = (i0Fn fm).run) ▸
    i0_specM fm _ .nearest

def i1Cert (fm : Bool) : CertifiedI1ef where
  fn := i1Fn fm
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i1Cert"
  sound := (funext (i1Fn fm).runM_nearest : (i1Fn fm).runM .nearest = (i1Fn fm).run) ▸
    i1_specM fm _ .nearest

def i2Cert (fm : Bool) : CertifiedI2f where
  fn := i2Fn fm
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i2Cert"
  sound := (funext (i2Fn fm).runM_nearest : (i2Fn fm).runM .nearest = (i2Fn fm).run) ▸
    i2_specM fm _ .nearest

def i0Alt (fm : Bool) : AnyMode32 where
  F := i0ef
  onRun f a := match a with
    | .cr => False
    | .p n => I0eSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofI0ef (i0Cert fm)
  anyMode := i0_specM fm _
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i0_specM"

def i1Alt (fm : Bool) : AnyMode32 where
  F := i1ef
  onRun f a := match a with
    | .cr => False
    | .p n => I1eSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofI1ef (i1Cert fm)
  anyMode := i1_specM fm _
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i1_specM"

def i2Alt (fm : Bool) : AnyMode32 where
  F := i2f
  onRun f a := match a with
    | .cr => False
    | .p n => I2Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofI2f (i2Cert fm)
  anyMode := i2_specM fm _
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i2_specM"

theorem i0ef_alt_any (p : CertifiedI0ef) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    I0eSpec32 (p.fn.runAlt (i0Fn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact i0_specM fm _ m

theorem i1ef_alt_any (p : CertifiedI1ef) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    I1eSpec32 (p.fn.runAlt (i1Fn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact i1_specM fm _ m

theorem i2f_alt_any (p : CertifiedI2f) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    I2Spec32 (p.fn.runAlt (i2Fn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact i2_specM fm _ m

def i0AltFma : AltMode32 where
  F := i0ef
  onRun := (i0Alt true).onRun
  promise_iff := (i0Alt true).promise_iff
  impl := ofI0ef i0ef_p0
  alt := i0Alt true
  anyMode := i0ef_alt_any i0ef_p0 true rfl
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i0ef_alt_any"

def i0AltNoFma : AltMode32 where
  F := i0ef
  onRun := (i0Alt false).onRun
  promise_iff := (i0Alt false).promise_iff
  impl := ofI0ef i0ef_p0NoFma
  alt := i0Alt false
  anyMode := i0ef_alt_any i0ef_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i0ef_alt_any"

def i1AltFma : AltMode32 where
  F := i1ef
  onRun := (i1Alt true).onRun
  promise_iff := (i1Alt true).promise_iff
  impl := ofI1ef i1ef_p0
  alt := i1Alt true
  anyMode := i1ef_alt_any i1ef_p0 true rfl
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i1ef_alt_any"

def i1AltNoFma : AltMode32 where
  F := i1ef
  onRun := (i1Alt false).onRun
  promise_iff := (i1Alt false).promise_iff
  impl := ofI1ef i1ef_p0NoFma
  alt := i1Alt false
  anyMode := i1ef_alt_any i1ef_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i1ef_alt_any"

def i2AltFma : AltMode32 where
  F := i2f
  onRun := (i2Alt true).onRun
  promise_iff := (i2Alt true).promise_iff
  impl := ofI2f i2f_p0
  alt := i2Alt true
  anyMode := i2f_alt_any i2f_p0 true rfl
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i2f_alt_any"

def i2AltNoFma : AltMode32 where
  F := i2f
  onRun := (i2Alt false).onRun
  promise_iff := (i2Alt false).promise_iff
  impl := ofI2f i2f_p0NoFma
  alt := i2Alt false
  anyMode := i2f_alt_any i2f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselIn.F32.P0.Any.i2f_alt_any"

end Mathri.Special.BesselIn.F32.P0.Any
