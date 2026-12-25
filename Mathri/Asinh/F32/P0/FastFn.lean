/-
Fast binary32 `asinh`, `acosh` and `atanh` `p0` programs in any rounding mode, built directly on
`Mathri.Asinh.fastLogIR` (no `fdiv` for `asinhf`/`acoshf`, 1-table degree-4 Estrin `log` on `v ≥ 1`):

    asinhf (|x| ≥ 2^-12):  v = a + √(a² + 1),          y = fastLog(v)
    acoshf (x ≥ 1):        v = a + √(a² - 1),          y = fastLog(v),  res = |rndB(y)|
    atanhf (|x| ≥ 2^-12):  v = (1 + a) / (1 - a),      y = fastLog(v) · 0.5

Since `a` is an extended binary32, `a²` is exact in binary64 (`f32_sq_onGrid`) in every rounding
mode, so `a² ± 1` incurs at most a single rounding even without FMA. Wrapping `acoshf`'s final
`rndBIR` in `.abs` guarantees `+0.0` at `x = 1.0` in all rounding modes (including `RD`).
-/
module

public import Mathri.Asinh.F32.P0.FastLog
public import Mathri.Asinh.F32.P0.Spec
import Mathri.Asinh.F32.AnyMode.Arg
import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.Asinh.F32.Kernel
import Mathri.F32.EFT
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (nan32 sgnOr wordOf)
open Mathri.Sinh (sgnInf wHalf)
open Mathri.Atan (ofNatBits_abs32)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-! ## Lean models and IR -/

/-- Fast `asinh a` kernel on `ax = |x|` in mode `m`. -/
noncomputable def fastAsinhKerM (fma : Bool) (m : Mode) (T : List (BitVec 64)) (ax : BitVec 32) :
    Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  let s2 := if fma then fma64M m a a (fd64 wFastOne) else add64M m (mul64M m a a) (fd64 wFastOne)
  let v := add64M m a (ExecFloat.Binary.sqrt s2 m)
  fastLogM fma m T v

/-- Fast `acosh x` kernel on `ux = bits(x)` in mode `m`. -/
noncomputable def fastAcoshKerM (fma : Bool) (m : Mode) (T : List (BitVec 64)) (ux : BitVec 32) :
    Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ux.toNat)
  let s2 := if fma then fma64M m a a (fd64 wFastMOne) else sub64M m (mul64M m a a) (fd64 wFastOne)
  let v := add64M m a (ExecFloat.Binary.sqrt s2 m)
  fastLogM fma m T v

/-- Fast `atanh a` kernel on `ax = |x|` in mode `m`. -/
noncomputable def fastAtanhKerM (fma : Bool) (m : Mode) (T : List (BitVec 64)) (ax : BitVec 32) :
    Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  let v := ExecFloat.Binary.div (add64M m (fd64 wFastOne) a) (sub64M m (fd64 wFastOne) a) m
  mul64M m (fastLogM fma m T v) (fd64 wHalf)

/-- IR for `fastAsinhKerM`, context `[ax, …]`. -/
def fastAsinhKerIR (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "y = log(v) with v = a + sqrt(a^2 + 1), a = |x|; a^2 is exact in binary64") <|
  .let_ "a" (.ext (.ofBits (v# 0)))
  (.let_ "v" (.add64 (v# 0) (.sqrt64
      (if fma then .fma64 (v# 0) (v# 0) (.f64 wFastOne)
       else .add64 (.mul64 (v# 0) (v# 0)) (.f64 wFastOne))))
    (fastLogIR fma T))

/-- IR for `fastAcoshKerM`, context `[ux, …]`. -/
def fastAcoshKerIR (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "y = log(v) with v = x + sqrt(x^2 - 1); x^2 is exact in binary64") <|
  .let_ "a" (.ext (.ofBits (v# 0)))
  (.let_ "v" (.add64 (v# 0) (.sqrt64
      (if fma then .fma64 (v# 0) (v# 0) (.f64 wFastMOne)
       else .sub64 (.mul64 (v# 0) (v# 0)) (.f64 wFastOne))))
    (fastLogIR fma T))

/-- IR for `fastAtanhKerM`, context `[ax, …]`. -/
def fastAtanhKerIR (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "y = log(v)/2 with v = (1 + a)/(1 - a), a = |x|") <|
  .let_ "a" (.ext (.ofBits (v# 0)))
  (.mul64 (.let_ "v" (.div64 (.add64 (.f64 wFastOne) (v# 0)) (.sub64 (.f64 wFastOne) (v# 0)))
    (fastLogIR fma T)) (.f64 wHalf))

/-- `acoshf` shell around `ker`, with `.abs` on the rounded result so `acoshf(1) = +0.0` in all modes. -/
def acoshfAbsGB (m : Mode) (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x - 0x3f800000#32).toNat < (0x40000000#32).toNat then
    ExecFloat.Binary.abs (F32.rndBF m (ker (wordOf x)))
  else if (wordOf x - 0x3f800000#32).toNat < (0x40000001#32).toNat then
    ExecFloat.Binary.ofNatBits 0x7f800000
  else nan32

/-- Fast `asinhf` program. -/
def fastAsinhfIR (fma : Bool) (T : List (BitVec 64)) : Exp [.f32] .f32 :=
  .note (.rem "asinhf, faithful in every rounding mode: a short binary64 logarithm, one") <|
  .note (.rem "rounding to float (absolute value taken), then the sign of x") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x7f800000#32))
    (.note (.rem "\nfinite x: |x| < 2^-12 returns x (underflow raised for a subnormal x)") <|
    .ite (.ult (v# 0) (.word 0x39800000#32))
      (.flag .underflow (v# 2) (v# 2))
      (.ofBits (.xor (.bits (.abs (F32.rndBIR (fastAsinhKerIR fma T))))
        (.and (v# 1) (.word 0x80000000#32)))))
    (.note (.rem "\n+-inf returns inf with the sign of x, NaN returns the quiet NaN") <|
    .ite (.ult (v# 0) (.word 0x7f800001#32))
      (.ofBits (.xor (.word 0x7f800000#32) (.and (v# 1) (.word 0x80000000#32))))
      (.ofBits (.word 0x7fc00000#32)))))

/-- Fast `acoshf` program (`.abs` guarantees `+0.0` at `1.0` in all rounding modes). -/
def fastAcoshfIR (fma : Bool) (T : List (BitVec 64)) : Exp [.f32] .f32 :=
  .note (.rem "acoshf, faithful in every rounding mode: for finite x >= 1 a short binary64") <|
  .note (.rem "logarithm and one rounding to float; fabs makes acosh(1) = +0 also when rounding") <|
  .note (.rem "down. ux - bits(1) < 0x40000000 (unsigned) selects 1 <= x < inf.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 0x3f800000#32)) (.word 0x40000000#32))
    (.abs (F32.rndBIR (fastAcoshKerIR fma T)))
    (.note (.rem "\n+inf returns +inf; x < 1 or NaN returns a quiet NaN") <|
    .ite (.ult (.isub (v# 0) (.word 0x3f800000#32)) (.word 0x40000001#32))
      (.ofBits (.word 0x7f800000#32))
      (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))))

/-- Fast `atanhf` program. -/
def fastAtanhfIR (fma : Bool) (T : List (BitVec 64)) : Exp [.f32] .f32 :=
  .note (.rem "atanhf, faithful in every rounding mode: a short binary64 logarithm, one") <|
  .note (.rem "rounding to float (absolute value taken), then the sign of x") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x3f800000#32))
    (.note (.rem "\n|x| < 1: |x| < 2^-12 returns x (underflow raised for a subnormal x)") <|
    .ite (.ult (v# 0) (.word 0x39800000#32))
      (.flag .underflow (v# 2) (v# 2))
      (.ofBits (.xor (.bits (.abs (F32.rndBIR (fastAtanhKerIR fma T))))
        (.and (v# 1) (.word 0x80000000#32)))))
    (.note (.rem "\n|x| = 1: inf with the sign of x, raising divide-by-zero; |x| > 1 or NaN:") <|
    .note (.rem "quiet NaN") <|
    .ite (.ult (v# 0) (.word 0x3f800001#32))
      (.flag .divByZero (.f32 0)
        (.ofBits (.xor (.word 0x7f800000#32) (.and (v# 1) (.word 0x80000000#32)))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

def fastAsinhfFn (fma : Bool) (T : List (BitVec 64)) (name : String) : Fn1 := ⟨name, fastAsinhfIR fma T⟩
def fastAcoshfFn (fma : Bool) (T : List (BitVec 64)) (name : String) : Fn1 := ⟨name, fastAcoshfIR fma T⟩
def fastAtanhfFn (fma : Bool) (T : List (BitVec 64)) (name : String) : Fn1 := ⟨name, fastAtanhfIR fma T⟩

/-! ## IR ↔ Model equivalence -/

private theorem fastAsinhKerIR_evalM (fma : Bool) (m : Mode) (pool : Nat → Binary32)
    (T : List (BitVec 64)) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (fastAsinhKerIR fma T).evalM m pool (.cons ax ρ) = fastAsinhKerM fma m T ax := by
  cases fma <;> simp only [fastAsinhKerIR, fastAsinhKerM, fastLogIR_evalM, fd64, add64M, mul64M,
    fma64M, extM, Exp.evalM, Env.get, Bool.false_eq_true, ↓reduceIte]

private theorem fastAcoshKerIR_evalM (fma : Bool) (m : Mode) (pool : Nat → Binary32)
    (T : List (BitVec 64)) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (fastAcoshKerIR fma T).evalM m pool (.cons ux ρ) = fastAcoshKerM fma m T ux := by
  cases fma <;> simp only [fastAcoshKerIR, fastAcoshKerM, fastLogIR_evalM, fd64, add64M, sub64M,
    mul64M, fma64M, extM, Exp.evalM, Env.get, Bool.false_eq_true, ↓reduceIte]

private theorem fastAtanhKerIR_evalM (fma : Bool) (m : Mode) (pool : Nat → Binary32)
    (T : List (BitVec 64)) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (fastAtanhKerIR fma T).evalM m pool (.cons ax ρ) = fastAtanhKerM fma m T ax := by
  simp only [fastAtanhKerIR, fastAtanhKerM, fastLogIR_evalM, fd64, add64M, sub64M, mul64M, extM,
    Exp.evalM, Env.get]

theorem fastAsinhfFn_runM (fma : Bool) (m : Mode) (T : List (BitVec 64)) (name : String) (x : Binary32) :
    (fastAsinhfFn fma T name).runM m x = asinhfGB m (fastAsinhKerM fma m T) x := by
  unfold fastAsinhfFn Fn1.runM fastAsinhfIR
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, fastAsinhKerIR_evalM, decide_eq_true_eq]
  rfl

theorem fastAcoshfFn_runM (fma : Bool) (m : Mode) (T : List (BitVec 64)) (name : String) (x : Binary32) :
    (fastAcoshfFn fma T name).runM m x = acoshfAbsGB m (fastAcoshKerM fma m T) x := by
  unfold fastAcoshfFn Fn1.runM fastAcoshfIR
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, fastAcoshKerIR_evalM, decide_eq_true_eq]
  rfl

theorem fastAtanhfFn_runM (fma : Bool) (m : Mode) (T : List (BitVec 64)) (name : String) (x : Binary32) :
    (fastAtanhfFn fma T name).runM m x = atanhfGB m (fastAtanhKerM fma m T) x := by
  unfold fastAtanhfFn Fn1.runM fastAtanhfIR
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, fastAtanhKerIR_evalM, decide_eq_true_eq]
  rfl

/-! ## Helper lemmas -/

/-- Any finite binary32 value squared lies on the binary64 grid. -/
private theorem f32_sq_onGrid {x : Binary32} (hx : F32.Fin32 x) :
    OnGrid (F32.val x * F32.val x) := by
  obtain ⟨mm, e, hval, hm, he⟩ := F32.onGrid_val hx
  refine ⟨mm * mm, 2 * e, ?_, ?_, by omega⟩
  · rw [hval]; push_cast
    rw [show (2 : ℝ) ^ (2 * e) = (2 : ℝ) ^ e * (2 : ℝ) ^ e by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), two_mul]]
    ring
  · rw [abs_mul]
    have h1 : |mm| ≤ 2 ^ 24 - 1 := by omega
    have h2 : |mm| * |mm| ≤ (2 ^ 24 - 1) * (2 ^ 24 - 1) :=
      mul_le_mul h1 h1 (abs_nonneg _) (by norm_num)
    omega

private theorem dec_one' : Fin64 (fd64 wFastOne) ∧ val (fd64 wFastOne) = 1 := by
  have := of_decodes (w := wFastOne) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem dec_mone' : Fin64 (fd64 wFastMOne) ∧ val (fd64 wFastMOne) = -1 := by
  have := of_decodes (w := wFastMOne) (q := -1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- Combine `|val v - V| ≤ c / 2^52 * V` with `fastLogM_spec` to get relative error `≤ 2^-28`. -/
private theorem combFastLog (fma : Bool) (m : Mode) {T : List (BitVec 64)} (hT : fastTabOK T = true)
    {v : Binary64} {V c : ℝ} (fv : Fin64 v) (hc12 : c ≤ 12)
    (hV_lo : 1 + 1 / 2 ^ 12 ≤ V) (hV_hi : V ≤ 2 ^ 129 + 2 ^ 128)
    (hv_err : |val v - V| ≤ c / 2 ^ 52 * V) :
    Fin64 (fastLogM fma m T v) ∧
      0 ≤ Real.log V ∧
      |val (fastLogM fma m T v) - Real.log V| ≤ Real.log V / 2 ^ 28 ∧
      val (fastLogM fma m T v) ≤ 2 ^ 7 := by
  have hV_pos : 0 < V := by linarith only [hV_lo]
  have hcv : c / 2 ^ 52 * V ≤ 12 / 2 ^ 52 * V :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc12 (by norm_num)) hV_pos.le
  obtain ⟨hv_l, hv_u⟩ := abs_le.1 hv_err
  have hv_lo13 : 1 + 1 / 2 ^ 13 ≤ val v := by
    have h1 : V - 12 / 2 ^ 52 * V ≤ val v := by linarith only [hv_l, hcv]
    linarith only [h1, hV_lo]
  have hv1 : 1 ≤ val v := by linarith only [hv_lo13]
  have hv2 : val v ≤ 2 ^ 130 := by linarith only [hv_u, hcv, hV_hi]
  obtain ⟨fy, -, ey, hy100⟩ := fastLogM_spec fma m hT fv hv1 hv2
  have ey' := ey hv_lo13
  have hlogV_lo : 1 / 2 ^ 13 ≤ Real.log V := by
    have hlb := (Mathri.Real.log_bounds hV_pos).1
    have hinv : 1 / V ≤ 1 / (1 + 1 / 2 ^ 12) := one_div_le_one_div_of_le (by norm_num) hV_lo
    linarith only [hlb, hinv]
  have hlog_diff : |Real.log (val v) - Real.log V| ≤ Real.log V / 2 ^ 33 := by
    rw [← Real.log_div (by linarith only [hv1]) hV_pos.ne']
    set q := val v / V
    have hq_err : |q - 1| ≤ 12 / 2 ^ 52 := by
      rw [show q - 1 = (val v - V) / V by simp only [q]; field_simp]
      rw [abs_div, abs_of_pos hV_pos, div_le_iff₀ hV_pos]
      linarith only [hv_err, hcv]
    have hq_lo : 1 / 2 ≤ q := by have := (abs_le.1 hq_err).1; linarith only [this]
    have hb := Mathri.Real.log_bounds (by linarith only [hq_lo] : 0 < q)
    have hab := abs_le.1 hq_err
    have hlogq : |Real.log q| ≤ 24 / 2 ^ 52 := by
      rw [abs_le]; constructor
      · have h1 : (q - 1) / q ≤ Real.log q := by
          have : 1 - 1 / q = (q - 1) / q := by field_simp
          linarith only [hb.1, this]
        have h2 : -(24 / 2 ^ 52) * q ≤ q - 1 := by nlinarith only [hab.1, hq_lo]
        rw [← le_div_iff₀ (by linarith only [hq_lo])] at h2
        linarith only [h1, h2]
      · linarith only [hb.2, hab.2]
    linarith only [hlogq, hlogV_lo]
  have hlogv_hi : Real.log (val v) ≤ Real.log V + Real.log V / 2 ^ 33 := by
    have := (abs_le.1 hlog_diff).2; linarith only [this]
  refine ⟨fy, by linarith only [hlogV_lo], ?_, by linarith only [hy100]⟩
  have eq1 : val (fastLogM fma m T v) - Real.log V =
      (val (fastLogM fma m T v) - Real.log (val v)) + (Real.log (val v) - Real.log V) := by ring
  rw [eq1]; refine (abs_add_le _ _).trans ?_
  linarith only [ey', hlog_diff, hlogv_hi, hlogV_lo]

/-- Relative error of `sqrt(s2)` when `|val s2 - S2| ≤ 2 / 2^52 * S2` and `S2 ≥ 1 / 2^30`. -/
private theorem sqrt_rel_err (m : Mode) {s2 : Binary64} {S2 : ℝ} (fs2 : Fin64 s2)
    (hS2_lo : 1 / 2 ^ 30 ≤ S2) (hS2_hi : S2 ≤ 2 ^ 257)
    (he : |val s2 - S2| ≤ 2 / 2 ^ 52 * S2) :
    Fin64 (ExecFloat.Binary.sqrt s2 m) ∧
      |val (ExecFloat.Binary.sqrt s2 m) - √S2| ≤ 4 / 2 ^ 52 * √S2 := by
  have hS2_pos : 0 < S2 := by linarith only [hS2_lo]
  obtain ⟨hl, hu⟩ := abs_le.1 he
  have hs2_lo : S2 / 2 ≤ val s2 := by linarith only [hl, hS2_pos]
  have hs2_nn : 0 ≤ val s2 := by linarith only [hs2_lo, hS2_pos]
  have hsq_pos : 0 < √S2 := Real.sqrt_pos.2 hS2_pos
  have hsq_lo : 1 / 2 ^ 15 ≤ √S2 := by
    rw [show (1 : ℝ) / 2 ^ 15 = √(1 / 2 ^ 30) by rw [show (1 : ℝ) / 2 ^ 30 = (1 / 2 ^ 15) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hS2_lo
  have hsq_hi : √(val s2) ≤ 2 ^ 129 := by
    have h1 : val s2 ≤ 2 ^ 258 := by linarith only [hu, hS2_hi]
    calc √(val s2) ≤ √(2 ^ 258) := Real.sqrt_le_sqrt h1
      _ = 2 ^ 129 := by rw [show (2 : ℝ) ^ 258 = (2 ^ 129) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨fsq, vsq⟩ := sqrtM_spec m fs2 hs2_nn
  refine ⟨fsq, ?_⟩
  have hsq_diff : |√(val s2) - √S2| ≤ 2 / 2 ^ 52 * √S2 := by
    have hden_pos : 0 < √(val s2) + √S2 := by linarith only [Real.sqrt_nonneg (val s2), hsq_pos]
    have hmul : (√(val s2) - √S2) * (√(val s2) + √S2) = val s2 - S2 := by
      have h1 := Real.mul_self_sqrt hs2_nn
      have h2 := Real.mul_self_sqrt hS2_pos.le
      nlinarith only [h1, h2]
    have h1 : |√(val s2) - √S2| * (√(val s2) + √S2) = |val s2 - S2| := by
      rw [← abs_of_pos hden_pos, ← abs_mul, hmul]
    have h2 : |√(val s2) - √S2| * √S2 ≤ |√(val s2) - √S2| * (√(val s2) + √S2) :=
      mul_le_mul_of_nonneg_left (by linarith only [Real.sqrt_nonneg (val s2)]) (abs_nonneg _)
    have h3 : 2 / 2 ^ 52 * S2 = 2 / 2 ^ 52 * √S2 * √S2 := by
      rw [mul_assoc, Real.mul_self_sqrt hS2_pos.le]
    nlinarith only [h1, h2, h3, he, hsq_pos]
  have hrnd : |val (ExecFloat.Binary.sqrt s2 m) - √(val s2)| ≤ 1 / 2 ^ 52 * √(val s2) + 2 * η := by
    rw [vsq]
    have h := roundAtM_err m (√(val s2))
    rw [abs_of_nonneg (Real.sqrt_nonneg _), show 2 * u = 1 / 2 ^ 52 by rw [u_val]; norm_num] at h
    exact h
  have hsq_u : √(val s2) ≤ (1 + 2 / 2 ^ 52) * √S2 := by
    have := (abs_le.1 hsq_diff).2; linarith only [this]
  have h2η : 2 * η ≤ 1 / 2 ^ 60 * √S2 := by
    have h1 : 2 * η ≤ 1 / 2 ^ 199 := by have := η_le; linarith only [this]
    nlinarith only [h1, hsq_lo]
  have eq1 : val (ExecFloat.Binary.sqrt s2 m) - √S2 =
      (val (ExecFloat.Binary.sqrt s2 m) - √(val s2)) + (√(val s2) - √S2) := by ring
  rw [eq1]; refine (abs_add_le _ _).trans ?_
  have h1 : 1 / 2 ^ 52 * √(val s2) ≤ 1 / 2 ^ 52 * ((1 + 2 / 2 ^ 52) * √S2) :=
    mul_le_mul_of_nonneg_left hsq_u (by norm_num)
  linarith only [hrnd, h1, h2η, hsq_diff, hsq_pos]

/-- `a² ± 1` computed via FMA or `a*a ± 1` has relative error `≤ 2 / 2^52` when `a` is an exact f32. -/
private theorem sq_pm_one_err (fma : Bool) (m : Mode) (s : ℝ) (hs : s = 1 ∨ s = -1)
    {a : Binary64} (fa : Fin64 a) (hsq_grid : OnGrid (val a * val a))
    (ha_nn : 0 ≤ val a) (ha_hi : val a < 2 ^ 128) (hS2_lo : 1 / 2 ^ 30 ≤ val a ^ 2 + s) :
    let wS := if s = 1 then wFastOne else wFastMOne
    let s2 := if fma then fma64M m a a (fd64 wS)
      else if s = 1 then add64M m (mul64M m a a) (fd64 wFastOne)
      else sub64M m (mul64M m a a) (fd64 wFastOne)
    Fin64 s2 ∧ |val s2 - (val a ^ 2 + s)| ≤ 2 / 2 ^ 52 * (val a ^ 2 + s) := by
  intro wS s2
  obtain ⟨f1, v1⟩ := dec_one'
  obtain ⟨fm1, vm1⟩ := dec_mone'
  have hS2_pos : 0 < val a ^ 2 + s := by linarith only [hS2_lo]
  have ha2_hi : val a ^ 2 ≤ 2 ^ 256 := by
    calc val a ^ 2 ≤ (2 ^ 128) ^ 2 := pow_le_pow_left₀ ha_nn ha_hi.le 2
      _ = 2 ^ 256 := by norm_num
  have hS2_hi : |val a ^ 2 + s| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_pos hS2_pos]
    rcases hs with rfl | rfl <;> linarith only [ha2_hi, bigM, q300.1]
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have h2η : 2 * η ≤ 1 / 2 ^ 60 * (val a ^ 2 + s) := by
    have h1 : 2 * η ≤ 1 / 2 ^ 199 := by have := η_le; linarith only [this]
    nlinarith only [h1, hS2_lo]
  have hmul_ex : Fin64 (mul64M m a a) ∧ val (mul64M m a a) = val a ^ 2 := by
    have hbd : |val a * val a| ≤ 2 ^ (1023 : ℤ) := by
      rw [← sq, abs_of_nonneg (sq_nonneg _)]; linarith only [ha2_hi, bigM, q300.1]
    obtain ⟨fm, vm⟩ := mulM_spec m fa fa hbd
    exact ⟨fm, by rw [vm, roundAtM_of_onGrid m hsq_grid, sq]⟩
  cases fma
  · simp only [s2, Bool.false_eq_true, ↓reduceIte]
    rcases hs with rfl | rfl
    · simp only [↓reduceIte]
      obtain ⟨fa', va'⟩ := addM_spec m hmul_ex.1 f1 (by rw [hmul_ex.2, v1]; exact hS2_hi)
      refine ⟨fa', ?_⟩
      rw [va', hmul_ex.2, v1]
      have h := roundAtM_err m (val a ^ 2 + 1)
      rw [h2u, abs_of_pos hS2_pos] at h
      linarith only [h, h2η, hS2_pos]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [hne, ↓reduceIte]
      obtain ⟨fs', vs'⟩ := subM_spec m hmul_ex.1 f1 (by
        rw [hmul_ex.2, v1, sub_eq_add_neg]; exact hS2_hi)
      refine ⟨fs', ?_⟩
      rw [vs', hmul_ex.2, v1, show val a ^ 2 - 1 = val a ^ 2 + -1 by ring]
      have h := roundAtM_err m (val a ^ 2 + -1)
      rw [h2u, abs_of_pos (a := val a ^ 2 + -1) hS2_pos] at h
      linarith only [h, h2η, hS2_pos]
  · simp only [s2, ↓reduceIte]
    have fwS : Fin64 (fd64 wS) ∧ val (fd64 wS) = s := by
      rcases hs with rfl | rfl
      · simpa [wS] using ⟨f1, v1⟩
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simpa [wS, hne] using ⟨fm1, vm1⟩
    obtain ⟨ff, vf⟩ := fmaM_spec' m fa fa fwS.1 (by rw [← sq, fwS.2]; exact hS2_hi)
    refine ⟨ff, ?_⟩
    rw [vf, ← sq, fwS.2]
    have h := roundAtM_err m (val a ^ 2 + s)
    rw [h2u, abs_of_pos hS2_pos] at h
    linarith only [h, h2η, hS2_pos]

/-! ## `KerMOK` for all three fast kernels -/

theorem fastAsinhKerM_ok (fma : Bool) (m : Mode) {T : List (BitVec 64)} (hT : fastTabOK T = true) :
    KerMOK (fastAsinhKerM fma m T) (fun x => wordOf x &&& 0x7fffffff#32)
      (fun x => Real.arsinh |F32.val x|) (fun x => 1 / 2 ^ 12 ≤ |F32.val x|) := by
  intro x hx ht
  obtain ⟨fa, va⟩ := extM_spec m (F32.abs_fin hx)
  rw [F32.val_abs hx] at va
  have ha_hi : val (extM m (ExecFloat.Binary.abs x)) < 2 ^ 128 := by
    have r2 := F32.abs_val_lt x hx
    rw [show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num, ← va] at r2; exact r2
  have ha_lo : 1 / 2 ^ 12 ≤ val (extM m (ExecFloat.Binary.abs x)) := by rw [va]; exact ht
  have ha_nn : 0 ≤ val (extM m (ExecFloat.Binary.abs x)) := by linarith only [ha_lo]
  have hsq_grid : OnGrid (val (extM m (ExecFloat.Binary.abs x)) * val (extM m (ExecFloat.Binary.abs x))) := by
    rw [va, abs_mul_abs_self]; exact f32_sq_onGrid hx
  simp only [fastAsinhKerM]
  rw [ofNatBits_abs32]
  set a := extM m (ExecFloat.Binary.abs x)
  have hS2_lo : 1 / 2 ^ 30 ≤ val a ^ 2 + 1 := by nlinarith only [sq_nonneg (val a)]
  have hS2_hi : val a ^ 2 + 1 ≤ 2 ^ 257 := by
    have : val a ^ 2 ≤ (2 ^ 128) ^ 2 := pow_le_pow_left₀ ha_nn ha_hi.le 2
    linarith only [this]
  have hs2 := sq_pm_one_err fma m 1 (Or.inl rfl) fa hsq_grid ha_nn ha_hi hS2_lo
  simp only [↓reduceIte] at hs2
  obtain ⟨fs2, es2⟩ := hs2
  set s2 := if fma then fma64M m a a (fd64 wFastOne) else add64M m (mul64M m a a) (fd64 wFastOne)
  obtain ⟨fsq, esq⟩ := sqrt_rel_err m fs2 hS2_lo hS2_hi es2
  set sq := ExecFloat.Binary.sqrt s2 m
  set V := val a + √(val a ^ 2 + 1)
  have hsq_ge1 : 1 ≤ √(val a ^ 2 + 1) :=
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(val a ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (val a)])
  have hV_lo : 1 + 1 / 2 ^ 12 ≤ V := by linarith only [ha_lo, hsq_ge1]
  have hsq_le : √(val a ^ 2 + 1) ≤ val a + 1 := by
    rw [← Real.sqrt_sq (by linarith only [ha_nn] : 0 ≤ val a + 1)]
    exact Real.sqrt_le_sqrt (by nlinarith only [ha_nn])
  have hV_hi : V ≤ 2 ^ 129 + 2 ^ 128 := by linarith only [ha_hi, hsq_le]
  have hV_pos : 0 < V := by linarith only [hV_lo]
  have hsum_err : |val a + val sq - V| ≤ 4 / 2 ^ 52 * V := by
    rw [show val a + val sq - V = val sq - √(val a ^ 2 + 1) by simp only [V]; ring]
    have h1 : √(val a ^ 2 + 1) ≤ V := by linarith only [ha_nn]
    linarith only [esq, h1, show (0 : ℝ) ≤ 4 / 2 ^ 52 by norm_num]
  obtain ⟨fv, vv⟩ := addM_spec m fa fsq (by
    have h1 := (abs_le.1 hsum_err).2
    have h2 := (abs_le.1 hsum_err).1
    rw [abs_of_nonneg (by linarith only [h2, hV_pos])]
    linarith only [h1, hV_hi, bigM, q300.2.2])
  have hv_err : |val (add64M m a sq) - V| ≤ 6 / 2 ^ 52 * V := by
    rw [show add64M m a sq = ExecFloat.Binary.add a sq m from rfl, vv]
    have h := roundAtM_err m (val a + val sq)
    rw [show 2 * u = 1 / 2 ^ 52 by rw [u_val]; norm_num] at h
    have h2η : 2 * η ≤ 1 / 2 ^ 60 * V := by
      have h1 : 2 * η ≤ 1 / 2 ^ 199 := by have := η_le; linarith only [this]
      nlinarith only [h1, hV_lo]
    have hab : |val a + val sq| ≤ (1 + 4 / 2 ^ 52) * V := by
      have h1 := (abs_le.1 hsum_err).1; have h2 := (abs_le.1 hsum_err).2
      rw [abs_of_nonneg (by linarith only [h1, hV_pos])]; linarith only [h2]
    have eq1 : Model.roundAt fmt (val a + val sq) m - V =
        (Model.roundAt fmt (val a + val sq) m - (val a + val sq)) + (val a + val sq - V) := by ring
    rw [eq1]; refine (abs_add_le _ _).trans ?_
    have h1 : 1 / 2 ^ 52 * |val a + val sq| ≤ 1 / 2 ^ 52 * ((1 + 4 / 2 ^ 52) * V) :=
      mul_le_mul_of_nonneg_left hab (by norm_num)
    linarith only [h, h1, h2η, hsum_err, hV_pos]
  have hlog_eq : Real.log V = Real.arsinh |F32.val x| := by
    rw [← va, Real.arsinh]; simp only [V]; rw [add_comm (val a ^ 2) 1]
  rw [← hlog_eq]
  exact combFastLog fma m hT fv (by norm_num) hV_lo hV_hi hv_err

theorem fastAcoshKerM_ok (fma : Bool) (m : Mode) {T : List (BitVec 64)} (hT : fastTabOK T = true) :
    KerMOK (fastAcoshKerM fma m T) wordOf (fun x => Real.arcosh (F32.val x)) (fun x => 1 ≤ F32.val x) := by
  intro x hx h1
  obtain ⟨fa, va⟩ := extM_spec m hx
  simp only [fastAcoshKerM]
  rw [show (ExecFloat.Binary.ofNatBits (wordOf x).toNat : Binary32) = x by
    rw [Mathri.F32.wordOf_toNat]; exact ExecFloat.Binary.ofNatBits_toNatBits x]
  set a := extM m x
  rcases eq_or_lt_of_le h1 with e1 | e1
  · -- x = 1: s2 = 0, sq = 0, v = 1, fastLogM = 0 = arcosh 1
    have va1 : val a = 1 := by rw [va, ← e1]
    obtain ⟨f1, v1⟩ := dec_one'
    obtain ⟨fm1, vm1⟩ := dec_mone'
    have hs2_0 : Fin64 (if fma then fma64M m a a (fd64 wFastMOne)
        else sub64M m (mul64M m a a) (fd64 wFastOne)) ∧
        val (if fma then fma64M m a a (fd64 wFastMOne)
        else sub64M m (mul64M m a a) (fd64 wFastOne)) = 0 := by
      cases fma
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨fm, vm⟩ := mulM_spec m fa fa (by rw [va1]; norm_num)
        have vm1' : val (mul64M m a a) = 1 := by
          rw [show mul64M m a a = ExecFloat.Binary.mul a a m from rfl, vm, va1, mul_one,
            roundAtM_of_onGrid m (by simpa using onGrid_int 1 (by norm_num))]
        obtain ⟨fs, vs⟩ := subM_spec m fm f1 (by rw [vm1', v1]; norm_num)
        exact ⟨fs, by rw [show sub64M m _ _ = _ from rfl, vs, vm1', v1, sub_self, roundAtM_of_onGrid m onGrid_zero]⟩
      · simp only [↓reduceIte]
        obtain ⟨ff, vf⟩ := fmaM_spec' m fa fa fm1 (by rw [va1, vm1]; norm_num)
        exact ⟨ff, by rw [vf, va1, vm1, mul_one, add_neg_cancel, roundAtM_of_onGrid m onGrid_zero]⟩
    set s2 := if fma then fma64M m a a (fd64 wFastMOne) else sub64M m (mul64M m a a) (fd64 wFastOne)
    obtain ⟨fsq, vsq⟩ := sqrtM_spec m hs2_0.1 (by rw [hs2_0.2])
    have vsq0 : val (ExecFloat.Binary.sqrt s2 m) = 0 := by
      rw [vsq, hs2_0.2, Real.sqrt_zero, roundAtM_of_onGrid m onGrid_zero]
    obtain ⟨fv, vv⟩ := addM_spec m fa fsq (by rw [va1, vsq0]; norm_num)
    have vv1 : val (add64M m a (ExecFloat.Binary.sqrt s2 m)) = 1 := by
      rw [show add64M m _ _ = _ from rfl, vv, va1, vsq0, add_zero,
        roundAtM_of_onGrid m (by simpa using onGrid_int 1 (by norm_num))]
    obtain ⟨fy, hy0, -, -⟩ := fastLogM_spec fma m hT fv (by rw [vv1]) (by rw [vv1]; norm_num)
    have harc1 : Real.arcosh 1 = 0 := by rw [Real.arcosh]; norm_num
    rw [hy0 vv1, ← e1, harc1]
    exact ⟨fy, le_refl _, by norm_num, by norm_num⟩
  · -- x > 1: x ≥ 1 + 2^-23
    have hx23 : 1 + 1 / 2 ^ 23 ≤ val a := by
      rw [va]
      obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 0
        (by rw [abs_of_pos (by linarith only [h1])]; norm_num; exact h1)
      rw [show (2 : ℝ) ^ ((0 : ℤ) - 23) = 1 / 8388608 by norm_num] at hn
      have hn1 : (8388608 : ℝ) < n := by linarith only [hn, e1]
      have hn2 : (8388608 : ℤ) < n := by exact_mod_cast hn1
      have hn3 : (8388609 : ℝ) ≤ n := by exact_mod_cast (show (8388609 : ℤ) ≤ n by omega)
      linarith only [hn, hn3]
    have ha_hi : val a < 2 ^ 128 := by
      have r2 := F32.abs_val_lt x hx
      rw [show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num, abs_of_nonneg (by linarith only [h1]), ← va] at r2
      exact r2
    have ha_nn : 0 ≤ val a := by linarith only [hx23]
    have hsq_grid : OnGrid (val a * val a) := by rw [va]; exact f32_sq_onGrid hx
    have hS2_lo : 1 / 2 ^ 30 ≤ val a ^ 2 + (-1) := by nlinarith only [hx23]
    have hS2_hi : val a ^ 2 + (-1) ≤ 2 ^ 257 := by
      have : val a ^ 2 ≤ (2 ^ 128) ^ 2 := pow_le_pow_left₀ ha_nn ha_hi.le 2
      linarith only [this]
    have hs2 := sq_pm_one_err fma m (-1) (Or.inr rfl) fa hsq_grid ha_nn ha_hi hS2_lo
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [hne, ↓reduceIte] at hs2
    obtain ⟨fs2, es2⟩ := hs2
    set s2 := if fma then fma64M m a a (fd64 wFastMOne) else sub64M m (mul64M m a a) (fd64 wFastOne)
    obtain ⟨fsq, esq⟩ := sqrt_rel_err m fs2 hS2_lo hS2_hi es2
    set sq := ExecFloat.Binary.sqrt s2 m
    set V := val a + √(val a ^ 2 + (-1))
    have hsq_lo : 1 / 2 ^ 11 ≤ √(val a ^ 2 + (-1)) := by
      rw [show (1 : ℝ) / 2 ^ 11 = √(1 / 2 ^ 22) by
        rw [show (1 : ℝ) / 2 ^ 22 = (1 / 2 ^ 11) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith only [hx23])
    have hV_lo : 1 + 1 / 2 ^ 12 ≤ V := by linarith only [hx23, hsq_lo]
    have hsq_le : √(val a ^ 2 + (-1)) ≤ val a :=
      calc √(val a ^ 2 + (-1)) ≤ √(val a ^ 2) := Real.sqrt_le_sqrt (by linarith only)
        _ = val a := Real.sqrt_sq ha_nn
    have hV_hi : V ≤ 2 ^ 129 + 2 ^ 128 := by linarith only [ha_hi, hsq_le]
    have hV_pos : 0 < V := by linarith only [hV_lo]
    have hsum_err : |val a + val sq - V| ≤ 4 / 2 ^ 52 * V := by
      rw [show val a + val sq - V = val sq - √(val a ^ 2 + (-1)) by simp only [V]; ring]
      have h1 : √(val a ^ 2 + (-1)) ≤ V := by linarith only [ha_nn]
      linarith only [esq, h1, show (0 : ℝ) ≤ 4 / 2 ^ 52 by norm_num]
    obtain ⟨fv, vv⟩ := addM_spec m fa fsq (by
      have h1 := (abs_le.1 hsum_err).2; have h2 := (abs_le.1 hsum_err).1
      rw [abs_of_nonneg (by linarith only [h2, hV_pos])]
      linarith only [h1, hV_hi, bigM, q300.2.2])
    have hv_err : |val (add64M m a sq) - V| ≤ 6 / 2 ^ 52 * V := by
      rw [show add64M m a sq = ExecFloat.Binary.add a sq m from rfl, vv]
      have h := roundAtM_err m (val a + val sq)
      rw [show 2 * u = 1 / 2 ^ 52 by rw [u_val]; norm_num] at h
      have h2η : 2 * η ≤ 1 / 2 ^ 60 * V := by
        have h1 : 2 * η ≤ 1 / 2 ^ 199 := by have := η_le; linarith only [this]
        nlinarith only [h1, hV_lo]
      have hab : |val a + val sq| ≤ (1 + 4 / 2 ^ 52) * V := by
        have h1 := (abs_le.1 hsum_err).1; have h2 := (abs_le.1 hsum_err).2
        rw [abs_of_nonneg (by linarith only [h1, hV_pos])]; linarith only [h2]
      have eq1 : Model.roundAt fmt (val a + val sq) m - V =
          (Model.roundAt fmt (val a + val sq) m - (val a + val sq)) + (val a + val sq - V) := by ring
      rw [eq1]; refine (abs_add_le _ _).trans ?_
      have h1 : 1 / 2 ^ 52 * |val a + val sq| ≤ 1 / 2 ^ 52 * ((1 + 4 / 2 ^ 52) * V) :=
        mul_le_mul_of_nonneg_left hab (by norm_num)
      linarith only [h, h1, h2η, hsum_err, hV_pos]
    have hlog_eq : Real.log V = Real.arcosh (F32.val x) := by
      rw [← va, Real.arcosh]
      simp only [V, sub_eq_add_neg]
    rw [← hlog_eq]
    exact combFastLog fma m hT fv (by norm_num) hV_lo hV_hi hv_err

theorem fastAtanhKerM_ok (fma : Bool) (m : Mode) {T : List (BitVec 64)} (hT : fastTabOK T = true) :
    KerMOK (fastAtanhKerM fma m T) (fun x => wordOf x &&& 0x7fffffff#32)
      (fun x => Real.artanh |F32.val x|)
      (fun x => 1 / 2 ^ 12 ≤ |F32.val x| ∧ |F32.val x| < 1) := by
  rintro x hx ⟨ht, h1⟩
  obtain ⟨fa, va⟩ := extM_spec m (F32.abs_fin hx)
  rw [F32.val_abs hx] at va
  simp only [fastAtanhKerM]
  rw [ofNatBits_abs32]
  set a := extM m (ExecFloat.Binary.abs x)
  have ha_lo : 1 / 2 ^ 12 ≤ val a := by rw [va]; exact ht
  have ha_hi : val a < 1 := by rw [va]; exact h1
  have ha_nn : 0 ≤ val a := by linarith only [ha_lo]
  -- 1 - a ≥ 2^-24 (since |x| < 1 is binary32)
  have h1ma_lo : 1 / 2 ^ 24 ≤ 1 - val a := by
    rw [va]
    by_cases hh : |F32.val x| < 1 / 2
    · linarith only [hh]
    · obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val (F32.abs_fin hx)) (-1)
        (by rw [F32.val_abs hx, abs_of_nonneg (abs_nonneg _)]; norm_num; linarith only [hh])
      rw [F32.val_abs hx, show (2 : ℝ) ^ ((-1 : ℤ) - 23) = 1 / 16777216 by norm_num] at hn
      have hn1 : (n : ℝ) < 16777216 := by linarith only [hn, h1]
      have hn2 : n < (16777216 : ℤ) := by exact_mod_cast hn1
      have hn3 : (n : ℝ) ≤ 16777215 := by exact_mod_cast (show n ≤ (16777215 : ℤ) by omega)
      linarith only [hn, hn3]
  obtain ⟨f1, v1⟩ := dec_one'
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have h2η : 2 * η ≤ 1 / 2 ^ 199 := by have := η_le; linarith only [this]
  obtain ⟨fnum, vnum⟩ := addM_spec m f1 fa (by
    rw [v1, abs_of_nonneg (by linarith only [ha_nn])]; linarith only [ha_hi, bigM, q300.2.2])
  have enum : |val (add64M m (fd64 wFastOne) a) - (1 + val a)| ≤ 2 / 2 ^ 52 * (1 + val a) := by
    rw [show add64M m _ _ = _ from rfl, vnum, v1]
    have h := roundAtM_err m (1 + val a)
    rw [h2u, abs_of_pos (a := 1 + val a) (by linarith only [ha_nn])] at h
    linarith only [h, h2η, ha_nn]
  obtain ⟨fden, vden⟩ := subM_spec m f1 fa (by
    rw [v1, abs_of_pos (by linarith only [ha_hi])]; linarith only [ha_nn, bigM, q300.2.2])
  have eden : |val (sub64M m (fd64 wFastOne) a) - (1 - val a)| ≤ 2 / 2 ^ 52 * (1 - val a) := by
    rw [show sub64M m _ _ = _ from rfl, vden, v1]
    have h := roundAtM_err m (1 - val a)
    rw [h2u, abs_of_pos (a := 1 - val a) (by linarith only [ha_hi])] at h
    nlinarith only [h, h2η, h1ma_lo]
  set num := add64M m (fd64 wFastOne) a
  set den := sub64M m (fd64 wFastOne) a
  set V := (1 + val a) / (1 - val a)
  have hD_pos : 0 < 1 - val a := by linarith only [h1ma_lo]
  have hden_pos : 0 < val den := by
    have := (abs_le.1 eden).1; nlinarith only [this, hD_pos]
  have hV_lo : 1 + 1 / 2 ^ 12 ≤ V := by
    simp only [V]; rw [le_div_iff₀ hD_pos]; nlinarith only [ha_lo, ha_hi]
  have hV_hi : V ≤ 2 ^ 25 := by
    simp only [V]; rw [div_le_iff₀ hD_pos]; nlinarith only [ha_hi, h1ma_lo]
  have hV_pos : 0 < V := by linarith only [hV_lo]
  have hq_err : |val num / val den - V| ≤ 5 / 2 ^ 52 * V := by
    have hden_lo : (1 - 2 / 2 ^ 52) * (1 - val a) ≤ val den := by
      have := (abs_le.1 eden).1; linarith only [this]
    have heq : val num / val den - V =
        ((val num - (1 + val a)) - V * (val den - (1 - val a))) / val den := by
      simp only [V]; field_simp; ring
    rw [heq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have htri := abs_sub (val num - (1 + val a)) (V * (val den - (1 - val a)))
    have h2 : |V * (val den - (1 - val a))| ≤ V * (2 / 2 ^ 52 * (1 - val a)) := by
      rw [abs_mul, abs_of_pos hV_pos]; exact mul_le_mul_of_nonneg_left eden hV_pos.le
    have hV1 : V * (1 - val a) = 1 + val a := div_mul_cancel₀ _ hD_pos.ne'
    have hV2 : 1 + val a ≤ V * (1 - val a) := hV1.symm.le
    nlinarith only [htri, enum, h2, hV1, hden_lo, hD_pos, hV_pos]
  obtain ⟨fv, vv⟩ := divM_spec m fnum fden hden_pos.ne' (by
    have h1 := (abs_le.1 hq_err).1; have h2 := (abs_le.1 hq_err).2
    rw [abs_of_nonneg (by linarith only [h1, hV_pos])]
    linarith only [h2, hV_hi, bigM, q300.2.2])
  have hv_err : |val (ExecFloat.Binary.div num den m) - V| ≤ 7 / 2 ^ 52 * V := by
    rw [vv]
    have h := roundAtM_err m (val num / val den)
    rw [h2u] at h
    have h2η' : 2 * η ≤ 1 / 2 ^ 60 * V := by nlinarith only [h2η, hV_lo]
    have hab : |val num / val den| ≤ (1 + 5 / 2 ^ 52) * V := by
      have h1 := (abs_le.1 hq_err).1; have h2 := (abs_le.1 hq_err).2
      rw [abs_of_nonneg (by linarith only [h1, hV_pos])]; linarith only [h2]
    have eq1 : Model.roundAt fmt (val num / val den) m - V =
        (Model.roundAt fmt (val num / val den) m - val num / val den) + (val num / val den - V) := by ring
    rw [eq1]; refine (abs_add_le _ _).trans ?_
    have h1 : 1 / 2 ^ 52 * |val num / val den| ≤ 1 / 2 ^ 52 * ((1 + 5 / 2 ^ 52) * V) :=
      mul_le_mul_of_nonneg_left hab (by norm_num)
    linarith only [h, h1, h2η', hq_err, hV_pos]
  obtain ⟨fy, hlog0, ey, hy128⟩ := combFastLog fma m hT fv (by norm_num) hV_lo
    (hV_hi.trans (by norm_num)) hv_err
  set y := fastLogM fma m T (ExecFloat.Binary.div num den m)
  have hlog_eq : Real.log V = 2 * Real.artanh (val a) := by
    simp only [V]
    rw [Real.artanh, Real.log_sqrt (by positivity)]
    ring
  rw [hlog_eq] at hlog0 ey
  -- `y * 0.5` is exact
  obtain ⟨fh, vh⟩ := Mathri.Sinh.half_spec
  have hlog_lo : 1 / 2 ^ 13 ≤ 2 * Real.artanh (val a) := by
    rw [← hlog_eq]
    have hlb := (Mathri.Real.log_bounds hV_pos).1
    have hinv : 1 / V ≤ 1 / (1 + 1 / 2 ^ 12) := one_div_le_one_div_of_le (by norm_num) hV_lo
    linarith only [hlb, hinv]
  have hy0 : 1 / 2 ^ 14 ≤ val y := by
    have := (abs_le.1 ey).1; linarith only [this, hlog_lo]
  obtain ⟨fm, vm⟩ := mulM_spec m fy fh (by
    rw [vh, abs_mul, abs_of_nonneg (by linarith only [hy0])]; norm_num; linarith only [hy128])
  have hy_half_grid : OnGrid (val y * (1 / 2)) := by
    obtain ⟨mm, e, hval, hm, he⟩ := onGrid_val fy
    by_cases he' : -1073 ≤ e
    · exact ⟨mm, e - 1, by rw [hval, zpow_sub_one₀ two_ne_zero]; ring, hm, by omega⟩
    · exfalso
      have hle : e ≤ -1074 := by omega
      have hz : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hle
      have hmR : |(mm : ℝ)| < (2 : ℝ) ^ 53 := by exact_mod_cast hm
      have h1 : |val y| < (2 : ℝ) ^ 53 * (2 : ℝ) ^ (-1074 : ℤ) := by
        rw [hval, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
        nlinarith only [hmR, hz, zpow_pos (by norm_num : (0 : ℝ) < 2) e]
      have h2 : (2 : ℝ) ^ 53 * (2 : ℝ) ^ (-1074 : ℤ) < 1 / 2 ^ 14 := by norm_num
      rw [abs_of_pos (by linarith only [hy0])] at h1
      exact lt_irrefl _ (hy0.trans_lt (h1.trans h2))
  have g : Model.roundAt fmt (val y * val (fd64 wHalf)) m = val y / 2 := by
    rw [show fd64 wHalf = f64w wHalf from rfl, vh, roundAtM_of_onGrid m hy_half_grid]
    ring
  rw [show mul64M m y (fd64 wHalf) = ExecFloat.Binary.mul y (fd64 wHalf) m from rfl]
  rw [show val (ExecFloat.Binary.mul y (fd64 wHalf) m) = val y / 2 by rw [vm, g], ← va]
  refine ⟨fm, by linarith only [hlog0], ?_, by linarith only [hy128]⟩
  rw [show val y / 2 - Real.artanh (val a) = (val y - 2 * Real.artanh (val a)) / 2 by ring,
    abs_div, abs_two]
  linarith only [ey]

/-! ## `acoshfAbsGB` faithfulness & main program theorems -/

private theorem acoshfAbsGB_faithful (m : Mode) {ker : BitVec 32 → Binary64}
    (hk : KerMOK ker wordOf (fun x => Real.arcosh (F32.val x)) (fun x => 1 ≤ F32.val x)) :
    AcoshSpec32 (acoshfAbsGB m ker) 0 := by
  refine ⟨fun x hx h1 => ?_, ?_⟩
  · unfold acoshfAbsGB
    rw [ite_eq_left_of_eq_true _ _ (eq_true (acosh_dom.2 ⟨hx, h1⟩)), zpow_zero, one_mul]
    obtain ⟨fK, hF0, eK, hK⟩ := hk x hx h1
    exact rndB_abs m fK hF0 eK hK
  · refine ⟨by unfold acoshfAbsGB; simp +decide only [ite_true, ite_false], fun x hx hi => ?_⟩
    have h0 := (acoshfGB_ends m ker).2 x hx hi
    unfold acoshfGB at h0
    unfold acoshfAbsGB
    have h1 : ¬ (wordOf x - 0x3f800000#32).toNat < (0x40000000#32).toNat :=
      fun h => hx (acosh_dom.1 h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h0 ⊢
    exact h0

theorem fastAsinhfFn_faithful (fma : Bool) {T : List (BitVec 64)} (hT : fastTabOK T = true)
    (name : String) (m : Mode) : AsinhSpec32 ((fastAsinhfFn fma T name).runM m) 0 := by
  rw [show (fastAsinhfFn fma T name).runM m = asinhfGB m (fastAsinhKerM fma m T) from
    funext (fastAsinhfFn_runM fma m T name)]
  exact asinhfGB_faithful m (fastAsinhKerM_ok fma m hT)

theorem fastAcoshfFn_faithful (fma : Bool) {T : List (BitVec 64)} (hT : fastTabOK T = true)
    (name : String) (m : Mode) : AcoshSpec32 ((fastAcoshfFn fma T name).runM m) 0 := by
  rw [show (fastAcoshfFn fma T name).runM m = acoshfAbsGB m (fastAcoshKerM fma m T) from
    funext (fastAcoshfFn_runM fma m T name)]
  exact acoshfAbsGB_faithful m (fastAcoshKerM_ok fma m hT)

theorem fastAtanhfFn_faithful (fma : Bool) {T : List (BitVec 64)} (hT : fastTabOK T = true)
    (name : String) (m : Mode) : AtanhSpec32 ((fastAtanhfFn fma T name).runM m) 0 := by
  rw [show (fastAtanhfFn fma T name).runM m = atanhfGB m (fastAtanhKerM fma m T) from
    funext (fastAtanhfFn_runM fma m T name)]
  exact atanhfGB_faithful m (fastAtanhKerM_ok fma m hT)

end Mathri.Asinh
