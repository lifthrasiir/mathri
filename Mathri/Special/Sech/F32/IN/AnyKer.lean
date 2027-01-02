/-
The kernels of the caller's rounding mode behind `mathri_sechf_in`, `mathri_cschf_in` and `mathri_cothf_in`
(`Mathri.Special.Sech.F32.IN.AnyMode`), with no FMA: with `E ≈ e^x` (`Mathri.Exp.expE`), `2E/(E² + 1)`,
`2E/(E² - 1)` and `(E² + 1)/(E² - 1)`, each within `2^-42` in every mode, and the models and programs of all
of them, the polynomial one included.
-/
module

public import Mathri.Special.F32.CutTry
public import Mathri.Special.Sech.Spec
public import Mathri.Exp.F64.AnyMode.Sum
public import Mathri.Exp2.F64.AnyMode.Data
import Mathri.Special.Sech.F32.IN.AnyReal
import Mathri.Special.Sech.F32.Real
import Mathri.F64.ModeDiv
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F64.Cvt
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Special.Sech.Try

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Special.Sech FloatLib.Floats
open Mathri.F32 (NaNOr nanEnds nanEndsIR cutTryIR cutF cutFn)
open Mathri.Exp (expE expEIR)
open Mathri.Exp2.F64.AnyMode.Data (T512)

set_option exponentiation.threshold 2000

/-! ## The kernels -/

def wOne64 : ℕ := 0x3ff0000000000000

/-- `c₁` and `c₃` of `csch` and of `coth`: `-1/6`, `7/360`, `1/3`, `-1/45`. -/
def wS1 : ℕ := 0xbfc5555555555555
def wS3 : ℕ := 0x3f93e93e93e93e94
def wT1 : ℕ := 0x3fd5555555555555
def wT3 : ℕ := 0xbf96c16c16c16c17

noncomputable def eF (m : IR.Mode) (x : Binary32) : Binary64 := expE T512 m (extM m x)

noncomputable def sechK (m : IR.Mode) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.div (ExecFloat.Binary.add (eF m x) (eF m x) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul (eF m x) (eF m x) m) (f64w wOne64) m) m

noncomputable def cschK (m : IR.Mode) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.div (ExecFloat.Binary.add (eF m x) (eF m x) m)
    (ExecFloat.Binary.sub (ExecFloat.Binary.mul (eF m x) (eF m x) m) (f64w wOne64) m) m

noncomputable def cothK (m : IR.Mode) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.div (ExecFloat.Binary.add (ExecFloat.Binary.mul (eF m x) (eF m x) m) (f64w wOne64) m)
    (ExecFloat.Binary.sub (ExecFloat.Binary.mul (eF m x) (eF m x) m) (f64w wOne64) m) m

/-- `1/a + a·(c₁ + a²·c₃)`. -/
noncomputable def polyK (c1 c3 : ℕ) (m : IR.Mode) (x : Binary32) : Binary64 :=
  let a := extM m x
  ExecFloat.Binary.add (ExecFloat.Binary.div (f64w wOne64) a m)
    (ExecFloat.Binary.mul a (ExecFloat.Binary.add (f64w c1)
      (ExecFloat.Binary.mul (ExecFloat.Binary.mul a a m) (f64w c3) m) m) m) m

/-- `body` on `a = x`, `E` and `s = E²`. -/
def expKIR (body : Exp [.f64, .f64, .f64, .u32, .f32] .f64) : Exp [.u32, .f32] .f64 :=
  .let_ "a" (.ext (v# 1))
  (.let_ "E" (expEIR T512)
  (.let_ "s" (.mul64 (v# 0) (v# 0)) body))

def sechKIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "sech x = 2E/(E^2 + 1) with E about e^x.") <|
    expKIR (.div64 (.add64 (v# 1) (v# 1)) (.add64 (v# 0) (.f64 wOne64)))

def cschKIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "csch x = 2E/(E^2 - 1) with E about e^x.") <|
    expKIR (.div64 (.add64 (v# 1) (v# 1)) (.sub64 (v# 0) (.f64 wOne64)))

def cothKIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "coth x = (E^2 + 1)/(E^2 - 1) with E about e^x.") <|
    expKIR (.div64 (.add64 (v# 0) (.f64 wOne64)) (.sub64 (v# 0) (.f64 wOne64)))

def polyKIR (c1 c3 : ℕ) : Exp [.u32, .f32] .f64 :=
  .note (.rem "Small |x|: 1/x + x*(c1 + c3*x^2).") <|
    .let_ "a" (.ext (v# 1))
    (.add64 (.div64 (.f64 wOne64) (v# 0))
      (.mul64 (v# 0) (.add64 (.f64 c1) (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 c3)))))

/-- The conversion and the constant of `expKIR`, as the models write them. Rewriting with these first keeps
the elaborator from unfolding `expE` to compare the two sides. -/
private theorem ext_eq (m : IR.Mode) (y : Binary32) :
    (ExecFloat.Binary.ofModel (Formats.BinaryInterchange.Model.cast Formats.BinaryInterchange.FloatFormat.binary32
      Formats.BinaryInterchange.FloatFormat.binary64 (ExecFloat.Binary.toModel y) m) : Binary64) = extM m y := rfl

private theorem one_eq : (ExecFloat.Binary.ofNatBits wOne64 : Binary64) = f64w wOne64 := rfl

section
variable (m : IR.Mode) (ux : BitVec 32) (x : Binary32)

theorem sechKIR_evalM : sechKIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
    sechK m x := by
  simp only [sechKIR, expKIR, Exp.evalM, Env.get, Mathri.Exp.expEIR_evalM]
  rw [ext_eq, one_eq]
  unfold sechK eF
  exact Eq.refl _

theorem cschKIR_evalM : cschKIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
    cschK m x := by
  simp only [cschKIR, expKIR, Exp.evalM, Env.get, Mathri.Exp.expEIR_evalM]
  rw [ext_eq, one_eq]
  unfold cschK eF
  exact Eq.refl _

theorem cothKIR_evalM : cothKIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
    cothK m x := by
  simp only [cothKIR, expKIR, Exp.evalM, Env.get, Mathri.Exp.expEIR_evalM]
  rw [ext_eq, one_eq]
  unfold cothK eF
  exact Eq.refl _

theorem polyKIR_evalM (c1 c3 : ℕ) :
    (polyKIR c1 c3).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      polyK c1 c3 m x := (rfl)

end

/-! ## Errors -/

/-- A rounding in a directed mode, away from the subnormal numbers. -/
theorem rnd {y z : ℝ} (h : |y - z| ≤ 2 * u * |z| + 2 * η) (hz : 1 / 2 ^ 900 ≤ |z|) :
    |y - z| ≤ 1 / 2 ^ 51 * |z| := by
  have h1 : 2 * η ≤ 1 / 2 ^ 100 * (1 / 2 ^ 900) := by unfold η; norm_num
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hz (by norm_num))
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  rw [hu] at h
  have n := abs_nonneg z
  generalize η = H at *
  linarith only [h, h2, n]

private theorem rel_trans {y z X a b : ℝ} (h : |y - z| ≤ 1 / 2 ^ 51 * |z|) (h' : |z - X| ≤ a * |X|)
    (a1 : a ≤ 1 / 2 ^ 30) (hb : a + 1 / 2 ^ 50 ≤ b) : |y - X| ≤ b * |X| := by
  have n := abs_nonneg X
  have hz : |z| ≤ (1 + 1 / 2 ^ 30) * |X| := by
    have := abs_sub_abs_le_abs_sub z X
    have := mul_le_mul_of_nonneg_right a1 n
    linarith only [‹|z| - |X| ≤ |z - X|›, this, h']
  have t := abs_sub_le y z X
  have := mul_le_mul_of_nonneg_right hb n
  linarith only [t, h, h', hz, this, n]

private theorem rel_div {p d N D a b c : ℝ} (hp : |p - N| ≤ a * |N|) (hd : |d - D| ≤ b * |D|) (D0 : D ≠ 0)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (b1 : b ≤ 1 / 2) (hc : 2 * (a + b) ≤ c) :
    |p / d - N / D| ≤ c * |N / D| := by
  have hD : 0 < |D| := abs_pos.2 D0
  have hd2 : |D| / 2 ≤ |d| := by
    have := abs_sub_abs_le_abs_sub D d
    rw [abs_sub_comm] at this
    have := mul_le_mul_of_nonneg_right b1 hD.le
    linarith only [‹|D| - |d| ≤ |d - D|›, this, hd]
  have d0 : 0 < |d| := lt_of_lt_of_le (by positivity) hd2
  have d0' : d ≠ 0 := abs_pos.1 d0
  have e : p / d - N / D = ((p - N) * D - N * (d - D)) / (d * D) := by field_simp; ring
  have hnum : |(p - N) * D - N * (d - D)| ≤ (a + b) * (|N| * |D|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hp hD.le
    have h2 := mul_le_mul_of_nonneg_left hd (abs_nonneg N)
    linarith only [h1, h2]
  have ec : c * |N / D| * |d * D| = c * (|N| * |d|) := by
    rw [abs_div, abs_mul]; field_simp
  rw [e, abs_div, div_le_iff₀ (abs_pos.2 (mul_ne_zero d0' D0)), ec]
  refine hnum.trans ?_
  have n := abs_nonneg N
  have h3 := mul_le_mul_of_nonneg_left hd2 (mul_nonneg (add_nonneg a0 b0) n)
  have h4 := mul_le_mul_of_nonneg_right hc (mul_nonneg n d0.le)
  linarith only [h3, h4]

theorem big {v : ℝ} (h : |v| ≤ 2 ^ 300) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by
    rw [show (2 : ℝ) ^ 300 = 2 ^ (300 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

theorem one_val : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

/-- A quotient of two roundings. -/
private theorem quot_spec (m : IR.Mode) {p d : Binary64} (fp : Fin64 p) (fd : Fin64 d) {N D a b : ℝ}
    (hp : |val p - N| ≤ a * |N|) (hd : |val d - D| ≤ b * |D|) (D0 : D ≠ 0)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (a1 : a ≤ 1 / 2 ^ 44) (b1 : b ≤ 1 / 2 ^ 43)
    (hab : 2 * (a + b) + 1 / 2 ^ 49 ≤ 1 / 2 ^ 42)
    (q1 : 1 / 2 ^ 300 ≤ |N / D|) (q2 : |N / D| ≤ 2 ^ 299) :
    Fin64 (ExecFloat.Binary.div p d m) ∧
      |val (ExecFloat.Binary.div p d m) - N / D| ≤ 1 / 2 ^ 42 * |N / D| := by
  have hc : |val p / val d - N / D| ≤ (2 * (a + b)) * |N / D| :=
    rel_div hp hd D0 a0 b0 (b1.trans (by norm_num)) le_rfl
  have d0 : val d ≠ 0 := by
    intro h
    rw [h, zero_sub, abs_neg] at hd
    have := mul_le_mul_of_nonneg_right (b1.trans (by norm_num : (1 : ℝ) / 2 ^ 43 ≤ 1 / 2)) (abs_nonneg D)
    have := abs_pos.2 D0
    linarith only [‹b * |D| ≤ 1 / 2 * |D|›, this, hd]
  have hc1 : 2 * (a + b) ≤ 1 / 2 ^ 30 := by
    have : 2 * (1 / 2 ^ 44 + 1 / 2 ^ 43) ≤ (1 : ℝ) / 2 ^ 30 := by norm_num
    linarith only [a1, b1, this]
  have n := abs_nonneg (N / D)
  have hm := mul_le_mul_of_nonneg_right hc1 n
  have lo := abs_sub_abs_le_abs_sub (N / D) (val p / val d)
  rw [abs_sub_comm] at lo
  have hi := abs_sub_abs_le_abs_sub (val p / val d) (N / D)
  have l1 : 1 / 2 ^ 900 ≤ |val p / val d| := by
    have : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 300 / 2 := by norm_num
    linarith only [lo, hc, hm, q1, this, n]
  have l2 : |val p / val d| ≤ 2 ^ 300 := by
    have : (2 : ℝ) ^ 299 * 2 ≤ 2 ^ 300 := by norm_num
    linarith only [hi, hc, hm, q2, this, n]
  obtain ⟨f, e⟩ := divM_err m fp fd d0 (big l2)
  refine ⟨f, rel_trans (rnd e l1) hc hc1 ?_⟩
  have : (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 49 := by norm_num
  linarith only [hab, this]

/-! ## The exponential's values -/

/-- `E`, `2E` and `E²` against `V = e^x`, for `|x| < 83`. -/
private theorem e_spec (m : IR.Mode) {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 83) :
    ∃ V : ℝ, V = Real.exp (F32.val x) ∧ 1 / 2 ^ 120 ≤ V ∧ V ≤ 2 ^ 120 ∧
      Fin64 (ExecFloat.Binary.add (eF m x) (eF m x) m) ∧
      |val (ExecFloat.Binary.add (eF m x) (eF m x) m) - 2 * V| ≤ 1 / 2 ^ 49 * |2 * V| ∧
      Fin64 (ExecFloat.Binary.mul (eF m x) (eF m x) m) ∧
      |val (ExecFloat.Binary.mul (eF m x) (eF m x) m) - V ^ 2| ≤ 1 / 2 ^ 49 * V ^ 2 := by
  obtain ⟨zf, zv⟩ := extM_spec m hx
  obtain ⟨Ef, Ee, -⟩ := Mathri.Exp.expE_spec Mathri.Exp2.F64.AnyMode.Data.tab512OK m zf
    (by rw [zv]; exact h.trans (by norm_num))
  rw [zv] at Ee
  set V := Real.exp (F32.val x) with hV
  have V0 : 0 < V := Real.exp_pos _
  obtain ⟨a1, a2⟩ := abs_le.1 h.le
  have V2 : V ≤ 2 ^ 120 := (Real.exp_le_exp.2 a2).trans exp_83
  have V1 : 1 / 2 ^ 120 ≤ V := by
    have := (Real.exp_le_exp.2 (show -F32.val x ≤ 83 by linarith only [a1])).trans exp_83
    rw [Real.exp_neg] at this
    have := inv_anti₀ (inv_pos.2 V0) this
    rwa [inv_inv, ← one_div] at this
  have hE : |val (eF m x) - V| ≤ 1 / 2 ^ 51 * |V| := by
    rw [abs_of_pos V0]
    exact Ee.trans (mul_le_mul_of_nonneg_right (by norm_num) V0.le)
  change Fin64 (eF m x) at Ef
  set E := eF m x
  have Ee1 : |val E - V| ≤ 1 / 2 ^ 51 * V := by rwa [abs_of_pos V0] at hE
  obtain ⟨e1, e2⟩ := abs_le.1 Ee1
  have v1 : V / 2 ≤ val E := by linarith only [e1, V0]
  have v2 : val E ≤ 2 * V := by linarith only [e2, V0]
  have E0 : 0 ≤ val E := le_trans (by positivity) v1
  have EA : |val E| ≤ 2 ^ 121 := by
    rw [abs_of_nonneg E0]
    have : 2 * (2 : ℝ) ^ 120 = 2 ^ 121 := by norm_num
    linarith only [v2, V2, this]
  -- `2E`
  have s0 : |val E + val E| ≤ 2 ^ 300 := by
    refine (abs_add_le _ _).trans ?_
    have : (2 : ℝ) ^ 121 + 2 ^ 121 ≤ 2 ^ 300 := by norm_num
    linarith only [EA, this]
  have l0 : 1 / 2 ^ 900 ≤ |val E + val E| := by
    rw [abs_of_nonneg (add_nonneg E0 E0)]
    have : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 120 := by norm_num
    linarith only [this, V1, v1]
  obtain ⟨af, ae⟩ := addM_err (m := m) Ef Ef (big s0)
  have d1 : |val E + val E - 2 * V| ≤ 1 / 2 ^ 51 * |2 * V| := by
    rw [abs_of_pos (by linarith only [V0] : (0 : ℝ) < 2 * V), abs_le]
    constructor <;> linarith only [e1, e2]
  have two := rel_trans (b := 1 / 2 ^ 49) (rnd ae l0) d1 (by norm_num) (by norm_num)
  -- `E²`
  have p0 : |val E * val E| ≤ 2 ^ 300 := by
    rw [abs_mul]
    refine (mul_le_mul EA EA (abs_nonneg _) (by positivity)).trans (by norm_num)
  have q0 : (V / 2) * (V / 2) ≤ val E * val E := mul_le_mul v1 v1 (by positivity) E0
  have l1 : 1 / 2 ^ 900 ≤ |val E * val E| := by
    rw [abs_of_nonneg (mul_nonneg E0 E0)]
    refine le_trans ?_ q0
    have h2 : (1 / 2 ^ 121 : ℝ) ≤ V / 2 := by
      have : (1 : ℝ) / 2 ^ 121 = 1 / 2 ^ 120 / 2 := by norm_num
      linarith only [this, V1]
    exact le_trans (by norm_num) (mul_le_mul h2 h2 (by positivity) (by positivity))
  obtain ⟨mf, me⟩ := mulM_err (m := m) Ef Ef (big p0)
  have d2 : |val E * val E - V ^ 2| ≤ 1 / 2 ^ 50 * |V ^ 2| := by
    rw [abs_of_nonneg (sq_nonneg V)]
    have : val E * val E - V ^ 2 = (val E - V) * (val E - V + 2 * V) := by ring
    rw [this, abs_mul]
    have h2 : |val E - V + 2 * V| ≤ (2 + 1 / 2 ^ 51) * V := by
      rw [abs_le]
      constructor <;> linarith only [e1, e2, V0]
    refine (mul_le_mul Ee h2 (abs_nonneg _) (by positivity)).trans ?_
    rw [show 5 / 2 ^ 54 * V * ((2 + 1 / 2 ^ 51) * V) = (5 / 2 ^ 54 * (2 + 1 / 2 ^ 51)) * V ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg V)
  have sq := rel_trans (b := 1 / 2 ^ 49) (rnd me l1) d2 (by norm_num) (by norm_num)
  rw [abs_of_nonneg (sq_nonneg V)] at sq
  exact ⟨V, rfl, V1, V2, af, two, mf, sq⟩

/-- `s ± 1` for `s` near `V²`. -/
private theorem shift_add (m : IR.Mode) {s : Binary64} (fs : Fin64 s) {V : ℝ} (V0 : 0 < V) (V2 : V ≤ 2 ^ 120)
    (hs : |val s - V ^ 2| ≤ 1 / 2 ^ 49 * V ^ 2) :
    Fin64 (ExecFloat.Binary.add s (f64w wOne64) m) ∧
      |val (ExecFloat.Binary.add s (f64w wOne64) m) - (V ^ 2 + 1)| ≤ 1 / 2 ^ 48 * |V ^ 2 + 1| := by
  have hq : V ^ 2 ≤ 2 ^ 240 := by
    refine (pow_le_pow_left₀ V0.le V2 2).trans (by norm_num)
  have q0 := sq_nonneg V
  obtain ⟨e1, e2⟩ := abs_le.1 hs
  have s0 : 0 ≤ val s := by linarith only [e1, q0]
  have p : 0 < V ^ 2 + 1 := by linarith only [q0]
  have z0 : |val s + val (f64w wOne64)| ≤ 2 ^ 300 := by
    rw [one_val.2, abs_of_nonneg (by linarith only [s0])]
    have : 2 * (2 : ℝ) ^ 240 + 1 ≤ 2 ^ 300 := by norm_num
    linarith only [e2, hq, q0, this]
  have l0 : 1 / 2 ^ 900 ≤ |val s + val (f64w wOne64)| := by
    rw [one_val.2, abs_of_nonneg (by linarith only [s0])]
    have : (1 : ℝ) / 2 ^ 900 ≤ 1 := by norm_num
    linarith only [this, s0]
  obtain ⟨f, e⟩ := addM_err (m := m) fs one_val.1 (big z0)
  have d : |val s + val (f64w wOne64) - (V ^ 2 + 1)| ≤ 1 / 2 ^ 49 * |V ^ 2 + 1| := by
    rw [one_val.2, abs_of_pos p, show val s + 1 - (V ^ 2 + 1) = val s - V ^ 2 by ring]
    exact hs.trans (mul_le_mul_of_nonneg_left (by linarith only []) (by norm_num))
  exact ⟨f, rel_trans (rnd e l0) d (by norm_num) (by norm_num)⟩

private theorem shift_sub (m : IR.Mode) {s : Binary64} (fs : Fin64 s) {V : ℝ} (V1 : 1 / 2 ^ 120 ≤ V)
    (V2 : V ≤ 2 ^ 120) (hs : |val s - V ^ 2| ≤ 1 / 2 ^ 49 * V ^ 2) (hc : V ^ 2 ≤ 33 * |V ^ 2 - 1|) :
    Fin64 (ExecFloat.Binary.sub s (f64w wOne64) m) ∧
      |val (ExecFloat.Binary.sub s (f64w wOne64) m) - (V ^ 2 - 1)| ≤ 34 / 2 ^ 49 * |V ^ 2 - 1| := by
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) V1
  have hq : V ^ 2 ≤ 2 ^ 240 := (pow_le_pow_left₀ V0.le V2 2).trans (by norm_num)
  have hq1 : 1 / 2 ^ 240 ≤ V ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) V1 2)
  have q0 := sq_nonneg V
  have d : |val s - val (f64w wOne64) - (V ^ 2 - 1)| ≤ 33 / 2 ^ 49 * |V ^ 2 - 1| := by
    rw [one_val.2, show val s - 1 - (V ^ 2 - 1) = val s - V ^ 2 by ring]
    refine hs.trans ?_
    have := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 49)
    linarith only [this]
  have n := abs_nonneg (V ^ 2 - 1)
  have hn : 1 / 2 ^ 250 ≤ |V ^ 2 - 1| := by
    have : (1 : ℝ) / 2 ^ 250 * 33 ≤ 1 / 2 ^ 240 := by norm_num
    linarith only [this, hq1, hc]
  have h33 := mul_le_mul_of_nonneg_right (by norm_num : (33 : ℝ) / 2 ^ 49 ≤ 1 / 2) n
  have lo := abs_sub_abs_le_abs_sub (V ^ 2 - 1) (val s - val (f64w wOne64))
  rw [abs_sub_comm (V ^ 2 - 1)] at lo
  have hi := abs_sub_abs_le_abs_sub (val s - val (f64w wOne64)) (V ^ 2 - 1)
  have l0 : 1 / 2 ^ 900 ≤ |val s - val (f64w wOne64)| := by
    have : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 250 / 2 := by norm_num
    linarith only [this, hn, lo, d, h33]
  have z0 : |val s - val (f64w wOne64)| ≤ 2 ^ 300 := by
    have : |V ^ 2 - 1| ≤ V ^ 2 + 1 := by rw [abs_le]; constructor <;> linarith only [q0]
    have h2 : 2 * ((2 : ℝ) ^ 240 + 1) ≤ 2 ^ 300 := by norm_num
    linarith only [hi, d, h33, this, hq, h2, n]
  obtain ⟨f, e⟩ := subM_err (m := m) fs one_val.1 (big z0)
  exact ⟨f, rel_trans (rnd e l0) d (by norm_num) (by norm_num)⟩

/-! ## The kernels' errors -/

private theorem cosh_exp (x : ℝ) : sechR x = 2 * Real.exp x / (Real.exp x ^ 2 + 1) := by
  have h := Real.exp_pos x
  unfold sechR
  rw [Real.cosh_eq, Real.exp_neg]; field_simp

private theorem csch_exp {x : ℝ} (_h0 : x ≠ 0) : cschR x = 2 * Real.exp x / (Real.exp x ^ 2 - 1) := by
  have h := Real.exp_pos x
  unfold cschR
  rw [Real.sinh_eq, Real.exp_neg]; field_simp

private theorem coth_exp {x : ℝ} (_h0 : x ≠ 0) :
    cothR x = (Real.exp x ^ 2 + 1) / (Real.exp x ^ 2 - 1) := by
  have h := Real.exp_pos x
  unfold cothR
  rw [Real.tanh_eq_sinh_div_cosh, inv_div, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have e : Real.exp x - (Real.exp x)⁻¹ = (Real.exp x ^ 2 - 1) / Real.exp x := by field_simp
  have e' : Real.exp x + (Real.exp x)⁻¹ = (Real.exp x ^ 2 + 1) / Real.exp x := by field_simp
  rw [e, e']; field_simp

private theorem exp_abs_le {x : ℝ} (h : |x| < 83) : Real.exp |x| ≤ 2 ^ 120 :=
  (Real.exp_le_exp.2 h.le).trans exp_83

private theorem cosh_le (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_le_exp.2 (show -|x| ≤ |x| by linarith only [abs_nonneg x])
  linarith only [this]

private theorem sinh_le (x : ℝ) : Real.sinh |x| ≤ Real.exp |x| := by
  rw [Real.sinh_eq]
  have := Real.exp_pos |x|; have := Real.exp_pos (-|x|)
  linarith only [‹0 < Real.exp |x|›, this]

private theorem inv_120 {s : ℝ} (h0 : 0 < s) (h : s ≤ 2 ^ 120) : (2 : ℝ) ^ (-120 : ℤ) ≤ s⁻¹ := by
  rw [zpow_neg]; exact inv_anti₀ h0 (by exact_mod_cast h)

private theorem le_127 {v : ℝ} (h : v ≤ 2 ^ 126) : v ≤ 2 ^ (127 : ℤ) :=
  h.trans (by norm_num)

/-- What `Mathri.F32.cutF_spec` asks of a kernel at `x`. -/
def Near (f : ℝ → ℝ) (x : Binary32) (y : Binary64) : Prop :=
  (2 : ℝ) ^ (-120 : ℤ) ≤ |f (F32.val x)| ∧ |f (F32.val x)| ≤ 2 ^ (127 : ℤ) ∧ Fin64 y ∧
    |val y - f (F32.val x)| ≤ 1 / 2 ^ 42 * |f (F32.val x)|

theorem sechK_near (m : IR.Mode) {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 83) :
    Near sechR x (sechK m x) := by
  obtain ⟨V, hV, V1, V2, tf, te, sf, se⟩ := e_spec m hx h
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) V1
  have q0 := sq_nonneg V
  have hT : sechR (F32.val x) = 2 * V / (V ^ 2 + 1) := by rw [hV]; exact cosh_exp _
  have lo : (2 : ℝ) ^ (-120 : ℤ) ≤ sechR (F32.val x) :=
    inv_120 (Real.cosh_pos _) ((cosh_le _).trans (exp_abs_le h))
  have hi : sechR (F32.val x) ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have T0 := sechR_pos (F32.val x)
  have ab : |sechR (F32.val x)| = sechR (F32.val x) := abs_of_pos T0
  obtain ⟨df, de⟩ := shift_add m sf V0 V2 se
  obtain ⟨f, e⟩ := quot_spec m tf df te de (by linarith only [q0]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [← hT, ab]; exact le_trans (by norm_num) lo)
    (by rw [← hT, ab]; exact hi.trans (one_le_pow₀ (by norm_num)))
  rw [← hT] at e
  refine ⟨by rw [ab]; exact lo, by rw [ab]; exact le_127 (hi.trans (one_le_pow₀ (by norm_num))), f, e⟩

/-- `|F|` of `csch` and `coth` is its value at `|x|`. -/
private theorem mag {F : ℝ → ℝ} (ho : ∀ v, F (-v) = -F v) (hp : ∀ v, 0 < v → 0 < F v) {v : ℝ}
    (h : v ≠ 0) : |F v| = F |v| := (odd_facts ho hp h).1

theorem cschK_near (m : IR.Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : 1 / 64 ≤ |F32.val x|)
    (h : |F32.val x| < 83) : Near cschR x (cschK m x) := by
  obtain ⟨V, hV, V1, V2, tf, te, sf, se⟩ := e_spec m hx h
  have h0 : F32.val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) h1)
  have hc : V ^ 2 ≤ 33 * |V ^ 2 - 1| := by rw [hV]; exact cancel33 h1
  have hT : cschR (F32.val x) = 2 * V / (V ^ 2 - 1) := by rw [hV]; exact csch_exp h0
  have ab : |cschR (F32.val x)| = cschR |F32.val x| := mag cschR_neg (fun v => cschR_pos) h0
  have s1 : |F32.val x| ≤ Real.sinh |F32.val x| := Real.self_le_sinh_iff.2 (abs_nonneg _)
  have s0 : 0 < Real.sinh |F32.val x| := lt_of_lt_of_le (by norm_num) (h1.trans s1)
  have lo : (2 : ℝ) ^ (-120 : ℤ) ≤ |cschR (F32.val x)| := by
    rw [ab]; exact inv_120 s0 ((sinh_le _).trans (exp_abs_le h))
  have hi : |cschR (F32.val x)| ≤ 64 := by
    rw [ab]
    have := inv_anti₀ (by norm_num) (h1.trans s1)
    rw [show (1 / 64 : ℝ)⁻¹ = 64 by norm_num] at this
    exact this
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) V1
  have D0 : V ^ 2 - 1 ≠ 0 := by
    intro c
    rw [c, abs_zero, mul_zero] at hc
    exact absurd hc (not_le.2 (pow_pos V0 2))
  obtain ⟨df, de⟩ := shift_sub m sf V1 V2 se hc
  obtain ⟨f, e⟩ := quot_spec m tf df te de D0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [← hT]; exact le_trans (by norm_num) lo)
    (by rw [← hT]; exact hi.trans (by norm_num))
  rw [← hT] at e
  exact ⟨lo, le_127 (hi.trans (by norm_num)), f, e⟩

theorem cothK_near (m : IR.Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : 1 / 64 ≤ |F32.val x|)
    (h : |F32.val x| < 9) : Near cothR x (cothK m x) := by
  have h' : |F32.val x| < 83 := h.trans (by norm_num)
  obtain ⟨V, hV, V1, V2, -, -, sf, se⟩ := e_spec m hx h'
  have h0 : F32.val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) h1)
  have hc : V ^ 2 ≤ 33 * |V ^ 2 - 1| := by rw [hV]; exact cancel33 h1
  have hT : cothR (F32.val x) = (V ^ 2 + 1) / (V ^ 2 - 1) := by rw [hV]; exact coth_exp h0
  have ab : |cothR (F32.val x)| = cothR |F32.val x| := mag cothR_neg (fun v => cothR_pos) h0
  have a0 : 0 < |F32.val x| := lt_of_lt_of_le (by norm_num) h1
  have s1 : |F32.val x| ≤ Real.sinh |F32.val x| := Real.self_le_sinh_iff.2 (abs_nonneg _)
  have s0 : 0 < Real.sinh |F32.val x| := lt_of_lt_of_le a0 s1
  have eR : cothR |F32.val x| = Real.cosh |F32.val x| / Real.sinh |F32.val x| := by
    unfold cothR; rw [Real.tanh_eq_sinh_div_cosh, inv_div]
  have lo : 1 ≤ |cothR (F32.val x)| := by
    rw [ab, eR, one_le_div s0]; exact (Real.sinh_lt_cosh _).le
  have hi : |cothR (F32.val x)| ≤ 2 ^ 126 := by
    rw [ab, eR, div_le_iff₀ s0]
    have c : Real.cosh |F32.val x| ≤ 2 ^ 120 := by
      refine (cosh_le _).trans ?_
      rw [abs_abs]; exact exp_abs_le h'
    have := mul_le_mul_of_nonneg_left (h1.trans s1) (by positivity : (0 : ℝ) ≤ 2 ^ 126)
    have e : (2 : ℝ) ^ 120 = 2 ^ 126 * (1 / 64) := by norm_num
    linarith only [c, this, e]
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) V1
  have D0 : V ^ 2 - 1 ≠ 0 := by
    intro c
    rw [c, abs_zero, mul_zero] at hc
    exact absurd hc (not_le.2 (pow_pos V0 2))
  obtain ⟨nf, ne⟩ := shift_add m sf V0 V2 se
  obtain ⟨df, de⟩ := shift_sub m sf V1 V2 se hc
  obtain ⟨f, e⟩ := quot_spec m nf df (ne.trans (mul_le_mul_of_nonneg_right
    (by norm_num : (1 : ℝ) / 2 ^ 48 ≤ 1 / 2 ^ 48) (abs_nonneg _))) de D0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [← hT]; exact le_trans (by norm_num) lo)
    (by rw [← hT]; exact hi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [← hT] at e
  exact ⟨le_trans (by norm_num) lo, le_127 hi, f, e⟩

end Mathri.Special.Sech.Try
