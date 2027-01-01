/-
The one-division programs of the binary64 `asinh`, `acosh` and `atanh` in the caller's mode
(`Mathri.Asinh.F64.AnyMode.OneDivFn`): faithful in the directed modes (`odAs_spec`, `odAc_spec`,
`odAt_spec`), and NaN or the result rounded in the mode for the programs with a rounding test
(`odAsCr_spec`, `odAcCr_spec`, `odAtCr_spec`).
-/
module

public import Mathri.Asinh.F64.AnyMode.OneDivFn
public import Mathri.Promise.AltDir64
import Mathri.Asinh.F64.AnyMode.CrOdd
import Mathri.Asinh.F64.AnyMode.CrSpec
import Mathri.Asinh.F64.AnyMode.NoFma.Prom
import Mathri.Asinh.F64.AcoshCore
import Mathri.Asinh.F64.AcoshSpec
import Mathri.Asinh.F64.AtanhCore
import Mathri.Asinh.F64.Core
import Mathri.Asinh.F64.Shell
import Mathri.Asinh.Spec
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- `|x|`. -/
def odAbs (x : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (absW x).toNat

noncomputable def odAsF (m : Mode) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOd26.toNat then x
  else a64Sgn (odBias m (asXd m (odAbs x)).1 (asXd m (odAbs x)).2) x

noncomputable def odAcF (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x - 0x3ff0000000000001#64).toNat < (0x3fdfffffffffffff#64).toNat then
    odBias m (acXd m x).1 (acXd m x).2
  else if bits64 x = 0x3ff0000000000000#64 then d64 0 else d64 0x7ff8000000000000

noncomputable def odAtF (m : Mode) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOd26.toNat then x
  else ExecFloat.Binary.mul (odFix m (atXd m x).1 (atXd m x).2) (d64 wHalfFs) m

noncomputable def odSmall (m : Mode) (c : Nat) (C : CraPoly) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3d70000000000000 then odTiny m c x else craOdd m C x

noncomputable def odAsCrF (m : Mode) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wCraSmall.toNat then odSmall m wOdNeg craAsinhP x
  else odTest m (asXd m (odAbs x)).1 (asXd m (odAbs x)).2 x

noncomputable def odAcCrF (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x).toNat < (0x8000000000000000#64).toNat then
    lcrTest m (odH m (acXd m x).1) (odL m (acXd m x).1 (acXd m x).2) (odE m (acXd m x).1)
  else altNaN64

noncomputable def odAtCrF (m : Mode) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wCraSmall.toNat then odSmall m wOdPos craAtanhP x
  else ExecFloat.Binary.mul
    (lcrTest m (odH m (atXd m x).1) (odL m (atXd m x).1 (atXd m x).2) (odE m (atXd m x).1))
    (d64 wCraHalf) m

theorem odAsFn_runM (name : String) (m : Mode) (x : Binary64) : (odAsFn name).runM m x = odAsF m x := by
  unfold odAsFn Fn1D.runM sgnIR odLt
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, asXIR_evalM, odBiasIR_evalM, decide_eq_true_eq]
  rfl

theorem odAcFn_runM (name : String) (m : Mode) (x : Binary64) : (odAcFn name).runM m x = odAcF m x := by
  unfold odAcFn Fn1D.runM
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, acXIR_evalM, odBiasIR_evalM, decide_eq_true_eq]
  rfl

theorem odAtFn_runM (name : String) (m : Mode) (x : Binary64) : (odAtFn name).runM m x = odAtF m x := by
  unfold odAtFn Fn1D.runM odLt
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, atXIR_evalM, odFixIR_evalM, decide_eq_true_eq]
  rfl

private theorem odSmallIR_evalM (c : Nat) (C : CraPoly) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (odSmallIR c C).evalM m pool (.cons x .nil) = odSmall m c C x := by
  unfold odSmallIR odLt
  simp only [Exp.evalM, Env.get, craOddIR_evalM, decide_eq_true_eq]
  rfl

theorem odAsCrFn_runM (name : String) (m : Mode) (x : Binary64) :
    (odAsCrFn name).runM m x = odAsCrF m x := by
  unfold odAsCrFn Fn1D.runM odLt
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, asXIR_evalM, odTestIR_evalM, odSmallIR_evalM,
    decide_eq_true_eq]
  rfl

theorem odAcCrFn_runM (name : String) (m : Mode) (x : Binary64) :
    (odAcCrFn name).runM m x = odAcCrF m x := by
  unfold odAcCrFn Fn1D.runM
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, acXIR_evalM, odTestPIR_evalM, decide_eq_true_eq]
  rfl

theorem odAtCrFn_runM (name : String) (m : Mode) (x : Binary64) :
    (odAtCrFn name).runM m x = odAtCrF m x := by
  unfold odAtCrFn Fn1D.runM odLt
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, atXIR_evalM, odTestPIR_evalM, odSmallIR_evalM,
    decide_eq_true_eq]
  rfl

/-! ## The words -/

private theorem wv26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
private theorem wv8 : wordAbs 0x3f70000000000000 = 1 / 2 ^ 8 := by unfold wordAbs; norm_num
private theorem wv40 : wordAbs 0x3d70000000000000 = 1 / 2 ^ 40 := by unfold wordAbs; norm_num
private theorem wv1 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
private theorem wvBig : wordAbs 0x7fd0000000000000 = 2 ^ (1022 : ℤ) := by unfold wordAbs; norm_num
private theorem wvLt1 : wordAbs 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by unfold wordAbs; norm_num
private theorem wv1020 : wordAbs 0x0030000000000000 = 2 ^ (-1020 : ℤ) := by
  unfold wordAbs; norm_num

/-- `|x|` of a word of at least `2^52`. -/
private theorem abs_ok {x : Binary64} (hx : Fin64 x) (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (odAbs x) ∧ val (odAbs x) = |val x| ∧
      |val x| = wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
  obtain ⟨fa, -, va, av⟩ := sp64_abs hx hn
  rw [sp64_absW] at fa va
  unfold odAbs
  rw [sp64_absW]
  exact ⟨fa, by rw [va, av], av⟩

/-- The sign. -/
private theorem sgn_ok {x : Binary64} (hx : Fin64 x) (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    val x = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then |val x| else -|val x| := by
  have h := sp64_val_sign hx hn
  rw [← (sp64_abs hx hn).2.2.2] at h
  rw [h]
  split_ifs <;> simp

/-! ## `asinh` -/

private theorem as_arg (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a)
    (h1 : val a ≤ 2 ^ (1022 : ℤ)) :
    DdArg (asXd m a).1 (asXd m a).2 (val a + √(1 + val a * val a)) ∧
      0 < val a + √(1 + val a * val a) ∧
      Real.log (val a + √(1 + val a * val a)) = Real.arsinh (val a) ∧
      1 / 2 ^ 27 ≤ |Real.log (val a + √(1 + val a * val a))| := by
  have a0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have e : Real.log (val a + √(1 + val a * val a)) = Real.arsinh (val a) := by rw [Real.arsinh, sq]
  refine ⟨asXd_spec m fa a0.le h1, ?_, e, ?_⟩
  · have := Real.sqrt_nonneg (1 + val a * val a); linarith only [this, a0]
  · rw [e]; exact (arsinh_ge h0).trans (le_abs_self _)

/-- The argument of `asinh` at `|x|`, and `asinh x` from its logarithm. -/
theorem odAs_arg (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : 0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOdBig.toNat) :
    DdArg (asXd m (odAbs x)).1 (asXd m (odAbs x)).2
        (val (odAbs x) + √(1 + val (odAbs x) * val (odAbs x))) ∧
      0 < val (odAbs x) + √(1 + val (odAbs x) * val (odAbs x)) ∧
      1 / 2 ^ 27 ≤ |Real.log (val (odAbs x) + √(1 + val (odAbs x) * val (odAbs x)))| ∧
      (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then
        Real.log (val (odAbs x) + √(1 + val (odAbs x) * val (odAbs x)))
        else -Real.log (val (odAbs x) + √(1 + val (odAbs x) * val (odAbs x)))) =
        Real.arsinh (val x) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, va, av⟩ := abs_ok hx hn
  have l : 1 / 2 ^ 26 ≤ val (odAbs x) := by
    rw [va, av, ← wv26]; exact sp64_le (by norm_num) h0
  have u : val (odAbs x) ≤ 2 ^ (1022 : ℤ) := by
    rw [va, av, ← wvBig]; exact sp64_le hn h1.le
  obtain ⟨A, hZ, e, hY⟩ := as_arg m fa l u
  refine ⟨A, hZ, hY, ?_⟩
  rw [e, va]
  conv_rhs => rw [sgn_ok hx hn]
  split_ifs
  · rfl
  · rw [Real.arsinh_neg]

/-- **`asinh` is faithful** in the directed modes. -/
theorem odAs_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOdBig.toNat) :
    Fin64 ((odAsFn name).runM m x) ∧
      |val ((odAsFn name).runM m x) - Real.arsinh (val x)| ≤ ulp (Real.arsinh (val x)) := by
  rw [odAsFn_runM]
  unfold odAsF
  rw [sp64_absW, show wOd26.toNat = 0x3e50000000000000 from rfl]
  rw [show wOdBig.toNat = 0x7fd0000000000000 from rfl] at hw
  split_ifs with h2
  · have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
    rw [wv26, max_eq_left (by norm_num)] at this
    have k := rel_ulp64 (asinh_tiny_real this)
    rw [zpow_zero, one_mul] at k
    exact ⟨hx, k⟩
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, va, av⟩ := abs_ok hx hn
  have l : 1 / 2 ^ 26 ≤ val (odAbs x) := by
    rw [va, av, ← wv26]; exact sp64_le (by norm_num) (by omega)
  have u : val (odAbs x) ≤ 2 ^ (1022 : ℤ) := by
    rw [va, av, ← wvBig]; exact sp64_le hn hw.le
  obtain ⟨A, hZ, e, hY⟩ := as_arg m fa l u
  have k := odBias_spec hm A hZ (by
    rwa [abs_of_pos (by rw [e]; exact Real.arsinh_pos_iff.2 (lt_of_lt_of_le (by norm_num) l))] at hY)
  rw [e, va, av] at k
  have := sp64_odd Real.arsinh_neg hx hn k.1 k.2
  rw [zpow_zero, one_mul] at this
  exact this

theorem odAs_zero (name : String) (m : Mode) (_ : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h0 : val x = 0) : (odAsFn name).runM m x = x := by
  rw [odAsFn_runM]
  unfold odAsF
  rw [sp64_absW, sp64_zero hx h0, ite_eq_left (by decide)]

/-- The tiny and the small arm of a function near `x`. -/
private theorem small_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {C : CraPoly} {f : ℝ → ℝ}
    (hC : CrAny.OddOK C f) {c : Nat} {σ : ℚ} (hσ : σ = 1 ∨ σ = -1)
    (hc : decodes c (σ / 2 ^ 60) = true)
    (near : ∀ {y : ℝ}, y ≠ 0 → |y| ≤ 1 / 2 ^ 40 →
      0 < (f y - y) * (σ * y) ∧ |f y - y| ≤ |y| / 2 ^ 54) {x : Binary64} (hx : Fin64 x)
    (h0 : 0x0030000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f70000000000000) :
    odSmall m c C x = altNaN64 ∨ IsRound m (f (val x)) (odSmall m c C x) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨-, -, av⟩ := abs_ok hx hn
  have u8 : |val x| ≤ 1 / 2 ^ 8 := by rw [av, ← wv8]; exact sp64_le hn h1.le
  have l1 : 2 ^ (-1020 : ℤ) ≤ |val x| := by rw [av, ← wv1020]; exact sp64_le (by norm_num) h0
  unfold odSmall
  rw [sp64_absW]
  split_ifs with h
  · have u40 : |val x| ≤ 1 / 2 ^ 40 := by rw [av, ← wv40]; exact sp64_le hn h.le
    obtain ⟨n1, n2⟩ := near (abs_pos.1 ((two_zpow_pos (-1020)).trans_le l1)) u40
    exact .inr (odTiny_spec hm hσ hc hx l1 (u8.trans (le_trans (by norm_num)
      (one_le_zpow₀ (by norm_num) (by norm_num) : (1 : ℝ) ≤ 2 ^ (900 : ℤ)))) n1 n2)
  · exact CrAny.cra_odd m hC hx (by rw [av, ← wv40]; exact sp64_le (by norm_num) (by omega)) u8

/-- **`asinh_cr`'s program**: NaN or the result rounded in the mode. -/
theorem odAsCr_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (h0 : 0x0030000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7fd0000000000000) :
    odAsCrF m x = altNaN64 ∨ IsRound m (Real.arsinh (val x)) (odAsCrF m x) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, va, av⟩ := abs_ok hx hn
  unfold odAsCrF
  rw [sp64_absW, show wCraSmall.toNat = 0x3f70000000000000 from rfl]
  split_ifs with h
  · refine small_spec hm CrAny.asinhOdd (σ := -1) (.inr rfl) (by decide +kernel) (fun hy h40 => ?_) hx h0 h
    obtain ⟨n1, n2⟩ := NF.asinh_near_x hy (h40.trans (by norm_num))
    exact ⟨by push_cast; rwa [neg_one_mul], n2⟩
  · obtain ⟨A, hZ, hY, e⟩ := odAs_arg m hx (by omega) h1
    have k := odTest_spec m (x := x) A hZ hY
    rwa [e] at k

/-! ## `acosh` -/

private theorem ac_arg (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (h1 : val x ≤ 2 ^ (1022 : ℤ)) :
    DdArg (acXd m x).1 (acXd m x).2 (val x + √(val x * val x - 1)) ∧
      0 < val x + √(val x * val x - 1) ∧
      Real.log (val x + √(val x * val x - 1)) = Real.arcosh (val x) ∧
      1 / 2 ^ 27 ≤ |Real.log (val x + √(val x * val x - 1))| := by
  have e : Real.log (val x + √(val x * val x - 1)) = Real.arcosh (val x) := by rw [Real.arcosh, sq]
  refine ⟨acXd_spec m fx h0 h1, ?_, e, ?_⟩
  · have := Real.sqrt_nonneg (val x * val x - 1); linarith only [this, h0]
  · rw [e]
    exact le_trans (by norm_num) ((arcosh_ge h0).trans (le_abs_self _))

private theorem ac_word {x : Binary64} (hx : Fin64 x) (h0 : 0x3ff0000000000001 ≤ ExecFloat.Binary.toNatBits x)
    (h1 : ExecFloat.Binary.toNatBits x < 0x7fd0000000000000) :
    1 + 1 / 2 ^ 52 ≤ val x ∧ val x ≤ 2 ^ (1022 : ℤ) := by
  have e : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt (by omega)
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have v := sp64_val_sign hx hn
  rw [e, ite_eq_left (by omega), one_mul] at v
  rw [v]
  constructor
  · rw [show (1 : ℝ) + 1 / 2 ^ 52 = wordAbs 0x3ff0000000000001 by unfold wordAbs; norm_num]
    exact sp64_le (by norm_num) h0
  · rw [← wvBig]; exact sp64_le (by omega) h1.le

/-- The argument of `acosh`. -/
theorem odAc_arg (m : Mode) {x : Binary64} (h0 : 0x3ff0000000000001 ≤ ExecFloat.Binary.toNatBits x)
    (h1 : ExecFloat.Binary.toNatBits x < wOdBig.toNat) :
    DdArg (acXd m x).1 (acXd m x).2 (val x + √(val x * val x - 1)) ∧
      0 < val x + √(val x * val x - 1) ∧
      1 / 2 ^ 27 ≤ |Real.log (val x + √(val x * val x - 1))| ∧
      Real.log (val x + √(val x * val x - 1)) = Real.arcosh (val x) := by
  rw [show wOdBig.toNat = 0x7fd0000000000000 from rfl] at h1
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨l, u⟩ := ac_word hx h0 h1
  obtain ⟨A, hZ, e, hY⟩ := ac_arg m hx l u
  exact ⟨A, hZ, hY, e⟩

private theorem ac_dom (x : Binary64) :
    (bits64 x - 0x3ff0000000000001#64).toNat < (0x3fdfffffffffffff#64).toNat ↔
      0x3ff0000000000001 ≤ ExecFloat.Binary.toNatBits x ∧
        ExecFloat.Binary.toNatBits x < 0x7fd0000000000000 := by
  have := toNatBits_lt64 x
  rw [BitVec.toNat_sub, sp64_bits]
  simp only [BitVec.toNat_ofNat]; omega

/-- **`acosh` is faithful** in the directed modes. -/
theorem odAc_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h1 : 1 ≤ val x)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOdBig.toNat) :
    Fin64 ((odAcFn name).runM m x) ∧
      |val ((odAcFn name).runM m x) - Real.arcosh (val x)| ≤ ulp (Real.arcosh (val x)) := by
  have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign x hx).2.1 (by omega); linarith only [this, h1]
  rw [Nat.mod_eq_of_lt hp, show wOdBig.toNat = 0x7fd0000000000000 from rfl] at hw
  have hge : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x := by
    by_contra hc
    have := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).1 (by omega)
    rw [wv1, abs_of_nonneg (by linarith only [h1])] at this
    linarith only [this, h1]
  rw [odAcFn_runM]
  unfold odAcF
  split_ifs with h2 h3
  · obtain ⟨l, u⟩ := ac_word hx ((ac_dom x).1 h2).1 hw
    obtain ⟨A, hZ, e, hY⟩ := ac_arg m hx l u
    have k := odBias_spec hm A hZ (by
      rwa [abs_of_pos (by rw [e]; exact lt_of_lt_of_le (by norm_num) (arcosh_ge l))] at hY)
    rwa [e] at k
  · obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [Rat.cast_zero] at v0
    have v1 : val x = 1 := by
      have hb : ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by
        have := congrArg BitVec.toNat h3; rwa [sp64_bits] at this
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      have v := sp64_val_sign hx hn
      rw [hb] at v
      rw [v]; unfold wordAbs; norm_num
    refine ⟨f0, ?_⟩
    rw [v0, v1, show Real.arcosh 1 = 0 by simp [Real.arcosh], sub_zero, abs_zero]
    exact le_trans (mul_nonneg (two_zpow_pos _).le (abs_nonneg _)) (ulp_ge _)
  · exfalso
    have h4 : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 := fun h => h3 (by
      apply BitVec.eq_of_toNat_eq; rw [sp64_bits, h]; rfl)
    exact h2 ((ac_dom x).2 ⟨by omega, hw⟩)

theorem odAc_nan (name : String) (m : Mode) (_ : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h1 : val x < 1)
    (_ : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOdBig.toNat) :
    ExecFloat.Binary.isNaN ((odAcFn name).runM m x) = true := by
  rw [odAcFn_runM]
  unfold odAcF
  have h2 : ¬ 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x ∨ 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
    by_contra hc
    push Not at hc
    exact absurd (acosh_one_le hx ((val_word_sign x hx).1 hc.2)
      (by rw [Nat.mod_eq_of_lt hc.2]; exact hc.1)) (not_le.2 h1)
  rw [ite_eq_right (fun h => by have := (ac_dom x).1 h; omega), ite_eq_right (fun h => by
    have := congrArg BitVec.toNat h
    rw [sp64_bits, show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl] at this
    omega)]
  decide

/-- **`acosh_cr`'s program**: NaN or the result rounded in the mode. -/
theorem odAcCr_spec (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : 0x3ff0000000000001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7fd0000000000000) :
    odAcCrF m x = altNaN64 ∨ IsRound m (Real.arcosh (val x)) (odAcCrF m x) := by
  unfold odAcCrF
  rw [sp64_bits, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h] at h0 h1
    obtain ⟨l, u⟩ := ac_word hx h0 h1
    obtain ⟨A, hZ, e, hY⟩ := ac_arg m hx l u
    have k := odTestP_spec m A hZ hY
    rwa [e] at k
  · exact .inl rfl

/-! ## `atanh` -/

private theorem at_arg (m : Mode) {x : Binary64} (fx : Fin64 x)
    (h1 : |val x| ≤ 1 - 1 / 2 ^ 53) :
    DdArg (atXd m x).1 (atXd m x).2 ((1 + val x) / (1 - val x)) ∧
      0 < (1 + val x) / (1 - val x) ∧
      Real.artanh (val x) = Real.log ((1 + val x) / (1 - val x)) / 2 ∧
      |val x| ≤ |Real.log ((1 + val x) / (1 - val x))| ∧
      |Real.log ((1 + val x) / (1 - val x))| ≤ 60 := by
  obtain ⟨x1, x2⟩ := abs_le.1 h1
  have hM : 0 < 1 - val x := by linarith only [x2]
  have hN : 0 < 1 + val x := by linarith only [x1]
  have hZ := div_pos hN hM
  refine ⟨atXd_spec m fx h1, hZ, ?_, ?_, ?_⟩
  · rw [Real.artanh_eq_half_log ⟨by linarith only [hN], by linarith only [hM]⟩]; ring
  · rcases le_total 0 (val x) with h | h
    · rw [abs_of_nonneg h]
      exact (log_atanhT_ge h (by linarith only [hM])).trans (le_abs_self _)
    · have k := log_atanhT_ge (a := -val x) (by linarith only [h]) (by linarith only [hN])
      rw [show (1 + -val x) / (1 - -val x) = ((1 + val x) / (1 - val x))⁻¹ by
        rw [inv_div]; ring, Real.log_inv] at k
      rw [abs_of_nonpos h]
      exact k.trans (neg_le_abs _)
  · have z1 : (1 + val x) / (1 - val x) ≤ 2 ^ 54 := by
      rw [div_le_iff₀ hM]; linarith only [x2]
    have z0 : (2 ^ 54 : ℝ)⁻¹ ≤ (1 + val x) / (1 - val x) := by
      rw [le_div_iff₀ hM]; norm_num; linarith only [x1, x2]
    have l1 := Real.log_le_log hZ z1
    have l0 := Real.log_le_log (by norm_num) z0
    rw [Real.log_inv, Real.log_pow] at l0
    rw [Real.log_pow] at l1
    have := Real.log_two_lt_d9
    push_cast at l0 l1
    rw [abs_le]; constructor <;> linarith only [l0, l1, this]

/-- The argument of `atanh`. -/
theorem odAt_arg (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : 0x3e48000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000) :
    DdArg (atXd m x).1 (atXd m x).2 ((1 + val x) / (1 - val x)) ∧
      0 < (1 + val x) / (1 - val x) ∧
      1 / 2 ^ 27 ≤ |Real.log ((1 + val x) / (1 - val x))| ∧
      Real.artanh (val x) = Real.log ((1 + val x) / (1 - val x)) / 2 := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨-, -, av⟩ := abs_ok hx hn
  have l : 1 / 2 ^ 27 ≤ |val x| := by
    rw [av, show (1 : ℝ) / 2 ^ 27 = wordAbs 0x3e40000000000000 by unfold wordAbs; norm_num]
    exact sp64_le (by norm_num) (by omega)
  have u : |val x| ≤ 1 - 1 / 2 ^ 53 := by rw [av, ← wvLt1]; exact sp64_le hn (by omega)
  obtain ⟨A, hZ, e, hY, -⟩ := at_arg m hx u
  exact ⟨A, hZ, l.trans hY, e⟩

/-- **`atanh` is faithful** in the directed modes. -/
theorem odAt_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h1 : |val x| < 1) :
    Fin64 ((odAtFn name).runM m x) ∧
      |val ((odAtFn name).runM m x) - Real.artanh (val x)| ≤ ulp (Real.artanh (val x)) := by
  rw [odAtFn_runM]
  unfold odAtF
  rw [sp64_absW, show wOd26.toNat = 0x3e50000000000000 from rfl]
  split_ifs with h2
  · have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
    rw [wv26, max_eq_left (by norm_num)] at this
    have k := rel_ulp64 (atanh_tiny_abs this)
    rw [zpow_zero, one_mul] at k
    exact ⟨hx, k⟩
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨-, -, av⟩ := abs_ok hx hn
  have hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
    have h3 := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).2.2
    by_contra h
    have h4 := sp64_le (a := 0x3ff0000000000000) (c := ExecFloat.Binary.toNatBits x % 2 ^ 63)
      (by norm_num) (by omega)
    rw [← av, wv1] at h4
    linarith only [h4, h1]
  have l : 1 / 2 ^ 26 ≤ |val x| := by rw [av, ← wv26]; exact sp64_le (by norm_num) (by omega)
  have u : |val x| ≤ 1 - 1 / 2 ^ 53 := by rw [av, ← wvLt1]; exact sp64_le hn (by omega)
  obtain ⟨A, hZ, e, hY, hY2⟩ := at_arg m hx u
  have k := odFix_spec hm A hZ (le_trans (by norm_num) (l.trans hY))
  rw [e]
  exact od_half m k.1 k.2 (le_trans (by norm_num) (l.trans hY)) hY2

theorem odAt_zero (name : String) (m : Mode) (_ : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h0 : val x = 0) : (odAtFn name).runM m x = x := by
  rw [odAtFn_runM]
  unfold odAtF
  rw [sp64_absW, sp64_zero hx h0, ite_eq_left (by decide)]

/-- **`atanh_cr`'s program**: NaN or the result rounded in the mode. -/
theorem odAtCr_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (h0 : 0x0030000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000) :
    odAtCrF m x = altNaN64 ∨ IsRound m (Real.artanh (val x)) (odAtCrF m x) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨-, -, av⟩ := abs_ok hx hn
  unfold odAtCrF
  rw [sp64_absW, show wCraSmall.toNat = 0x3f70000000000000 from rfl]
  split_ifs with h
  · refine small_spec hm CrAny.atanhOdd (σ := 1) (.inl rfl) (by decide +kernel) (fun hy h40 => ?_) hx h0 h
    obtain ⟨n1, n2⟩ := NF.atanh_near_x hy (h40.trans (by norm_num))
    exact ⟨by push_cast; rwa [one_mul], n2⟩
  · have l : 1 / 2 ^ 8 ≤ |val x| := by rw [av, ← wv8]; exact sp64_le (by norm_num) (by omega)
    have u : |val x| ≤ 1 - 1 / 2 ^ 53 := by rw [av, ← wvLt1]; exact sp64_le hn (by omega)
    obtain ⟨A, hZ, e, hY, hY2⟩ := at_arg m hx u
    have l2 := l.trans hY
    have k := odTestP_spec m A hZ (le_trans (by norm_num) l2)
    rw [e]
    exact CrAny.half m hm k (le_trans (by norm_num) l2) (hY2.trans (by norm_num))

end Mathri.Asinh
