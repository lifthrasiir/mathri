/-
The binary64 `log2` program of every rounding mode (`l2mFn`): `log2_p0`'s program
(`Mathri.Log2.l64pFn`), the kernel's operations rounding in the caller's mode `m`, and the sum
`h + l` replaced by the correction `Mathri.F64.fixDD`:

    y = h + l,  e = (h - y) + l,  result y + (e + e)

`l2mFn_spec`: in a directed mode, faithful on every finite `x > 0`, with `log2`'s ends
(`Mathri.Log2.Log2Spec64`, `p = 0`). `h + l` is within `(1.1·9·2^-58 + 2^-80)·|log2 x|` of
`log2 x` (`Mathri.Log2.l2mMainB_spec`), below the `2^-54 - 2^-60` of `Mathri.F64.fixDD_faithful`.
-/
module

public import Mathri.Log2.F64.AnyMode.Kernel
public import Mathri.Log2.F64.P0.Fn
public import Mathri.F64.ModeDD
public import Mathri.IR.Mode64
import Mathri.Log2.F64.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- The main path in the mode `m`. -/
noncomputable def l2mMainF (m : Mode) (W : L64Words) (x : Binary64) : Binary64 :=
  let p := l2mPre m x
  let r := l2mKerB m (l2mBody m W) W p.1 p.2
  fixDD m r.1 r.2

/-! ## The program -/

theorem l64pKerIR_evalM (W : L64Words) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x a : Binary64) (ρ : Env Γ) :
    (l64pKerIR W).evalM m pool (.cons x (.cons a ρ)) =
      ((l2mKerB m (l2mBody m W) W x a).1, (l2mKerB m (l2mBody m W) W x a).2, ()) := by
  simp only [l64pKerIR, l64TabIR, Exp.evalM, Env.get]
  rfl

/-- The main path: `log2_p0`'s kernel, then the correction. -/
def l2mMainIR (W : L64Words) : Exp [.u64, .f64] .f64 :=
  .note (.rem "A subnormal x is scaled by 2^52 (exact); then")
    <| .note (.rem "(h, l) ~ log2(x) from the fast kernel, run in")
    <| .note (.rem "the current rounding mode.")
  <| .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2) (.f64 w2p52)) (v# 2))
  -- [x', a, ux, x]
  (.unpack (names := ["h", "l"]) (l64pKerIR W)
  -- y: [l, h, x', a, ux, x]
  (.note (.rem "\ny = h + l and its error e; y + 2 * e is faithful in a directed mode.")
  <| .let_ "y" (.add64 (v# 1) (v# 0))
  -- e: [y, l, h, ...]
  (.let_ "e" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- [e, y, l, h, ...]
    (.add64 (v# 1) (.add64 (v# 0) (v# 0)))))))

private theorem l2mMainIR_evalM (W : L64Words) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (l2mMainIR W).evalM m pool
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      l2mMainF m W x := by
  simp only [l2mMainIR, l2mMainF, l2mPre, fixDD, Exp.evalM, l64pKerIR_evalM, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte]

/-- The program of every mode, named `name`. -/
def l2mFn (W : L64Words) (name : String) : Fn1D := ⟨name, l64ShellIR (l2mMainIR W)⟩

theorem l2mFn_runM (W : L64Words) (name : String) (m : Mode) (x : Binary64) :
    (l2mFn W name).runM m x = l64Shell (l2mMainF m W) x := by
  unfold l2mFn Fn1D.runM l64ShellIR l64Shell
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, l2mMainIR_evalM]

/-! ## Faithful -/

set_option maxRecDepth 8000 in
/-- **Faithful in the directed modes**, with no axiom. -/
theorem l2mFn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) (name : String) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Log2Spec64 ((l2mFn W name).runM m) 0 := by
  have hrun : (l2mFn W name).runM m = l64Shell (l2mMainF m W) := funext (l2mFn_runM W name m)
  rw [hrun]
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  rw [l64Shell_pos _ hx hpos, zpow_zero, one_mul]
  unfold l2mMainF
  dsimp only
  obtain ⟨g1, g2, e1, e2, e3⟩ := l2mMainB_spec m (by norm_num) (by norm_num) (l2mBody_ok m hI hP)
    hI.tab htab2 hx hpos
  have hyb := abs_logb2_le64 hx hpos
  set y := Real.logb 2 (val x)
  set h := (l2mKerB m (l2mBody m W) W (l2mPre m x).1 (l2mPre m x).2).1
  set l := (l2mKerB m (l2mBody m W) W (l2mPre m x).1 (l2mPre m x).2).2
  clear_value y h l
  have hy0 := abs_nonneg y
  rcases e3 with hy | hy
  · -- `x = 1`: `h + l = 0` exactly
    rw [hy, abs_zero, mul_zero] at e1 e2
    have l0 : val l = 0 := abs_nonpos_iff.1 e2
    have h0 : val h = 0 := by
      rw [l0, add_zero, sub_zero] at e1; exact abs_nonpos_iff.1 e1
    obtain ⟨f, v⟩ := fixDD_zero m g1 g2 h0 l0
    refine ⟨f, ?_⟩
    rw [v, hy, sub_zero, abs_zero]; exact le_trans (by positivity) (ulp_ge 0)
  · have c1 : (11 / 10 * (9 / 2 ^ 58) + 1 / 2 ^ 80) * |y| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |y| :=
      mul_le_mul_of_nonneg_right (by norm_num) hy0
    have c2 : (3 / 2 * (1 / 256) + 1 / 2 ^ 30) * |y| ≤ 1 / 128 * |y| :=
      mul_le_mul_of_nonneg_right (by norm_num) hy0
    have hd := abs_le_of_sub e1
    have hl := e2.trans c2
    have c3 : (11 / 10 * (9 / 2 ^ 58) + 1 / 2 ^ 80) * |y| ≤ 1 / 32 * |y| :=
      mul_le_mul_of_nonneg_right (by norm_num) hy0
    have t1 := abs_sub_abs_le_abs_sub y (val h + val l)
    rw [abs_sub_comm] at t1
    have t2 := abs_add_le (val h) (val l)
    have e1' := e1.trans c3
    have hh : 15 / 16 * |y| ≤ |val h| := by linarith only [t1, t2, e1', hl, hy0]
    have hp1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 15 / 16 * (1 / 2 ^ 54) := by norm_num
    have hh1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h| :=
      le_trans hp1000 (by linarith only [hh, hy])
    have hh2 : |val h| ≤ 2 ^ (1000 : ℤ) := by
      have t3 : |val h| ≤ |val h + val l - y| + |y| + |val l| := by
        have := abs_add_le (val h + val l - y) y
        have := abs_sub (val h + val l - y + y) (val l)
        rw [show val h + val l - y + y - val l = val h by ring] at this
        linarith
      have : (2 : ℝ) ^ 12 ≤ 2 ^ (1000 : ℤ) := by
        rw [show (2 : ℝ) ^ 12 = 2 ^ (12 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact le_trans (by linarith only [t3, e1', hl, hy0, hyb] : |val h| ≤ 2 ^ 12) this
    have hl4 : |val l| ≤ |val h| / 4 := by linarith only [hl, hh, hy0]
    exact fixDD_faithful hm g1 g2 hh1 hh2 hl4
      (le_trans (by norm_num : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 54) hy) (e1.trans c1)

end Mathri.Log2
