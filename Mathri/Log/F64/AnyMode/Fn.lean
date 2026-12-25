/-
The binary64 `log` program of every rounding mode (`lnmFn`): `log_p0`'s program
(`Mathri.Log.lnpFn`) on the `log2` kernel of every mode (`Mathri.Log2.l2mKerB`), every operation
rounding in the caller's mode `m`, and the last sum replaced by the correction `Mathri.F64.fixDD`:

    (h, l) = log2's kernel in the mode m
    rh = h·LH,  t = fma(h, LL, fma(h, LH, -rh)),  lo = fma(l, LH, t)
    y = rh + lo,  e = (rh - y) + lo,  result y + (e + e)

`fma(h, LH, -rh)` is exact in any mode (`Mathri.F64.twoProdM'`). `lnmFn_spec`: in a directed
mode, faithful on every finite `x > 0`, with `log`'s ends (`Mathri.Log.LogSpec64`, `p = 0`).
-/
module

public import Mathri.Log2.F64.AnyMode.Fn
public import Mathri.Log.F64.P0.Fn
import Mathri.Log.F64.AnyMode.Err
import Mathri.Log.F64.Spec
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `rh = h·LH` and `t = h·LL + (h·LH - rh)`, rounded in the mode `m`. -/
noncomputable def lnHeadM (m : Mode) (h : Binary64) : Binary64 × Binary64 :=
  let rh := ExecFloat.Binary.mul h (d64 wLnH) m
  (rh, ExecFloat.Binary.fma h (d64 wLnL) (ExecFloat.Binary.fma h (d64 wLnH) (-rh) m) m)

/-- The main path in the mode `m`. -/
noncomputable def lnmMainF (m : Mode) (W : L64Words) (x : Binary64) : Binary64 :=
  let p := l2mPre m x
  let r := l2mKerB m (l2mBody m W) W p.1 p.2
  let q := lnHeadM m r.1
  fixDD m q.1 (ExecFloat.Binary.fma r.2 (d64 wLnH) q.2 m)

/-! ## The program -/

/-- The main path: `log2_p0`'s kernel, the product by `LH + LL`, then the correction. -/
def lnmMainIR (W : L64Words) : Exp [.u64, .f64] .f64 :=
  .note (.rem "A subnormal x is scaled by 2^52 (exact), and a adjusted to match.") <|
  .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2) (.f64 w2p52)) (v# 2))
  -- [x', a, ux, x]
  (.unpack (names := ["h", "l"]) (l64pKerIR W)
  -- rh: [l, h, x', a, ux, x]
  (.note (.rem "\nln x = (h + l) * ln 2, with (h, l) ~ log2(x): rh + t = h*(LH + LL)") <|
   .let_ "rh" (.mul64 (v# 1) (.f64 wLnH))
  -- t: [rh, l, h, ...]
  (.let_ "t" (.fma64 (v# 2) (.f64 wLnL) (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))))
  -- lo: [t, rh, l, h, ...]
  (.let_ "lo" (.fma64 (v# 2) (.f64 wLnH) (v# 0))
  -- y: [lo, t, rh, ...]
  (.note (.rem "\ny = rh + lo, e its rounding error; y + 2e makes directed modes round right") <|
   .let_ "y" (.add64 (v# 2) (v# 0))
  -- e: [y, lo, t, rh, ...]
  (.let_ "e" (.add64 (.sub64 (v# 3) (v# 0)) (v# 1))
  -- [e, y, lo, t, rh, ...]
    (.add64 (v# 1) (.add64 (v# 0) (v# 0))))))))))

private theorem lnmMainIR_evalM (W : L64Words) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (lnmMainIR W).evalM m pool
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      lnmMainF m W x := by
  simp only [lnmMainIR, lnmMainF, lnHeadM, l2mPre, fixDD, Exp.evalM, l64pKerIR_evalM, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte]

/-- The program of every mode, named `name`. -/
def lnmFn (W : L64Words) (name : String) : Fn1D := ⟨name, l64ShellIR (lnmMainIR W)⟩

theorem lnmFn_runM (W : L64Words) (name : String) (m : Mode) (x : Binary64) :
    (lnmFn W name).runM m x = l64Shell (lnmMainF m W) x := by
  unfold lnmFn Fn1D.runM l64ShellIR l64Shell
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, lnmMainIR_evalM]

/-! ## The head of the product -/

private theorem two_eta : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num

set_option maxRecDepth 8000 in
/-- `rh = RM(h·LH)`, `e1 = fma(h, LH, -rh) = h·LH - rh` exactly, `t = RM(h·LL + e1)`. -/
theorem lnHeadM_spec (m : Mode) {h : Binary64} (fh : Fin64 h) (hb : |val h| ≤ 1100)
    (h0 : 1 / 2 ^ 56 ≤ |val h|) :
    Fin64 (lnHeadM m h).1 ∧ Fin64 (lnHeadM m h).2 ∧
      |val (lnHeadM m h).1 - val h * val (d64 wLnH)| ≤
        1 / 2 ^ 52 * |val h * val (d64 wLnH)| + 2 * η ∧
      ∃ e1 : ℝ, val (lnHeadM m h).1 + e1 = val h * val (d64 wLnH) ∧
        |val (lnHeadM m h).2 - (val h * val (d64 wLnL) + e1)| ≤
          1 / 2 ^ 52 * |val h * val (d64 wLnL) + e1| + 2 * η := by
  obtain ⟨fH, fL, -, hLL, hH1, hH2⟩ := lnw64_spec
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  set H := val (d64 wLnH)
  set L := val (d64 wLnL)
  have hHa : |H| ≤ 7 / 10 := by rw [abs_le]; constructor <;> linarith only [hH1, hH2]
  have hhH : |val h * H| ≤ 770 := by
    rw [abs_mul]; nlinarith only [hb, hHa, abs_nonneg (val h), abs_nonneg H]
  obtain ⟨frh, fe1, ve1⟩ := twoProdM' m fh fH (hhH.trans (by norm_num))
    (Or.inr ⟨le_trans (by norm_num) h0, by rw [abs_of_pos (by linarith only [hH1])]; linarith only [hH1]⟩)
  have erh : |val (ExecFloat.Binary.mul h (d64 wLnH) m) - val h * H| ≤
      1 / 2 ^ 52 * |val h * H| + 2 * η := by
    rw [(mulM_spec m fh fH (hhH.trans (by norm_num))).2, ← hu]; exact roundAtM_err m _
  set e1 := val (ExecFloat.Binary.fma h (d64 wLnH) (-(ExecFloat.Binary.mul h (d64 wLnH) m)) m)
  have he1 : val (ExecFloat.Binary.mul h (d64 wLnH) m) + e1 = val h * H := by rw [ve1]; ring
  have hhL : |val h * L| ≤ 1 := by
    rw [abs_mul]; nlinarith only [hb, hLL, abs_nonneg (val h), abs_nonneg L]
  have be1 : |e1| ≤ 2000 := by
    rw [ve1]; have := abs_sub (val h * H) (val (ExecFloat.Binary.mul h (d64 wLnH) m))
    have : (2 : ℝ) * η ≤ 1 := by norm_num
    have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul h (d64 wLnH) m)) (val h * H)
    have : 1 / 2 ^ 52 * |val h * H| ≤ 770 := by nlinarith only [hhH]
    linarith
  obtain ⟨ft, vt⟩ := fmaM_val m fh fL fe1 (by
      have := abs_add_le (val h * L) e1
      have : (2001 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith)
  refine ⟨frh, ft, erh, e1, he1, ?_⟩
  show |val (ExecFloat.Binary.fma h (d64 wLnL) (ExecFloat.Binary.fma h (d64 wLnH)
    (-(ExecFloat.Binary.mul h (d64 wLnH) m)) m) m) - _| ≤ _
  rw [vt, ← hu]; exact roundAtM_err m _

/-- At `h = 0`, `rh = t = 0`. -/
theorem lnHeadM_zero (m : Mode) {h : Binary64} (fh : Fin64 h) (h0 : val h = 0) :
    Fin64 (lnHeadM m h).1 ∧ val (lnHeadM m h).1 = 0 ∧ Fin64 (lnHeadM m h).2 ∧
      val (lnHeadM m h).2 = 0 := by
  obtain ⟨fH, fL, -⟩ := lnw64_spec
  have hz : (0 : ℝ) ≤ 2 ^ (1023 : ℤ) := by positivity
  obtain ⟨f1, v1⟩ := mulM_exact m fh fH (by rw [h0, zero_mul, abs_zero]; exact hz)
    (by rw [h0, zero_mul]; exact onGrid_zero)
  rw [h0, zero_mul] at v1
  obtain ⟨f2, v2⟩ := fmaM_val m fh fH (neg_fin f1)
    (by rw [val_neg f1, h0, v1]; simp)
  rw [val_neg f1, h0, v1, zero_mul, neg_zero, add_zero, roundAtM_of_onGrid m onGrid_zero] at v2
  obtain ⟨f3, v3⟩ := fmaM_val m fh fL f2 (by rw [h0, v2]; simp)
  rw [h0, v2, zero_mul, add_zero, roundAtM_of_onGrid m onGrid_zero] at v3
  exact ⟨f1, v1, f3, v3⟩

set_option maxRecDepth 8000 in
/-- **The product by `log 2` and the correction**, in a directed mode, for a kernel within
`K·|y|` of `y = log2 x` whose `|l|` is at most `Lr·|y|`. -/
theorem lnP0M {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h l : Binary64}
    {y K Lr : ℝ} (hLr0 : 0 ≤ Lr) (hLr : Lr ≤ 1 / 128)
    (hKL : K + 145 / 100 * Lr / 2 ^ 55 + 1 / 2 ^ 100 + 102 / 100 * Lr / 2 ^ 52 + 1 / 2 ^ 101 ≤
      1 / 2 ^ 54 - 1 / 2 ^ 60) (fh : Fin64 h) (fl : Fin64 l)
    (hk : |val h + val l - y| ≤ K * |y|) (hl : |val l| ≤ Lr * |y|)
    (hy : y = 0 ∨ 1 / 2 ^ 54 ≤ |y|) (hy1 : |y| ≤ 1074) :
    Fin64 (fixDD m (lnHeadM m h).1 (ExecFloat.Binary.fma l (d64 wLnH) (lnHeadM m h).2 m)) ∧
      |val (fixDD m (lnHeadM m h).1 (ExecFloat.Binary.fma l (d64 wLnH) (lnHeadM m h).2 m)) -
        y * Real.log 2| ≤ ulp (y * Real.log 2) := by
  obtain ⟨fH, -, hL, hLL, hLH1, hLH2⟩ := lnw64_spec
  rcases hy with hy0 | hy
  · rw [hy0, abs_zero, mul_zero] at hk hl
    have l0 : val l = 0 := abs_nonpos_iff.1 hl
    have h0 : val h = 0 := abs_nonpos_iff.1 (by simpa [l0] using hk)
    obtain ⟨g1, v1, g2, v2⟩ := lnHeadM_zero m fh h0
    obtain ⟨f3, v3⟩ := fmaM_val m fl fH g2 (by rw [l0, v2]; simp)
    rw [l0, v2, zero_mul, add_zero, roundAtM_of_onGrid m onGrid_zero] at v3
    obtain ⟨f4, v4⟩ := fixDD_zero m g1 f3 v1 v3
    refine ⟨f4, ?_⟩
    rw [v4, hy0, zero_mul, sub_zero, abs_zero]; exact (ulp_ge 0).trans' (by simp)
  have hy0 := abs_nonneg y
  have hK : K ≤ 1 / 2 ^ 50 := by
    have : 0 ≤ Lr / 2 ^ 52 := by positivity
    have : 0 ≤ Lr / 2 ^ 55 := by positivity
    linarith only [hKL, ‹0 ≤ Lr / 2 ^ 52›, this]
  have hKY : K * |y| ≤ 1 / 2 ^ 50 * |y| := mul_le_mul_of_nonneg_right hK hy0
  have hLY : Lr * |y| ≤ 1 / 128 * |y| := mul_le_mul_of_nonneg_right hLr hy0
  have hH1 : |val h| ≤ 1100 := by
    have h1 := abs_sub (val h + val l - y) (val l - y)
    rw [show val h + val l - y - (val l - y) = val h by ring] at h1
    have h2 := abs_sub (val l) y
    linarith only [h1, h2, hk, hl, hy1, hy0, hKY, hLY]
  have hH0 : 1 / 2 ^ 56 ≤ |val h| := by
    have h1 := abs_sub_abs_le_abs_sub y (val h)
    have h2 : |y - val h| ≤ |val h + val l - y| + |val l| := by
      have := abs_add_le (-(val h + val l - y)) (val l)
      rw [abs_neg, show -(val h + val l - y) + val l = y - val h by ring] at this; exact this
    linarith only [h1, h2, hk, hl, hy, hKY, hLY]
  obtain ⟨f1, f2, e1, e, he, et⟩ := lnHeadM_spec m fh hH1 hH0
  have hLH : |val (d64 wLnH)| ≤ 7 / 10 := by
    rw [abs_le]; constructor <;> linarith only [hLH1, hLH2]
  obtain ⟨s1, s2, s3⟩ := ln_sumGM Mathri.Real.log2_gt hK hLr0 (hLr.trans (by norm_num)) hk hl hL
    hLL hLH he e1 et hy (by positivity) two_eta
  set ℓ := y * Real.log 2
  set rh := val (lnHeadM m h).1
  set A := val l * val (d64 wLnH)
  set t := val (lnHeadM m h).2
  have hℓ0' := abs_nonneg ℓ
  have hℓ1 : |ℓ| ≤ 750 := by
    rw [abs_mul, abs_of_pos Mathri.Real.log2_pos]
    nlinarith only [hy1, Mathri.Real.log2_lt, abs_nonneg y]
  have hℓ0 : 1 / 2 ^ 55 ≤ |ℓ| := by
    rw [abs_mul, abs_of_pos Mathri.Real.log2_pos]
    nlinarith only [hy, Mathri.Real.log2_gt]
  have hLℓ : Lr * |ℓ| ≤ 1 / 128 * |ℓ| := mul_le_mul_of_nonneg_right hLr hℓ0'
  have hLℓ0 : 0 ≤ Lr * |ℓ| := mul_nonneg hLr0 hℓ0'
  have hA : |A + t| ≤ 101 / 100 * Lr * |ℓ| + 1 / 2 ^ 50 * |ℓ| := by
    have := abs_add_le A t; linarith only [this, s2, s3]
  obtain ⟨f3, v3⟩ := fmaM_val m fl fH f2 (by
    have : (1000 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hA, hℓ1, hLℓ, hℓ0', this])
  have e3 := roundAtM_err m (A + t)
  rw [← v3, u_eq] at e3
  set d := val (ExecFloat.Binary.fma l (d64 wLnH) (lnHeadM m h).2 m)
  have hη : 2 * η ≤ 1 / 2 ^ 900 * |ℓ| := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 55) := by norm_num
    nlinarith only [this, two_eta, hℓ0]
  have hd : |d - (A + t)| ≤ 1 / 2 ^ 52 * (101 / 100 * Lr * |ℓ| + 1 / 2 ^ 50 * |ℓ|) +
      1 / 2 ^ 900 * |ℓ| := by
    have : 1 / 2 ^ 52 * |A + t| ≤ 1 / 2 ^ 52 * (101 / 100 * Lr * |ℓ| + 1 / 2 ^ 50 * |ℓ|) :=
      mul_le_mul_of_nonneg_left hA (by norm_num)
    have h2 : 2 * (1 / 9007199254740992 : ℝ) = 1 / 2 ^ 52 := by norm_num
    rw [h2] at e3
    linarith only [e3, this, hη]
  have ed : |rh + d - ℓ| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |ℓ| := by
    have := abs_add_le (rh + A + t - ℓ) (d - (A + t))
    rw [show rh + A + t - ℓ + (d - (A + t)) = rh + d - ℓ by ring] at this
    have hk' := mul_le_mul_of_nonneg_right hKL hℓ0'
    linarith only [this, hd, s1, hLℓ0, hℓ0', hk']
  -- the correction's conditions
  have hd1 : |d| ≤ 3 / 200 * |ℓ| := by
    have := abs_sub_abs_le_abs_sub d (A + t)
    linarith only [this, hd, hA, hLℓ, hLℓ0, hℓ0']
  have hrh : 9 / 10 * |ℓ| ≤ |rh| := by
    have := abs_sub_abs_le_abs_sub ℓ (rh + d)
    rw [abs_sub_comm] at this
    have := abs_add_le rh d
    linarith
  have hrh1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |rh| :=
    le_trans (by norm_num : (2 : ℝ) ^ (-1000 : ℤ) ≤ 9 / 10 * (1 / 2 ^ 55)) (by linarith only [hrh, hℓ0])
  have hrh2 : |rh| ≤ 2 ^ (1000 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (rh + d) ℓ
    have := abs_sub (rh + d) d
    rw [show rh + d - d = rh by ring] at this
    have : (2 : ℝ) ^ 12 ≤ 2 ^ (1000 : ℤ) := by
      rw [show (2 : ℝ) ^ 12 = 2 ^ (12 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans (by linarith : |rh| ≤ 2 ^ 12) this
  exact fixDD_faithful hm f1 f3 hrh1 hrh2 (by linarith only [hd1, hrh, hℓ0'])
    (le_trans (by norm_num : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 55) hℓ0) ed

/-! ## Faithful -/

/-- **Faithful in the directed modes**, with no axiom. -/
theorem lnmFn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) (name : String) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    LogSpec64 ((lnmFn W name).runM m) 0 := by
  rw [show (lnmFn W name).runM m = l64Shell (lnmMainF m W) from funext (lnmFn_runM W name m)]
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  rw [l64Shell_pos _ hx hpos, zpow_zero, one_mul, Mathri.Real.log_eq_logb2]
  obtain ⟨g1, g2, e1, e2, e3⟩ := l2mMainB_spec m (by norm_num) (by norm_num) (l2mBody_ok m hI hP)
    hI.tab htab2 hx hpos
  exact lnP0M hm (by norm_num) (by norm_num) (by norm_num) g1 g2 e1 e2 e3
    (abs_logb2_le64 hx hpos)

end Mathri.Log
