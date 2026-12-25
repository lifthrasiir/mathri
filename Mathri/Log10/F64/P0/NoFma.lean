/-
The FMA-free binary64 `log10_p0`, as `log_p0`'s (`Mathri.Log.F64.P0.NoFma`): the kernel of the
FMA-free `log2_p0` (`Mathri.Log2.F64.P0.NoFma.Fn`), then the product by `log10 2` without FMA.
`c = hi(LH, 30)` has 23 bits, so `h·c` splits exactly (`lg_th`), and `cr = RN((LH - c) + LL)`
carries the rest of `log10 2`:

    (h, l) = log2_p0's kernel without FMA           within (1.1·2^-55 + 2^-80)·|log2 x|
    h1 = hi(h, 27)
    p0 = h1·c + (l·LH + (h·cr + (h - h1)·c))

`lgP0N`: faithful when `K + Lr·2^-51 + 2^-65 ≤ 2^-54` (`Mathri.Log10.lg_sumN`), which `log2_p0`'s
kernel meets with room (`lgnFn_faithful`).
-/
module

public import Mathri.Log2.F64.P0.NoFma.Fn
public import Mathri.Log10.F64.P0.Fn
public import Mathri.Log10.F64.NoFma.Err
import Mathri.Log10.Real

@[expose] public section

namespace Mathri.Log10

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Sin Mathri.NoFma FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- The product by `log10 2` without FMA. -/
def lgHeadN (h l : Binary64) : Binary64 :=
  let h1 := hi h 27
  h1 * d64 wLgHa + (l * d64 wLgH + (h * d64 wLgHb + (h - h1) * d64 wLgHa))

/-- The main path. -/
def lgnMainF (W : L64Words) (x : Binary64) : Binary64 :=
  let p := l64Pre x
  let r := l64nKer W p.1 p.2.1
  lgHeadN r.1 r.2

/-! ## Faithful -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- `p0`'s main path without FMA, given the kernel's facts: faithful when
`K + Lr/2^51 + 2^-65 ≤ 2^-54`. -/
private theorem lgP0N {h l : Binary64} {y K Lr : ℝ} (hLr0 : 0 ≤ Lr) (hLr : Lr ≤ 1 / 64)
    (hKL : K + Lr / 2 ^ 51 + 1 / 2 ^ 65 ≤ 1 / 2 ^ 54) (fh : Fin64 h) (fl : Fin64 l)
    (hk : |val h + val l - y| ≤ K * |y|) (hl : |val l| ≤ Lr * |y|)
    (hy : y = 0 ∨ 1 / 2 ^ 54 ≤ |y|) (hy1 : |y| ≤ 1074) :
    Fin64 (lgHeadN h l) ∧ |val (lgHeadN h l) - y * Real.logb 10 2| ≤ ulp (y * Real.logb 10 2) := by
  obtain ⟨fH, -, hL, hLL, hLH1, hLH2, -⟩ := lgw64_spec
  obtain ⟨fa, fb, hcM, hc1, hc2, hcr, hcrb⟩ := lgSplit_spec
  have hLH : |val (d64 wLgH)| ≤ 31 / 100 := by
    rw [abs_le]; constructor <;> linarith only [hLH1, hLH2]
  unfold lgHeadN
  rcases hy with hy0 | hy
  · -- `y = 0`: every part is zero
    rw [hy0, abs_zero, mul_zero] at hk hl
    have l0 : val l = 0 := abs_nonpos_iff.1 hl
    have h0 : val h = 0 := abs_nonpos_iff.1 (by simpa [l0] using hk)
    obtain ⟨fh1, -, -, -, hh1⟩ := hi_spec fh (Or.inl h0) 27 ⟨by norm_num, by norm_num⟩
    rw [h0, abs_zero] at hh1
    have v10 : val (hi h 27) = 0 := abs_nonpos_iff.1 hh1
    obtain ⟨f1, v1⟩ := z_mul fh1 fa (by rw [v10, zero_mul])
    obtain ⟨f2, v2⟩ := z_mul fl fH (by rw [l0, zero_mul])
    obtain ⟨f3, v3⟩ := z_mul fh fb (by rw [h0, zero_mul])
    obtain ⟨f4, v4⟩ := z_sub fh fh1 (by rw [h0, v10, sub_zero])
    obtain ⟨f5, v5⟩ := z_mul f4 fa (by rw [v4, zero_mul])
    obtain ⟨f6, v6⟩ := z_add f3 f5 (by rw [v3, v5, add_zero])
    obtain ⟨f7, v7⟩ := z_add f2 f6 (by rw [v2, v6, add_zero])
    obtain ⟨f8, v8⟩ := z_add f1 f7 (by rw [v1, v7, add_zero])
    refine ⟨f8, ?_⟩
    rw [v8, hy0, zero_mul, sub_zero, abs_zero]; exact (ulp_ge 0).trans' (by simp)
  have hK : K ≤ 1 / 2 ^ 50 := by
    have : 0 ≤ Lr / 2 ^ 51 := by positivity
    linarith only [hKL, this]
  have hy0 := abs_nonneg y
  have hKY : K * |y| ≤ 1 / 2 ^ 50 * |y| := mul_le_mul_of_nonneg_right hK hy0
  have hLY : Lr * |y| ≤ 1 / 64 * |y| := mul_le_mul_of_nonneg_right hLr hy0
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
  have hlb : |val l| ≤ 17 := by linarith only [hl, hLY, hy1]
  -- `rh + e1 = h·c`, exact
  obtain ⟨frh, fe1, vre, -, be1, -⟩ := lg_th fh fa (Or.inr (le_trans (by norm_num) hH0))
    (hH1.trans (by norm_num)) hcM (by norm_num) hc1 hc2
  -- `t`, `d`
  obtain ⟨fm, em, am⟩ := rn_mul fh fb hH1 (hcrb.trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1))
    (by norm_num)
  obtain ⟨ft, et, at'⟩ := rn_add fm fe1 am (be1.trans (by
    have := mul_le_mul_of_nonneg_left hH1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    exact this.trans (by norm_num : (1 : ℝ) / 2 ^ 24 * 1100 ≤ 1))) (by norm_num)
  obtain ⟨fn, en, an⟩ := rn_mul fl fH hlb (hLH.trans (by norm_num : (31 : ℝ) / 100 ≤ 1))
    (by norm_num)
  obtain ⟨fd, ed, -⟩ := rn_add fn ft an at' (by norm_num)
  have E := lg_sumN Mathri.Log10.lg2_gt hK hLr0 hLr hk hl hL hLL hLH hcr hcrb vre be1
    (weaken_η em) (weaken_η et) (weaken_η en) (weaken_η ed) hy
  set ℓ := y * Real.logb 10 2
  have hℓ0' := abs_nonneg ℓ
  have hℓ1 : |ℓ| ≤ 750 := by
    rw [abs_mul, abs_of_pos Mathri.Log10.lg2_pos]
    nlinarith only [hy1, Mathri.Log10.lg2_lt, hy0]
  have ed' : |val (hi h 27 * d64 wLgHa) + val (l * d64 wLgH + (h * d64 wLgHb +
      (h - hi h 27) * d64 wLgHa)) - ℓ| ≤ 1 / 2 ^ 54 * |ℓ| :=
    E.trans (mul_le_mul_of_nonneg_right hKL hℓ0')
  have f9 : Fin64 (hi h 27 * d64 wLgHa + (l * d64 wLgH + (h * d64 wLgHb +
      (h - hi h 27) * d64 wLgHa))) :=
    add_fin frh fd (big1023 (by
      have := abs_sub_abs_le_abs_sub (val (hi h 27 * d64 wLgHa) + val (l * d64 wLgH +
        (h * d64 wLgHb + (h - hi h 27) * d64 wLgHa))) ℓ
      linarith only [this, ed', hℓ1, hℓ0']))
  refine ⟨f9, ?_⟩
  rw [add_val f9]
  refine faithful (le_trans ed' ?_)
  have := ulp_ge ℓ
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this, hℓ0']

/-! ## The program -/

/-- The main path. -/
def lgnMainIR (W : L64Words) : Exp [.u64, .f64] .f64 :=
  .note (.rem "Subnormal x: scale by 2^52 (xp) and adjust the constant a.") <|
   .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2)
      (.f64 w2p52)) (v# 2))
  -- [x', a, ux, x]
  (.note (.rem "\nh + l ~ log2(x), by the FMA-free kernel of log2_p0.") <|
   .unpack (names := ["h", "l"]) (l64nKerIR W)
  -- [l, h, x', a, ux, x]
  (.note (.rem "Times log10(2) without FMA: h1*c is exact (c: high part of log10(2)); add") <|
   .note (.rem "l*LH + h*cr + (h - h1)*c.") <|
   .let_ "h1" (hiIR (v# 1) 27)
  -- [h1, l, h, x', a, ux, x]
  (.add64 (.mul64 (v# 0) (.f64 wLgHa))
    (.add64 (.mul64 (v# 1) (.f64 wLgH))
      (.add64 (.mul64 (v# 2) (.f64 wLgHb))
        (.mul64 (.sub64 (v# 2) (v# 0)) (.f64 wLgHa))))))))

private theorem lgnMainIR_eval (W : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (lgnMainIR W).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      lgnMainF W x := by
  simp only [lgnMainIR, lgnMainF, lgHeadN, hiIR, l64Pre, Exp.evalP, l64nKerIR_eval, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte] <;> rfl

/-- The function an instance names. -/
def lgnFn (W : L64Words) (name : String) : Fn1D := ⟨name, l64ShellIR (lgnMainIR W)⟩

private theorem lgnFn_run (W : L64Words) (name : String) (x : Binary64) :
    (lgnFn W name).run x = l64Shell (lgnMainF W) x :=
  l64ShellIR_eval (fun x => lgnMainIR_eval W _ x) x

/-- **`log10_p0` without FMA**: faithful, with no axiom. -/
theorem lgnFn_faithful {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) (name : String) :
    Log10Spec64 (lgnFn W name).run 0 := by
  rw [show (lgnFn W name).run = l64Shell (lgnMainF W) from funext (lgnFn_run W name)]
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  rw [l64Shell_pos _ hx hpos, zpow_zero, one_mul, Mathri.Log10.logb10_eq]
  obtain ⟨g1, g2, e1, e2, e3⟩ := l64MainB_spec (by norm_num) (by norm_num) (l64nBody_ok hI hP)
    hI.tab hx hpos
  exact lgP0N (by norm_num) (by norm_num) (by norm_num) g1 g2 e1 e2 e3 (abs_logb2_le64 hx hpos)

end Mathri.Log10
