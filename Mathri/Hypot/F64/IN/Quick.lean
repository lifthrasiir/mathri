/-
The fast path of `mathri_hypot_in` with FMA: the kernel of `mathri_hypot_cr` (`Mathri.Hypot.F64.nLetsIR`:
no table, no division, the squares in any order) and the neighbour test (`Mathri.F64.NbrS`).

    |x|, |y| < 2^499, 2^-900 ≤ r = x² + y² < 2^1000 (rounded)
    th = √r, d, y0                      th + d·y0 within 2^-8.05 ulp of h = √(x² + y²) (`n_close`)
    w = half a unit of th, less a 2^-7th part
    lo = th + fma(d, y0, -w);  hi = th + fma(d, y0, w)
    [lo, hi] if they are neighbours in one binade, else slow(x, y);  out(x, y) out of the range

`slow` and `out` are whole `hypot_in`s: `slow` on about 0.8% of the pairs and on those whose norm is a
binary64 or as close to one (`y = 0`, `|y|` far below `|x|`). `out`, which takes the NaN, must decide them by
their words: a comparison of floats would raise invalid. Both are called as plain functions, so they should
answer the pairs with `|y|` far below `|x|` at once (`Mathri.Hypot.F64.farInFn`) and call the rest cold.
-/
module

public import Mathri.Hypot.F64.CR.FastN
public import Mathri.Hypot.F64.Far
public import Mathri.Hypot.Spec
public import Mathri.F64.NbrIR
public import Mathri.Promise.DualIn
import Mathri.Hypot.F64.CR.FastNErr
import Mathri.Hypot.F64.CR.Err
import Mathri.Rsqrt.F64.CR.FastSpec
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Rsqrt.F64 (fRange fRange_spec)

set_option exponentiation.threshold 2000

/-- `53·2^52 + δ·2^53` for `δ = 2^-7`. -/
def wNbrH : BitVec 64 := 0x0350400000000000#64

/-- The ends of `th + d·y0`. -/
def nEnds (x y : Binary64) : Binary64 × Binary64 :=
  (nTh x y + ExecFloat.Binary.fma (nD x y) (nY (nR x y)) (-nbrHalf wNbrH (nTh x y)),
    nTh x y + ExecFloat.Binary.fma (nD x y) (nY (nR x y)) (nbrHalf wNbrH (nTh x y)))

/-- The Lean model. -/
def nInF (out slow : Binary64 → Binary64 → Binary64 × Binary64) (x y : Binary64) : Binary64 × Binary64 :=
  if nGate x y then
    if fRange (nR x y) then nbrSelS (nEnds x y) (slow x y) else out x y
  else out x y

/-- The program past the test of the arguments. -/
def nInBodyIR (out slow : Fn2DI) (outName slowName : String) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  -- [y, x]; x2: [x2, y, x]
  .note (.rem "hypot with FMA, |x|, |y| < 2^499: the kernel of hypot_cr.") <|
  .let_ "x2" (.mul64 (v# 1) (v# 1))
  -- y2: [y2, x2, y, x]
  (.let_ "y2" (.mul64 (v# 1) (v# 1))
  -- r: [r, y2, x2, y, x]
  (.let_ "r" (.add64 (v# 1) (v# 0))
  (.ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word 0x07b0000000000000#64))
      (.word 0x76c0000000000000#64)) true)
    (nLetsIR
    -- w: [w, d, y0, w', e, small, big, c, th, r, y2, x2, y, x]
    (.let_ "w" (.note (.rem "\nlo, hi = th + (d*y0 -+ w): they enclose h if they are neighbours.") <|
        nbrHalfIR wNbrH (v# 7))
    -- lo: [lo, w, d, …]
    (.let_ "lo" (.add64 (v# 8) (.fma64 (v# 1) (v# 2) (.neg64 (v# 0))))
    -- hi: [hi, lo, w, d, …]
    (.let_ "hi" (.add64 (v# 9) (.fma64 (v# 2) (v# 3) (v# 1)))
      (nbrEndSIR (slow.plain slowName (v# 15) (v# 14)))))))
    (out.plain outName (v# 4) (v# 3)))))

/-- The program. -/
def nInFn (out slow : Fn2DI) (outName slowName name : String) : Fn2DI := ⟨name,
  .note (.rem "One test on both words for |x|, |y| < 2^499, so that no square overflows.") <|
  .ite (.expect (.ult (.or (gateIR (v# 1)) (gateIR (v# 0))) (.word 0x8000000000000000#64)) true)
    (nInBodyIR out slow outName slowName) (out.plain outName (v# 1) (v# 0))⟩

private theorem nInBody_eval (out slow : Fn2DI) (outName slowName : String) (x y : Binary64) :
    (nInBodyIR out slow outName slowName).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      ((if fRange (nR x y) then nbrSelS (nEnds x y) (slow.run x y) else out.run x y).1,
        (if fRange (nR x y) then nbrSelS (nEnds x y) (slow.run x y) else out.run x y).2, ()) := by
  unfold nInBodyIR nLetsIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases h : fRange (nR x y)
  · rw [ite_eq_left h]
    refine (ite_eq_left (show _ < _ from h)).trans ?_
    refine (nbrEndSIR_eval (z := slow.run x y) _ _ _ ?_).trans ?_ <;> rfl
  · rw [ite_eq_right h]
    exact ite_eq_right (show ¬ _ < _ from h)

theorem nInFn_run (out slow : Fn2DI) (outName slowName name : String) (x y : Binary64) :
    (nInFn out slow outName slowName name).run x y = nInF out.run slow.run x y := by
  have e : ∀ (n : Note) (b c : Exp [.f64, .f64] (.tup [.f64, .f64])),
      (Exp.note n (.ite (.expect (.ult (.or (gateIR (v# 1)) (gateIR (v# 0)))
        (.word 0x8000000000000000#64)) true) b c)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      if nGate x y then b.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
      else c.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) :=
    fun _ _ _ => rfl
  unfold nInFn nInF Fn2DI.run Exp.eval
  simp only
  rw [e]
  split_ifs with h h1
  · rw [nInBody_eval, ite_eq_left h1]; rfl
  · rw [nInBody_eval, ite_eq_right h1]; rfl
  · rfl

/-- **`th + d·y0` near `h`**, on reals: `T = RN(√R)`, `h = √S`, `d` near `S - T²`, `y0` near `1/(2√R)`. -/
private theorem n_close {S R T s h d y0 : ℝ} (hh : 0 < h) (hS : h ^ 2 = S) (hs0 : 0 < s)
    (hs : s * s = R) (hTs : |T - s| ≤ 1 / 2 ^ 53 * s + 1 / 2 ^ 100 * s)
    (hR : |R - S| ≤ 21 / 10 / 2 ^ 53 * S) (hd : |d - (S - T * T)| ≤ S / 2 ^ 100)
    (hy0 : 0 ≤ y0) (h0 : y0 * (2 * s) ≤ 1 - 7 / 1000000)
    (h1 : 1 - 181 / 100000 ≤ y0 * (2 * s)) :
    |d * y0| ≤ 3 / 2 ^ 53 * T ∧ |T + d * y0 - h| ≤ 38 / 10000 / 2 ^ 53 * T := by
  have hsh := sqrt_close hh hS hs0.le (by rw [sq]; exact hs) hR
  have hsh' := abs_le.1 hsh
  have hTs' := abs_le.1 hTs
  have hT0 : 0 < T := by linarith only [hTs'.1, hs0]
  have hTh : |h - T| ≤ 207 / 100 / 2 ^ 53 * T := by
    rw [abs_le]
    constructor <;> linarith only [hTs'.1, hTs'.2, hsh'.1, hsh'.2, hs0, hh]
  -- `V = T + h` near `2s`
  have hV0 : 0 < T + h := by linarith only [hT0, hh]
  have v1 : T + h ≤ 2 * s * (1 + 1 / 2 ^ 40) := by linarith only [hTs'.2, hsh'.1, hsh'.2, hs0, hh]
  have v2 : 2 * s * (1 - 1 / 2 ^ 40) ≤ T + h := by linarith only [hTs'.1, hsh'.1, hsh'.2, hs0, hh]
  have p0 : y0 * (T + h) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left v1 hy0
    linarith only [this, h0]
  have p1 : 1 - 182 / 100000 ≤ y0 * (T + h) := by
    have := mul_le_mul_of_nonneg_left v2 hy0
    linarith only [this, h1, h0]
  have hD : (T + h) * (h - T) = S - T * T := by rw [← hS]; ring
  have hy1 : y0 * h ≤ 1 := by
    have := mul_nonneg hy0 hT0.le
    linarith only [p0, this]
  -- `(d - (S - T²))·y0`
  have e1 : |(d - (S - T * T)) * y0| ≤ h / 2 ^ 100 := by
    rw [abs_mul, abs_of_nonneg hy0]
    have h3 := mul_le_mul_of_nonneg_right hd hy0
    have h4 := mul_le_mul_of_nonneg_left hy1 hh.le
    rw [← hS] at h3
    have h5 : h ^ 2 / 2 ^ 100 * y0 = h * (y0 * h) / 2 ^ 100 := by ring
    rw [← hS]
    linarith only [h3, h4, h5]
  have e2 : T + d * y0 - h = (d - (S - T * T)) * y0 + (h - T) * (y0 * (T + h) - 1) := by
    rw [← hD]; ring
  have e3 : |(h - T) * (y0 * (T + h) - 1)| ≤ 207 / 100 / 2 ^ 53 * T * (182 / 100000) := by
    rw [abs_mul]
    exact mul_le_mul hTh (by rw [abs_le]; constructor <;> linarith only [p0, p1]) (abs_nonneg _)
      (by positivity)
  have hhT : h ≤ 2 * T := by
    have := (abs_le.1 hTh).2
    linarith only [this, hT0]
  have e4 : |T + d * y0 - h| ≤ 38 / 10000 / 2 ^ 53 * T := by
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    linarith only [e1, e3, hhT, hT0]
  refine ⟨?_, e4⟩
  have h6 := abs_add_le (T + d * y0 - h) (h - T)
  rw [show T + d * y0 - h + (h - T) = d * y0 by ring] at h6
  linarith only [h6, e4, hTh, hT0]

/-- **The kernel**, on the range. -/
private theorem n_ker {x y : Binary64} (h : fRange (nR x y)) :
    Fin64 x ∧ Fin64 y ∧ Fin64 (nTh x y) ∧ Fin64 (nD x y) ∧ Fin64 (nY (nR x y)) ∧
      (2 : ℝ) ^ (-451 : ℤ) ≤ val (nTh x y) ∧ val (nTh x y) ≤ 2 ^ (501 : ℤ) ∧
      0 < norm (val x) (val y) ∧
      |val (nD x y) * val (nY (nR x y))| ≤ 3 / 2 ^ 53 * val (nTh x y) ∧
      |val (nTh x y) + val (nD x y) * val (nY (nR x y)) - norm (val x) (val y)| ≤
        38 / 10000 / 2 ^ 53 * val (nTh x y) := by
  obtain ⟨fr, r1, r2⟩ := fRange_spec h
  obtain ⟨fx, fy, -, -⟩ := n_fin h
  obtain ⟨fT, fd, vT, bR, bd⟩ := nD_spec h
  obtain ⟨g0, g1, y0, y1, y2, -⟩ := nY_spec h
  have hR0 : 0 < val (nR x y) := (two_zpow_pos _).trans_le r1
  have bR' := abs_le.1 bR
  unfold norm
  have hS0 : 0 < val x ^ 2 + val y ^ 2 := by
    by_contra hc
    have : val x ^ 2 + val y ^ 2 = 0 :=
      le_antisymm (not_lt.1 hc) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [this] at bR'; linarith only [bR'.2, hR0]
  generalize val x ^ 2 + val y ^ 2 = S at *
  have hh : 0 < Real.sqrt S := Real.sqrt_pos.2 hS0
  have hhS : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0.le
  generalize Real.sqrt S = hy at *
  have hs0 : 0 < Real.sqrt (val (nR x y)) := Real.sqrt_pos.2 hR0
  have hss : Real.sqrt (val (nR x y)) * Real.sqrt (val (nR x y)) = val (nR x y) :=
    Real.mul_self_sqrt hR0.le
  have hs1 : (2 : ℝ) ^ (-450 : ℤ) ≤ Real.sqrt (val (nR x y)) := by
    rw [Real.le_sqrt (two_zpow_pos _).le hR0.le, sq, ← zpow_add₀ (by norm_num)]; exact r1
  have hs2 : Real.sqrt (val (nR x y)) ≤ 2 ^ (500 : ℤ) := by
    rw [Real.sqrt_le_left (two_zpow_pos _).le, sq, ← zpow_add₀ (by norm_num)]; exact r2
  generalize Real.sqrt (val (nR x y)) = s at *
  have hTs : |val (nTh x y) - s| ≤ 1 / 2 ^ 53 * s + 1 / 2 ^ 100 * s := by
    have h3 := roundAt_err s
    rw [← vT, abs_of_pos hs0, u_val] at h3
    have h4 : η ≤ 1 / 2 ^ 100 * 2 ^ (-450 : ℤ) := by norm_num [η]
    have h5 := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 100)
    linarith only [h3, h4, h5]
  have hTs' := abs_le.1 hTs
  -- `y0` from below, through its product with `wC`
  have y3 : 1 - 181 / 100000 ≤ val (nY (nR x y)) * (2 * s) := by
    obtain ⟨fC, vC⟩ := of_decodes (show decodes wC (65655 / 65536) = true by decide +kernel)
    have vC' : val (d64 wC) = 65655 / 65536 := (show _ = _ from vC).trans (by norm_num)
    have e := roundAt_err (val (nY (nR x y)) * val (d64 wC))
    rw [← mul_val g1, vC', abs_of_nonneg (mul_nonneg y0 (by norm_num)), u_val] at e
    have e' := (abs_le.1 e).2
    have k1 : val (nY (nR x y) * d64 wC) ≤
        val (nY (nR x y)) * (65655 / 65536) * (1 + 1 / 2 ^ 53) + η := by linarith only [e']
    have k2 := mul_le_mul_of_nonneg_right k1 (by linarith only [hs0] : 0 ≤ 2 * s)
    have k3 : η * (2 * s) ≤ 1 / 2 ^ 100 := by
      have a1 := mul_le_mul_of_nonneg_left hs2 (by norm_num [η] : (0 : ℝ) ≤ η)
      have a2 : η * 2 ^ (500 : ℤ) * 2 ≤ 1 / 2 ^ 100 := by norm_num [η]
      calc η * (2 * s) = η * s * 2 := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right a1 (by norm_num)).trans a2
    have k4 : (val (nY (nR x y)) * (65655 / 65536) * (1 + 1 / 2 ^ 53) + η) * (2 * s) =
        val (nY (nR x y)) * (2 * s) * (65655 / 65536 * (1 + 1 / 2 ^ 53)) + η * (2 * s) := by ring
    rw [k4] at k2
    linarith only [k2, k3, y1, y2]
  obtain ⟨c1, c2⟩ := n_close hh hhS hs0 hss hTs bR bd y0 y1 y3
  refine ⟨fx, fy, fT, fd, g0, ?_, ?_, hh, c1, c2⟩
  · have : (2 : ℝ) ^ (-451 : ℤ) = 1 / 2 * 2 ^ (-450 : ℤ) := by norm_num
    rw [this]
    generalize (2 : ℝ) ^ (-450 : ℤ) = q at hs1
    linarith only [hTs'.1, hs1, hs0]
  · have : (2 : ℝ) ^ (501 : ℤ) = 2 * 2 ^ (500 : ℤ) := by norm_num
    rw [this]
    generalize (2 : ℝ) ^ (500 : ℤ) = q at hs2
    linarith only [hTs'.2, hs2, hs0]

/-- **The ends enclose strictly** when they pass the test. -/
private theorem nEnds_encl {x y : Binary64} (h : fRange (nR x y))
    (hn : nbrOKS (nEnds x y).1 (nEnds x y).2) :
    EnclX (nEnds x y).1 (nEnds x y).2 (norm (val x) (val y)) := by
  obtain ⟨-, -, fT, fd, fY, t1, t2, -, b1, b2⟩ := n_ker h
  have t0 : 0 < val (nTh x y) := (two_zpow_pos _).trans_le t1
  have hT : |val (nTh x y)| = val (nTh x y) := abs_of_pos t0
  have t1' : (2 : ℝ) ^ (-900 : ℤ) ≤ val (nTh x y) :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans t1
  have t2' : val (nTh x y) ≤ 2 ^ (1001 : ℤ) :=
    t2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fw, i, vw, i1, -⟩ := nbrHalf_spec (K := wNbrH) (D := 2 ^ 46) (by decide) (by norm_num)
    (by norm_num) fT (by rwa [hT])
  rw [hT] at i1
  have hw : |val (nbrHalf wNbrH (nTh x y))| ≤ 1 / 2 ^ 52 * val (nTh x y) := by
    rw [vw, abs_of_nonneg (mul_nonneg (two_zpow_pos i).le (by norm_num))]
    have := mul_le_mul_of_nonneg_left (by norm_num : 1 - ((2 ^ 46 : ℕ) : ℝ) / 2 ^ 53 ≤ 1)
      (two_zpow_pos i).le
    linarith only [this, i1]
  have key : ∀ {c : Binary64}, Fin64 c → |val c| ≤ 1 / 2 ^ 52 * val (nTh x y) →
      Fin64 (ExecFloat.Binary.fma (nD x y) (nY (nR x y)) c) ∧
        |val (ExecFloat.Binary.fma (nD x y) (nY (nR x y)) c) -
          (val (nD x y) * val (nY (nR x y)) + val c)| ≤ 1 / 2 ^ 100 * |val (nTh x y)| := by
    intro c fc hc
    have hs := (abs_add_le (val (nD x y) * val (nY (nR x y))) (val c)).trans (add_le_add b1 hc)
    have ff : Fin64 (ExecFloat.Binary.fma (nD x y) (nY (nR x y)) c) := fma_fin fd fY fc
      (hs.trans (by
        have hb : (2 : ℝ) ^ (501 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        linarith only [t2, hb, t0]))
    refine ⟨ff, ?_⟩
    rw [fma_val ff, hT]
    have e := roundAt_err (val (nD x y) * val (nY (nR x y)) + val c)
    rw [u_val] at e
    have hη : η ≤ 1 / 2 ^ 170 * val (nTh x y) := by
      have h1 : η = 1 / 2 ^ 175 * 2 ^ (-900 : ℤ) := by unfold η; norm_num
      rw [h1]
      clear t1 t2 t2' hs hc
      generalize (2 : ℝ) ^ (-900 : ℤ) = q at t1'
      linarith only [t1', t0]
    linarith only [e, hs, hη, t0]
  obtain ⟨f1, e1⟩ := key (neg_fin fw) (by rw [val_neg fw, abs_neg]; exact hw)
  obtain ⟨f2, e2⟩ := key fw hw
  rw [val_neg fw, ← sub_eq_add_neg] at e1
  unfold nEnds at hn ⊢
  refine nbr_ends (K := wNbrH) (D := 2 ^ 46) (κ := 3 / 2 ^ 53) (ε := 38 / 10000 / 2 ^ 53)
    (by decide) (by norm_num) (by norm_num) fT fT f1 f2 (by rwa [hT])
    (by rw [hT]; linarith only [t0]) (by rwa [hT]) (by norm_num) (by rwa [hT]) (by norm_num) e1 e2
    (by rwa [hT]) ?_ hn
  rw [hT]
  refine mul_le_mul_of_nonneg_right ?_ t0.le
  norm_num

/-- **The program encloses strictly**, given slow paths that do. -/
theorem nInFn_spec {out slow : Fn2DI} (hO : HypotSpec64In out.run) (hS : HypotSpec64In slow.run)
    (outName slowName name : String) : HypotSpec64In (nInFn out slow outName slowName name).run := by
  rw [show (nInFn out slow outName slowName name).run = nInF out.run slow.run from
    funext₂ (nInFn_run out slow outName slowName name)]
  have hsl := hS.1
  obtain ⟨hin, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hO
  have off : ∀ {x y : Binary64}, ¬ fRange (nR x y) → nInF out.run slow.run x y = out.run x y := fun h => by
    unfold nInF; rw [ite_eq_right h, ite_self]
  have nan : ∀ {x : Binary64}, IsInf64 x → ¬ Fin64 x := by
    rintro x (h | h) <;> subst h <;> decide
  have oInf : ∀ {x y : Binary64}, IsInf64 x ∨ IsInf64 y → ¬ fRange (nR x y) := fun h hr => by
    rcases h with h | h
    · exact nan h (n_fin hr).1
    · exact nan h (n_fin hr).2.1
  have oNan : ∀ {x y : Binary64}, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
      ¬ fRange (nR x y) := fun h hr => by
    rcases h with h | h
    · exact sp64_nan_not_fin h (n_fin hr).1
    · exact sp64_nan_not_fin h (n_fin hr).2.1
  have oZero : ∀ {x y : Binary64}, val x = 0 → val y = 0 → ¬ fRange (nR x y) := fun hx hy hr => by
    obtain ⟨-, -, -, -, -, -, -, h0, -, -⟩ := n_ker hr
    rw [hx, hy] at h0
    simp [norm] at h0
  refine ⟨fun x y fx fy => ?_, ⟨fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩,
    ⟨fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩⟩
  · unfold nInF
    split_ifs with hg hr
    · exact nbrSelS_enclX (nEnds_encl hr) (hsl x y fx fy)
    · exact hin x y fx fy
    · exact hin x y fx fy
  · simp only [off (oInf h)]; exact a1 x y h
  · simp only [off (oNan h)]; exact a2 x y h h'
  · simp only [off (oZero hx hy)]; exact a3 x y fx fy hx hy
  · simp only [off (oInf h)]; exact b1 x y h
  · simp only [off (oNan h)]; exact b2 x y h h'
  · simp only [off (oZero hx hy)]; exact b3 x y fx fy hx hy

end Mathri.Hypot.F64
