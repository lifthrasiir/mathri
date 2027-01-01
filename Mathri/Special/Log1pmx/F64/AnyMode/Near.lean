/-
The kernel of `log1pmx` near 0 (`Mathri.Special.Log1pmx.F64.nearF`), with FMA, in the directed modes: the same
`p + S`, `p = -xh²/2` exact in every mode, for `2^-64 ≤ |x| ≤ 1/32`, where the roundings of `S`, now up to twice as
large, are below `0.17·2^-53·x²`. The end is `Mathri.F64.fixDD` in place of the sum (`nearM_spec`).
-/
module

public import Mathri.Special.Log1pmx.F64.Near
public import Mathri.Special.Log1pmx.F64.NearErr
public import Mathri.IR.SL.Mode
public import Mathri.F64.ModeDD
public import Mathri.F64.ModeOut
import Mathri.Special.Log1pmx.Real
import Mathri.Pow.F64.CR.DdSL
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Log1pmx.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `S`, in the mode `m`. -/
def nearSM (m : Mode) (x xh xl : Binary64) : Binary64 := (SL.runM m Data.opsF [xl, xh, x]).getD 0 (SL.word 0)

/-- `p = -xh²/2`. -/
def nearPM (m : Mode) (xh : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.mul (d64 wNH) xh m) xh m

/-- The kernel. -/
noncomputable def nearM (m : Mode) (x : Binary64) : Binary64 :=
  fixDD m (nearPM m (hi x 27)) (nearSM m x (hi x 27) (ExecFloat.Binary.sub x (hi x 27) m))

/-- The kernel on `[x]`. -/
def nearMIR : Exp [.f64] .f64 :=
  -- [xh, x]
  .note (.rem "|x| < 1/32: -x^2/2 = p + g*(x + xh), with xh the high half of x and p = -xh^2/2 exact.")
  <| .let_ "xh" (.ofBits64 (.shl (.shr (.bits64 (v# 0)) 27) 27))
  -- [g, xh, x]
  (.let_ "g" (.mul64 (.f64 wNH) (.sub64 (v# 1) (v# 0)))
  -- [x2, g, xh, x]
  (.note (.rem "q ~= (log(1 + x) - x + x^2/2)/x^3, its Taylor series to degree 12.")
  <| .let_ "x2" (.mul64 (v# 2) (v# 2))
  -- [x4, x2, g, xh, x]
  (.let_ "x4" (.mul64 (v# 0) (v# 0))
  -- [q0, x4, x2, g, xh, x]
  (.let_ "q0" (.fma64 (v# 0)
      (.fma64 (v# 1) (.fma64 (.f64 Data.c7) (v# 4) (.f64 Data.c6)) (.fma64 (.f64 Data.c5) (v# 4) (.f64 Data.c4)))
      (.fma64 (v# 1) (.fma64 (.f64 Data.c3) (v# 4) (.f64 Data.c2)) (.fma64 (.f64 Data.c1) (v# 4) (.f64 Data.c0))))
  -- [q1, q0, x4, x2, g, xh, x]
  (.let_ "q1" (.fma64 (v# 1) (.f64 Data.c12)
      (.fma64 (v# 2) (.fma64 (.f64 Data.c11) (v# 5) (.f64 Data.c10)) (.fma64 (.f64 Data.c9) (v# 5) (.f64 Data.c8))))
  -- [q, q1, q0, x4, x2, g, xh, x]
  (.let_ "q" (.fma64 (.mul64 (v# 2) (v# 2)) (v# 0) (v# 1))
  -- [p, q, …, x]; [S, p, …]
  (.let_ "p" (.mul64 (.mul64 (.f64 wNH) (v# 6)) (v# 6))
  (.let_ "S" (.fma64 (.mul64 (v# 5) (v# 8)) (v# 1) (.mul64 (.add64 (v# 8) (v# 7)) (v# 6)))
    fixDDIR))))))))

theorem nearMIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    nearMIR.evalM m pool (.cons x .nil) = nearM m x := by
  unfold nearMIR
  simp only [Exp.evalM, Env.get, fixDDIR_evalM]
  rfl

/-! ## The roundings -/

private theorem irun_eq (m : Mode) (x xh xl : Binary64) (X Xh Xl : ℝ) :
    (SL.irunM m Data.opsF [xl, xh, x] [Xl, Xh, X]).getD 0 0 = nearI X Xh Xl := rfl

/-- `ρ = |x|` in `[2^-64, 1/32]`. -/
private def cfg : SL.Cfg := ⟨2 ^ 251, 64⟩

private def avs : List SL.AV := [⟨2 ^ 231, 0, 0, 1, 1074⟩, ⟨2 ^ 256, 0, 0, 1, 1074⟩, ⟨2 ^ 256, 0, 0, 1, 1074⟩]

/-- `0.17·2^-53`. -/
private def errN : Nat := 17 * 2 ^ 203 / 100

private theorem chk_ok : ∃ rs a, SL.absRunM cfg Data.opsF avs = some rs ∧ rs[0]? = some a ∧
    a.p = 2 ∧ a.m ≤ 2 ^ 250 ∧ a.e ≤ errN := by
  have h : (match SL.absRunM cfg Data.opsF avs with
    | some (a :: _) => a.p == 2 && decide (a.m ≤ 2 ^ 250) && decide (a.e ≤ errN)
    | _ => false) = true := by decide +kernel
  split at h
  · rename_i a l hr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨_, a, hr, rfl, h.1.1, h.1.2, h.2⟩
  · exact absurd h (by simp)

private theorem nearSM_spec (m : Mode) {x xh xl : Binary64} (fx : Fin64 x) (fh : Fin64 xh) (fl : Fin64 xl)
    (h1 : 1 / 2 ^ 64 ≤ |val x|) (h2 : |val x| ≤ 1 / 32) (hh : |val xh| ≤ |val x|)
    (hl : |val xl| ≤ 1 / 2 ^ 25 * |val x|) :
    Fin64 (nearSM m x xh xl) ∧ |nearI (val x) (val xh) (val xl)| ≤ 1 / 64 * val x ^ 2 ∧
      |val (nearSM m x xh xl) - nearI (val x) (val xh) (val xl)| ≤ 17 / 100 / 2 ^ 53 * val x ^ 2 := by
  have h0 := abs_nonneg (val x)
  have ok : cfg.Ok |val x| := by
    refine ⟨h0, h2.trans (by norm_num), ?_, .inr ?_⟩
    · rw [SL.S_eq]; unfold cfg
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      refine this.trans ?_; push_cast; norm_num
    · unfold cfg
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ 64)
      refine le_trans ?_ this; norm_num
  have g : SL.Goods |val x| avs [xl, xh, x] [val xl, val xh, val x] := by
    refine ⟨SL.good_exact fl ?_ ?_ h0 (by norm_num), SL.good_exact fh ?_ ?_ h0 (by norm_num),
      SL.good_exact fx ?_ ?_ h0 (by norm_num), trivial⟩
    · push_cast; rw [pow_one]; refine hl.trans (le_of_eq ?_); norm_num
    · simp
    · push_cast; rw [pow_one]; refine hh.trans (le_of_eq ?_); norm_num
    · simp
    · push_cast; rw [pow_one]; refine le_of_eq ?_; norm_num
    · simp
  obtain ⟨rs, a, hr, ha, hp, hm, he⟩ := chk_ok
  obtain ⟨f, H⟩ := SL.goods_nth (SL.absRunM_good m ok Data.opsF g hr) ha
  have k1 := H.m
  have k2 := H.e
  rw [irun_eq, hp, sq_abs, SL.S_eq] at k1 k2
  have hx2 := sq_nonneg (val x)
  have m' : (a.m : ℝ) ≤ 2 ^ 250 := by exact_mod_cast hm
  have e' : (a.e : ℝ) ≤ 17 * 2 ^ 203 / 100 := by
    have k : a.e * 100 ≤ 17 * 2 ^ 203 := (Nat.mul_le_mul_right 100 he).trans (by decide +kernel)
    have k' : (a.e : ℝ) * 100 ≤ 17 * 2 ^ 203 := by exact_mod_cast k
    linarith only [k']
  refine ⟨f, ?_, ?_⟩
  · have := k1.trans (mul_le_mul_of_nonneg_right m' hx2)
    refine le_of_mul_le_mul_right (this.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < 2 ^ 256)
    ring
  · have := k2.trans (mul_le_mul_of_nonneg_right e' hx2)
    refine le_of_mul_le_mul_right (this.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < 2 ^ 256)
    ring

/-- `-xh²/2` is exact in every mode. -/
private theorem nearPM_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h1 : 1 / 2 ^ 64 ≤ |val x|)
    (h2 : |val x| ≤ 1 / 32) :
    Fin64 (nearPM m (hi x 27)) ∧ val (nearPM m (hi x 27)) = -(val (hi x 27) ^ 2 / 2) := by
  obtain ⟨fn, vn⟩ := wNH_spec
  obtain ⟨fh, ⟨M, e, hM, hMb, he⟩, -, hd, hle⟩ := hi_spec fx (.inr (le_trans (by norm_num) h1)) 27
    ⟨by norm_num, by norm_num⟩
  norm_num at hd hMb
  have hb : 1 / 2 ^ 111 ≤ |val (hi x 27)| := by
    have := abs_sub_abs_le_abs_sub (val x) (val (hi x 27))
    linarith only [this, hd, h1]
  have h3 := hle.trans h2
  have he' : -150 ≤ e := by
    by_contra hc
    have k : (2 : ℝ) ^ e ≤ 2 ^ (-150 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [hM, abs_mul, abs_of_pos (two_zpow_pos e)] at hb
    have hMr : |(M : ℝ)| ≤ 2 ^ 26 := by exact_mod_cast (by norm_num; exact hMb.le : |M| ≤ 2 ^ 26)
    have h26 : (2 : ℝ) ^ 26 * 2 ^ (-150 : ℤ) < 1 / 2 ^ 111 := by norm_num
    exact absurd (hb.trans (mul_le_mul hMr k (two_zpow_pos e).le (by norm_num))) (not_le.2 h26)
  have one : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have b1 : |val (d64 wNH) * val (hi x 27)| ≤ 1 := by
    rw [vn, abs_mul]; norm_num; linarith only [h3]
  have g1 : OnGrid (val (d64 wNH) * val (hi x 27)) := by
    refine ⟨-M, e - 1, ?_, ?_, by omega⟩
    · rw [vn, hM, zpow_sub_one₀ (by norm_num)]; push_cast; ring
    · rw [abs_neg]; exact hMb.trans (by norm_num)
  obtain ⟨f1, v1⟩ := mulM_spec m fn fh (b1.trans one)
  rw [roundAtM_of_onGrid m g1, vn] at v1
  have hs : |val (ExecFloat.Binary.mul (d64 wNH) (hi x 27) m) * val (hi x 27)| ≤ 1 := by
    rw [v1, abs_mul, abs_mul]; norm_num
    have := mul_le_mul h3 h3 (abs_nonneg _) (by norm_num); linarith only [this]
  have g2 : OnGrid (val (ExecFloat.Binary.mul (d64 wNH) (hi x 27) m) * val (hi x 27)) := by
    refine ⟨-(M * M), e + e - 1, ?_, ?_, by omega⟩
    · rw [v1, hM, zpow_sub_one₀ (by norm_num), zpow_add₀ (by norm_num)]; push_cast; ring
    · rw [abs_neg, abs_mul]
      have := mul_lt_mul'' hMb hMb (abs_nonneg _) (abs_nonneg _)
      exact this.trans_le (by norm_num)
  obtain ⟨f2, v2⟩ := mulM_spec m f1 fh (hs.trans one)
  rw [roundAtM_of_onGrid m g2, v1] at v2
  exact ⟨f2, v2.trans (by ring)⟩

/-- **Near 0** in the directed modes: faithful. -/
theorem nearM_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (fx : Fin64 x)
    (h1 : 1 / 2 ^ 64 ≤ |val x|) (h2 : |val x| ≤ 1 / 32) :
    Fin64 (nearM m x) ∧ |val (nearM m x) - log1pmxR (val x)| ≤ ulp (log1pmxR (val x)) := by
  have h16 : |val x| ≤ 1 / 16 := h2.trans (by norm_num)
  obtain ⟨fh, -, hg, hd, hle⟩ := hi_spec fx (.inr (le_trans (by norm_num) h1)) 27 ⟨by norm_num, by norm_num⟩
  norm_num at hd
  have hxh : |val x - val (hi x 27)| ≤ 1 := hd.trans (by linarith only [h2])
  obtain ⟨fl, vl⟩ := subM_spec m fx fh (hxh.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  rw [roundAtM_of_onGrid m hg] at vl
  obtain ⟨fp, vp⟩ := nearPM_spec m fx h1 h2
  obtain ⟨fs, m', e⟩ := nearSM_spec m fx fh fl h1 h2 hle (by rw [vl]; refine hd.trans (le_of_eq ?_); norm_num)
  rw [vl] at m' e
  have i := ideal_err (xh := val (hi x 27)) h16
  have t := tay_near h16
  have g := sq_near h16
  have hx2 := sq_nonneg (val x)
  have hx2' : val x ^ 2 ≤ 1 / 1024 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans (by norm_num)
  have hx2l : (1 / 2 ^ 64) ^ 2 ≤ val x ^ 2 := by
    rw [← sq_abs (val x)]; exact pow_le_pow_left₀ (by positivity) h1 2
  -- the result
  have F1 : 484 / 1000 * val x ^ 2 ≤ |log1pmxR (val x)| := by
    have k := mul_le_mul_of_nonneg_left (show |val x| / 2 ≤ 1 / 64 by linarith only [h2]) hx2
    have := (abs_le.1 g).2
    refine le_trans ?_ (neg_le_abs _)
    linarith only [this, k, hx2]
  -- the head
  have hh1 : |val (hi x 27)| ≤ |val x| := hle
  have hh2 : (1 - 1 / 2 ^ 25) * |val x| ≤ |val (hi x 27)| := by
    have := abs_sub_abs_le_abs_sub (val x) (val (hi x 27))
    norm_num at this ⊢; linarith only [this, hd]
  have p1 : val (hi x 27) ^ 2 ≤ val x ^ 2 := sq_le_sq.2 hle
  have p2 : 9 / 10 * val x ^ 2 ≤ val (hi x 27) ^ 2 := by
    rw [← sq_abs (val x), ← sq_abs (val (hi x 27))]
    have := pow_le_pow_left₀ (by positivity) hh2 2
    refine le_trans ?_ this
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  unfold nearM
  set S := nearSM m x (hi x 27) (ExecFloat.Binary.sub x (hi x 27) m)
  set I := nearI (val x) (val (hi x 27)) (val x - val (hi x 27))
  have ap : |val (nearPM m (hi x 27))| = val (hi x 27) ^ 2 / 2 := by
    rw [vp, abs_neg, abs_of_nonneg (by positivity)]
  have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 * (1 / 2 ^ 64) ^ 2 := by
    rw [show (1 : ℝ) / 10 * (1 / 2 ^ 64) ^ 2 = 1 / 10 * 2 ^ (-128 : ℤ) by norm_num]
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-132 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine this.trans (by norm_num)
  have large : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have aS : |val S| ≤ 1 / 32 * val x ^ 2 := by
    have := abs_sub_abs_le_abs_sub (val S) I
    linarith only [this, m', e, hx2]
  refine fixDD_faithful hm fp fs ?_ ?_ ?_ ?_ ?_
  · rw [ap]; linarith only [small, hx2l, p2]
  · rw [ap]; linarith only [large, p1, hx2']
  · rw [ap]; linarith only [aS, p2, hx2]
  · exact small.trans (by linarith only [hx2l, F1, hx2])
  · rw [vp]
    have a := abs_add_three (val S - I) (-(val (hi x 27) ^ 2 / 2) + I - (-(val x ^ 2 / 2) + val x ^ 3 * tayT (val x)))
      (-(log1pmxR (val x) - (-(val x ^ 2 / 2) + val x ^ 3 * tayT (val x))))
    rw [abs_neg, show val S - I + (-(val (hi x 27) ^ 2 / 2) + I - (-(val x ^ 2 / 2) + val x ^ 3 * tayT (val x))) +
      -(log1pmxR (val x) - (-(val x ^ 2 / 2) + val x ^ 3 * tayT (val x))) =
      -(val (hi x 27) ^ 2 / 2) + val S - log1pmxR (val x) by ring] at a
    refine (a.trans (add_le_add_three e i t)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left F1 (by norm_num)))
    linarith only [hx2]

end Mathri.Special.Log1pmx.F64.AnyMode
