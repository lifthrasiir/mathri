/-
What the one-division programs of the binary64 `asinh`, `acosh` and `atanh` in the caller's mode
(`Mathri.Asinh.F64.AnyMode.OneDivFn`) do with `log(X + T)` (`Mathri.Log.lcrDD_front`), for `X + T` near `Z`:

* `odFix`: the faithful sum (`odFix_spec`), and `odBias` where it is positive, which is faster (`odBias_spec`);
* `odTest`: NaN or the value rounded in the mode, with the sign of a binary64 `x` put on `h` and `l`
  before the test, as a directed mode is not odd (`odTest_spec`);
* `odTiny`: `x ± 2^-60·x`, one operation, for a function that close to `x` (`odTiny_spec`).
-/
module

public import Mathri.Log.F64.AnyMode.DD
public import Mathri.Log1p.F64.AnyMode.Fn
public import Mathri.Log.F64.CR.FastData
public import Mathri.Asinh.F64.AnyMode.OneDiv
public import Mathri.F64.ModeBias
import Mathri.F64.TinyStep
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words of the kernel. -/
abbrev odP : LFWords := Mathri.Log.F64.CR.FastData.P

/-- The word of `2·cE·2^-53`, `cE = 85/8`. -/
def wOdE : Nat := 0x3ce5400000000000

/-! ## The Lean model -/

/-- The head `h` of `log(X + T)`. -/
noncomputable def odH (m : Mode) (X : Binary64) : Binary64 := lcrH m (lcrS m odP X) (lcrV m odP X)

/-- The tail `l`. -/
noncomputable def odL (m : Mode) (X T : Binary64) : Binary64 :=
  lcrL m odP (lcrV m odP X) (lcrS m odP X) (lcrV m odP X) (lcrDA m odP X T)

/-- The width `e` of the test. -/
noncomputable def odE (m : Mode) (X : Binary64) : Binary64 := lcrE m wOdE (lcrV m odP X) (odH m X)

/-- `log(X + T)`, faithful. -/
noncomputable def odFix (m : Mode) (X T : Binary64) : Binary64 := fixDD m (odH m X) (odL m X T)

/-- `log(X + T)`, faithful where it is positive. -/
noncomputable def odBias (m : Mode) (X T : Binary64) : Binary64 := biasDD m (odH m X) (odL m X T)

/-- `log(X + T)` with the sign of `x` and the rounding test. -/
noncomputable def odTest (m : Mode) (X T x : Binary64) : Binary64 :=
  lcrTest m (a64Sgn (odH m X) x) (a64Sgn (odL m X T) x) (odE m X)

/-- `x + c·x`. -/
noncomputable def odTiny (m : Mode) (c : Nat) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma x (d64 c) x m

/-! ## The programs -/

/-- The context of an ending: `[a, t, s, v, d, lo, s, kf, v, iw, kk, u, ix, X, T, …]`. -/
abbrev OdCtx (Γ : List Ty) : List Ty := .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
  .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: .f64 :: Γ

/-- The kernel and the correction on `[a, t, s, v]`. -/
def odFixKIR (P : LFWords) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "\nh + l ~ log from s (table, exponent), t ~ v/ln b, a (low part), poly in v") <|
  .let_ "h" (.add64 (v# 2) (v# 1))
  -- l0: [h, a, t, s, v]
  (.let_ "l0" (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) (v# 1))
  -- v2: [l0, h, a, t, s, v]
  (.let_ "v2" (.mul64 (v# 5) (v# 5))
  -- l: [v2, l0, h, a, t, s, v]
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 6) (.f64 P.p5) (.f64 P.p4))
          (.fma64 (v# 6) (.f64 P.p3) (.f64 P.p2)))
        (.fma64 (v# 6) (.f64 P.p1) (.f64 P.p0)))
      (v# 1))
  -- [l, h, …]
  (.let_ "h'" (v# 3) (.let_ "l'" (v# 1) fixDDIR)))))

theorem odFixKIR_evalM (P : LFWords) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (v s t a : Binary64) (ρ : Env Γ) :
    (odFixKIR P).evalM m pool (.cons a (.cons t (.cons s (.cons v ρ)))) =
      fixDD m (lcrH m s t) (lcrL m P v s t a) := by
  simp only [odFixKIR, Exp.evalM, Env.get, fixDDIR_evalM]
  rfl

/-- `odFix` on `[X, T, …]`. -/
def odFixIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  lcrDDIR odP (odFixKIR odP)

theorem odFixIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (X T : Binary64) (ρ : Env Γ) :
    odFixIR.evalM m pool (.cons X (.cons T ρ)) = odFix m X T := by
  unfold odFixIR
  rw [lcrDDIR_evalM, odFixKIR_evalM]
  rfl

/-- `y` with the sign of `x` flipped in. -/
def sgnIR {Γ : List Ty} (y x : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 y) (.and (.bits64 x) (.word 0x8000000000000000#64)))

/-- `h`, `l` and `e` on `[a, t, s, v, …]`, for `fin` on `[e, l, v2, l0, h, a, t, s, v, …]`. -/
def odHLIR {Γ : List Ty} {t : Ty} (fin : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: OdCtx Γ) t) :
    Exp (OdCtx Γ) t :=
  .note (.rem "\nh + l ~ log(X + T) from s (table, exponent), t, a (low part) and a polynomial in v, within e") <|
  .let_ "h" (.add64 (v# 2) (v# 1))
  -- l0: [h, a, t, s, v, …]
  (.let_ "l0" (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) (v# 1))
  -- v2: [l0, h, a, t, s, v, …]
  (.let_ "v2" (.mul64 (v# 5) (v# 5))
  -- l: [v2, l0, h, a, t, s, v, …]
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 6) (.f64 odP.p5) (.f64 odP.p4))
          (.fma64 (v# 6) (.f64 odP.p3) (.f64 odP.p2)))
        (.fma64 (v# 6) (.f64 odP.p1) (.f64 odP.p0)))
      (v# 1))
  -- e: [l, v2, l0, h, a, t, s, v, …]
  (.let_ "e" (.fma64 (v# 1) (.f64 wOdE) (.mul64 (.ofBits64 (.and (.bits64 (v# 3))
      (.word 0x7fffffffffffffff#64))) (.f64 lcrW69)))
    fin))))

/-- What follows `h`, `l` and `e` sees them, and what stands before `[X, T]`. -/
theorem odHLIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    {fin : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: OdCtx Γ) t} {r : t.denote} (X T : Binary64) (ρ : Env Γ)
    (hf : ∀ v2 l0 a t s v d lo s' kf v' iw kk u ix, fin.evalM m pool
      (.cons (odE m X) (.cons (odL m X T) (.cons v2 (.cons l0 (.cons (odH m X) (.cons a (.cons t (.cons s
        (.cons v (.cons d (.cons lo (.cons s' (.cons kf (.cons v' (.cons iw (.cons kk (.cons u (.cons ix
          (.cons X (.cons T ρ)))))))))))))))))))) = r) :
    (lcrDDIR odP (odHLIR fin)).evalM m pool (.cons X (.cons T ρ)) = r := by
  rw [lcrDDIR_evalM, ← hf]
  simp only [odHLIR, Exp.evalM, Env.get]
  rfl

/-- `odBias` on `[X, T, …]`. -/
def odBiasIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [e, l, v2, l0, h, …]
  lcrDDIR odP (odHLIR (.let_ "h'" (v# 4) (.let_ "l'" (v# 2) biasDDIR)))

theorem odBiasIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (X T : Binary64) (ρ : Env Γ) :
    odBiasIR.evalM m pool (.cons X (.cons T ρ)) = odBias m X T := by
  refine odHLIR_evalM m pool X T _ fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp only [Exp.evalM, Env.get, biasDDIR_evalM]
  rfl

/-- The test, with the sign of `x`, the second variable after `[X, T]`. -/
def odTestEndIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: OdCtx (.f64 :: .f64 :: Γ)) .f64 :=
  -- [e, l, v2, l0, h, a, t, s, v, …], `x` at 21
  .note (.rem "Rounding test on the result with its sign: lb and ub are h + l moved down and up by more \
      than its error.\nIf they differ, return NaN (undecided).") <|
  .let_ "hs" (sgnIR (v# 4) (v# 21))
  (.let_ "ls" (sgnIR (v# 2) (v# 22))
  -- [ls, hs, e, …]
  (.let_ "lb" (.add64 (v# 1) (.sub64 (v# 0) (v# 2)))
  (.let_ "ub" (.add64 (v# 2) (.add64 (v# 1) (v# 3)))
    (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
      (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- `odTest` on `[X, T, a, x]`. -/
def odTestIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  lcrDDIR odP (odHLIR odTestEndIR)

theorem odTestIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (X T a x : Binary64) (ρ : Env Γ) :
    odTestIR.evalM m pool (.cons X (.cons T (.cons a (.cons x ρ)))) = odTest m X T x := by
  refine odHLIR_evalM m pool X T _ fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp only [odTestEndIR, sgnIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- The test without a sign, on `[X, T, …]`. -/
def odTestPIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 := lcrDDIR odP (lcrEndIR odP wOdE)

theorem odTestPIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (X T : Binary64) (ρ : Env Γ) :
    odTestPIR.evalM m pool (.cons X (.cons T ρ)) = lcrTest m (odH m X) (odL m X T) (odE m X) := by
  unfold odTestPIR
  rw [lcrDDIR_evalM, lcrEndIR_evalM]
  rfl

/-! ## The endings -/

/-- The kernel on an argument of `log Z`: `h`, `l` and `e`, and the faithful sum. -/
theorem od_gen (m : Mode) {X T : Binary64} {Z : ℝ} (A : DdArg X T Z) (hZ0 : 0 < Z)
    (hY : 1 / 2 ^ 27 ≤ |Real.log Z|) :
    LCRHL m odP wOdE (500001 / 1000000 : ℚ) (1363 / 1000 + 13 / 2) (85 / 8 : ℚ) (lcrV m odP X) (lcrS m odP X) (lcrV m odP X) (lcrDA m odP X T) (Real.log Z) ∧
      (m = .down ∨ m = .up ∨ m = .towardZero →
        Fin64 (odFix m X T) ∧ |val (odFix m X T) - Real.log Z| ≤ ulp (Real.log Z)) := by
  obtain ⟨F, ⟨δ, hδ, hE⟩, hw⟩ := lcrDD_front m Mathri.Log.F64.CR.FastData.all A.fX A.fT A.h0 A.h1 A.hT
    hZ0 A.hZ hY
  have hP := Mathri.Log.F64.CR.FastData.poly
  have k := hP.poly (val (lcrV m odP X)) F.hv
  set v := val (lcrV m odP X)
  obtain ⟨k1, k2⟩ := lcrEnd_gen m hP (cE2 := wOdE) (cE := 85 / 8) (φ := 1363 / 1000 + 13 / 2)
    (G := lfG 1 v + δ * (v * v)) (by norm_num) (by norm_num) (by push_cast; norm_num) F (by
      have v0 := mul_self_nonneg v
      have a2 : |δ * (v * v)| ≤ 13 / 2 / 2 ^ 53 * (v * v) := by
        rw [abs_mul, abs_of_nonneg v0]; exact mul_le_mul_of_nonneg_right hδ v0
      rw [show ∀ q g d : ℝ, q - (g + d) = (q - g) - d from fun _ _ _ => by ring]
      refine (abs_sub _ _).trans ?_
      push_cast at k ⊢
      linarith only [k, a2]) hE
  exact ⟨k1 (by decide +kernel), fun hm => k2 hm 48 hw (by norm_num) (by push_cast; norm_num)⟩

/-- **The faithful sum.** -/
theorem odFix_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {X T : Binary64} {Z : ℝ}
    (A : DdArg X T Z) (hZ0 : 0 < Z) (hY : 1 / 2 ^ 27 ≤ |Real.log Z|) :
    Fin64 (odFix m X T) ∧ |val (odFix m X T) - Real.log Z| ≤ ulp (Real.log Z) :=
  (od_gen m A hZ0 hY).2 hm

/-- **The faithful sum of a positive logarithm.** -/
theorem odBias_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {X T : Binary64} {Z : ℝ}
    (A : DdArg X T Z) (hZ0 : 0 < Z) (hY : 1 / 2 ^ 27 ≤ Real.log Z) :
    Fin64 (odBias m X T) ∧ |val (odBias m X T) - Real.log Z| ≤ ulp (Real.log Z) := by
  have hY' := hY.trans (le_abs_self _)
  have hw := (lcrDD_front m Mathri.Log.F64.CR.FastData.all A.fX A.fT A.h0 A.h1 A.hT hZ0 A.hZ hY').2.2
  have H := (od_gen m A hZ0 hY').1
  have h1 := H.hh; have h2 := H.hE; have h3 := H.hL; have h4 := H.hH
  have fh : Fin64 (odH m X) := H.fh
  have fl : Fin64 (odL m X T) := H.fl
  change RndM (val (odH m X)) _ at h1
  change |val (odH m X) + val (odL m X T) - _| ≤ _ at h2
  change |val (odL m X T)| ≤ _ at h3
  change |val (odH m X)| ≤ _ at h4
  rw [RndM] at h1
  push_cast at h2 h3
  set st := val (lcrS m odP X) + val (lcrV m odP X)
  set w := val (lcrV m odP X) * val (lcrV m odP X)
  have st0 := abs_nonneg st
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  obtain ⟨c1, c2⟩ := abs_le.1 h3
  obtain ⟨d1, d2⟩ := abs_le.1 h4
  have hst : 0 < st := by
    by_contra hc
    rw [abs_of_nonpos (not_lt.1 hc)] at *
    linarith only [a2, b1, c2, hw, hY, not_lt.1 hc]
  rw [abs_of_pos hst] at *
  have hlo : 99 / 100 * st ≤ val (odH m X) := by linarith only [a1, b1, c2, hw, hY, hst]
  refine biasDD_faithful hm fh fl (by linarith only [hlo, a2, b1, c2, hw, hY, hst]) (by linarith only [d2])
    (h3.trans (by linarith only [hlo, hw, hst])) (h2.trans (by linarith only [hlo, hw, hst]))

/-- **The test** without a sign. -/
theorem odTestP_spec (m : Mode) {X T : Binary64} {Z : ℝ} (A : DdArg X T Z) (hZ0 : 0 < Z)
    (hY : 1 / 2 ^ 27 ≤ |Real.log Z|) :
    lcrTest m (odH m X) (odL m X T) (odE m X) = altNaN64 ∨
      IsRound m (Real.log Z) (lcrTest m (odH m X) (odL m X T) (odE m X)) :=
  (od_gen m A hZ0 hY).1.test

/-- **The test** with the sign of `x`. -/
theorem odTest_spec (m : Mode) {X T x : Binary64} {Z : ℝ} (A : DdArg X T Z) (hZ0 : 0 < Z)
    (hY : 1 / 2 ^ 27 ≤ |Real.log Z|) :
    odTest m X T x = altNaN64 ∨
      IsRound m (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then Real.log Z else -Real.log Z)
        (odTest m X T x) := by
  have H := (od_gen m A hZ0 hY).1
  unfold odTest
  rw [sp64_sgn, sp64_sgn]
  split_ifs
  · exact H.test
  · exact H.testNeg

/-- **`x + c·x`**, `c = ±2^-60`, for `v` on the side of `c` of `x` and within `|x|/2^54` of it. -/
theorem odTiny_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {c : Nat} {σ : ℚ}
    (hσ : σ = 1 ∨ σ = -1) (hc : decodes c (σ / 2 ^ 60) = true) {x : Binary64} (hx : Fin64 x)
    (hlo : 2 ^ (-1020 : ℤ) ≤ |val x|) (hhi : |val x| ≤ 2 ^ (900 : ℤ)) {v : ℝ}
    (hside : 0 < (v - val x) * (σ * val x)) (hclose : |v - val x| ≤ |val x| / 2 ^ 54) :
    IsRound m v (odTiny m c x) := by
  obtain ⟨fc, vc⟩ := of_decodes hc
  push_cast at vc
  have h0 := (two_zpow_pos (-1020)).trans_le hlo
  have s1 : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e : val x * val (d64 c) + val x = val x + σ / 2 ^ 60 * val x := by rw [vc]; ring
  have ht : |(σ : ℝ) / 2 ^ 60 * val x| = |val x| / 2 ^ 60 := by
    rw [abs_mul, abs_div, s1, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]; ring
  obtain ⟨fy, vy⟩ := fmaM_val m hx fc hx (by
    rw [e]
    have a1 := abs_add_le (val x) ((σ : ℝ) / 2 ^ 60 * val x)
    rw [ht] at a1
    have a2 : (2 : ℝ) ^ (900 : ℤ) * 2 ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_add_one₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [a1, a2, hhi, h0])
  rw [e] at vy
  refine step_core hm (onGrid_val hx) hlo hhi (t := (σ : ℝ) / 2 ^ 60 * val x)
    (by rw [ht]; linarith only [h0]) ?_ (by linarith only [hclose, h0]) fy vy
  rw [show (v - val x) * ((σ : ℝ) / 2 ^ 60 * val x) = (v - val x) * (σ * val x) * (1 / 2 ^ 60) by ring]
  exact mul_pos hside (by norm_num)

/-- **Half of a faithful value** is faithful for the half. -/
theorem od_half (m : Mode) {y : Binary64} {L : ℝ} (fy : Fin64 y) (hy : |val y - L| ≤ ulp L)
    (h1 : 1 / 2 ^ 27 ≤ |L|) (h2 : |L| ≤ 60) :
    Fin64 (ExecFloat.Binary.mul y (d64 wHalfFs) m) ∧
      |val (ExecFloat.Binary.mul y (d64 wHalfFs) m) - L / 2| ≤ ulp (L / 2) := by
  obtain ⟨fh, vh⟩ := of_decodes (w := wHalfFs) (q := 1 / 2) (by decide +kernel)
  push_cast at vh
  have hu : ulp L ≤ 2 ^ ((6 : ℤ) - 53) := ulp_le_of_lt
    (abs_pos.1 (lt_of_lt_of_le (by norm_num) h1)) (by norm_num) (by norm_num; linarith only [h2])
  rw [show (2 : ℝ) ^ ((6 : ℤ) - 53) = 1 / 2 ^ 47 by norm_num] at hu
  have y1 : 1 / 2 ^ 28 ≤ |val y| := by
    have := abs_sub_abs_le_abs_sub L (val y); rw [abs_sub_comm] at this
    linarith only [this, hy, hu, h1]
  have y2 : |val y| ≤ 61 := by
    have := abs_sub_abs_le_abs_sub (val y) L; linarith only [this, hy, hu, h2]
  have z0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 29 := by norm_num
  have em : ∀ z : ℝ, z * 2 ^ (-1 : ℤ) = z / 2 := fun z => by rw [zpow_neg_one, div_eq_mul_inv]
  have a2 : ∀ z : ℝ, |z / 2| = |z| / 2 := fun z => by rw [abs_div, abs_two]
  obtain ⟨fm, vm⟩ := mulM_spec m fy fh (by
    rw [vh, show val y * (1 / 2) = val y / 2 by ring, a2]
    exact le_trans (by linarith only [y2]) (by norm_num : (61 : ℝ) ≤ 2 ^ (1023 : ℤ)))
  have sc := roundAtM_mul_two_zpow m (v := val y) (-1) (z0.trans (by linarith only [y1]))
    (by rw [em, a2]; exact z0.trans (by linarith only [y1]))
  rw [em, em, roundAtM_of_onGrid m (onGrid_val fy)] at sc
  rw [vh, show val y * (1 / 2) = val y / 2 by ring, sc] at vm
  refine ⟨fm, ?_⟩
  have hu2 := ulp_mul_two_zpow (v := L / 2) 1 (by rw [a2]; exact z0.trans (by linarith only [h1])) (by
    rw [zpow_one, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact z0.trans (by linarith only [h1]))
  rw [zpow_one, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hu2
  rw [vm, show val y / 2 - L / 2 = (val y - L) / 2 by ring, a2]
  linarith only [hy, hu2]

end Mathri.Asinh
