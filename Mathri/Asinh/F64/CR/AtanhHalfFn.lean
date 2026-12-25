/-
The binary64 correctly rounded `atanh` with a fast path in base `e²` (`atanhHalfFn`), and its
correctness from that of its slow path (`atanhHalfFn_spec`): on `2^-26 ≤ |x| < 1`, the argument `X + T` of
`Mathri.Asinh.F64.CR.AtanhFastX` and `log(X + T)/2` of `Mathri.Asinh.F64.CR.AtanhHalfDD`, whose test decides
on the result itself; the program `g`, called as a cold function, where the test fails and elsewhere.
-/
module

public import Mathri.Asinh.F64.CR.AtanhFastXFn
public import Mathri.Asinh.F64.CR.AtanhHalfDD
public import Mathri.Asinh.F64.CR.AtanhHalfData

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The words of the kernel. -/
abbrev ahP : LFWords := Mathri.Asinh.F64.CR.AtanhHalfData.P

/-- `ahEnd` on `[a, d, lo, s, kf, w, …]`; `slow` sees `[e, l, w2, h, a, d, lo, s, kf, w, …]`. -/
def ahEndIR (P : LFWords) {Γ : List Ty} (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- h: [a, d, lo, s, kf, w, …]
  .note (.rem "log(X + T)/2 ~= h + l with h = s + w; the polynomial in w = v/2 gives the rest \
      of\nlog(1 + v)/2, and l also takes the rounding error of s + w and the term a") <|
  .let_ "h" (.add64 (v# 3) (v# 5))
  -- w2: [h, a, d, lo, s, kf, w, …]
  (.let_ "w2" (.mul64 (v# 6) (v# 6))
  -- l: [w2, h, a, d, lo, s, kf, w, …]
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 7) (.f64 (ahWord 7 P.p5)) (.f64 (ahWord 6 P.p4)))
          (.fma64 (v# 7) (.f64 (ahWord 5 P.p3)) (.f64 (ahWord 4 P.p2))))
        (.fma64 (v# 7) (.f64 (ahWord 3 P.p1)) (.f64 (ahWord 2 P.p0))))
      (.add64 (.add64 (.sub64 (v# 5) (v# 1)) (v# 7)) (v# 2)))
  -- e: [l, w2, h, a, d, lo, s, kf, w, …]
  (.note (.rem "Rounding test: e bounds the error of h + l; if h + (l - e) and h + (l + e) are \
      the\nsame binary64, h + l is the correctly rounded result, else take the slow path") <|
  .let_ "e" (.fma64 (v# 1) (.f64 (ahWord 2 P.cE)) (.mul64 (.ofBits64 (.and (.bits64 (v# 2))
      (.word 0x7fffffffffffffff#64))) (.f64 wP70)))
  -- [e, l, w2, h, a, d, lo, s, kf, w, …]
  (.ite (.expect (.ult (.word 0#64) (.xor (.bits64 (.add64 (v# 3) (.sub64 (v# 1) (v# 0))))
      (.bits64 (.add64 (v# 3) (.add64 (v# 1) (v# 0)))))) false)
    slow (.add64 (v# 3) (v# 1))))))

theorem ahEndIR_eval (P : LFWords) {Γ : List Ty} {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64} {y : Binary64} (a d lo s kf w : Binary64) (ρ : Env Γ)
    (pool : Nat → Binary32)
    (hs : ∀ e l w2 h, slow.evalP pool (.cons e (.cons l (.cons w2 (.cons h (.cons a (.cons d
      (.cons lo (.cons s (.cons kf (.cons w ρ)))))))))) = y) :
    (ahEndIR P slow).evalP pool (.cons a (.cons d (.cons lo (.cons s (.cons kf (.cons w ρ)))))) =
      ahEnd P w s a y := by
  simp only [ahEndIR, Exp.evalP, Env.get, hs, decide_eq_true_eq]
  rfl

/-- The context of the slow path: `[e, l, w2, h, a, d, lo, s, kf, w, iw, kk, u, ix, X, T, …]`. -/
abbrev AhCtx (Γ : List Ty) : List Ty := .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
  .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: .f64 :: Γ

/-- `ahDD` on `[X, T, …]`. -/
def ahDDIR (P : LFWords) {Γ : List Ty} (slow : Exp (AhCtx Γ) .f64) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- ix: [X, T, …]
  .note (.rem "Table reduction: X = 2^k*z, kk = k + 1023, iw indexes the tables, 1 + v = z*R") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, X, T, …]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, X, T, …]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, X, T, …]
  (.let_ "iw" (.shr (v# 1) 45)
  -- w: [iw, kk, u, ix, X, T, …]
  (.note (.rem "w = (z*R - 1)/2 exactly (z/2 is z with the exponent lowered by one)") <|
  .let_ "w" (.fma64 (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52))
    (.word 0x3ff0000000000000#64)))
      (l64TabIR P.R (v# 0)) (.f64 wMHalf64))
  -- kf: [w, iw, kk, u, ix, X, T, …]
  (.note (.rem "s + lo ~= (k*log 2 - log R)/2, from the tables of this index") <|
  .let_ "kf" (.cvt64 (v# 2))
  -- s: [kf, w, iw, kk, u, ix, X, T, …]
  (.let_ "s" (.fma64 (v# 0) (.f64 P.wCH) (l64TabIR P.Lh (v# 2)))
  -- lo: [s, kf, w, iw, kk, u, ix, X, T, …]
  (.let_ "lo" (.fma64 (v# 1) (.f64 P.wCL) (l64TabIR P.Ll (v# 3)))
  -- d: [lo, s, kf, w, iw, kk, u, ix, X, T, …]
  (.note (.rem "d ~= (T/X)*(1 + v)/2 without a division, so that log(X + T) = log X + d - d*v + \
      ...\nand a = lo + d - 2*w*d") <|
  .let_ "d" (.mul64 (v# 9) (.mul64 (.ofBits64 (.shl (.isub (.word 2046#64) (v# 5)) 52))
      (l64TabIR P.R (v# 4))))
  -- a: [d, lo, s, kf, w, iw, kk, u, ix, X, T, …]
  (.let_ "a" (.add64 (v# 1) (.fma64 (.neg64 (.add64 (v# 4) (v# 4))) (v# 0) (v# 0)))
    (ahEndIR P slow))))))))))

theorem ahDDIR_eval (P : LFWords) {Γ : List Ty} {slow : Exp (AhCtx Γ) .f64} {y : Binary64}
    (X T : Binary64) (ρ : Env Γ) (pool : Nat → Binary32)
    (hs : ∀ e l w2 h a d lo s kf w iw kk u ix, slow.evalP pool (.cons e (.cons l (.cons w2 (.cons h
      (.cons a (.cons d (.cons lo (.cons s (.cons kf (.cons w (.cons iw (.cons kk (.cons u (.cons ix
      (.cons X (.cons T ρ)))))))))))))))) = y) :
    (ahDDIR P slow).evalP pool (.cons X (.cons T ρ)) = ahDD P X T y := by
  simp only [ahDDIR, l64TabIR, Exp.evalP, Env.get]
  exact ahEndIR_eval P _ _ _ _ _ _ _ pool (fun e l w2 h => hs _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- The program, `g` its slow path, printed as the cold function `cold`. -/
def atanhHalfFn (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .ite (.expect atDomIR true)
    (.unpack (names := ["T", "X"]) atXIR (ahDDIR ahP (g.cold cold (v# 16))))
    (g.cold cold (v# 0))⟩

theorem atanhHalfFn_run (g : Fn1D) (cold name : String) (x : Binary64) :
    (atanhHalfFn g cold name).run x =
      if atDom x = true then ahDD ahP (atX x).1 (atX x).2 (g.run x) else g.run x := by
  have hd : atDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = atDom x := by
    simp only [atDomIR, Exp.evalP, Env.get]; rfl
  have hc := Fn1D.cold_eval g cold (v# 0) (.cons x .nil)
  have hk := ahDDIR_eval ahP (Γ := [.f64]) (slow := g.cold cold (v# 16)) (y := g.run x) (atX x).1 (atX x).2
    (.cons x .nil) (fun w => ExecFloat.Binary.ofNatBits w) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      rw [Fn1D.cold_eval]; simp only [Exp.evalP, Env.get])
  have hu : (Exp.unpack (names := ["T", "X"]) atXIR (ahDDIR ahP (g.cold cold (v# 16)))).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ahDD ahP (atX x).1 (atX x).2 (g.run x) := by
    simp only [Exp.evalP, atXIR_eval]; exact hk
  unfold atanhHalfFn Fn1D.run Exp.eval
  rw [Exp.evalP, Exp.evalP, hd, hc, hu]
  simp only [Exp.evalP, Env.get]
  rfl

/-! ## Its correctness -/

/-- The fast path, from its slow path. -/
private theorem ahFast_spec {x slow : Binary64} (hd : atDom x = true)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.artanh (val x))) :
    Fin64 (ahDD ahP (atX x).1 (atX x).2 slow) ∧
      val (ahDD ahP (atX x).1 (atX x).2 slow) = Model.roundAt fmt (Real.artanh (val x)) := by
  obtain ⟨hx, h26, h1⟩ := atDom_spec hd
  have h := atX_spec hx h26 h1
  have h1' : |val x| < 1 := by linarith only [h1]
  obtain ⟨x1, x2⟩ := abs_lt.1 h1'
  have hZ0 : 0 < (1 + val x) / (1 - val x) := div_pos (by linarith only [x1]) (by linarith only [x2])
  have hY := h26.trans (at_log_ge h1')
  have hR : Real.artanh (val x) = Real.log ((1 + val x) / (1 - val x)) / 2 := by
    rw [Real.artanh_eq_half_log ⟨x1.le, x2.le⟩]; ring
  have h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (atX x).1 := by
    have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -60)
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num] at h2
    exact h2.trans h.h0
  unfold ahDD ahEnd
  split_ifs with ht
  · exact hs
  · rw [hR]
    exact ahDD_spec F64.CR.AtanhHalfData.tab F64.CR.AtanhHalfData.poly F64.CR.AtanhHalfData.words h.fX h.fT h0
      (h.h1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) h.hT hY
      ((fsArg_log h hZ0).trans (by linarith only [hY])) ht

/-- **`atanh_cr` with its fast path in base `e²` is correctly rounded**, around a slow path that is. -/
theorem atanhHalfFn_spec {g : Fn1D} (hg : AtanhSpec64CR g.run) (cold name : String) :
    AtanhSpec64CR (atanhHalfFn g cold name).run := by
  have hr := atanhHalfFn_run g cold name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ atDom x = true → (atanhHalfFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : atDom x = true
    · rw [hr, ite_eq_left hd]; exact ahFast_spec hd (hs x hx h1)
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => hx ⟨(atDom_spec h).1, (atDom_spec h).2.2.trans (by norm_num)⟩)]
    exact e3 x hx
  · rw [off x (fun h => by
      have := (atDom_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

end Mathri.Asinh
