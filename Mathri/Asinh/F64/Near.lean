/-
The kernels of the fast paths of the binary64 `asinh_cr`, `acosh_cr` and `atanh_cr` without their
rounding test, as MathriIR around what a program does with `h` and `l` (`knFn`, `knInFn`): the fast paths
of `mathri_<f>_p0` and `mathri_<f>_in`.

* `lfNearIR`: `h + l ≈ log(X + T)` (`Mathri.Log.F64.CR.FastDD`), for `asinh` and `acosh`;
* `ahNearIR`: `h + l ≈ log(X + T)/2` (`Mathri.Asinh.F64.CR.AtanhHalfDD`), for `atanh`;
* `kendsIR`: the ends of the neighbour test on `h + l` (`Mathri.Log.F64.CR.FastNear`).

`fsKNear` and `ahKNear` say how near `h + l` is, on an argument `FsArg X T Z`.
-/
module

public import Mathri.Asinh.F64.CR.AtanhHalfFn
public import Mathri.Asinh.F64.CR.AcoshFastXFn
public import Mathri.Log.F64.CR.FastNear
public import Mathri.F64.NbrIR
public import Mathri.F64.Word
import Mathri.Asinh.F64.CR.Spec
import Mathri.Asinh.F64.Core
import Mathri.Asinh.F64.AcoshCore

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The data: those of the fast paths, with a width a little below theirs -/

/-- `asinh`'s and `acosh`'s: `cE = 117/16`. -/
def knP : LFWords := { fsP with cE := 0x3ccd400000000000 }
/-- `atanh`'s: `cE = 117/32`. -/
def ahnP : LFWords := { ahP with cE := 0x3cbd400000000000 }

/-! ## The programs -/

/-- What follows the kernel sees `[l, v2, h, a, d, lo, s, kf, v, iw, kk, u, ix, X, T, …]`. -/
abbrev KnCtx (Γ : List Ty) : List Ty := .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
  .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: .f64 :: Γ

/-- The kernel `log(X + T)`, on `[X, T, …]`. -/
def lfNearIR (P : LFWords) {Γ : List Ty} {t : Ty} (body : Exp (KnCtx Γ) t) : Exp (.f64 :: .f64 :: Γ) t :=
  lfFrontIR P
    -- d: [lo, s, kf, v, iw, kk, u, ix, X, T, …]
    (.let_ "d" (.mul64 (v# 9) (.mul64 (.ofBits64 (.shl (.isub (.word 2047#64) (v# 5)) 52))
      (l64TabIR P.R (v# 4))))
    -- a: [d, lo, s, kf, v, …]
    (.note (.rem "log(X + T) ~= h + l: h = s + v, l = v2*Q(v) + the rounding error of h + a") <|
    .let_ "a" (.add64 (v# 1) (.fma64 (.neg64 (v# 4)) (v# 0) (v# 0)))
    -- h: [a, d, lo, s, kf, v, …]
    (.let_ "h" (.add64 (v# 3) (v# 5))
    -- v2: [h, a, d, lo, s, kf, v, …]
    (.let_ "v2" (.mul64 (v# 6) (v# 6))
    -- l: [v2, h, a, d, lo, s, kf, v, …]
    (.let_ "l" (.fma64 (v# 0)
        (.fma64 (v# 0)
          (.fma64 (v# 0) (.fma64 (v# 7) (.f64 P.p5) (.f64 P.p4)) (.fma64 (v# 7) (.f64 P.p3) (.f64 P.p2)))
          (.fma64 (v# 7) (.f64 P.p1) (.f64 P.p0)))
        (.add64 (.add64 (.sub64 (v# 5) (v# 1)) (v# 7)) (v# 2)))
      body)))))

theorem lfNearIR_eval (P : LFWords) {Γ : List Ty} {t : Ty} (body : Exp (KnCtx Γ) t) (X T : Binary64)
    (ρ : Env Γ) (pool : Nat → Binary32) :
    ∃ a d lo s kf v iw kk u ix, (lfNearIR P body).evalP pool (.cons X (.cons T ρ)) =
      body.evalP pool (.cons (lfDDl P X T) (.cons (lfV P X * lfV P X) (.cons (lfH P X) (.cons a (.cons d
        (.cons lo (.cons s (.cons kf (.cons v (.cons iw (.cons kk (.cons u (.cons ix (.cons X
        (.cons T ρ))))))))))))))) := by
  refine ⟨lfDA P X T, lfD P X T, lfLo P X, lfS P X, cvt64F (lfK X), lfV P X, lfI X, lfK X,
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X), ?_⟩
  unfold lfNearIR
  rw [lfFrontIR_eval]
  simp only [l64TabIR, Exp.evalP, Env.get]
  rfl

/-- The kernel `log(X + T)/2`, on `[X, T, …]`. -/
def ahNearIR (P : LFWords) {Γ : List Ty} {t : Ty} (body : Exp (KnCtx Γ) t) : Exp (.f64 :: .f64 :: Γ) t :=
  -- ix: [X, T, …]
  .note (.rem "log(X + T)/2 ~= h + l: X = 2^k*z, w = (z*R[iw] - 1)/2, small, d = T/(2X),") <|
  .note (.rem "h = s + w, l = w2*Q(w) + the rounding error of h + a") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, X, T, …]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, X, T, …]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, X, T, …]
  (.let_ "iw" (.shr (v# 1) 45)
  -- w: [iw, kk, u, ix, X, T, …]
  (.let_ "w" (.fma64 (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x3ff0000000000000#64)))
      (l64TabIR P.R (v# 0)) (.f64 wMHalf64))
  -- kf: [w, iw, kk, u, ix, X, T, …]
  (.let_ "kf" (.cvt64 (v# 2))
  -- s: [kf, w, iw, kk, u, ix, X, T, …]
  (.let_ "s" (.fma64 (v# 0) (.f64 P.wCH) (l64TabIR P.Lh (v# 2)))
  -- lo: [s, kf, w, iw, kk, u, ix, X, T, …]
  (.let_ "lo" (.fma64 (v# 1) (.f64 P.wCL) (l64TabIR P.Ll (v# 3)))
  -- d: [lo, s, kf, w, iw, kk, u, ix, X, T, …]
  (.let_ "d" (.mul64 (v# 9) (.mul64 (.ofBits64 (.shl (.isub (.word 2046#64) (v# 5)) 52))
      (l64TabIR P.R (v# 4))))
  -- a: [d, lo, s, kf, w, …]
  (.let_ "a" (.add64 (v# 1) (.fma64 (.neg64 (.add64 (v# 4) (v# 4))) (v# 0) (v# 0)))
  -- h: [a, d, lo, s, kf, w, …]
  (.let_ "h" (.add64 (v# 3) (v# 5))
  -- w2: [h, a, d, lo, s, kf, w, …]
  (.let_ "w2" (.mul64 (v# 6) (v# 6))
  -- l: [w2, h, a, d, lo, s, kf, w, …]
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 7) (.f64 (ahWord 7 P.p5)) (.f64 (ahWord 6 P.p4)))
          (.fma64 (v# 7) (.f64 (ahWord 5 P.p3)) (.f64 (ahWord 4 P.p2))))
        (.fma64 (v# 7) (.f64 (ahWord 3 P.p1)) (.f64 (ahWord 2 P.p0))))
      (.add64 (.add64 (.sub64 (v# 5) (v# 1)) (v# 7)) (v# 2)))
    body))))))))))))

theorem ahNearIR_eval (P : LFWords) {Γ : List Ty} {t : Ty} (body : Exp (KnCtx Γ) t) (X T : Binary64)
    (ρ : Env Γ) (pool : Nat → Binary32) :
    ∃ a d lo s kf v iw kk u ix, (ahNearIR P body).evalP pool (.cons X (.cons T ρ)) =
      body.evalP pool (.cons (ahT P X T) (.cons (ahW P X * ahW P X) (.cons (ahH P X) (.cons a (.cons d
        (.cons lo (.cons s (.cons kf (.cons v (.cons iw (.cons kk (.cons u (.cons ix (.cons X
        (.cons T ρ))))))))))))))) := by
  refine ⟨ahA P X T, ahD P X T, lfLo P X, lfS P X, cvt64F (lfK X), ahW P X, lfI X, lfK X,
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X), ?_⟩
  simp only [ahNearIR, l64TabIR, Exp.evalP, Env.get]
  rfl

/-- The width `e`, from `v2` and `h`, `cE` its word. -/
def kwIR {Γ : List Ty} (cE : Nat) (v2 h : Exp Γ .f64) : Exp Γ .f64 :=
  .fma64 v2 (.f64 cE) (.mul64 (.ofBits64 (.and (.bits64 h) (.word 0x7fffffffffffffff#64))) (.f64 wP70))

/-- The ends of `h + l` on `[l, h, e, …]`, `slow` in the context `[hi, lo, w, l, h, e, …]`. -/
def kendsIR {Γ : List Ty}
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- w: [l, h, e, …]
  .note (.rem "\nthe neighbour test: w is half a unit of h less e; lo and hi are the ends if they are") <|
  .note (.rem "neighbours, else the slow path gives them") <|
  .let_ "w" (.sub64 (nbrHalfIR wNbrK (v# 1)) (v# 2))
  -- lo: [w, l, h, e, …]
  (.let_ "lo" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  -- hi: [lo, w, l, h, e, …]
  (.let_ "hi" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    (nbrEndSIR slow)))

theorem kendsIR_eval {Γ : List Ty}
    {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])}
    (h l e : Binary64) (ρ : Env Γ) {z : Binary64 × Binary64}
    (hz : ∀ a b c, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons l (.cons h (.cons e ρ)))))) = (z.1, z.2, ())) :
    (kendsIR slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons h (.cons e ρ))) =
      ((nbrSelS (kends h l e) z).1, (nbrSelS (kends h l e) z).2, ()) := by
  unfold kendsIR
  simp only [Exp.evalP]
  exact nbrEndSIR_eval _ _ _ (hz _ _ _)

/-- A program: `ker` on the argument `(T, X)` of `x` where the test `dom` holds, `slow` elsewhere. -/
def knIR {t : Ty} (dom : Exp [.f64] .bool) (arg : Exp [.f64] (.tup [.f64, .f64]))
    (ker : Exp [.f64, .f64, .f64] t) (slow : Exp [.f64] t) : Exp [.f64] t :=
  .ite (.expect dom true) (.unpack (names := ["T", "X"]) arg ker) slow

theorem knIR_eval {t : Ty} {dom : Exp [.f64] .bool} {arg : Exp [.f64] (.tup [.f64, .f64])}
    {ker : Exp [.f64, .f64, .f64] t} {slow : Exp [.f64] t} {D : Bool} {X T x : Binary64}
    {pool : Nat → Binary32} (hd : dom.evalP pool (.cons x .nil) = D)
    (ha : arg.evalP pool (.cons x .nil) = (T, X, ())) :
    (knIR dom arg ker slow).evalP pool (.cons x .nil) =
      if D = true then ker.evalP pool (.cons X (.cons T (.cons x .nil))) else
        slow.evalP pool (.cons x .nil) := by
  simp only [knIR, Exp.evalP, hd, ha]
  rfl

/-- `r` with the sign of `x`. -/
def knSgnIR {Γ : List Ty} (r x : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 r) (.and (.bits64 x) (.word 0x8000000000000000#64)))

/-! ## How near -/

private theorem kn_poly : LFPoly knP (lfG 1) (13 / 4 : ℚ) (500001 / 1000000 : ℚ) (1363 / 1000 : ℚ) (117 / 16 : ℚ)
    (-4503599627370497 / 9007199254740992 : ℚ) (6004799503160669 / 18014398509481984 : ℚ)
    (-2251799813025789 / 9007199254740992 : ℚ) (7205759400011231 / 36028797018963968 : ℚ)
    (-6005019679222969 / 36028797018963968 : ℚ) (321700100279141 / 2251799813685248 : ℚ) where
  dec := by decide +kernel
  bnd := by decide +kernel
  poly := Mathri.Log.F64.CR.FastDDData.poly3.poly

private theorem ahn_poly : LFPoly ahnP (lfG 2) (13 / 8) (250001 / 1000000 : ℚ) ((1363 / 1000 : ℚ) / 2) (117 / 32 : ℚ)
    (-4503599627370497 / 18014398509481984 : ℚ) (6004799503160669 / 36028797018963968 : ℚ)
    (-2251799813025789 / 18014398509481984 : ℚ) (7205759400011231 / 72057594037927936 : ℚ)
    (-6005019679222969 / 72057594037927936 : ℚ) (321700100279141 / 4503599627370496 : ℚ) where
  dec := by decide +kernel
  bnd := by decide +kernel
  poly := F64.CR.AtanhHalfData.poly.poly

private theorem ahn_words : AtanhHalfWords ahnP (117 / 32 : ℚ)
    (-4503599627370497 / 18014398509481984 : ℚ) (6004799503160669 / 36028797018963968 : ℚ)
    (-2251799813025789 / 18014398509481984 : ℚ) (7205759400011231 / 72057594037927936 : ℚ)
    (-6005019679222969 / 72057594037927936 : ℚ) (321700100279141 / 4503599627370496 : ℚ) := by
  decide +kernel

private theorem arg_lo {X T : Binary64} {Z : ℝ} (h : FsArg X T Z) : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X := by
  have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -60)
  rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num] at h2
  exact h2.trans h.h0

/-- **The kernel `log(X + T)`** on an argument. -/
theorem fsKNear {X T : Binary64} {Z : ℝ} (h : FsArg X T Z) (hZ0 : 0 < Z)
    (hY : 1 / 2 ^ 27 ≤ |Real.log Z|) : KNear (lfH knP X) (lfDDl knP X T) (lfW knP X) (Real.log Z) := by
  obtain ⟨k, w, m⟩ := lfDD_near (P := knP)
    ⟨Mathri.Log.F64.CR.FastDDData.tab3.hL, Mathri.Log.F64.CR.FastDDData.tab3.dec,
      Mathri.Log.F64.CR.FastDDData.tab3.base, Mathri.Log.F64.CR.FastDDData.tab3.tab⟩ kn_poly le_rfl h.fX h.fT
    (arg_lo h) h.h1 (by have := h.hT; push_cast; exact this) hY
    ((fsArg_log h hZ0).trans (by linarith only [hY]))
  refine k.knear m ?_ ?_ <;> push_cast <;> linarith only [w, m]

/-- **The kernel `log(X + T)/2`** on an argument. -/
theorem ahKNear {X T : Binary64} {Z : ℝ} (h : FsArgS X T Z) (hZ0 : 0 < Z)
    (hY : 1 / 2 ^ 26 ≤ |Real.log Z|) :
    KNear (ahH ahnP X) (ahT ahnP X T) (ahEE ahnP X) (Real.log Z / 2) := by
  obtain ⟨k, w, m⟩ := ahDD_near (P := ahnP)
    ⟨F64.CR.AtanhHalfData.tab.hL, F64.CR.AtanhHalfData.tab.dec,
      F64.CR.AtanhHalfData.tab.base, F64.CR.AtanhHalfData.tab.tab⟩ ahn_poly ahn_words h.fX h.fT
    (arg_lo h.toFsArg) h.h2 h.hT hY ((fsArg_log h.toFsArg hZ0).trans (by linarith only [hY]))
  refine k.knear m ?_ ?_ <;> push_cast <;> linarith only [w, m]

theorem not_fin_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) : ¬ Fin64 x := fun h =>
  Bool.false_ne_true ((Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx).symm.trans h)

/-- The kernel of an odd function at `|x|`, with the sign of `x`. -/
theorem knear_odd {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x h l e : Binary64} (hx : Fin64 x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (k : KNear h l e (g |val x|)) :
    KNear (a64Sgn h x) (a64Sgn l x) e (g (val x)) := by
  rw [(sp64_abs hx hn).2.2.2] at k
  rw [sp64_sgn, sp64_sgn, sp64_val_sign hx hn]
  split_ifs
  · rw [one_mul]; exact k
  · rw [neg_one_mul, hodd]; exact k.neg

/-- `asinh`'s kernel. -/
theorem asinh_knear {x : Binary64} (hd : asDom x = true) :
    KNear (lfH knP (asX (asAbs x)).1) (lfDDl knP (asX (asAbs x)).1 (asX (asAbs x)).2)
      (lfW knP (asX (asAbs x)).1) (Real.arsinh |val x|) := by
  obtain ⟨hx, -, h26, hbig⟩ := asDom_spec hd
  obtain ⟨fa, va⟩ := lfAbs_spec hx
  replace va : val (asAbs x) = |val x| := va
  replace fa : Fin64 (asAbs x) := fa
  rw [← va] at h26 hbig ⊢
  have hZ : Real.log (val (asAbs x) + √(1 + val (asAbs x) * val (asAbs x))) =
      Real.arsinh (val (asAbs x)) := by rw [Real.arsinh, sq]
  rw [← hZ]
  refine fsKNear (asX_spec fa h26 hbig) ?_ (by rw [hZ]; exact (arsinh_ge h26).trans (le_abs_self _))
  have := Real.sqrt_nonneg (1 + val (asAbs x) * val (asAbs x)); linarith only [this, h26]

/-- `acosh`'s kernel. -/
theorem acosh_knear {x : Binary64} (hd : acDom x = true) :
    KNear (lfH knP (acX x).1) (lfDDl knP (acX x).1 (acX x).2) (lfW knP (acX x).1)
      (Real.arcosh (val x)) := by
  obtain ⟨hx, h1, hbig⟩ := acDom_spec hd
  have hZ : Real.log (val x + √(val x * val x - 1)) = Real.arcosh (val x) := by
    rw [Real.arcosh, sq]
  have hY := arcosh_ge h1
  rw [← hZ]
  refine fsKNear (acX_spec hx h1 hbig) ?_ (by
    rw [hZ]; exact le_trans (by linarith only [hY]) (le_abs_self _))
  have := Real.sqrt_nonneg (val x * val x - 1); linarith only [this, h1]

/-- `atanh`'s kernel. -/
theorem atanh_knear {x : Binary64} (hd : atDom x = true) :
    KNear (ahH ahnP (atX x).1) (ahT ahnP (atX x).1 (atX x).2) (ahEE ahnP (atX x).1)
      (Real.artanh (val x)) := by
  obtain ⟨hx, h26, h1⟩ := atDom_spec hd
  have h1' : |val x| < 1 := by linarith only [h1]
  obtain ⟨x1, x2⟩ := abs_lt.1 h1'
  rw [show Real.artanh (val x) = Real.log ((1 + val x) / (1 - val x)) / 2 by
    rw [Real.artanh_eq_half_log ⟨x1.le, x2.le⟩]; ring]
  exact ahKNear (atX_spec hx h26 h1) (div_pos (by linarith only [x1]) (by linarith only [x2]))
    (h26.trans (at_log_ge h1'))

end Mathri.Asinh
