/-
The kernels of the fast paths of the binary64 `asinh`, `acosh` and `atanh` without FMA: `log1p`'s front and
end on `X + T` in base `e` (`Mathri.Log1p.lnFrontIR`, `lnHLIR`) around the correction `nkD1`, on the arguments
of `Mathri.Asinh.F64.NoFma.Arg`, as MathriIR around what a program does with `h + l` and its width (`nkIR`):

* `h` and `l` near the function of `|x|`, twice that for `atanh`; `e = v2·cE + |h|·2^-69`.
* `nkFinIR` gives a result the sign of `x` for the odd functions and halves it for `atanh`.

`asnh_near`, `acnh_near` and `atnh_near` say how near `h + l` is; `asnh_knear` and `atnh_knear` the same for
`h`, `l` and `e` through `nkFin`, as the neighbour test takes them.
-/
module

public import Mathri.Asinh.F64.NoFma.Arg
public import Mathri.Asinh.F64.NoFma.D1
public import Mathri.Asinh.F64.Near
public import Mathri.Asinh.F64.Tiny
public import Mathri.Log1p.F64.NoFma.Fn
import Mathri.Asinh.F64.AcoshCore
import Mathri.Asinh.F64.Core
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log.LFN (lfHLN)

set_option exponentiation.threshold 2000

/-! ## The arguments -/

/-- `[r, n, …]` to `(T, X)`: `fsEndN` of `b`, `s`. -/
def fsEndNIR {Γ : List Ty} (b s : Exp (.f64 :: .f64 :: Γ) .f64) (b' s' : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- X: [r, n, …]
  .note (.rem "X + T: X the sum, T its rounding error and the correction n/(2r) of the root r") <|
  .let_ "X" (.add64 b s)
    (.tcons (.add64 (.sub64 s' (.sub64 (v# 0) b')) (.div64 (v# 2) (.add64 (v# 1) (v# 1)))) (.tcons (v# 0) .tnil))

/-- `(n, r)` of `asinh`, on `[a, …]`. -/
def asnRNIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.expect (.lt64 (v# 0) (.f64 wP25)) true)
    -- a2h: [a, …]
    (.note (.rem "asinh, a < 2^25: r = sqrt(sh) with sh + sl = 1 + a2h; the residue n of r^2 against") <|
    .note (.rem "1 + a^2 by Dekker's products") <|
    .let_ "a2h" (.mul64 (v# 0) (v# 0))
    -- bg: [a2h, a, …];  sm: [bg, a2h, a, …]
    (.let_ "bg" (.ite (.lt64 (v# 0) (.f64 wOne64)) (.f64 wOne64) (v# 0))
    (.let_ "sm" (.ite (.lt64 (v# 1) (.f64 wOne64)) (v# 1) (.f64 wOne64))
    -- sh: [sm, bg, a2h, a, …];  r: [sh, sm, bg, a2h, a, …]
    (.let_ "sh" (.add64 (v# 1) (v# 0))
    (.let_ "r" (.sqrt64 (v# 0))
    -- [r, sh, sm, bg, a2h, a, …]
    (.tcons (.add64 (resNIR true (v# 0) (v# 0) (v# 1))
        (.add64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3))) (fmsNIR true (v# 5) (v# 5) (v# 4))))
      (.tcons (v# 0) .tnil)))))))
    (.tcons (.ite (.lt64 (v# 0) (.f64 wP50)) (.f64 wOne64) (.f64 wZero64)) (.tcons (v# 0) .tnil))

/-- `(T, X)` of `asinh`, on `[a, …]`. -/
def asnXIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["n", "r"]) asnRNIR (fsEndNIR (v# 0) (v# 2) (v# 1) (v# 3))

/-- `(n, r)` of `acosh`, on `[x, …]`. -/
def acnRNIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.expect (.lt64 (v# 0) (.f64 wP25)) true)
    -- u: [x, …];  a2h: [u, x, …];  w: [a2h, u, x, …]
    (.note (.rem "acosh, x < 2^25: with u = x - 1, r = sqrt(sh) with sh + sl = a2h + 2u; the residue n") <|
    .note (.rem "of r^2 against x^2 - 1 = u^2 + 2u by Dekker's products") <|
    .let_ "u" (.sub64 (v# 0) (.f64 wOne64))
    (.let_ "a2h" (.mul64 (v# 0) (v# 0))
    (.let_ "w" (.add64 (v# 1) (v# 1))
    -- bg: [w, a2h, u, x, …];  sm: [bg, w, a2h, u, x, …]
    (.let_ "bg" (.ite (.lt64 (v# 1) (v# 0)) (v# 0) (v# 1))
    (.let_ "sm" (.ite (.lt64 (v# 2) (v# 1)) (v# 2) (v# 1))
    -- sh: [sm, bg, w, a2h, u, x, …];  r: [sh, sm, bg, w, a2h, u, x, …]
    (.let_ "sh" (.add64 (v# 1) (v# 0))
    (.let_ "r" (.sqrt64 (v# 0))
    -- [r, sh, sm, bg, w, a2h, u, x, …]
    (.tcons (.add64 (resNIR true (v# 0) (v# 0) (v# 1))
        (.add64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3))) (fmsNIR true (v# 6) (v# 6) (v# 5))))
      (.tcons (v# 0) .tnil)))))))))
    (.tcons (.ite (.lt64 (v# 0) (.f64 wP50)) (.f64 wMOne64) (.f64 wZero64)) (.tcons (v# 0) .tnil))

/-- `(T, X)` of `acosh`, on `[x, …]`. -/
def acnXIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["n", "r"]) acnRNIR (fsEndNIR (v# 2) (v# 0) (v# 3) (v# 1))

/-- `(T, X)` of `atanh`, on `[a, …]`. -/
def atnXIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["ql", "q"]) (atanhTIR true) (.tcons (v# 1) (.tcons (v# 0) .tnil))

theorem asnXIR_eval {Γ : List Ty} (a : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    asnXIR.evalP pool (.cons a ρ) = ((asnX a).2, (asnX a).1, ()) := by
  have e : asnRNIR.evalP pool (.cons a ρ) = ((asnRN a).2, (asnRN a).1, ()) := by
    unfold asnRNIR asnRN sumOne
    by_cases h : a < d64 wP25
    · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, fmsNIR_eval, resNIR_eval]
    · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]
  change (fsEndNIR _ _ _ _).evalP pool
    (Env.pushT (asnRNIR.evalP pool (Env.cons (t := .f64) a ρ)) (Env.cons (t := .f64) a ρ)) = _
  rw [e]
  rfl

theorem acnXIR_eval {Γ : List Ty} (x : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    acnXIR.evalP pool (.cons x ρ) = ((acnX x).2, (acnX x).1, ()) := by
  have e : acnRNIR.evalP pool (.cons x ρ) = ((acnRN x).2, (acnRN x).1, ()) := by
    unfold acnRNIR acnRN sumTwo
    by_cases h : x < d64 wP25
    · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, fmsNIR_eval, resNIR_eval]
    · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]
  change (fsEndNIR _ _ _ _).evalP pool
    (Env.pushT (acnRNIR.evalP pool (Env.cons (t := .f64) x ρ)) (Env.cons (t := .f64) x ρ)) = _
  rw [e]
  rfl

theorem atnXIR_eval {Γ : List Ty} (a : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    atnXIR.evalP pool (.cons a ρ) = ((atnX a).2, (atnX a).1, ()) := by
  change Exp.evalP pool _
    (Env.pushT ((atanhTIR true).evalP pool (Env.cons (t := .f64) a ρ)) (Env.cons (t := .f64) a ρ)) = _
  rw [atanhTIR_eval]
  rfl

/-- `|x|`, and `1` for `|x| < 2^-26`, where Dekker's products would be subnormal. -/
def absOneIR : Exp [.f64] .f64 :=
  .ofBits64 (.ite (.expect (tinyIR wT26) false) (.word 0x3ff0000000000000#64)
    (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))

/-- What `absOneIR` computes. -/
def absOne (x : Binary64) : Binary64 :=
  if ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT26.toNat then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
  else asAbs x

theorem absOneIR_eval (x : Binary64) :
    absOneIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = absOne x := by
  unfold absOneIR absOne
  rw [Exp.evalP, expect_evalP (tinyIR_eval wT26 x)]
  by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT26.toNat
  · rw [ite_eq_left (by simpa using h), ite_eq_left h]; rfl
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]; rfl

/-! ## The kernel -/

/-- The data: `asinh_cr`'s with the width of `κ = 1/50` for `nkD1`: `cE = 37/8`. -/
def nkP : LFWords := { fsP with cE := 0x3cc2800000000000 }

/-- `h` and `l`. -/
def nkHL (X T : Binary64) : Binary64 × Binary64 :=
  lfHLN nkP (lpnV nkP X) (lpnS nkP X) (lpnV nkP X) (lpnLo nkP X + nkD1 (lpnV nkP X) (lfD nkP X T))

/-- `e`. -/
def nkE (X T : Binary64) : Binary64 :=
  lpnV nkP X * lpnV nkP X * d64 nkP.cE + lfAbs (nkHL X T).1 * d64 wP69

/-- `z`, halved for `half`, with the sign of `x` for `sg`. -/
def nkFin (sg half : Bool) (z x : Binary64) : Binary64 :=
  let y := if half then z * d64 wHalfFs else z
  if sg then a64Sgn y x else y

/-- `z` as `nkFin` leaves it. -/
def nkFinIR (sg half : Bool) {Γ : List Ty} (z x : Exp Γ .f64) : Exp Γ .f64 :=
  let y := if half then .mul64 z (.f64 wHalfFs) else z
  if sg then knSgnIR y x else y

theorem nkFinIR_eval (sg half : Bool) {Γ : List Ty} (z x : Exp Γ .f64) (ρ : Env Γ) (pool : Nat → Binary32) :
    (nkFinIR sg half z x).evalP pool ρ = nkFin sg half (z.evalP pool ρ) (x.evalP pool ρ) := by
  cases sg <;> cases half <;> rfl

/-- What follows sees `[l, h, e, l0, v2, h0, …, X, T, x]`. -/
abbrev NkCtx : List Ty := .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: LnCtx [.f64]

/-- The end's words, `e`, then `h` and `l`, each through `nkFinIR`, bound around `body`. -/
def nkTailIR (sg half : Bool) {t : Ty} (body : Exp NkCtx t) : Exp (.f64 :: .f64 :: .f64 :: LnCtx [.f64]) t :=
  -- e: [l0, v2, h0, a, t, s, v, d1, v2, d, lo, s, kf, v, zh, z, r, zw, iw, kk, u, ix, X, T, x]
  .note (.rem "\ne = v2*cE + |h|*2^-69: h + l is within e of the logarithm, with room for l +- e") <|
  .let_ "e" (nkFinIR false half (.add64 (.mul64 (v# 1) (.f64 nkP.cE))
      (.mul64 (.ofBits64 (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))) (.f64 wP69))) (v# 24))
  -- h: [e, l0, v2, h0, …]
  (.let_ "h" (nkFinIR sg half (v# 3) (v# 25))
  -- l: [h, e, l0, …]
  (.let_ "l" (nkFinIR sg half (v# 2) (v# 26)) body))

/-- The kernel's middle: `d1`, and the rest `lo + d1`. -/
def nkMidIR {t : Ty} (body : Exp (LnCtx [.f64]) t) : Exp (LnFront [.f64]) t :=
  -- v2: [d, lo, s, kf, v, …];  d1: [v2, d, lo, s, kf, v, …]
  .note (.rem "d1 = d*((1 - v) + v^2) ~ T/X: the part of T joins the low part lo in a") <|
  .let_ "v2" (.mul64 (v# 4) (v# 4))
  (.let_ "d1" (.mul64 (v# 1) (.add64 (.sub64 (.f64 wOne64) (v# 5)) (v# 0)))
  -- v, s, t: [d1, v2, d, lo, s, kf, v, …];  a: [t, s, v, d1, v2, d, lo, …]
  (.let_ "v" (v# 6) (.let_ "s" (v# 5) (.let_ "t" (v# 1)
  (.let_ "a" (.add64 (v# 6) (v# 3)) body)))))

/-- The kernel on `[X, T, x]`, its results bound around `body`. -/
def nkIR (sg half : Bool) {t : Ty} (body : Exp NkCtx t) : Exp [.f64, .f64, .f64] t :=
  lnFrontIR nkP (nkMidIR (lnHLIR nkP (nkTailIR sg half body)))

/-- The last three of the kernel's results. -/
def nkH (sg half : Bool) (X T x : Binary64) : Binary64 := nkFin sg half (nkHL X T).1 x
@[inherit_doc nkH]
def nkL (sg half : Bool) (X T x : Binary64) : Binary64 := nkFin sg half (nkHL X T).2 x
@[inherit_doc nkH]
def nkEE (half : Bool) (X T x : Binary64) : Binary64 := nkFin false half (nkE X T) x

private theorem nkTailIR_eval (sg half : Bool) {t : Ty} (body : Exp NkCtx t) (l v2 h x : Binary64)
    (ρ : Env (LnCtx [.f64])) (pool : Nat → Binary32)
    (hx : (v# 24 : Exp (.f64 :: .f64 :: .f64 :: LnCtx [.f64]) .f64).evalP pool (.cons l (.cons v2 (.cons h ρ))) = x) :
    (nkTailIR sg half body).evalP pool (.cons l (.cons v2 (.cons h ρ))) =
      body.evalP pool (.cons (nkFin sg half l x) (.cons (nkFin sg half h x)
        (.cons (nkFin false half (v2 * d64 nkP.cE + lfAbs h * d64 wP69) x)
          (.cons l (.cons v2 (.cons h ρ)))))) := by
  subst hx
  unfold nkTailIR
  rw [note_evalP, let_evalP (nkFinIR_eval _ _ _ _ _ _), let_evalP (nkFinIR_eval _ _ _ _ _ _),
    let_evalP (nkFinIR_eval _ _ _ _ _ _)]
  rfl

private theorem nkMidIR_eval {t : Ty} (body : Exp (LnCtx [.f64]) t) (d lo s kf v : Binary64)
    (ρ : Env (.f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: .f64 :: [.f64]))
    (pool : Nat → Binary32) :
    (nkMidIR body).evalP pool (.cons d (.cons lo (.cons s (.cons kf (.cons v ρ))))) =
      body.evalP pool (.cons (lo + nkD1 v d) (.cons v (.cons s (.cons v (.cons (nkD1 v d) (.cons (v * v)
        (.cons d (.cons lo (.cons s (.cons kf (.cons v ρ))))))))))) := by
  simp only [nkMidIR, Exp.evalP, Env.get]
  rfl

/-- The kernel's results `l`, `h` and `e` on top, `x` below. -/
theorem nkIR_eval (sg half : Bool) {t : Ty} (body : Exp NkCtx t) (X T x : Binary64) (pool : Nat → Binary32) :
    ∃ ρ : Env (.f64 :: .f64 :: .f64 :: LnCtx [.f64]),
      (nkIR sg half body).evalP pool (.cons X (.cons T (.cons x .nil))) =
        body.evalP pool (.cons (nkL sg half X T x) (.cons (nkH sg half X T x) (.cons (nkEE half X T x) ρ))) ∧
      (v# 24 : Exp (.f64 :: .f64 :: .f64 :: LnCtx [.f64]) .f64).evalP pool ρ = x := by
  unfold nkIR
  rw [lnFrontIR_eval, nkMidIR_eval, lnHLIR_eval]
  exact ⟨_, nkTailIR_eval sg half body _ _ _ x _ pool rfl, rfl⟩

/-! ## How near -/

private theorem nk_poly : LFPoly nkP (lfG 1) (1 / 50 : ℚ) (500001 / 1000000 : ℚ) (1363 / 1000 : ℚ) (37 / 8 : ℚ)
    (-4503599627370497 / 9007199254740992 : ℚ) (6004799503160669 / 18014398509481984 : ℚ)
    (-2251799813025789 / 9007199254740992 : ℚ) (7205759400011231 / 36028797018963968 : ℚ)
    (-6005019679222969 / 36028797018963968 : ℚ) (321700100279141 / 2251799813685248 : ℚ) where
  dec := by decide +kernel
  bnd := by decide +kernel
  poly := Mathri.Log.F64.CR.FastDDData.poly3.poly

/-- `KNear` with some room, so that its halves are near the half. -/
structure NkNear (h l e : Binary64) (Y : ℝ) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  fe : Fin64 e
  h0 : 1 / 2 ^ 50 ≤ |val h|
  h1 : |val h| ≤ 1102
  hl : |val l| ≤ |val h| / 65
  e0 : 0 ≤ val e
  he : val e ≤ 1240 / 10000 / 2 ^ 53 * |val h|
  near : |val h + val l - Y| + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 190 ≤ val e

theorem NkNear.toK {h l e : Binary64} {Y : ℝ} (k : NkNear h l e Y) : KNear h l e Y :=
  ⟨k.fh, k.fl, k.fe, by linarith only [k.h0], k.h1, by linarith only [k.hl, abs_nonneg (val h)], k.e0,
    by linarith only [k.he, abs_nonneg (val h)], by linarith only [k.near]⟩

private theorem half_val {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 2 ^ 13) :
    Fin64 (x * d64 wHalfFs) ∧ |val (x * d64 wHalfFs) - val x / 2| ≤ 1 / 2 ^ 199 := by
  obtain ⟨f5, v5⟩ := of_decodes (w := wHalfFs) (q := 1 / 2) (by decide +kernel)
  push_cast at v5
  obtain ⟨f, v⟩ := mul_ok fx f5 (by
    rw [show val (d64 wHalfFs) = 1 / 2 from v5, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hx])
  rw [show val (d64 wHalfFs) = 1 / 2 from v5] at v
  refine ⟨f, ?_⟩
  rw [v, show val x * (1 / 2) = val x / 2 by ring]
  obtain ⟨m, e, hm, hmb, he⟩ := onGrid_val fx
  by_cases hc : -1073 ≤ e
  · have : OnGrid (val x / 2) := by
      refine ⟨m, e - 1, ?_, hmb, by omega⟩
      rw [hm, zpow_sub_one₀ (by norm_num)]; ring
    rw [roundAt_of_onGrid this, sub_self, abs_zero]; positivity
  · have he' : e = -1074 := by omega
    have h1 : |val x| ≤ 1 / 2 ^ 200 := by
      have h2 : |(m : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hmb.le
      rw [hm, he', abs_mul, abs_of_pos (two_zpow_pos _)]
      refine (mul_le_mul_of_nonneg_right h2 (two_zpow_pos _).le).trans ?_
      norm_num
    have h3 := rn_err (val x / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
    linarith only [h3, h1]

/-- **Halves.** -/
theorem NkNear.half {h l e : Binary64} {Y : ℝ} (k : NkNear h l e Y) :
    KNear (h * d64 wHalfFs) (l * d64 wHalfFs) (e * d64 wHalfFs) (Y / 2) := by
  have h0 := k.h0
  have h1 := k.h1
  have hl := k.hl
  have e0 := k.e0
  have he := k.he
  have hn := k.near
  obtain ⟨fh, dh⟩ := half_val k.fh (h1.trans (by norm_num))
  obtain ⟨fl, dl⟩ := half_val k.fl (hl.trans (by linarith only [h1]))
  obtain ⟨fe, de⟩ := half_val k.fe (by rw [abs_of_nonneg e0]; linarith only [he, h1])
  set h' := h * d64 wHalfFs
  set l' := l * d64 wHalfFs
  set e' := e * d64 wHalfFs
  have a2 : (0 : ℝ) < 2 := by norm_num
  have bh1 : |val h| / 2 - 1 / 2 ^ 199 ≤ |val h'| := by
    have := abs_sub_abs_le_abs_sub (val h / 2) (val h')
    rw [abs_sub_comm, abs_div, abs_of_pos a2] at this; linarith only [this, dh]
  have bh2 : |val h'| ≤ |val h| / 2 + 1 / 2 ^ 199 := by
    have := abs_sub_abs_le_abs_sub (val h') (val h / 2)
    rw [abs_div, abs_of_pos a2] at this; linarith only [this, dh]
  have bl2 : |val l'| ≤ |val l| / 2 + 1 / 2 ^ 199 := by
    have := abs_sub_abs_le_abs_sub (val l') (val l / 2)
    rw [abs_div, abs_of_pos a2] at this; linarith only [this, dl]
  obtain ⟨de1, de2⟩ := abs_le.1 de
  have hY : |val h' + val l' - Y / 2| ≤ |val h + val l - Y| / 2 + 1 / 2 ^ 198 := by
    have e1 : val h' + val l' - Y / 2 =
        (val h' - val h / 2) + (val l' - val l / 2) + (val h + val l - Y) / 2 := by ring
    rw [e1]
    have t1 := abs_add_le ((val h' - val h / 2) + (val l' - val l / 2)) ((val h + val l - Y) / 2)
    have t2 := abs_add_le (val h' - val h / 2) (val l' - val l / 2)
    rw [abs_div, abs_of_pos a2] at t1
    linarith only [t1, t2, dh, dl]
  have nn := abs_nonneg (val h + val l - Y)
  have nl := abs_nonneg (val l)
  exact ⟨fh, fl, fe, by linarith only [bh1, h0], by linarith only [bh2, h1],
    by linarith only [bl2, hl, bh1, h0], by linarith only [de1, hn, nn, nl, e0],
    by linarith only [de2, he, bh1, h0], by linarith only [hY, bl2, de1, de2, hn, nl, e0]⟩

/-- `log(X + T)` against `log Z`. -/
private theorem argN_log {X T : Binary64} {Z : ℝ} (h : FsArgN X T Z) (hZ0 : 0 < Z) :
    |Real.log (val X + val T) - Real.log Z| ≤ 101 / 100 / 2 ^ 98 := by
  obtain ⟨z1, z2⟩ := abs_le.1 h.hZ
  have hp : 0 < val X + val T := by linarith only [z1, hZ0]
  rw [← Real.log_div hp.ne' hZ0.ne']
  obtain ⟨lo, hi⟩ := Mathri.Real.log_bounds (div_pos hp hZ0)
  have e1 : (val X + val T) / Z ≤ 1 + 1 / 2 ^ 98 := by
    rw [div_le_iff₀ hZ0]; linarith only [z2]
  have e2 : 1 / ((val X + val T) / Z) ≤ 1 + 101 / 100 / 2 ^ 98 := by
    rw [one_div_div, div_le_iff₀ hp]; linarith only [z1, hZ0]
  rw [abs_le]; constructor <;> linarith only [lo, hi, e1, e2]

/-- **The kernel** on an argument. -/
theorem nkNear {X T : Binary64} {Z : ℝ} (h : FsArgN X T Z) (hZ0 : 0 < Z)
    (hY : 3 / 4 / 2 ^ 26 ≤ |Real.log Z|) : NkNear (nkHL X T).1 (nkHL X T).2 (nkE X T) (Real.log Z) := by
  have hX0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -1)
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at this
    exact this.trans h.h0
  have hI : LFInst nkP 1 _ _ _ _ _ _ := ⟨Mathri.Log.F64.CR.FastDDData.tab3.hL, Mathri.Log.F64.CR.FastDDData.tab3.dec,
    Mathri.Log.F64.CR.FastDDData.tab3.base, Mathri.Log.F64.CR.FastDDData.tab3.tab⟩
  obtain ⟨k, r, hR⟩ := lpnRed_spec hI h.fX hX0
  have H := (nkD1_pre hR h.fT hX0 h.h1 h.hT (by linarith only [hY])
    ((argN_log h hZ0).trans (by linarith only [hY]))).toN
  have hvv := lfVVv hR
  obtain ⟨fh, fl, fe, h1, h2, w0, w1, w2, w3⟩ : Fin64 (nkHL X T).1 ∧ Fin64 (nkHL X T).2 ∧ Fin64 (nkE X T) ∧
      99 / 100 * |val (lpnS nkP X) + val (lpnV nkP X)| ≤ |val (nkHL X T).1| ∧ |val (nkHL X T).1| ≤ 1102 ∧
      0 ≤ val (nkE X T) ∧ val (nkE X T) ≤ 1 ∧
      val (nkE X T) ≤ 1205 / 10000 / 2 ^ 53 * |val (lpnS nkP X) + val (lpnV nkP X)| ∧
      |val (nkHL X T).1 + val (nkHL X T).2 - Real.log Z| + (|val (nkHL X T).2| + val (nkE X T)) / 2 ^ 53 +
        1 / 2 ^ 190 ≤ val (nkE X T) :=
    lfHLN_width nk_poly (by norm_num) H (L := 1) (by norm_num) (by push_cast; norm_num) hvv
  obtain ⟨-, -, -, -, -, -, -, c2⟩ := lpnHL_spec nk_poly H
  have h3 : |val (nkHL X T).2| ≤ 1 / 100 * |val (lpnS nkP X) + val (lpnV nkP X)| := by
    refine c2.trans ?_
    push_cast
    linarith only [hvv, abs_nonneg (val (lpnS nkP X) + val (lpnV nkP X))]
  have hh : 1 / 2 ^ 50 ≤ |val (nkHL X T).1| := by
    have a1 := abs_sub_abs_le_abs_sub (Real.log Z) (val (nkHL X T).1)
    have a2 := abs_sub_abs_le_abs_sub (Real.log Z - val (nkHL X T).1) (val (nkHL X T).2)
    rw [show Real.log Z - val (nkHL X T).1 - val (nkHL X T).2 = -(val (nkHL X T).1 + val (nkHL X T).2 - Real.log Z) by
      ring, abs_neg] at a2
    have := abs_nonneg (val (nkHL X T).2)
    linarith only [a1, a2, hY, w3, w2, h3, h1, this, w0]
  have hM := abs_nonneg (val (lpnS nkP X) + val (lpnV nkP X))
  exact ⟨fh, fl, fe, hh, h2, by linarith only [h1, h3, hM], w0, by linarith only [h1, w2, hM], w3⟩

private theorem absOne_eq {x : Binary64} (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT26.toNat) :
    absOne x = asAbs x := ite_eq_right h

private theorem word_ge {x : Binary64} (hx : Fin64 x) (h : 1 / 2 ^ 26 ≤ |val x|) :
    ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT26.toNat := fun hc => by
  have h2 := (word_cmp hx (c := 0x3e50000000000000) (by norm_num)).1 hc
  rw [show wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 by unfold wordAbs; norm_num] at h2
  linarith only [h, h2]

private theorem arsinh_ge34 {a : ℝ} (ha : 1 / 2 ^ 26 ≤ a) : 3 / 4 / 2 ^ 26 ≤ Real.arsinh a := by
  have hq : 1 ≤ √(1 + a ^ 2) := Real.one_le_sqrt.2 (by linarith only [sq_nonneg a])
  have hT : 1 + 1 / 2 ^ 26 ≤ a + √(1 + a ^ 2) := by linarith only [ha, hq]
  have hT0 : 0 < a + √(1 + a ^ 2) := by linarith only [hT]
  have k := (Mathri.Real.log_bounds hT0).1
  have : 1 / (a + √(1 + a ^ 2)) ≤ 1 / (1 + 1 / 2 ^ 26) := one_div_le_one_div_of_le (by norm_num) hT
  rw [Real.arsinh]
  linarith only [k, this, show 1 / (1 + 1 / 2 ^ 26 : ℝ) ≤ 1 - 3 / 4 / 2 ^ 26 by norm_num]

/-- `asinh`'s kernel. -/
theorem asnh_near {x : Binary64} (hd : asDom x = true) :
    NkNear (nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).1 (nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).2
      (nkE (asnX (absOne x)).1 (asnX (absOne x)).2) (Real.arsinh |val x|) := by
  obtain ⟨hx, -, h26, hbig⟩ := asDom_spec hd
  rw [absOne_eq (word_ge hx h26)]
  obtain ⟨fa, va⟩ := lfAbs_spec hx
  replace va : val (asAbs x) = |val x| := va
  replace fa : Fin64 (asAbs x) := fa
  rw [← va] at h26 hbig ⊢
  have hZ : Real.log (val (asAbs x) + √(1 + val (asAbs x) * val (asAbs x))) =
      Real.arsinh (val (asAbs x)) := by rw [Real.arsinh, sq]
  rw [← hZ]
  refine nkNear (asnX_spec fa h26 hbig) ?_ (by rw [hZ]; exact (arsinh_ge34 h26).trans (le_abs_self _))
  have := Real.sqrt_nonneg (1 + val (asAbs x) * val (asAbs x)); linarith only [this, h26]

/-- `asinh`'s kernel with the sign of `x`. -/
theorem asnh_knear {x : Binary64} (hd : asDom x = true) :
    KNear (nkH true false (asnX (absOne x)).1 (asnX (absOne x)).2 x)
      (nkL true false (asnX (absOne x)).1 (asnX (absOne x)).2 x)
      (nkEE false (asnX (absOne x)).1 (asnX (absOne x)).2 x) (Real.arsinh (val x)) :=
  knear_odd Real.arsinh_neg (asDom_spec hd).1 (asDom_spec hd).2.1 (asnh_near hd).toK

/-- `acosh`'s kernel. -/
theorem acnh_near {x : Binary64} (hd : acDom x = true) :
    NkNear (nkHL (acnX x).1 (acnX x).2).1 (nkHL (acnX x).1 (acnX x).2).2 (nkE (acnX x).1 (acnX x).2)
      (Real.arcosh (val x)) := by
  obtain ⟨hx, h1, hbig⟩ := acDom_spec hd
  have hZ : Real.log (val x + √(val x * val x - 1)) = Real.arcosh (val x) := by
    rw [Real.arcosh, sq]
  have hY := arcosh_ge h1
  rw [← hZ]
  refine nkNear (acnX_spec hx h1 hbig) ?_ (by
    rw [hZ]; exact le_trans (by linarith only [hY]) (le_abs_self _))
  have := Real.sqrt_nonneg (val x * val x - 1); linarith only [this, h1]

theorem atDom_word {x : Binary64} (hd : atDom x = true) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have := word_ge (atDom_spec hd).1 (atDom_spec hd).2.1
  rw [show wT26.toNat = 0x3e50000000000000 from rfl] at this; omega

/-- `atanh`'s kernel, for twice the function. -/
theorem atnh_near {x : Binary64} (hd : atDom x = true) :
    NkNear (nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).1 (nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).2
      (nkE (atnX (absOne x)).1 (atnX (absOne x)).2) (2 * Real.artanh |val x|) := by
  obtain ⟨hx, h26, h1⟩ := atDom_spec hd
  rw [absOne_eq (word_ge hx h26)]
  obtain ⟨fa, va⟩ := lfAbs_spec hx
  replace va : val (asAbs x) = |val x| := va
  replace fa : Fin64 (asAbs x) := fa
  rw [← va] at h26 h1 ⊢
  have x2 : val (asAbs x) < 1 := by linarith only [h1]
  have x1 : -1 ≤ val (asAbs x) := by linarith only [h26]
  rw [show 2 * Real.artanh (val (asAbs x)) = Real.log ((1 + val (asAbs x)) / (1 - val (asAbs x))) by
    rw [Real.artanh_eq_half_log ⟨x1, x2.le⟩]; ring]
  have h3 := at_log_ge (x := val (asAbs x)) (by rw [abs_of_pos (by linarith only [h26])]; exact x2)
  rw [abs_of_pos (by linarith only [h26] : 0 < val (asAbs x))] at h3
  exact nkNear (atnX_spec fa h26 h1) (div_pos (by linarith only [h26]) (by linarith only [x2]))
    (by linarith only [h3, h26])

/-- `atanh`'s kernel, halved, with the sign of `x`. -/
theorem atnh_knear {x : Binary64} (hd : atDom x = true) :
    KNear (nkH true true (atnX (absOne x)).1 (atnX (absOne x)).2 x)
      (nkL true true (atnX (absOne x)).1 (atnX (absOne x)).2 x)
      (nkEE true (atnX (absOne x)).1 (atnX (absOne x)).2 x) (Real.artanh (val x)) := by
  refine knear_odd artanh_odd (atDom_spec hd).1 (atDom_word hd) ?_
  have := (atnh_near hd).half
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at this

/-! ## Halving a result -/

theorem nk_two {Y : ℝ} (hY : 1 / 2 ^ 100 ≤ |Y|) :
    Model.roundAt fmt (Y / 2) = Model.roundAt fmt Y / 2 ∧ ulp (Y / 2) = ulp Y / 2 := by
  have e : ∀ z : ℝ, z / 2 = z * 2 ^ (-1 : ℤ) := fun z => by rw [zpow_neg_one]; rfl
  have h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 101 := by
    rw [show (1 : ℝ) / 2 ^ 101 = 2 ^ (-101 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1 := h0.trans (by linarith only [hY] : (1 : ℝ) / 2 ^ 101 ≤ |Y|)
  have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Y * 2 ^ (-1 : ℤ)| := by
    rw [← e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h0.trans (by linarith only [hY])
  exact ⟨by rw [e, e, roundAt_mul_two_zpow _ h1 h2], by rw [e, e, ulp_mul_two_zpow _ h1 h2]⟩

/-- `z/2` is exact. -/
theorem nk_half {z : Binary64} (fz : Fin64 z) (h0 : 1 / 2 ^ 100 ≤ |val z|) (h1 : |val z| ≤ 2 ^ 13) :
    Fin64 (z * d64 wHalfFs) ∧ val (z * d64 wHalfFs) = val z / 2 := by
  obtain ⟨f5, v5⟩ := of_decodes (w := wHalfFs) (q := 1 / 2) (by decide +kernel)
  replace v5 : val (d64 wHalfFs) = 1 / 2 := by push_cast at v5; exact v5
  have g : OnGrid (val z * val (d64 wHalfFs)) := by
    rw [v5, mul_one_div]
    refine onGrid_half (onGrid_val fz) (le_trans ?_ h0)
    rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have f : Fin64 (z * d64 wHalfFs) := mul_fin fz f5 (by
    rw [v5, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact le_trans (by linarith only [h1]) (by norm_num : (2 : ℝ) ^ 13 ≤ _))
  exact ⟨f, by rw [mul_exact f g, v5, mul_one_div]⟩

end Mathri.Asinh
