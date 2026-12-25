/-
The binary64 `log2_p0` as a MathriIR program, and its proof: `l64Fn` with the body `l64pBody`
(`Mathri.Log2.F64.P0.Kernel`) in place of `l64Body`, around the same reduction, tables and shell.

    s0 = (kk - a) + Lh[j]                         as in `l64Ker`
    th + t1 = wh·C1h,  q by Estrin's scheme,  lo = fma(wh, C1l, zl·C1h) + wh·(wh + 2zl)·q
    h = s0 + th,  e = (s0 - h) + th,  l = ((e + t1) + lo) + Ll[j]
    p0 = h + l

The program needs FMA. `l64pFn_faithful`: `h + l` is within `(1.1·2^-55 + 2^-80)·|log2 x|` of
`log2 x` (`Mathri.Log2.l64MainB_spec` with `l64pBody_ok`), and its rounding is faithful.
-/
module

public import Mathri.Log2.F64.P0.Kernel
public import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- The kernel: `(h, l)`. -/
abbrev l64pKer (W : L64Words) : Binary64 → Binary64 → Binary64 × Binary64 :=
  l64KerB (l64pBody W) W

/-- The main path. -/
def l64pMainF (W : L64Words) (x : Binary64) : Binary64 :=
  let p := l64Pre x
  let r := l64pKer W p.1 p.2.1
  r.1 + r.2

/-! ## The program -/

/-- The kernel on `x` on top of `a`: the tuple `(h, l)`. -/
def l64pKerIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ix: [x, a]
  .note (.rem "Reduction: x' = 2^(kk - a) * z with z in about [0.7, 1.4).") <|
  .note (.rem "The bits j of u above bit 45 select R = R[j], near 1/z, from the tables.") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x, a]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, x, a]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x, a]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, x, a]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, x, a]
  (.let_ "r" (l64TabIR W.R (v# 1))
  -- zr: [r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nw = z*R - 1 = wh + zl exactly (zl is the rounding error of z*R).") <|
   .let_ "zr" (.mul64 (v# 1) (v# 0))
  -- zl: [zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "zl" (.fma64 (v# 2) (v# 1) (.neg64 (v# 0)))
  -- wh: [zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "wh" (.sub64 (v# 1) (.f64 wOne64))
  -- s0: [wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "s0 = (kk - a) + Lh[j], the exponent minus log2(R), high part.") <|
   .let_ "s0" (.add64 (.sub64 (.cvt64 (v# 6)) (v# 10)) (l64TabIR W.Lh (v# 5)))
  -- th: [s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nlog2(1 + w): th + t1 = wh * C1h exactly.") <|
   .let_ "th" (.mul64 (v# 1) (.f64 W.wC1h))
  -- t1: [th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "t1" (.fma64 (v# 2) (.f64 W.wC1h) (.neg64 (v# 0)))
  -- w2: [t1, th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "q: the higher terms of the polynomial, by Estrin's scheme.") <|
   .let_ "w2" (.mul64 (v# 3) (v# 3))
  -- q: [w2, t1, th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "q" (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 4) (.f64 W.wC7) (.f64 W.wC6)) (.fma64 (v# 4) (.f64 W.wC5) (.f64 W.wC4))) (.fma64 (v# 4) (.f64 W.wC3) (.f64 W.wC2h)))
  -- lo: [q, w2, t1, th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "lo: everything of log2(1 + w) below th and t1.") <|
   .let_ "lo" (.add64 (.fma64 (v# 5) (.f64 W.wC1l) (.mul64 (v# 6) (.f64 W.wC1h))) (.mul64 (.mul64 (v# 5) (.add64 (v# 5) (.add64 (v# 6) (v# 6)))) (v# 0)))
  -- h: [lo, q, w2, t1, th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nh + e = s0 + th; the result is h + l, l collecting the small terms.") <|
   .let_ "h" (.add64 (v# 5) (v# 4))
  -- e: [h, lo, q, w2, t1, th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "e" (.add64 (.sub64 (v# 6) (v# 0)) (v# 5))
  -- [e, h, lo, q, w2, t1, th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.tcons (v# 1) (.tcons (.add64 (.add64 (.add64 (v# 0) (v# 5)) (v# 2)) (l64TabIR W.Ll (v# 13))) .tnil))))))))))))))))))

theorem l64pKerIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (x a : Binary64)
    (ρ : Env Γ) :
    (l64pKerIR W).evalP pool (.cons x (.cons a ρ)) = ((l64pKer W x a).1, (l64pKer W x a).2, ()) := by
  simp only [l64pKerIR, l64TabIR, Exp.evalP, Env.get]
  rfl

/-- The main path. -/
def l64pMainIR (W : L64Words) : Exp [.u64, .f64] .f64 :=
  .note (.rem "A subnormal x is scaled by 2^52; its exponent offset a is 1076, not 1024.") <|
  .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2)
      (.f64 w2p52)) (v# 2))
  -- [x', a, ux, x]
  (.unpack (names := ["h", "l"]) (l64pKerIR W)
  -- [l, h, x', a, ux, x]
  (.note (.rem "Faithfully rounded log2(x).") <|
   .add64 (v# 1) (v# 0))))

private theorem l64pMainIR_eval (W : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (l64pMainIR W).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      l64pMainF W x := by
  simp only [l64pMainIR, l64pMainF, l64Pre, Exp.evalP, l64pKerIR_eval, Env.pushT, List.reverseAux,
    Env.get, decide_eq_true_eq]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte]

/-- The function an instance names. -/
def l64pFn (W : L64Words) (name : String) : Fn1D := ⟨name, l64ShellIR (l64pMainIR W)⟩

private theorem l64pFn_run (W : L64Words) (name : String) (x : Binary64) :
    (l64pFn W name).run x = l64Shell (l64pMainF W) x :=
  l64ShellIR_eval (fun x => l64pMainIR_eval W _ x) x

/-! ## Faithful -/

/-- **Faithful**, with no axiom. -/
theorem l64pFn_faithful {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) (name : String) :
    Log2Spec64 (l64pFn W name).run 0 := by
  have hrun : (l64pFn W name).run = l64Shell (l64pMainF W) := funext (l64pFn_run W name)
  rw [hrun]
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  rw [l64Shell_pos _ hx hpos, zpow_zero, one_mul]
  unfold l64pMainF
  dsimp only
  obtain ⟨g1, g2, e1, -, -⟩ := l64MainB_spec (by norm_num) (by norm_num) (l64pBody_ok hI hP)
    hI.tab hx hpos
  have hyb := abs_logb2_le64 hx hpos
  set y := Real.logb 2 (val x)
  set h := (l64pKer W (l64Pre x).1 (l64Pre x).2.1).1
  set l := (l64pKer W (l64Pre x).1 (l64Pre x).2.1).2
  have hy0 := abs_nonneg y
  have hs : |val h + val l| ≤ 2 * 1074 := by
    have := abs_le_of_sub e1; nlinarith only [this, hyb, hy0]
  have fs : Fin64 (h + l) := add_fin g1 g2 (hs.trans (by norm_num))
  refine ⟨fs, ?_⟩
  rw [add_val fs]
  refine faithful (le_trans e1 ?_)
  have := ulp_ge y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  have : (11 / 10 * (1 / 2 ^ 55) + 1 / 2 ^ 80) * |y| ≤ 1 / 2 ^ 54 * |y| :=
    mul_le_mul_of_nonneg_right (by norm_num) hy0
  linarith

end Mathri.Log2
