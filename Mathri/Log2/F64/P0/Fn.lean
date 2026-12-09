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
import Mathri.Log2.F64.P0.Kernel
import Mathri.Log2.F64.Spec

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats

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
  .let_ (.bits64 (.var .zero))
  -- u: [ix, x, a]
  (.let_ (.iadd (.var .zero) (.word wAdd))
  -- kk: [u, ix, x, a]
  (.let_ (.shr (.var .zero) 52)
  -- iw: [kk, u, ix, x, a]
  (.let_ (.shr (.var (.succ .zero)) 45)
  -- z: [iw, kk, u, ix, x, a]
  (.let_ (.ofBits64 (.iadd (.isub (.var (.succ (.succ (.succ .zero)))) (.shl (.var (.succ .zero)) 52)) (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, x, a]
  (.let_ (l64TabIR W.R (.var (.succ .zero)))
  -- zr: [r, z, iw, kk, u, ix, x, a]
  (.let_ (.mul64 (.var (.succ .zero)) (.var .zero))
  -- zl: [zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.fma64 (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.neg64 (.var .zero)))
  -- wh: [zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.sub64 (.var (.succ .zero)) (.f64 wOne64))
  -- s0: [wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.sub64 (.cvt64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (l64TabIR W.Lh (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
  -- th: [s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.mul64 (.var (.succ .zero)) (.f64 W.wC1h))
  -- t1: [th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.fma64 (.var (.succ (.succ .zero))) (.f64 W.wC1h) (.neg64 (.var .zero)))
  -- w2: [t1, th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.mul64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ .zero)))))
  -- q: [w2, t1, th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.fma64 (.var .zero) (.fma64 (.var .zero) (.fma64 (.var (.succ (.succ (.succ (.succ .zero))))) (.f64 W.wC7) (.f64 W.wC6)) (.fma64 (.var (.succ (.succ (.succ (.succ .zero))))) (.f64 W.wC5) (.f64 W.wC4))) (.fma64 (.var (.succ (.succ (.succ (.succ .zero))))) (.f64 W.wC3) (.f64 W.wC2h)))
  -- lo: [q, w2, t1, th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.fma64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 W.wC1l) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.f64 W.wC1h))) (.mul64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.add64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.var .zero)))
  -- h: [lo, q, w2, t1, th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- e: [h, lo, q, w2, t1, th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.sub64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var .zero)) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
  -- [e, h, lo, q, w2, t1, th, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.tcons (.var (.succ .zero)) (.tcons (.add64 (.add64 (.add64 (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ .zero)))) (l64TabIR W.Ll (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))) .tnil))))))))))))))))))

theorem l64pKerIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (x a : Binary64)
    (ρ : Env Γ) :
    (l64pKerIR W).evalP pool (.cons x (.cons a ρ)) = ((l64pKer W x a).1, (l64pKer W x a).2, ()) := by
  simp only [l64pKerIR, l64TabIR, Exp.evalP, Env.get]
  rfl

/-- The main path. -/
def l64pMainIR (W : L64Words) : Exp [.u64, .f64] .f64 :=
  .let_ (.ite (.ult (.var .zero) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ (.ite (.ult (.var (.succ .zero)) (.word wMinN)) (.mul64 (.var (.succ (.succ .zero)))
      (.f64 w2p52)) (.var (.succ (.succ .zero))))
  -- [x', a, ux, x]
  (.unpack (l64pKerIR W)
  -- [l, h, x', a, ux, x]
  (.add64 (.var (.succ .zero)) (.var .zero))))

theorem l64pMainIR_eval (W : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (l64pMainIR W).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      l64pMainF W x := by
  simp only [l64pMainIR, l64pMainF, l64Pre, Exp.evalP, l64pKerIR_eval, Env.pushT, List.reverseAux,
    Env.get, decide_eq_true_eq]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte]

/-- The function an instance names. -/
def l64pFn (W : L64Words) (name : String) : Fn1D := ⟨name, l64ShellIR (l64pMainIR W)⟩

theorem l64pFn_run (W : L64Words) (name : String) (x : Binary64) :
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
