/-
The FMA-free binary64 `log2_p0` as a MathriIR program: `l64pFn` (`Mathri.Log2.F64.P0.Fn`) with the
body `l64nBody` (`Mathri.Log2.F64.P0.NoFma.Kernel`), around the same reduction, tables and shell.

    the reduction of p0 on x': kk, j, z, R = R[j], s0 = (kk - a) + Lh[j]
    zh = hi(z, 29),  zo = z - zh,  rh = hi(R, 31)
    A = zh·R - 1,  B = zo·R,  E = zo·(R - rh) - (B - zo·rh)
    wh = A + B,  zl = ((A - wh) + B) + E                      wh + RN⁻¹(zl) = z·R - 1
    th = hi(wh, 27)·c1,  t1 = (wh - hi(wh, 27))·c1
    q  = w2·(w2·(wh·C7 + C6) + (wh·C5 + C4)) + (wh·C3 + C2),  w2 = wh·wh
    lo = (wh·cl + zl·C1h) + (wh·(wh + (zl + zl)))·q
    h  = s0 + th,  e = (s0 - h) + th,  l = ((e + t1) + lo) + Ll[j]

The words `c1 = hi(C1h, 30)` and `cl = RN((C1h - c1) + C1l)` are computed from `p0`'s.
-/
import Mathri.Log2.F64.P0.Fn
import Mathri.Log2.F64.P0.NoFma.Kernel
import Mathri.Log2.F64.P1.NoFma.Fn

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats

/-! ## The Lean model -/

/-- The kernel: `(h, l)`. -/
abbrev l64nKer (W : L64Words) : Binary64 → Binary64 → Binary64 × Binary64 :=
  l64KerB (l64nBody W) W

/-- The main path. -/
def l64nMainF (W : L64Words) (x : Binary64) : Binary64 :=
  let p := l64Pre x
  let r := l64nKer W p.1 p.2.1
  r.1 + r.2

/-! ## The program -/

/-- The kernel on `x` on top of `a`: the tuple `(h, l)`. -/
def l64nKerIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ix: [x, a]
  (.let_ (.bits64 (.var .zero))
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
  -- s0: [r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.sub64 (.cvt64 (.var (.succ (.succ (.succ .zero))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (l64TabIR W.Lh (.var (.succ (.succ .zero)))))
  -- ll: [s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (l64TabIR W.Ll (.var (.succ (.succ (.succ .zero)))))
  -- zh: [ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (hiIR (.var (.succ (.succ (.succ .zero)))) 29)
  -- zo: [zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.sub64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero))
  -- rh: [zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (hiIR (.var (.succ (.succ (.succ (.succ .zero))))) 31)
  -- A: [rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.sub64 (.mul64 (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.f64 wOne64))
  -- B: [A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.mul64 (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  -- E: [B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.sub64 (.mul64 (.var (.succ (.succ (.succ .zero)))) (.sub64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ .zero))))) (.sub64 (.var .zero) (.mul64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero))))))
  -- wh: [E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero)))
  -- zl: [wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.add64 (.sub64 (.var (.succ (.succ (.succ .zero)))) (.var .zero)) (.var (.succ (.succ .zero)))) (.var (.succ .zero)))
  -- w1: [zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (hiIR (.var (.succ .zero)) 27)
  -- th: [w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.mul64 (.var .zero) (.f64 (wC1a W)))
  -- t1: [th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.mul64 (.sub64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero))) (.f64 (wC1a W)))
  -- w2: [t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.mul64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- q: [w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.mul64 (.var .zero) (.add64 (.mul64 (.var .zero) (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 W.wC7)) (.f64 W.wC6))) (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 W.wC5)) (.f64 W.wC4)))) (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 W.wC3)) (.f64 W.wC2h)))
  -- lo: [q, w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.f64 (wC1b W))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 W.wC1h))) (.mul64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.add64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var .zero)))
  -- h: [lo, q, w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- e: [h, lo, q, w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.sub64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))) (.var .zero)) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
  -- [e, h, lo, q, w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.tcons (.var (.succ .zero)) (.tcons (.add64 (.add64 (.add64 (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ .zero)))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))) .tnil))))))))))))))))))))))))))

set_option maxRecDepth 4000 in
theorem l64nKerIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (x a : Binary64)
    (ρ : Env Γ) :
    (l64nKerIR W).evalP pool (.cons x (.cons a ρ)) = ((l64nKer W x a).1, (l64nKer W x a).2, ()) := by
  simp only [l64nKerIR, hiIR, l64TabIR, Exp.evalP, Env.get]
  rfl

/-- The main path. -/
def l64nMainIR (W : L64Words) : Exp [.u64, .f64] .f64 :=
  .let_ (.ite (.ult (.var .zero) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ (.ite (.ult (.var (.succ .zero)) (.word wMinN)) (.mul64 (.var (.succ (.succ .zero)))
      (.f64 w2p52)) (.var (.succ (.succ .zero))))
  -- [x', a, ux, x]
  (.unpack (l64nKerIR W)
  -- [l, h, x', a, ux, x]
  (.add64 (.var (.succ .zero)) (.var .zero))))

theorem l64nMainIR_eval (W : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (l64nMainIR W).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      l64nMainF W x := by
  simp only [l64nMainIR, l64nMainF, l64Pre, Exp.evalP, l64nKerIR_eval, Env.pushT, List.reverseAux,
    Env.get, decide_eq_true_eq]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte]

/-- The function an instance names. -/
def l64nFn (W : L64Words) (name : String) : Fn1D := ⟨name, l64ShellIR (l64nMainIR W)⟩

theorem l64nFn_run (W : L64Words) (name : String) (x : Binary64) :
    (l64nFn W name).run x = l64Shell (l64nMainF W) x :=
  l64ShellIR_eval (fun x => l64nMainIR_eval W _ x) x

end Mathri.Log2
