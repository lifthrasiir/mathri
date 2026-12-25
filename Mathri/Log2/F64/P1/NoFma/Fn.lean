/-
The FMA-free variant of the binary64 `log2_p1` and `log_p1` (`Mathri.Log2.F64.P1.Fn`), with the same
words and tables. Every FMA of `p1` becomes a product and a sum, except the two products that must
be exact, which split their factors (`Mathri.NoFma.nf_prod2`): `hi(a, k)` clears the low `k` bits
of the word of `a`.

`p1` leaves the inputs other than positive normal numbers to `p0`, which needs an FMA. Here the
shell of `cr` (`l64Shell`) takes the special values, and a subnormal `x` is scaled by `2^52` with
the offset `a = 1076` in place of `1024` (`l64Pre`), as in `cr`:

    the reduction of p1 on x': kk, j, z
    zh = hi(z, 27),  rh = hi(R[j], 26)
    p  = zh·rh                                  exact
    pe = zh·(R[j] - rh) + (z - zh)·R[j]         ≈ z·R[j] - p
    w  = (p - 1) + pe                           p - 1 exact; w = z - 1 exactly where R = 1
    kf = kk - a
    s  = kf·CH + Lh[j],  lo = kf·CL + Ll[j]     s exact
    q  = w4·(w2·C7 + (w·C6 + C5)) + (w2·(w·C4 + C3) + (w·C2 + C1))
    m  = w2·q + lo
    ch = hi(C0, 27),  wh = hi(w, 26)
    t  = ch·wh + ((ch·(w - wh) + (C0 - ch)·w) + m)     ch·wh exact, the rest ≈ w·C0 - ch·wh
    s + t
-/
module

public import Mathri.Log2.F64.P1.Fn
public import Mathri.F64.Split

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats

/-! ## The Lean model -/

/-- The FMA-free fast path, on a positive normal `x` with the offset `a` of its exponent. -/
def lq64nFast (P : LQ64Words) (a x : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd
  let kk := u >>> 52
  let iw := u >>> 45
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let r := l64Tab P.R iw
  let zh := hi z 27
  let w := (zh * hi r 26 - d64 wOne64) + (zh * (r - hi r 26) + (z - zh) * r)
  let kf := cvt64F kk - a
  let s := kf * d64 P.wCH + l64Tab P.Lh iw
  let lo := kf * d64 P.wCL + l64Tab P.Ll iw
  let w2 := w * w
  let w4 := w2 * w2
  let q := w4 * (w2 * d64 P.c7 + (w * d64 P.c6 + d64 P.c5)) +
    (w2 * (w * d64 P.c4 + d64 P.c3) + (w * d64 P.c2 + d64 P.c1))
  let m := w2 * q + lo
  let ch := hi (d64 P.c0) 27
  let t := ch * hi w 26 + ((ch * (w - hi w 26) + (d64 P.c0 - ch) * w) + m)
  s + t

/-! ## The program -/

/-- The fast path, on `x` and the offset `a` on top of the context. -/
def lq64nFastIR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- ix: [x, a]
  .note (.rem "Reduction: x' = 2^(kk - a) * z with z in [0.7, 1.4); j selects the tables.") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, x]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, x]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52))
    (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, x]
  (.let_ "r" (l64TabIR P.R (v# 1))
  -- zh: [r, z, iw, kk, u, ix, x]
  (.note (.rem "\nw = z*R[j] - 1 without FMA: zh * hi(R[j]) is exact, the other two") <|
   .note (.rem "products give the rest.") <|
   .let_ "zh" (hiIR (v# 1) 27)
  -- w: [zh, r, z, iw, kk, u, ix, x]
  (.let_ "w" (.add64 (.sub64 (.mul64 (v# 0) (hiIR (v# 1) 26)) (.f64 wOne64))
      (.add64 (.mul64 (v# 0) (.sub64 (v# 1) (hiIR (v# 1) 26)))
        (.mul64 (.sub64 (v# 2) (v# 0)) (v# 1))))
  -- kf: [w, zh, r, z, iw, kk, u, ix, x]
  (.note (.rem "\ns + lo = kf*log_b(2) - log_b(R[j]) in two parts, s exact.") <|
   .let_ "kf" (.sub64 (.cvt64 (v# 5))
    (v# 9))
  -- s: [kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ "s" (.add64 (.mul64 (v# 0) (.f64 P.wCH))
    (l64TabIR P.Lh (v# 5)))
  -- lo: [s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ "lo" (.add64 (.mul64 (v# 1) (.f64 P.wCL))
    (l64TabIR P.Ll (v# 6)))
  -- w2: [lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.note (.rem "\nPolynomial for log_b(1 + w), by Estrin's scheme.") <|
   .let_ "w2" (.mul64 (v# 3) (v# 3))
  -- w4: [w2, lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ "w4" (.mul64 (v# 0) (v# 0))
  -- q: [w4, w2, lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ "q" (.add64
      (.mul64 (v# 0) (.add64 (.mul64 (v# 1) (.f64 P.c7))
        (.add64 (.mul64 (v# 5) (.f64 P.c6)) (.f64 P.c5))))
      (.add64 (.mul64 (v# 1)
          (.add64 (.mul64 (v# 5) (.f64 P.c4)) (.f64 P.c3)))
        (.add64 (.mul64 (v# 5) (.f64 P.c2)) (.f64 P.c1))))
  -- m: [q, w4, w2, lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ "m" (.add64 (.mul64 (v# 2) (v# 0)) (v# 3))
  -- ch: [m, q, w4, w2, lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.note (.rem "Linear term w*C0 without FMA: ch * hi(w) is exact, the rest is small.") <|
   .let_ "ch" (hiIR (.f64 P.c0) 27)
  -- t: [ch, m, q, w4, w2, lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ "t" (.add64 (.mul64 (v# 0) (hiIR (v# 8) 26))
    (.add64 (.add64
        (.mul64 (v# 0) (.sub64 (v# 8) (hiIR (v# 8) 26)))
        (.mul64 (.sub64 (.f64 P.c0) (v# 0)) (v# 8))) (v# 1)))
  -- [t, ch, m, q, w4, w2, lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.note (.rem "Result: s + t.") <|
   .add64 (v# 7) (v# 0))))))))))))))))))

set_option maxRecDepth 4000 in
private theorem lq64nFastIR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty} (x a : Binary64)
    (ρ : Env Γ) : (lq64nFastIR P).evalP pool (.cons x (.cons a ρ)) = lq64nFast P a x := by
  simp only [lq64nFastIR, hiIR, l64TabIR, Exp.evalP, Env.get]
  rfl

/-- The main path, on a finite `x > 0`: the fast path on `x` scaled to a normal number. -/
def lq64nMainF (P : LQ64Words) (x : Binary64) : Binary64 :=
  lq64nFast P (l64Pre x).2.1 (l64Pre x).1

/-- The main path as a program, on `[ux, x]`. -/
def lq64nMainIR (P : LQ64Words) : Exp [.u64, .f64] .f64 :=
  .note (.rem "A subnormal x is scaled by 2^52; its exponent offset a is 1076, not 1024.") <|
  .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  -- [a, ux, x]
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2)
      (.f64 w2p52)) (v# 2))
  -- [x', a, ux, x]
  (lq64nFastIR P))

private theorem lq64nMainIR_eval (P : LQ64Words) (x : Binary64) :
    (lq64nMainIR P).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = lq64nMainF P x := by
  simp only [lq64nMainIR, lq64nMainF, l64Pre, Exp.evalP, Env.get, decide_eq_true_eq,
    lq64nFastIR_eval]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte]

/-- The function an instance names. -/
def lq64nFn (P : LQ64Words) (name : String) : Fn1D := ⟨name, l64ShellIR (lq64nMainIR P)⟩

theorem lq64nFn_run (P : LQ64Words) (name : String) (x : Binary64) :
    (lq64nFn P name).run x = l64Shell (lq64nMainF P) x :=
  l64ShellIR_eval (fun x => lq64nMainIR_eval P x) x

end Mathri.Log2
