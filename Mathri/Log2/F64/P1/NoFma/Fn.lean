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
import Mathri.Log2.F64.P1.Fn
import Mathri.F64.Split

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

/-- `hi(a, k)` as a program: the word with its low `k` bits cleared. -/
def hiIR {Γ : List Ty} (a : Exp Γ .f64) (k : Nat) : Exp Γ .f64 :=
  .ofBits64 (.shl (.shr (.bits64 a) k) k)

/-- The fast path, on `x` and the offset `a` on top of the context. -/
def lq64nFastIR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- ix: [x, a]
  .let_ (.bits64 (.var .zero))
  -- u: [ix, x]
  (.let_ (.iadd (.var .zero) (.word wAdd))
  -- kk: [u, ix, x]
  (.let_ (.shr (.var .zero) 52)
  -- iw: [kk, u, ix, x]
  (.let_ (.shr (.var (.succ .zero)) 45)
  -- z: [iw, kk, u, ix, x]
  (.let_ (.ofBits64 (.iadd (.isub (.var (.succ (.succ (.succ .zero)))) (.shl (.var (.succ .zero)) 52))
    (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, x]
  (.let_ (l64TabIR P.R (.var (.succ .zero)))
  -- zh: [r, z, iw, kk, u, ix, x]
  (.let_ (hiIR (.var (.succ .zero)) 27)
  -- w: [zh, r, z, iw, kk, u, ix, x]
  (.let_ (.add64 (.sub64 (.mul64 (.var .zero) (hiIR (.var (.succ .zero)) 26)) (.f64 wOne64))
      (.add64 (.mul64 (.var .zero) (.sub64 (.var (.succ .zero)) (hiIR (.var (.succ .zero)) 26)))
        (.mul64 (.sub64 (.var (.succ (.succ .zero))) (.var .zero)) (.var (.succ .zero)))))
  -- kf: [w, zh, r, z, iw, kk, u, ix, x]
  (.let_ (.sub64 (.cvt64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  -- s: [kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ (.add64 (.mul64 (.var .zero) (.f64 P.wCH))
    (l64TabIR P.Lh (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
  -- lo: [s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ (.add64 (.mul64 (.var (.succ .zero)) (.f64 P.wCL))
    (l64TabIR P.Ll (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  -- w2: [lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ (.mul64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ .zero)))))
  -- w4: [w2, lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ (.mul64 (.var .zero) (.var .zero))
  -- q: [w4, w2, lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ (.add64
      (.mul64 (.var .zero) (.add64 (.mul64 (.var (.succ .zero)) (.f64 P.c7))
        (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 P.c6)) (.f64 P.c5))))
      (.add64 (.mul64 (.var (.succ .zero))
          (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 P.c4)) (.f64 P.c3)))
        (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 P.c2)) (.f64 P.c1))))
  -- m: [q, w4, w2, lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ (.add64 (.mul64 (.var (.succ (.succ .zero))) (.var .zero)) (.var (.succ (.succ (.succ .zero)))))
  -- ch: [m, q, w4, w2, lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ (hiIR (.f64 P.c0) 27)
  -- t: [ch, m, q, w4, w2, lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.let_ (.add64 (.mul64 (.var .zero) (hiIR (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero))))))))) 26))
    (.add64 (.add64
        (.mul64 (.var .zero) (.sub64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))) (hiIR (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))) 26)))
        (.mul64 (.sub64 (.f64 P.c0) (.var .zero)) (.var (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))) (.var (.succ .zero))))
  -- [t, ch, m, q, w4, w2, lo, s, kf, w, zh, r, z, iw, kk, u, ix, x]
  (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var .zero))))))))))))))))))

set_option maxRecDepth 4000 in
theorem lq64nFastIR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty} (x a : Binary64)
    (ρ : Env Γ) : (lq64nFastIR P).evalP pool (.cons x (.cons a ρ)) = lq64nFast P a x := by
  simp only [lq64nFastIR, hiIR, l64TabIR, Exp.evalP, Env.get]
  rfl

/-- The main path, on a finite `x > 0`: the fast path on `x` scaled to a normal number. -/
def lq64nMainF (P : LQ64Words) (x : Binary64) : Binary64 :=
  lq64nFast P (l64Pre x).2.1 (l64Pre x).1

/-- The main path as a program, on `[ux, x]`. -/
def lq64nMainIR (P : LQ64Words) : Exp [.u64, .f64] .f64 :=
  .let_ (.ite (.ult (.var .zero) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  -- [a, ux, x]
  (.let_ (.ite (.ult (.var (.succ .zero)) (.word wMinN)) (.mul64 (.var (.succ (.succ .zero)))
      (.f64 w2p52)) (.var (.succ (.succ .zero))))
  -- [x', a, ux, x]
  (lq64nFastIR P))

theorem lq64nMainIR_eval (P : LQ64Words) (x : Binary64) :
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
