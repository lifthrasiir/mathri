/-
The binary64 `log2_p1` and `log_p1` as MathriIR programs, in base `b` with `L = log b`.

    if bits(x) - 2^52 < 0x7fe0000000000000         -- x positive and normal
      u  = bits(x) + (2^62 - OFF),  kk = u >> 52,  j = (u >> 45) mod 128
      z  = value of bits(x) - kk·2^52 + 2^62                   z ∈ [0.7, 1.4), x = 2^(kk-1024)·z
      w  = fma(z, R[j], -1)
      kf = kk - 1024
      s  = fma(kf, CH, Lh[j]),  lo = fma(kf, CL, Ll[j])        s exact
      q  = fma(w4, fma(w2, C7, fma(w, C6, C5)), fma(w2, fma(w, C4, C3), fma(w, C2, C1)))
      t  = fma(w, C0, fma(w2, q, lo))                          w2 = w·w, w4 = w2·w2
      s + t
    else
      the faithful function, on the same x

The reduction and the intervals are those of the binary64 `log2` (`Mathri.Log2.F64.Fn`); the tables
are the `p1` ones of the base (`Mathri.Log2.F64.P1.Table`), with `R = 1` on the intervals near `1`.
The program needs FMA.
-/
import Mathri.Log2.F64.Fn

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of the fast path: `CH`, `CL`, the coefficients `C0 … C7`, the three tables. -/
structure LQ64Words where
  wCH : Nat
  wCL : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  R : List (BitVec 64)
  Lh : List (BitVec 64)
  Ll : List (BitVec 64)

/-- `-1`. -/
def wMOne64 : Nat := 0xbff0000000000000
/-- The width of the fast path's test: positive normal words, from `2^52` on. -/
def wNormW : BitVec 64 := 0x7fe0000000000000#64

/-! ## The Lean model -/

/-- The fast path, on a positive normal `x`. -/
def lq64Fast (P : LQ64Words) (x : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd
  let kk := u >>> 52
  let iw := u >>> 45
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let w := ExecFloat.Binary.fma z (l64Tab P.R iw) (d64 wMOne64)
  let kf := cvt64F kk - d64 w1024
  let s := ExecFloat.Binary.fma kf (d64 P.wCH) (l64Tab P.Lh iw)
  let lo := ExecFloat.Binary.fma kf (d64 P.wCL) (l64Tab P.Ll iw)
  let w2 := w * w
  let w4 := w2 * w2
  let q := ExecFloat.Binary.fma w4
    (ExecFloat.Binary.fma w2 (d64 P.c7) (ExecFloat.Binary.fma w (d64 P.c6) (d64 P.c5)))
    (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma w (d64 P.c4) (d64 P.c3))
      (ExecFloat.Binary.fma w (d64 P.c2) (d64 P.c1)))
  let m := ExecFloat.Binary.fma w2 q lo
  let t := ExecFloat.Binary.fma w (d64 P.c0) m
  s + t

/-- A fast path `fast` on positive normal `x`, `slow` otherwise. -/
def lq64G (fast slow : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wMinN).toNat < wNormW.toNat then fast x
  else slow x

/-- The whole function: the fast path on positive normal `x`, `slow` otherwise. -/
abbrev lq64F (P : LQ64Words) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  lq64G (lq64Fast P) slow

/-! ## The program -/

/-- The fast path, on `x` on top of the context. -/
def lq64FastIR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- ix: [x]
  .let_ (.bits64 (.var .zero))
  -- u: [ix, x]
  (.let_ (.iadd (.var .zero) (.word wAdd))
  -- kk: [u, ix, x]
  (.let_ (.shr (.var .zero) 52)
  -- iw: [kk, u, ix, x]
  (.let_ (.shr (.var (.succ .zero)) 45)
  -- z: [iw, kk, u, ix, x]
  (.let_ (.ofBits64 (.iadd (.isub (.var (.succ (.succ (.succ .zero)))) (.shl (.var (.succ .zero)) 52)) (.word 0x4000000000000000#64)))
  -- w: [z, iw, kk, u, ix, x]
  (.let_ (.fma64 (.var .zero) (l64TabIR P.R (.var (.succ .zero))) (.f64 wMOne64))
  -- kf: [w, z, iw, kk, u, ix, x]
  (.let_ (.sub64 (.cvt64 (.var (.succ (.succ (.succ .zero))))) (.f64 w1024))
  -- s: [kf, w, z, iw, kk, u, ix, x]
  (.let_ (.fma64 (.var .zero) (.f64 P.wCH) (l64TabIR P.Lh (.var (.succ (.succ (.succ .zero))))))
  -- lo: [s, kf, w, z, iw, kk, u, ix, x]
  (.let_ (.fma64 (.var (.succ .zero)) (.f64 P.wCL) (l64TabIR P.Ll (.var (.succ (.succ (.succ (.succ .zero)))))))
  -- w2: [lo, s, kf, w, z, iw, kk, u, ix, x]
  (.let_ (.mul64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ .zero)))))
  -- w4: [w2, lo, s, kf, w, z, iw, kk, u, ix, x]
  (.let_ (.mul64 (.var .zero) (.var .zero))
  -- q: [w4, w2, lo, s, kf, w, z, iw, kk, u, ix, x]
  (.let_ (.fma64 (.var .zero) (.fma64 (.var (.succ .zero)) (.f64 P.c7) (.fma64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 P.c6) (.f64 P.c5)))
    (.fma64 (.var (.succ .zero)) (.fma64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 P.c4) (.f64 P.c3)) (.fma64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 P.c2) (.f64 P.c1))))
  -- m: [q, w4, w2, lo, s, kf, w, z, iw, kk, u, ix, x]
  (.let_ (.fma64 (.var (.succ (.succ .zero))) (.var .zero) (.var (.succ (.succ (.succ .zero)))))
  -- t: [m, q, w4, w2, lo, s, kf, w, z, iw, kk, u, ix, x]
  (.let_ (.fma64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.f64 P.c0) (.var .zero))
  -- [t, m, q, w4, w2, lo, s, kf, w, z, iw, kk, u, ix, x]
  (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var .zero)))))))))))))))

theorem lq64FastIR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) : (lq64FastIR P).evalP pool (.cons x ρ) = lq64Fast P x := by
  simp only [lq64FastIR, l64TabIR, Exp.evalP, Env.get]
  rfl

/-- The whole program, around the program `slow` of the other inputs. -/
def lq64IR (P : LQ64Words) (slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.ult (.isub (.bits64 (.var .zero)) (.word wMinN)) (.word wNormW)) (lq64FastIR P) slow

/-- The function an instance names. -/
def lq64Fn (P : LQ64Words) (slow : Exp [.f64] .f64) (name : String) : Fn1D := ⟨name, lq64IR P slow⟩

theorem lq64Fn_run (P : LQ64Words) {slow : Exp [.f64] .f64} {slowF : Binary64 → Binary64}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary64) :
    (lq64Fn P slow name).run x = lq64F P slowF x := by
  have h0 := hs x
  unfold Exp.eval at h0
  unfold lq64Fn Fn1D.run Exp.eval lq64IR lq64F lq64G
  simp only [Exp.evalP, Env.get, lq64FastIR_eval, decide_eq_true_eq, h0]

end Mathri.Log2
