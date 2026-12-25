/-
The binary32 `log2f_p1` and `logf_p1` as MathriIR programs, all in binary32, in base `b` with
`L = log b`.

    if bits(x) - 2^23 < 0x7f000000                 -- x positive and normal
      u  = bits(x) + (2^30 - OFF),  kk = u >> 23,  j = (u >> 16) mod 128
      z  = value of bits(x) - kk·2^23 + 2^30                   z ∈ [0.70, 1.40), x = 2^(kk-128)·z
      w  = fma(z, R[j], -1)
      kf = kk - 128
      s  = fma(kf, CH, Lh[j]),  lo = fma(kf, CL, Ll[j])        s exact
      q  = fma(w, fma(w, C3, C2), C1)
      t  = fma(w, C0, fma(w2, q, lo))                          w2 = w·w
      s + t
    else
      the faithful function, on the same x

The 128 intervals of `z` are runs of `2^16` binary32 words from `OFF = 0x3f338000`
(`Mathri.Log2.lq32_red_word`); the tables hold binary32 words (`Mathri.Log2.F32.P1.Table`), with
`R = 1` on the intervals near `1`. The program needs FMA.
-/
module

public import Mathri.Log2.F32.P1.Red
public import Mathri.F32.Cvt
public import Mathri.IR

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- The words of the fast path: `CH`, `CL`, the coefficients `C0 … C3`, the three tables. -/
structure LQ32Words where
  wCH : Nat
  wCL : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  R : List (BitVec 32)
  Lh : List (BitVec 32)
  Ll : List (BitVec 32)

/-- A binary32 constant from its word. -/
abbrev d32 (w : Nat) : Binary32 := ExecFloat.Binary.ofNatBits w

/-- `1`. -/
def wOne32 : Nat := 0x3f800000

/-- `-1`. -/
def wMOne32 : Nat := 0xbf800000
/-- `128`, the bias of `kk`. -/
def w128f : Nat := 0x43000000
/-- The smallest positive normal word. -/
def wMinN32 : BitVec 32 := 0x00800000#32
/-- The width of the fast path's test: positive normal words, from `2^23` on. -/
def wNormW32 : BitVec 32 := 0x7f000000#32

/-- The table entry of index `i mod #T`. -/
def lq32Tab (T : List (BitVec 32)) (i : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (T.getD (i.toNat % T.length) 0).toNat

/-! ## The Lean model -/

/-- The fast path, on a positive normal `x`. -/
def lq32Fast (P : LQ32Words) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd32
  let kk := u >>> 23
  let iw := u >>> 16
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 23)) + 0x40000000#32)).toNat : Binary32)
  let w := ExecFloat.Binary.fma z (lq32Tab P.R iw) (d32 wMOne32)
  let kf := cvtF (kk.setWidth 64) - d32 w128f
  let s := ExecFloat.Binary.fma kf (d32 P.wCH) (lq32Tab P.Lh iw)
  let lo := ExecFloat.Binary.fma kf (d32 P.wCL) (lq32Tab P.Ll iw)
  let w2 := w * w
  let q := ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (d32 P.c3) (d32 P.c2)) (d32 P.c1)
  let m := ExecFloat.Binary.fma w2 q lo
  let t := ExecFloat.Binary.fma w (d32 P.c0) m
  s + t

/-- The whole function: the fast path on positive normal `x`, `slow` otherwise. -/
def lq32F (P : LQ32Words) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat then
    lq32Fast P x
  else slow x

/-! ## The program -/

/-- The fast path, on `x` on top of the context. -/
def lq32FastIR (P : LQ32Words) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- ix: [x]
  .note (.rem "log(x) in binary32: x = 2^k * z with z in")
    <| .note (.rem "[0.70, 1.40), k = kk - 128, j = table index.")
  <| .let_ "ix" (.bits (v# 0))
  -- u: [ix, x]
  (.let_ "u" (.iadd (v# 0) (.word wAdd32))
  -- kk: [u, ix, x]
  (.let_ "kk" (.shr (v# 0) 23)
  -- iw: [kk, u, ix, x]
  (.let_ "iw" (.shr (v# 1) 16)
  -- z: [iw, kk, u, ix, x]
  (.let_ "z" (.ofBits (.iadd (.isub (v# 3) (.shl (v# 1) 23))
    (.word 0x40000000#32)))
  -- w: [z, iw, kk, u, ix, x]
  (.note (.rem "\nw = z * R[j] - 1, by FMA.")
  <| .let_ "w" (.fma (v# 0) (.ofBits (.table "" P.R (v# 1))) (.f32 wMOne32))
  -- kf: [w, z, iw, kk, u, ix, x]
  (.let_ "kf" (.sub (.cvt (.zext (v# 3))) (.f32 w128f))
  -- s: [kf, w, z, iw, kk, u, ix, x]
  (.note (.rem "s = k * CH + Lh[j] is exact; lo = k * CL + Ll[j] is the low part.")
  <| .let_ "s" (.fma (v# 0) (.f32 P.wCH) (.ofBits (.table "" P.Lh (v# 3))))
  -- lo: [s, kf, w, z, iw, kk, u, ix, x]
  (.let_ "lo" (.fma (v# 1) (.f32 P.wCL)
    (.ofBits (.table "" P.Ll (v# 4))))
  -- w2: [lo, s, kf, w, z, iw, kk, u, ix, x]
  (.note (.rem "\nResult: s + (w * C0 + w^2 * (C1 + C2 * w + C3 * w^2) + lo).")
  <| .let_ "w2" (.mul (v# 3) (v# 3))
  -- q: [w2, lo, s, kf, w, z, iw, kk, u, ix, x]
  (.let_ "q" (.fma (v# 4)
    (.fma (v# 4) (.f32 P.c3) (.f32 P.c2)) (.f32 P.c1))
  -- m: [q, w2, lo, s, kf, w, z, iw, kk, u, ix, x]
  (.let_ "m" (.fma (v# 1) (v# 0) (v# 2))
  -- t: [m, q, w2, lo, s, kf, w, z, iw, kk, u, ix, x]
  (.let_ "t" (.fma (v# 6) (.f32 P.c0) (v# 0))
  -- [t, m, q, w2, lo, s, kf, w, z, iw, kk, u, ix, x]
  (.add (v# 5) (v# 0))))))))))))))

private theorem lq32FastIR_eval (P : LQ32Words) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (lq32FastIR P).eval (.cons x ρ) = lq32Fast P x := by
  simp only [lq32FastIR, Exp.eval, Exp.evalP, Env.get]
  rfl

/-- The whole program, around the program `slow` of the other inputs. -/
def lq32IR (P : LQ32Words) (slow : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Fast path for positive normal x; the other inputs go to the faithful function.")
  <| .ite (.ult (.isub (.bits (v# 0)) (.word wMinN32)) (.word wNormW32)) (lq32FastIR P) slow

/-- The function an instance names. -/
def lq32Fn (P : LQ32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 := ⟨name, lq32IR P slow⟩

theorem lq32Fn_run (P : LQ32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (lq32Fn P slow name).run x = lq32F P slowF x := by
  have h0 := hs x
  have h1 := lq32FastIR_eval P x (.nil)
  unfold Exp.eval at h0 h1
  unfold lq32Fn Fn1.run Exp.eval lq32IR lq32F
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

end Mathri.Log2
