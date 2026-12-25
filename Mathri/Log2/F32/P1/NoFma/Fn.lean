/-
The FMA-free variant of the binary32 `log2f_p1` and `logf_p1` (`Mathri.Log2.F32.P1.Fn`), all in
binary32, in base `b` with `L = log b`. The reduction keeps `kk`, `j` and `z`, but replaces
`w = fma(z, R[j], -1)` by a difference and one product: `c`, the midpoint of the interval of `z`
(`1` on the seven intervals around `1`), so that `z - c` is exact. The scalar program reads its
word from a table; the SPMD program computes it from the word of `z` by a select (a table costs
the vectors a gather; the select, a branch in the scalar function). Both give the same `c`.

    if bits(x) - 2^23 < 0x7f000000                 -- x positive and normal
      u  = bits(x) + (2^30 - OFF),  kk = u >> 23,  j = (u >> 16) mod 128
      zw = bits(x) - kk·2^23 + 2^30,  z = value of zw                  as in p1
      cw = C[j]                                                        scalar program
      cw = 0x3f800000 if zw - 0x3f7b8000 < 0x70000                     SPMD: intervals 72..78
           else ((zw + 2^15) >> 16) << 16                              the midpoint's word
      w  = (z - c)·R[j]                          z - c exact; R ≈ 1/c, R = 1 where c = 1
      kf = kk - 128,  w2 = w·w,  q = w·(w·C3 + C2) + C1
      base 2:  s = kf + Lh[j],  m = w2·q + Ll[j],  t = w·C0h + (w·C0l + m)      C0 = C0h + C0l
      base e:  s = kf·CH + Lh[j],  m = w2·q + (kf·CL + Ll[j]),  t = w + m      C0 = 1
      s + t
    else
      the faithful FMA-free function, on the same x

`Lh + Ll ≈ log c / L`, and `C0h` has few bits, so that `w·C0h` is exact where `w = z - 1`. The
constants `CH`, `CL` and `C0 … C3` are those of `p1` (an `LQ32Words`, whose tables go unused).
-/
module

public import Mathri.Log2.F32.P1.Fn

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- The words of the FMA-free fast path: the base, the constants of `p1` (`P`), the split
`C0 = C0h + C0l` (base `2`), and the four tables. -/
structure LQN32Words where
  b2 : Bool
  P : LQ32Words
  c0h : Nat
  c0l : Nat
  R : List (BitVec 32)
  Lh : List (BitVec 32)
  Ll : List (BitVec 32)
  /-- The words of `c`, for the scalar program. -/
  C : List (BitVec 32)

/-- The word of the bottom of the interval `72`, the first of the seven around `1`. -/
def wC1Lo32 : BitVec 32 := 0x3f7b8000#32
/-- The width of the seven intervals around `1`, in words. -/
def wC1W32 : BitVec 32 := 0x00070000#32

/-- The word of `c` from the word `zw` of `z`: `1`, or the midpoint of the interval. -/
def lqnCw (zw : BitVec 32) : BitVec 32 :=
  if decide ((zw - wC1Lo32).toNat < wC1W32.toNat) then
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (d32 wOne32))
  else ((zw + 0x8000#32) >>> 16) <<< 16

/-- The word of `c`: read from the table `C` (`tab`, the scalar program), or computed from `zw`
(`lqnCw`, the SPMD program, where a gather costs more than the select). -/
def lqnCwT (N : LQN32Words) (tab : Bool) (zw iw : BitVec 32) : BitVec 32 :=
  if tab then N.C.getD (iw.toNat % N.C.length) 0 else lqnCw zw

/-! ## The Lean model -/

/-- The fast path, on a positive normal `x`. -/
def lqn32Fast (N : LQN32Words) (tab : Bool) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd32
  let kk := u >>> 23
  let iw := u >>> 16
  let zw := (ix - (kk <<< 23)) + 0x40000000#32
  let z := (ExecFloat.Binary.ofNatBits zw.toNat : Binary32)
  let w := (z - (ExecFloat.Binary.ofNatBits (lqnCwT N tab zw iw).toNat : Binary32)) * lq32Tab N.R iw
  let kf := cvtF (kk.setWidth 64) - d32 w128f
  let w2 := w * w
  let q := w * (w * d32 N.P.c3 + d32 N.P.c2) + d32 N.P.c1
  if N.b2 then
    let s := kf + lq32Tab N.Lh iw
    let m := w2 * q + lq32Tab N.Ll iw
    let t := w * d32 N.c0h + (w * d32 N.c0l + m)
    s + t
  else
    let s := kf * d32 N.P.wCH + lq32Tab N.Lh iw
    let lo := kf * d32 N.P.wCL + lq32Tab N.Ll iw
    let m := w2 * q + lo
    let t := w + m
    s + t

/-- The whole function: the fast path on positive normal `x`, `slow` otherwise. -/
def lqn32F (N : LQN32Words) (tab : Bool) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat then
    lqn32Fast N tab x
  else slow x

/-! ## The program -/

/-- The tail in base `2`, on `[q, w2, kf, w, cw, z, zw, iw, kk, u, ix, x]`. -/
def lqn32Tail2IR (N : LQN32Words) {Γ : List Ty} :
    Exp (.f32 :: .f32 :: .f32 :: .f32 :: .u32 :: .f32 :: .u32 :: .u32 :: .u32 ::
      .u32 :: .u32 :: .f32 :: Γ) .f32 :=
  -- s: [q, w2, kf, w, cw, z, zw, iw, ...]
  .note (.rem "\nBase 2: s = k + Lh[j]; add w * C0 (split C0h + C0l) + w^2 * q + Ll[j].")
  <| .let_ "s" (.add (v# 2) (.ofBits (.table "" N.Lh (v# 7))))
  -- m: [s, q, w2, kf, w, cw, z, zw, iw, ...]
  (.let_ "m" (.add (.mul (v# 2) (v# 1)) (.ofBits (.table "" N.Ll (v# 8))))
  -- t: [m, s, q, w2, kf, w, ...]
  (.let_ "t" (.add (.mul (v# 5) (.f32 N.c0h)) (.add (.mul (v# 5) (.f32 N.c0l)) (v# 0)))
  -- [t, m, s, ...]
  (.add (v# 2) (v# 0))))

/-- The tail in base `e`, on `[q, w2, kf, w, cw, z, zw, iw, kk, u, ix, x]`. -/
def lqn32TailEIR (N : LQN32Words) {Γ : List Ty} :
    Exp (.f32 :: .f32 :: .f32 :: .f32 :: .u32 :: .f32 :: .u32 :: .u32 :: .u32 ::
      .u32 :: .u32 :: .f32 :: Γ) .f32 :=
  -- s: [q, w2, kf, w, cw, z, zw, iw, ...]
  .note (.rem "\nBase e or 10: s = k * CH + Lh[j]; add w + w^2 * q + (k * CL + Ll[j]).")
  <| .let_ "s" (.add (.mul (v# 2) (.f32 N.P.wCH)) (.ofBits (.table "" N.Lh (v# 7))))
  -- lo: [s, q, w2, kf, w, cw, z, zw, iw, ...]
  (.let_ "lo" (.add (.mul (v# 3) (.f32 N.P.wCL)) (.ofBits (.table "" N.Ll (v# 8))))
  -- m: [lo, s, q, w2, kf, w, ...]
  (.let_ "m" (.add (.mul (v# 3) (v# 2)) (v# 0))
  -- t: [m, lo, s, q, w2, kf, w, ...]
  (.let_ "t" (.add (v# 6) (v# 0))
  -- [t, m, lo, s, ...]
  (.add (v# 3) (v# 0)))))

/-- The word of `c`, on `[z, zw, iw, kk, u, ix, x]`: the table, or `1` around `1` and the
midpoint's word elsewhere (a select, whose `1` is an opaque word so that the compiler does not
branch). -/
def lqnCwIR (N : LQN32Words) (tab : Bool) {Γ : List Ty} :
    Exp (.f32 :: .u32 :: .u32 :: .u32 :: .u32 :: .u32 :: .f32 :: Γ) .u32 :=
  if tab then .table "" N.C (v# 2)
  else .ite (.ult (.isub (v# 1) (.word wC1Lo32)) (.word wC1W32)) (.bits (.f32 wOne32))
    (.shl (.shr (.iadd (v# 1) (.word 0x8000#32)) 16) 16)

/-- The fast path, on `x` on top of the context. -/
def lqn32FastIR (N : LQN32Words) (tab : Bool) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- ix: [x]
  .note (.rem "log(x) in binary32 without FMA: x = 2^k *")
    <| .note (.rem "z with z in [0.70, 1.40), k = kk - 128,")
    <| .note (.rem "j = table index.")
  <| .let_ "ix" (.bits (v# 0))
  -- u: [ix, x]
  (.let_ "u" (.iadd (v# 0) (.word wAdd32))
  -- kk: [u, ix, x]
  (.let_ "kk" (.shr (v# 0) 23)
  -- iw: [kk, u, ix, x]
  (.let_ "iw" (.shr (v# 1) 16)
  -- zw: [iw, kk, u, ix, x]
  (.let_ "zw" (.iadd (.isub (v# 3) (.shl (v# 1) 23)) (.word 0x40000000#32))
  -- z: [zw, iw, kk, u, ix, x]
  (.let_ "z" (.ofBits (v# 0))
  -- cw: [z, zw, iw, kk, u, ix, x]
  (.note (.rem "\nc is 1 around 1, else the midpoint of the")
    <| .note (.rem "interval of z, so that z - c is exact;")
    <| .note (.rem "w = (z - c) * R[j] ~ z / c - 1.")
  <| .let_ "cw" (lqnCwIR N tab)
  -- w: [cw, z, zw, iw, kk, u, ix, x]
  (.let_ "w" (.mul (.sub (v# 1) (.ofBits (v# 0))) (.ofBits (.table "" N.R (v# 3))))
  -- kf: [w, cw, z, zw, iw, kk, u, ix, x]
  (.let_ "kf" (.sub (.cvt (.zext (v# 5))) (.f32 w128f))
  -- w2: [kf, w, cw, z, zw, iw, kk, u, ix, x]
  (.note (.rem "\nq = C1 + C2 * w + C3 * w^2 ~ (log(1 + w) - C0 * w) / w^2.")
  <| .let_ "w2" (.mul (v# 1) (v# 1))
  -- q: [w2, kf, w, cw, z, zw, iw, kk, u, ix, x]
  (.let_ "q" (.add (.mul (v# 2) (.add (.mul (v# 2) (.f32 N.P.c3)) (.f32 N.P.c2))) (.f32 N.P.c1))
  (if N.b2 then lqn32Tail2IR N else lqn32TailEIR N)))))))))))

set_option maxRecDepth 8000 in
private theorem lqn32FastIR_eval (N : LQN32Words) (tab : Bool) {Γ : List Ty} (x : Binary32)
    (ρ : Env Γ) : (lqn32FastIR N tab).eval (.cons x ρ) = lqn32Fast N tab x := by
  unfold lqn32FastIR lqn32Fast lqnCwT lqnCwIR
  cases hb : N.b2 <;> cases tab
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [lqn32TailEIR, Exp.eval, Exp.evalP, Env.get]
    rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [lqn32TailEIR, Exp.eval, Exp.evalP, Env.get]
    rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [lqn32Tail2IR, Exp.eval, Exp.evalP, Env.get]
    rfl
  · simp only [↓reduceIte]
    simp only [lqn32Tail2IR, Exp.eval, Exp.evalP, Env.get]
    rfl

/-- The whole program, around the program `slow` of the other inputs. -/
def lqn32IR (N : LQN32Words) (tab : Bool) (slow : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Fast path for positive normal x; the other")
    <| .note (.rem "inputs go to the faithful FMA-free function.")
  <| .ite (.ult (.isub (.bits (v# 0)) (.word wMinN32)) (.word wNormW32)) (lqn32FastIR N tab) slow

/-- The function an instance names. -/
def lqn32Fn (N : LQN32Words) (tab : Bool) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, lqn32IR N tab slow⟩

theorem lqn32Fn_run (N : LQN32Words) (tab : Bool) {slow : Exp [.f32] .f32}
    {slowF : Binary32 → Binary32} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary32) : (lqn32Fn N tab slow name).run x = lqn32F N tab slowF x := by
  have h0 := hs x
  have h1 := lqn32FastIR_eval N tab x (.nil)
  unfold Exp.eval at h0 h1
  unfold lqn32Fn Fn1.run Exp.eval lqn32IR lqn32F
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

end Mathri.Log2
