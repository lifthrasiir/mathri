/-
The binary32 `asinhf_p2`, `acoshf_p2` and `atanhf_p2` as MathriIR programs, all in binary32 with
FMA: a binary32 `log` of `(vh + vl)·2^adj` on the reduction and the tables of `logf_p1`
(`Mathri.Log2.F32.P1.Fn`), where `vh + vl` is a sum of two binary32 values.

    kernel(vh, vl, adj):
      ix = bits(vh),  kk = (ix + (2^30 - OFF)) >> 23,  j = ((ix + (2^30 - OFF)) >> 16) mod 128
      z  = value of ix - kk·2^23 + 2^30                         vh = 2^(kk-128)·z
      w  = fma(z, R[j], -1),  kf = (kk + adj) - 128
      s  = fma(kf, CH, Lh[j]),  lo = fma(kf, CL, Ll[j])          s exact
      c  = (vl·2^(128-kk))·R[j]                                  vl·2^(128-kk) exact
      lo2 = fma(-w, c, lo + c)                                   ≈ lo + c·(1 - w)
      s + fma(w, C0, fma(w·w, q, lo2)),  q = fma(w, fma(w, C3, C2), C1)

    asinhf, 2^-12 ≤ a = |x| < 2^12:  u = fma(a, a/(1 + √(fma(a, a, 1))), a),
                                     vh = 1 + u, vl = u - (vh - 1), adj = 0
            2^12 ≤ a:                vh = a/4, vl = 0, adj = 3          log(2a)
    acoshf, 1 < x < 2^12:            s = √(fma(x, x, -1)), vh = x + s, vl = s - (vh - x), adj = 0
            2^12 ≤ x:                vh = x/4, vl = 0, adj = 3          log(2x)
    atanhf, 2^-12 ≤ a ≤ 1 - 2^-22:   u = (a + a)/(1 - a), vh = 1 + u, vl = u - (vh - 1), adj = 0,
                                     the kernel halved

The small and the large arms of `asinhf` and `acoshf` are both computed (the small one on `0` or
`1` in place of a large input, so that it raises no flag) and selected. The sign of `x` is put back
on the word (`Mathri.F32.sgnOr`). Every other input goes to a fallback, `p0`.
-/
module

public import Mathri.Log2.F32.P1.Fn
public import Mathri.Log2.F32.P1.Kernel
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F32 Mathri.Log2 FloatLib.Floats

/-- `1`, `1/2`, `1/4`, `0`. -/
def wOne32 : Nat := 0x3f800000
def wHalf32 : Nat := 0x3f000000
def wQuarter32 : Nat := 0x3e800000
def wZero32 : Nat := 0

/-- `2^(128-kk)`, from the word `(255 - kk)·2^23`. -/
def a2Sc (kk : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits ((0xff#32 - kk) <<< 23).toNat

/-! ## The Lean model -/

/-- The kernel: `log((vh + vl)·2^adj)`. -/
def a2Ker (P : LQ32Words) (vh vl : Binary32) (adj : BitVec 32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits vh)
  let kk := (ix + wAdd32) >>> 23
  let iw := (ix + wAdd32) >>> 16
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 23)) + 0x40000000#32)).toNat : Binary32)
  let r := lq32Tab P.R iw
  let w := ExecFloat.Binary.fma z r (d32 wMOne32)
  let kf := cvtF ((kk + adj).setWidth 64) - d32 w128f
  let s := ExecFloat.Binary.fma kf (d32 P.wCH) (lq32Tab P.Lh iw)
  let lo := ExecFloat.Binary.fma kf (d32 P.wCL) (lq32Tab P.Ll iw)
  let c := (vl * a2Sc kk) * r
  let lo2 := ExecFloat.Binary.fma (-w) c (lo + c)
  s + lq32Tail P w lo2

/-- The small arm of `asinhf`: `u = a + a²/(1 + √(1 + a²))`, and `1 + u` as `vh + vl`. -/
def a2AsU (a : Binary32) : Binary32 :=
  ExecFloat.Binary.fma a (a / (d32 wOne32 + ExecFloat.Binary.sqrt
    (ExecFloat.Binary.fma a a (d32 wOne32)))) a

/-- `vh = 1 + u`. -/
def a2Vh (uu : Binary32) : Binary32 := d32 wOne32 + uu

/-- `vl = u - (vh - 1)`. -/
def a2Vl (uu : Binary32) : Binary32 := uu - (a2Vh uu - d32 wOne32)

/-- `asinhf` on `2^-12 ≤ |x|`, finite. -/
def a2AsinhFast (P : LQ32Words) (x : Binary32) : Binary32 :=
  let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  let a := (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  let sm := decide (ax.toNat < (0x45800000#32).toNat)
  let as := if sm = true then a else d32 wZero32
  let uu := a2AsU as
  let ah := a * d32 wQuarter32
  let vh := if sm = true then a2Vh uu else ah
  let vl := if sm = true then a2Vl uu else d32 wZero32
  let adj := if sm = true then 0#32 else 3#32
  sgnOr (a2Ker P vh vl adj) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- `s = √(x² - 1)`. -/
def a2AcS (x : Binary32) : Binary32 :=
  ExecFloat.Binary.sqrt (ExecFloat.Binary.fma x x (d32 wMOne32))

/-- `acoshf` on `1 < x`, finite. -/
def a2AcoshFast (P : LQ32Words) (x : Binary32) : Binary32 :=
  let sm := decide ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x45800000#32).toNat)
  let xs := if sm = true then x else d32 wOne32
  let sq := a2AcS xs
  let vh0 := xs + sq
  let vl0 := sq - (vh0 - xs)
  let xh := x * d32 wQuarter32
  let vh := if sm = true then vh0 else xh
  let vl := if sm = true then vl0 else d32 wZero32
  let adj := if sm = true then 0#32 else 3#32
  a2Ker P vh vl adj

/-- `u = 2a/(1 - a)`. -/
def a2AtU (a : Binary32) : Binary32 := (a + a) / (d32 wOne32 - a)

/-- `atanhf` on `2^-12 ≤ |x| ≤ 1 - 2^-22`. -/
def a2AtanhFast (P : LQ32Words) (x : Binary32) : Binary32 :=
  let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  let uu := a2AtU (ExecFloat.Binary.ofNatBits ax.toNat)
  sgnOr (a2Ker P (a2Vh uu) (a2Vl uu) 0#32 * d32 wHalf32)
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- The tests of the fast paths, on the word of `x`: `2^-12 ≤ |x| < ∞`, `1 < x < ∞`,
`2^-12 ≤ |x| ≤ 1 - 2^-22`. -/
def a2AsinhCond (x : Binary32) : Prop :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 0x39800000#32).toNat <
    (0x46000000#32).toNat
def a2AcoshCond (x : Binary32) : Prop :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 0x3f800001#32).toNat < (0x3fffffff#32).toNat
def a2AtanhCond (x : Binary32) : Prop :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 0x39800000#32).toNat <
    (0x05fffffd#32).toNat

instance (x : Binary32) : Decidable (a2AsinhCond x) := by unfold a2AsinhCond; infer_instance
instance (x : Binary32) : Decidable (a2AcoshCond x) := by unfold a2AcoshCond; infer_instance
instance (x : Binary32) : Decidable (a2AtanhCond x) := by unfold a2AtanhCond; infer_instance

/-- The whole functions: the fast path, `slow` otherwise. -/
def a2AsinhF (P : LQ32Words) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if a2AsinhCond x then a2AsinhFast P x else slow x
def a2AcoshF (P : LQ32Words) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if a2AcoshCond x then a2AcoshFast P x else slow x
def a2AtanhF (P : LQ32Words) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if a2AtanhCond x then a2AtanhFast P x else slow x

/-! ## The programs -/

/-- The kernel, on `adj`, `vl`, `vh` on top of the context. -/
def a2KerIR (P : LQ32Words) {Γ : List Ty} : Exp (.u32 :: .f32 :: .f32 :: Γ) .f32 :=
  -- ix: [adj, vl, vh]
  .note (.rem "\nlog((vh + vl)*2^adj): vh = 2^(kk - 128)*z, and j (the index into R, Lh, Ll) is") <|
  .note (.rem "the next 7 bits of its mantissa; R[j] ~ 1/z and Lh + Ll ~ -log R[j]") <|
  .let_ "ix" (.bits (v# 2))
  -- kk: [ix, adj, vl, vh]
  (.let_ "kk" (.shr (.iadd (v# 0) (.word wAdd32)) 23)
  -- iw: [kk, ix, adj, vl, vh]
  (.let_ "iw" (.shr (.iadd (v# 1) (.word wAdd32)) 16)
  -- z: [iw, kk, ix, adj, vl, vh]
  (.let_ "z" (.ofBits (.iadd (.isub (v# 2) (.shl (v# 1) 23)) (.word 0x40000000#32)))
  -- r: [z, iw, kk, ix, adj, vl, vh]
  (.let_ "r" (.ofBits (.table "" P.R (v# 1)))
  -- w: [r, z, iw, kk, ix, adj, vl, vh]
  (.note (.rem "w = z*R[j] - 1; kf = kk + adj - 128") <|
  .let_ "w" (.fma (v# 1) (v# 0) (.f32 wMOne32))
  -- kf: [w, r, z, iw, kk, ix, adj, vl, vh]
  (.let_ "kf" (.sub (.cvt (.zext (.iadd (v# 4) (v# 6)))) (.f32 w128f))
  -- s: [kf, w, r, z, iw, kk, ix, adj, vl, vh]
  (.note (.rem "s + lo = kf*log 2 + Lh + Ll, with log 2 = CH + CL; s is exact") <|
  .let_ "s" (.fma (v# 0) (.f32 P.wCH) (.ofBits (.table "" P.Lh (v# 4))))
  -- lo: [s, kf, w, r, z, iw, kk, ix, adj, vl, vh]
  (.let_ "lo" (.fma (v# 1) (.f32 P.wCL) (.ofBits (.table "" P.Ll (v# 5))))
  -- c: [lo, s, kf, w, r, z, iw, kk, ix, adj, vl, vh]
  (.note (.rem "c = vl*2^(128 - kk)*R[j]: the share of vl, as a change of w") <|
  .let_ "c" (.mul (.mul (v# 10) (.ofBits (.shl (.isub (.word 0xff#32) (v# 7)) 23))) (v# 4))
  -- lo2: [c, lo, s, kf, w, r, z, iw, kk, ix, adj, vl, vh]
  (.let_ "lo2" (.fma (.neg (v# 4)) (v# 0) (.add (v# 1) (v# 0)))
  -- w2: [lo2, c, lo, s, kf, w, r, …]
  (.note (.rem "log(1 + w) ~ C0*w + w^2*q(w), q quadratic; the result is s + (C0*w + (w^2*q +") <|
  .note (.rem "lo2))") <|
  .let_ "w2" (.mul (v# 5) (v# 5))
  -- q: [w2, lo2, c, lo, s, kf, w, r, …]
  (.let_ "q" (.fma (v# 6) (.fma (v# 6) (.f32 P.c3) (.f32 P.c2)) (.f32 P.c1))
  -- m: [q, w2, lo2, c, lo, s, kf, w, r, …]
  (.let_ "m" (.fma (v# 1) (v# 0) (v# 2))
  -- t: [m, q, w2, lo2, c, lo, s, kf, w, r, …]
  (.let_ "t" (.fma (v# 8) (.f32 P.c0) (v# 0))
  -- [t, m, q, w2, lo2, c, lo, s, kf, w, r, …]
  (.add (v# 7) (v# 0))))))))))))))))

theorem a2KerIR_eval (P : LQ32Words) {Γ : List Ty} (adj : BitVec 32) (vl vh : Binary32)
    (ρ : Env Γ) : (a2KerIR P).eval (.cons adj (.cons vl (.cons vh ρ))) = a2Ker P vh vl adj := by
  simp only [a2KerIR, Exp.eval, Exp.evalP, Env.get]
  rfl

/-- The fast path of `asinhf`, on `x` on top of the context. -/
def a2AsinhIR (P : LQ32Words) : Exp [.f32] .f32 :=
  -- ax: [x]
  .note (.rem "\nasinhf on finite |x| >= 2^-12: both arms are computed, then selected") <|
  .let_ "ax" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  -- a: [ax, x]
  (.let_ "a" (.ofBits (v# 0))
  -- sm: [a, ax, x]
  (.let_ "sm" (.expect (.ult (v# 1) (.word 0x45800000#32)) true)
  -- as: [sm, a, ax, x]
  (.note (.rem "a < 2^12: u = a + a^2/(1 + sqrt(1 + a^2)) and 1 + u = vh + vl (a large a runs") <|
  .note (.rem "this arm on 0, so no flag is raised)") <|
  .let_ "as" (.ite (v# 0) (v# 1) (.f32 wZero32))
  -- uu: [as, sm, a, ax, x]
  (.let_ "uu" (.fma (v# 0) (.div (v# 0) (.add (.f32 wOne32) (.sqrt (.fma (v# 0) (v# 0)
    (.f32 wOne32))))) (v# 0))
  -- vh0: [uu, as, sm, a, ax, x]
  (.let_ "vh0" (.add (.f32 wOne32) (v# 0))
  -- vl0: [vh0, uu, as, sm, a, ax, x]
  (.let_ "vl0" (.sub (v# 1) (.sub (v# 0) (.f32 wOne32)))
  -- ah: [vl0, vh0, uu, as, sm, a, ax, x]
  (.note (.rem "a >= 2^12: arsinh a = log(2a) = log((a/4)*2^3)") <|
  .let_ "ah" (.mul (v# 5) (.f32 wQuarter32))
  -- vh: [ah, vl0, vh0, uu, as, sm, a, ax, x]
  (.let_ "vh" (.ite (v# 5) (v# 2) (v# 0))
  -- vl: [vh, ah, vl0, vh0, uu, as, sm, a, ax, x]
  (.let_ "vl" (.ite (v# 6) (v# 2) (.f32 wZero32))
  -- adj: [vl, vh, ah, vl0, vh0, uu, as, sm, a, ax, x]
  (.let_ "adj" (.ite (v# 7) (.word 0#32) (.word 3#32))
  -- y: [adj, vl, vh, ah, vl0, vh0, uu, as, sm, a, ax, x]
  (.let_ "y" (a2KerIR P)
  -- [y, adj, vl, vh, ah, vl0, vh0, uu, as, sm, a, ax, x]
  (.ofBits (.xor (.bits (v# 0)) (.and (.bits (v# 12)) (.word 0x80000000#32)))))))))))))))

theorem a2AsinhIR_eval (P : LQ32Words) (x : Binary32) :
    (a2AsinhIR P).eval (.cons x .nil) = a2AsinhFast P x := by
  simp only [a2AsinhIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (a2KerIR P).evalP _ _ = _ from a2KerIR_eval P _ _ _ _]
  rfl

/-- The fast path of `acoshf`. -/
def a2AcoshIR (P : LQ32Words) : Exp [.f32] .f32 :=
  -- sm: [x]
  .note (.rem "\nacoshf on finite x > 1: both arms are computed, then selected") <|
  .let_ "sm" (.expect (.ult (.bits (v# 0)) (.word 0x45800000#32)) true)
  -- xs: [sm, x]
  (.let_ "xs" (.ite (v# 0) (v# 1) (.f32 wOne32))
  -- sq: [xs, sm, x]
  (.note (.rem "x < 2^12: log(x + sqrt(x^2 - 1)), the sum as vh + vl (a large x runs this arm") <|
  .note (.rem "on 1)") <|
  .let_ "sq" (.sqrt (.fma (v# 0) (v# 0) (.f32 wMOne32)))
  -- vh0: [sq, xs, sm, x]
  (.let_ "vh0" (.add (v# 1) (v# 0))
  -- vl0: [vh0, sq, xs, sm, x]
  (.let_ "vl0" (.sub (v# 1) (.sub (v# 0) (v# 2)))
  -- xh: [vl0, vh0, sq, xs, sm, x]
  (.note (.rem "x >= 2^12: arcosh x = log(2x) = log((x/4)*2^3)") <|
  .let_ "xh" (.mul (v# 5) (.f32 wQuarter32))
  -- vh: [xh, vl0, vh0, sq, xs, sm, x]
  (.let_ "vh" (.ite (v# 5) (v# 2) (v# 0))
  -- vl: [vh, xh, vl0, vh0, sq, xs, sm, x]
  (.let_ "vl" (.ite (v# 6) (v# 2) (.f32 wZero32))
  -- adj: [vl, vh, xh, vl0, vh0, sq, xs, sm, x]
  (.let_ "adj" (.ite (v# 7) (.word 0#32) (.word 3#32))
  -- [adj, vl, vh, …]
  (a2KerIR P)))))))))

theorem a2AcoshIR_eval (P : LQ32Words) (x : Binary32) :
    (a2AcoshIR P).eval (.cons x .nil) = a2AcoshFast P x := by
  simp only [a2AcoshIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (a2KerIR P).evalP _ _ = _ from a2KerIR_eval P _ _ _ _]
  rfl

/-- The fast path of `atanhf`. -/
def a2AtanhIR (P : LQ32Words) : Exp [.f32] .f32 :=
  -- a: [x]
  .note (.rem "\natanhf: log(1 + u)/2 with u = 2a/(1 - a), a = |x|, and 1 + u = vh + vl") <|
  .let_ "a" (.ofBits (.and (.bits (v# 0)) (.word 0x7fffffff#32)))
  -- uu: [a, x]
  (.let_ "uu" (.div (.add (v# 0) (v# 0)) (.sub (.f32 wOne32) (v# 0)))
  -- vh: [uu, a, x]
  (.let_ "vh" (.add (.f32 wOne32) (v# 0))
  -- vl: [vh, uu, a, x]
  (.let_ "vl" (.sub (v# 1) (.sub (v# 0) (.f32 wOne32)))
  -- adj: [vl, vh, uu, a, x]
  (.let_ "adj" (.word 0#32)
  -- y: [adj, vl, vh, uu, a, x]
  (.let_ "y" (a2KerIR P)
  -- [y, adj, vl, vh, uu, a, x]
  (.ofBits (.xor (.bits (.mul (v# 0) (.f32 wHalf32)))
    (.and (.bits (v# 6)) (.word 0x80000000#32)))))))))

theorem a2AtanhIR_eval (P : LQ32Words) (x : Binary32) :
    (a2AtanhIR P).eval (.cons x .nil) = a2AtanhFast P x := by
  simp only [a2AtanhIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (a2KerIR P).evalP _ _ = _ from a2KerIR_eval P _ _ _ _]
  rfl

/-- The whole programs, around the program `slow` of the other inputs. -/
def a2AsinhFn (P : LQ32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.word 0x46000000#32)) (a2AsinhIR P) slow⟩
def a2AcoshFn (P : LQ32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.bits (v# 0)) (.word 0x3f800001#32)) (.word 0x3fffffff#32))
    (a2AcoshIR P) slow⟩
def a2AtanhFn (P : LQ32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.word 0x05fffffd#32)) (a2AtanhIR P) slow⟩

theorem a2AsinhFn_run (P : LQ32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (a2AsinhFn P slow name).run x = a2AsinhF P slowF x := by
  have h0 := hs x
  have h1 := a2AsinhIR_eval P x
  unfold Exp.eval at h0 h1
  unfold a2AsinhFn Fn1.run Exp.eval a2AsinhF a2AsinhCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem a2AcoshFn_run (P : LQ32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (a2AcoshFn P slow name).run x = a2AcoshF P slowF x := by
  have h0 := hs x
  have h1 := a2AcoshIR_eval P x
  unfold Exp.eval at h0 h1
  unfold a2AcoshFn Fn1.run Exp.eval a2AcoshF a2AcoshCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem a2AtanhFn_run (P : LQ32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (a2AtanhFn P slow name).run x = a2AtanhF P slowF x := by
  have h0 := hs x
  have h1 := a2AtanhIR_eval P x
  unfold Exp.eval at h0 h1
  unfold a2AtanhFn Fn1.run Exp.eval a2AtanhF a2AtanhCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

end Mathri.Asinh
