/-
The binary64 `log2` as MathriIR programs, and their Lean models.

    ux = bits(x)
    1 ≤ ux ≤ bits(max finite)  → the main path (x positive finite)
    ux = ±0                    → -∞
    x = +∞                     → +∞
    otherwise                  → NaN (x < 0, -∞, NaN)

The main path scales a subnormal `x` by `2^52` (exactly), then runs the kernel on `x' = 2^k·z`,
`z ∈ [0.7, 1.4)`, with `a = 1024` (or `1076` after scaling):

    u  = bits(x') + (2^62 - OFF)             OFF = 0x3fe66aaaaaaaaaab, the word of ≈ 0.7
    kk = u >> 52 = k + 1024,  j = (u >> 45) mod 128
    z  = value of bits(x') - kk·2^52 + 2^62
    zr = z·R[j],  zl = fma(z, R[j], -zr),  wh = zr - 1      w = wh + zl = z·R[j] - 1 exactly
    s0 = (kk - a) + Lh[j]                                   exact: k + Lh[j]
    P1 = C1 + C2·w + w²·(C3 + … + C9·w^6)                   ≈ log2(1 + w)/w, as p1h + lo
    th + tl ≈ w·P1                                          th = wh·p1h, exact low part by an FMA
    h  = s0 + th,  e = (s0 - h) + th                        Fast2Sum: |th| ≤ |s0| or s0 = 0
    l  = (e + tl) + Ll[j]

* `p0` (`l64F`): `h + l`.
* `cr` (`l64CRF`): Ziv's test, `e = h·2^-63`, `lb = h + (l - e)`, `ub = h + (l + e)`; if they are
  the same word, `lb`; else the accurate path on the word of `x'`, its sign bit set when `x` was
  scaled.

The programs need FMA (`zl`, `ul`, `tl`).
-/
import Mathri.Log2.Spec
import Mathri.Log2.Red
import Mathri.IR
import Mathri.F64.Cvt

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of the fast path: the coefficients and the three tables. -/
structure L64Words where
  wC1h : Nat
  wC1l : Nat
  wC2h : Nat
  wC2l : Nat
  wC3 : Nat
  wC4 : Nat
  wC5 : Nat
  wC6 : Nat
  wC7 : Nat
  wC8 : Nat
  wC9 : Nat
  R : List (BitVec 64)
  Lh : List (BitVec 64)
  Ll : List (BitVec 64)

/-- The binary64 value of a word. -/
abbrev d64 (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w

/-- `1`. -/
def wOne64 : Nat := 0x3ff0000000000000
/-- `1024`. -/
def w1024 : Nat := 0x4090000000000000
/-- `1076 = 1024 + 52`. -/
def w1076 : Nat := 0x4090d00000000000
/-- `2^52`. -/
def w2p52 : Nat := 0x4330000000000000
/-- `2^-63`, the width of Ziv's test. -/
def wE63 : Nat := 0x3c00000000000000
/-- The word of `2^-1022`: a positive `x` below it is subnormal. -/
def wMinN : BitVec 64 := 0x0010000000000000#64

/-! ## The Lean model -/

/-- The table entry at `i mod #T`. -/
def l64Tab (T : List (BitVec 64)) (i : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD ((i.setWidth 32).toNat % T.length) 0).toNat

/-- The kernel on `x` (normal, positive) and `a = 1024` (or `1076`): `(h, l)`. -/
def l64Ker (W : L64Words) (x a : Binary64) : Binary64 × Binary64 :=
  let ix := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
  let u := (ix + wAdd)
  let kk := (u >>> 52)
  let iw := (u >>> 45)
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let r := (l64Tab W.R iw)
  let zr := (z * r)
  let zl := (ExecFloat.Binary.fma z r (-zr))
  let wh := (zr - (d64 wOne64))
  let s0 := (((cvt64F kk) - a) + (l64Tab W.Lh iw))
  let uu := ((d64 W.wC2h) * wh)
  let ul := (ExecFloat.Binary.fma (d64 W.wC2h) wh (-uu))
  let p1h := ((d64 W.wC1h) + uu)
  let p1e := (((d64 W.wC1h) - p1h) + uu)
  let q := ((d64 W.wC3) + (wh * ((d64 W.wC4) + (wh * ((d64 W.wC5) + (wh * ((d64 W.wC6) + (wh * ((d64 W.wC7) + (wh * ((d64 W.wC8) + (wh * (d64 W.wC9)))))))))))))
  let lo := ((((p1e + ul) + (d64 W.wC1l)) + (((d64 W.wC2l) * wh) + ((d64 W.wC2h) * zl))) + ((wh * (wh + (zl + zl))) * q))
  let th := (wh * p1h)
  let tl := ((ExecFloat.Binary.fma wh p1h (-th)) + (((wh + zl) * lo) + (zl * p1h)))
  let h := (s0 + th)
  let e := ((s0 - h) + th)
  (h, ((e + tl) + (l64Tab W.Ll iw)))

/-- The scaled input, `a`, and the flag of the accurate path. -/
def l64Pre (x : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat then
    (x * d64 w2p52, d64 w1076, 0x8000000000000000#64)
  else (x, d64 w1024, 0#64)

/-- `p0`'s main path. -/
def l64MainF (W : L64Words) (x : Binary64) : Binary64 :=
  let p := l64Pre x
  let r := l64Ker W p.1 p.2.1
  r.1 + r.2

/-- `cr`'s main path, for an accurate path `acc` on a word. -/
def l64CRMainF (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  let p := l64Pre x
  let r := l64Ker W p.1 p.2.1
  let e := r.1 * d64 wE63
  let lb := r.1 + (r.2 - e)
  let ub := r.1 + (r.2 + e)
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then
    acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1) ||| p.2.2)
  else lb

/-- The whole function around a main path (on finite `x > 0`). -/
def l64Shell (main : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  if (ux - 1#64).toNat < (0x7fefffffffffffff#64).toNat then main x
  else if (ux &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat then
    ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat
  else if (ux ^^^ 0x7ff0000000000000#64).toNat < (1#64).toNat then
    ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- `p0`. -/
def l64F (W : L64Words) : Binary64 → Binary64 := l64Shell (l64MainF W)

/-- `cr`. -/
def l64CRF (W : L64Words) (acc : BitVec 64 → Binary64) : Binary64 → Binary64 :=
  l64Shell (l64CRMainF W acc)

/-! ## The programs -/

/-- A table read at the word `i`. -/
def l64TabIR {Γ : List Ty} (T : List (BitVec 64)) (i : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.table T (.trunc i))

/-- The kernel on `x` on top of `a`: the tuple `(h, l)`. -/
def l64KerIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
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
  -- uu: [s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.mul64 (.f64 W.wC2h) (.var (.succ .zero)))
  -- ul: [uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.fma64 (.f64 W.wC2h) (.var (.succ (.succ .zero))) (.neg64 (.var .zero)))
  -- p1h: [ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.f64 W.wC1h) (.var (.succ .zero)))
  -- p1e: [p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.sub64 (.f64 W.wC1h) (.var .zero)) (.var (.succ (.succ .zero))))
  -- q: [p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.f64 W.wC3) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.add64 (.f64 W.wC4) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.add64 (.f64 W.wC5) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.add64 (.f64 W.wC6) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.add64 (.f64 W.wC7) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.add64 (.f64 W.wC8) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 W.wC9)))))))))))))
  -- lo: [q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.add64 (.add64 (.add64 (.var (.succ .zero)) (.var (.succ (.succ (.succ .zero))))) (.f64 W.wC1l)) (.add64 (.mul64 (.f64 W.wC2l) (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.mul64 (.f64 W.wC2h) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.mul64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.var .zero)))
  -- th: [lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ .zero)))))
  -- tl: [th, lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.fma64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ (.succ (.succ (.succ .zero))))) (.neg64 (.var .zero))) (.add64 (.mul64 (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.var (.succ .zero))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.var (.succ (.succ (.succ (.succ .zero))))))))
  -- h: [tl, th, lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ .zero)))
  -- e: [h, tl, th, lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ (.add64 (.sub64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.var .zero)) (.var (.succ (.succ .zero))))
  -- [e, h, tl, th, lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.tcons (.var (.succ .zero)) (.tcons (.add64 (.add64 (.var .zero) (.var (.succ (.succ .zero)))) (l64TabIR W.Ll (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))) .tnil)))))))))))))))))))))

theorem l64KerIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (x a : Binary64)
    (ρ : Env Γ) :
    (l64KerIR W).evalP pool (.cons x (.cons a ρ)) = ((l64Ker W x a).1, (l64Ker W x a).2, ()) := by
  simp only [l64KerIR, l64TabIR, Exp.evalP, Env.get]
  rfl

/-- `p0`'s main path. -/
def l64MainIR (W : L64Words) : Exp [.u64, .f64] .f64 :=
  .let_ (.ite (.ult (.var .zero) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ (.ite (.ult (.var (.succ .zero)) (.word wMinN)) (.mul64 (.var (.succ (.succ .zero)))
      (.f64 w2p52)) (.var (.succ (.succ .zero))))
  -- [x', a, ux, x]
  (.unpack (l64KerIR W)
  -- [l, h, x', a, ux, x]
  (.add64 (.var (.succ .zero)) (.var .zero))))

theorem l64MainIR_eval (W : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (l64MainIR W).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      l64MainF W x := by
  simp only [l64MainIR, l64MainF, l64Pre, Exp.evalP, l64KerIR_eval, Env.pushT, List.reverseAux,
    Env.get, decide_eq_true_eq]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte]

/-- `cr`'s main path, for an accurate path program on the word on top of the context. -/
def l64CRMainIR (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .f64] .f64 :=
  .let_ (.ite (.ult (.var .zero) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ (.ite (.ult (.var (.succ .zero)) (.word wMinN)) (.mul64 (.var (.succ (.succ .zero)))
      (.f64 w2p52)) (.var (.succ (.succ .zero))))
  -- [x', a, ux, x]
  (.unpack (l64KerIR W)
  -- [l, h, x', a, ux, x]
  (.let_ (.mul64 (.var (.succ .zero)) (.f64 wE63))
  -- [e, l, h, x', a, ux, x]
  (.let_ (.add64 (.var (.succ (.succ .zero))) (.sub64 (.var (.succ .zero)) (.var .zero)))
  -- [lb, e, l, h, x', a, ux, x]
  (.let_ (.add64 (.var (.succ (.succ (.succ .zero))))
      (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  -- [ub, lb, e, l, h, x', a, ux, x]
  (.ite (.ult (.word 0#64) (.xor (.bits64 (.var (.succ .zero))) (.bits64 (.var .zero))))
    (.let_ (.or (.bits64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.ite (.ult (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
          (.word wMinN)) (.word 0x8000000000000000#64) (.word 0#64)))
      (acc _))
    (.var (.succ .zero))))))))

/-- An accurate path program that computes `accF` of the word on top of its context. -/
def AccIR64 (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (accF : BitVec 64 → Binary64) : Prop :=
  ∀ (Γ : List Ty) (ρ : Env Γ) (w : BitVec 64),
    (acc Γ).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = accF w

theorem l64CRMainIR_eval (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (x : Binary64) :
    (l64CRMainIR W acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      l64CRMainF W accF x := by
  unfold AccIR64 at hacc
  simp only [l64CRMainIR, l64CRMainF, l64Pre, Exp.evalP, l64KerIR_eval, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq, hacc]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte] <;> rfl

/-- The whole program around a main path (on `[ux, x]`). -/
def l64ShellIR (main : Exp [.u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ (.bits64 (.var .zero))
  (.ite (.ult (.isub (.var .zero) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    main
    (.ite (.ult (.and (.var .zero) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.ofBits64 (.word 0xfff0000000000000#64))
      (.ite (.ult (.xor (.var .zero) (.word 0x7ff0000000000000#64)) (.word 1#64))
        (.ofBits64 (.word 0x7ff0000000000000#64))
        (.ofBits64 (.word 0x7ff8000000000000#64)))))

theorem l64ShellIR_eval {main : Exp [.u64, .f64] .f64} {mainF : Binary64 → Binary64}
    (hm : ∀ x : Binary64, main.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = mainF x)
    (x : Binary64) : (l64ShellIR main).eval (.cons x .nil) = l64Shell mainF x := by
  unfold l64ShellIR l64Shell Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hm]

/-- `p0` as a function. -/
def l64Fn (W : L64Words) (name : String) : Fn1D := ⟨name, l64ShellIR (l64MainIR W)⟩

theorem l64Fn_run (W : L64Words) (name : String) (x : Binary64) :
    (l64Fn W name).run x = l64F W x :=
  l64ShellIR_eval (fun x => l64MainIR_eval W _ x) x

/-- `cr` as a function. -/
def l64CRFn (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, l64ShellIR (l64CRMainIR W acc)⟩

theorem l64CRFn_run (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (l64CRFn W acc name).run x = l64CRF W accF x :=
  l64ShellIR_eval (fun x => l64CRMainIR_eval W hacc x) x

end Mathri.Log2
