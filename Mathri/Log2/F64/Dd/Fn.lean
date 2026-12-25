/-
**`log2` of a double-double to about `2^-100`**, the first half of the binary64 double-double mid
path (`Mathri.Exp2.DdExp` is the second): between a fast path whose Ziv test failed and the
integer accurate path, in `rootn`, `compoundn`, `pow`, `powr` and `pown`.

On `ah + al` (`ah` positive normal, `|al| ≤ ah·2^-53`) and `a = 1024` (or `1076` after a scaling
by `2^52`), the reduction and tables of `log2`'s fast path (`Mathri.Log2.l64Ker`, `L64Words`):

    u  = bits(ah) + (2^62 - OFF),  kk = u >> 52,  j = (u >> 45) mod 128
    z  = value of bits(ah) - kk·2^52 + 2^62,  r = R[j]
    zr = z·r,  zl = fma(z, r, -zr),  wh = zr - 1                exact: wh + zl = z·r - 1
    zl' = fma(al·2^e1·2^e2, r, zl)                              al, scaled as ah, times r
    zh = wh + zl',  zt = zl' - (zh - wh)                        Fast2Sum: w = zh + zt
    q  = c7 + zh·(c8 + … + zh·c12)                              Horner, in doubles
    (h, l) = c_k + zh·(h, l) for k = 6, …, 1                     double-double steps (`ddStep`)
    p  = zh·(h, l) + (zt/(1 + zh))·c1                           ≈ log2(1 + w)
    t  = (kk - a) + Lh[j]                                       exact
    (H, L) = t + p + Ll[j], by TwoSum and Fast2Sum

`al` is scaled by `2^(1024 - kk)` in two factors, `e1 = 512 - ⌊kk/2⌋` and `e2 = 512 - ⌈kk/2⌉`,
both normal: `kk` runs over `[2, 2048]`, and one factor `2^(1024 - kk)` would be `0` or `-∞` (a
NaN on `al = 0`) from `ah ≥ 1.4·2^1022` on.

`c_k = (-1)^(k+1)/(k ln 2)` (`DdWords`, `Mathri.Log2.F64.Dd.Data`). `|w| ≤ 1/256`, so the
series' truncation is below `2^-107`; the tables are within `2^-97` (`l2TabOKG` at `2^-96`, a
second check of the same words).
-/
module

public import Mathri.F64.Dd.Step
public import Mathri.Log2.F64.Fn
public import Mathri.Log2.F64.Kernel
public import Mathri.F64.Word
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Log2


open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The coefficient words of the mid path: `log2(1 + z)`'s series (`q…`, signed, double-doubles
for `k ≤ 6`) and `2^r`'s (`e1 = ln 2`, `e2 = ln² 2/2` as double-doubles, `e3 … e6` doubles). -/
structure DdWords where
  q1h : Nat
  q1l : Nat
  q2h : Nat
  q2l : Nat
  q3h : Nat
  q3l : Nat
  q4h : Nat
  q4l : Nat
  q5h : Nat
  q5l : Nat
  q6h : Nat
  q6l : Nat
  q7 : Nat
  q8 : Nat
  q9 : Nat
  q10 : Nat
  q11 : Nat
  q12 : Nat
  e1h : Nat
  e1l : Nat
  e2h : Nat
  e2l : Nat
  e3 : Nat
  e4 : Nat
  e5 : Nat
  e6 : Nat

/-! ## The checks of the coefficients -/

/-- The value of a word (`0` for an infinity or a NaN). -/
def wq (w : Nat) : ℚ := (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary64)).getD 0

/-- A double-double `(h, l)` within `2^-104` (relative) of `(-1)^(k+1)/(k ln 2)`, for `ln 2` at
both ends of `[ln2Lo, ln2Hi]`. `l ≠ 0` makes its word finite (`wq` is `0` on the others). -/
def ddQkOK (k : ℕ) (h l : ℚ) : Bool :=
  decide (l ≠ 0) && decide (|l| ≤ |h| / 2 ^ 52) &&
    [Mathri.Real.ln2Lo, Mathri.Real.ln2Hi].all fun c =>
      decide (|(h + l) * k * c - (-1) ^ (k + 1)| ≤ 1 / 2 ^ 104)

/-- **The checks of the coefficient words.** -/
def ddQOK (Q : DdWords) : Bool :=
  ddQkOK 1 (wq Q.q1h) (wq Q.q1l) && ddQkOK 2 (wq Q.q2h) (wq Q.q2l) &&
  ddQkOK 3 (wq Q.q3h) (wq Q.q3l) && ddQkOK 4 (wq Q.q4h) (wq Q.q4l) &&
  ddQkOK 5 (wq Q.q5h) (wq Q.q5l) && ddQkOK 6 (wq Q.q6h) (wq Q.q6l) &&
  [(7, Q.q7), (8, Q.q8), (9, Q.q9), (10, Q.q10), (11, Q.q11), (12, Q.q12)].all
    (fun (kq : ℕ × ℕ) => [Mathri.Real.ln2Lo, Mathri.Real.ln2Hi].all fun c =>
      decide (|wq kq.2 * kq.1 * c - (-1) ^ (kq.1 + 1)| ≤ 1 / 2 ^ 50)) &&
  decide (|wq Q.e1l| ≤ |wq Q.e1h| / 2 ^ 52) && decide (|wq Q.e2l| ≤ |wq Q.e2h| / 2 ^ 52) &&
  [Mathri.Real.ln2Lo, Mathri.Real.ln2Hi].all fun c =>
    decide (|wq Q.e1h + wq Q.e1l - c| ≤ 1 / 2 ^ 105) &&
    decide (|wq Q.e2h + wq Q.e2l - c ^ 2 / 2| ≤ 1 / 2 ^ 106) &&
    [(3, Q.e3), (4, Q.e4), (5, Q.e5), (6, Q.e6)].all (fun (kq : ℕ × ℕ) =>
      decide (|wq kq.2 - c ^ kq.1 / kq.1.factorial| ≤ c ^ kq.1 / kq.1.factorial / 2 ^ 50))

/-! ## The Lean model -/

/-- `log2(1 + z)/z`'s tail `c7 + z·(c8 + … + z·c12)`, by Horner's scheme in FMAs. -/
noncomputable def ddLogTail (Q : DdWords) (zh : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.fma (ExecFloat.Binary.fma (ExecFloat.Binary.fma
    (ExecFloat.Binary.fma (d64 Q.q12) zh (d64 Q.q11)) zh (d64 Q.q10)) zh (d64 Q.q9)) zh
    (d64 Q.q8)) zh (d64 Q.q7)

/-- The double-double series `c1 + zh·(c2 + … + zh·(c6 + zh·q))`. -/
noncomputable def ddLogSeries (Q : DdWords) (zh q : Binary64) : Binary64 × Binary64 :=
  let s6 := ddStep (d64 Q.q6h) (d64 Q.q6l) zh q (d64 0)
  let s5 := ddStep (d64 Q.q5h) (d64 Q.q5l) zh s6.1 s6.2
  let s4 := ddStep (d64 Q.q4h) (d64 Q.q4l) zh s5.1 s5.2
  let s3 := ddStep (d64 Q.q3h) (d64 Q.q3l) zh s4.1 s4.2
  let s2 := ddStep (d64 Q.q2h) (d64 Q.q2l) zh s3.1 s3.2
  ddStep (d64 Q.q1h) (d64 Q.q1l) zh s2.1 s2.2

/-- **`log2(ah + al) + 1024 - a`** as `(H, L)`. -/
noncomputable def ddLog2 (L : L64Words) (Q : DdWords) (ah al a : Binary64) : Binary64 × Binary64 :=
  let ix := word64 ah
  let u := ix + wAdd
  let kk := u >>> 52
  let iw := u >>> 45
  let z := ofW64 (ix - (kk <<< 52) + 0x4000000000000000#64)
  let r := l64Tab L.R iw
  let zr := z * r
  let zl0 := ExecFloat.Binary.fma z r (-zr)
  let wh := zr - d64 wOne64
  let zl := ExecFloat.Binary.fma ((al * ofW64 ((0x5ff#64 - (kk >>> 1)) <<< 52)) *
    ofW64 ((0x5ff#64 + (kk >>> 1) - kk) <<< 52)) r zl0
  let zh := wh + zl
  let zt := zl - (zh - wh)
  let s := ddLogSeries Q zh (ddLogTail Q zh)
  let ph := zh * s.1
  let pl := ExecFloat.Binary.fma zh s.1 (-ph)
  let pl2 := ExecFloat.Binary.fma zh s.2 pl
  let pl3 := ExecFloat.Binary.fma (zt / (d64 wOne64 + zh)) (d64 Q.q1h) pl2
  let t := (cvt64F kk - a) + l64Tab L.Lh iw
  let tl := l64Tab L.Ll iw
  let sh := t + ph
  let bb := sh - t
  let err := (t - (sh - bb)) + (ph - bb)
  let lo := err + (tl + pl3)
  let H := sh + lo
  (H, lo - (H - sh))

/-! ## The program -/

/-- **`ddLog2`** on `[ah, al, a]`: the tuple `(H, L)`. -/
def ddLog2IR (L : L64Words) (Q : DdWords) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ix: [ah, al, a]
  .note (.rem "(H, L) = log2(ah + al) + 1024 - a as a double-double,")
    <| .note (.rem "to about 2^-100: ah = 2^(kk - 1024) * z")
    <| .note (.rem "with z in [0.7, 1.4), and j the table index.")
  <| .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, ah, al, a]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, ah, al, a]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, ah, al, a]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, ah, al, a]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, ah, al, a]
  (.let_ "r" (l64TabIR L.R (v# 1))
  -- zr: [r, z, iw, kk, u, ix, ah, al, a]
  (.note (.rem "\nz * r - 1 = wh + zl0 exactly, with r = R[j].")
  <| .let_ "zr" (.mul64 (v# 1) (v# 0))
  -- zl0: [zr, r, z, iw, kk, u, ix, ah, al, a]
  (.let_ "zl0" (.fma64 (v# 2) (v# 1) (.neg64 (v# 0)))
  -- wh: [zl0, zr, r, z, iw, kk, u, ix, ah, al, a]
  (.let_ "wh" (.sub64 (v# 1) (.f64 wOne64))
  -- zl: [wh, zl0, zr, r, z, iw, kk, u, ix, ah, al, a]
  (.note (.rem "al, scaled as ah by 2^(1024 - kk) (in two factors, both normal), times r.")
    <| .note (.rem "Then w = (ah + al) / 2^(kk - 1024) * r - 1 = zh + zt.")
  <| .let_ "zl"
    (.fma64 (.mul64 (.mul64 (v# 10) (.ofBits64 (.shl (.isub (.word 0x5ff#64) (.shr (v# 6) 1))
      52))) (.ofBits64 (.shl (.isub (.iadd (.word 0x5ff#64) (.shr (v# 6) 1)) (v# 6)) 52))) (v# 3)
      (v# 1))
  -- zh: [zl, wh, zl0, zr, r, z, iw, kk, u, ix, ah, al, a]
  (.let_ "zh" (.add64 (v# 1) (v# 0))
  -- zt: [zh, zl, wh, zl0, zr, r, z, iw, kk, u, ix, ah, al, a]
  (.let_ "zt" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- q: [zt, zh, zl, wh, zl0, zr, r, z, iw, kk, u, ix, ah, al, a]
  (.note (.rem "\nSeries of log2(1 + zh) / zh: terms c7..c12 in doubles, c1..c6 in double-doubles.")
  <| .let_ "q" (.fma64 (.fma64 (.fma64 (.fma64 (.fma64 (.f64 Q.q12) (v# 1) (.f64 Q.q11)) (v# 1)
      (.f64 Q.q10)) (v# 1) (.f64 Q.q9)) (v# 1) (.f64 Q.q8)) (v# 1) (.f64 Q.q7))
  -- l0: [q, zt, zh, …]
  (.let_ "l0" (.f64 0)
  -- [l0, q, zt, zh, …]: six steps, `zh` at 1, 3, …, 11 below the pair
  (.unpack (names := ["h6", "l6"]) (ddStepIR Q.q6h Q.q6l (.succ .zero))
  (.unpack (names := ["h5", "l5"]) (ddStepIR Q.q5h Q.q5l (.succ (.succ (.succ .zero))))
  (.unpack (names := ["h4", "l4"])
      (ddStepIR Q.q4h Q.q4l (.succ (.succ (.succ (.succ (.succ .zero))))))
  (.unpack (names := ["h3", "l3"])
      (ddStepIR Q.q3h Q.q3l (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  (.unpack (names := ["h2", "l2"]) (ddStepIR Q.q2h Q.q2l
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  (.unpack (names := ["h1", "l1"]) (ddStepIR Q.q1h Q.q1l
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
  -- ph: [l1, h1, l2, h2, l3, h3, l4, h4, l5, h5, l6, h6, l0, q, zt(14), zh(15), zl, wh, zl0, zr,
  -- r, z, iw(22), kk(23), u, ix, ah, al, a(28)]
  (.note (.rem "\np = zh * (h1, l1) + zt / (1 + zh) * c1 ~ log2(1 + w).")
  <| .let_ "ph" (.mul64 (v# 15) (v# 1))
  -- pl: [ph, l1, h1, …, zh(16)]
  (.let_ "pl" (.fma64 (v# 16) (v# 2) (.neg64 (v# 0)))
  -- pl2: [pl, ph, l1, h1, …, zh(17)]
  (.let_ "pl2" (.fma64 (v# 17) (v# 2) (v# 0))
  -- pl3: [pl2, pl, ph, l1, …, zt(17), zh(18)]
  (.let_ "pl3" (.fma64 (.div64 (v# 17) (.add64 (.f64 wOne64) (v# 18))) (.f64 Q.q1h) (v# 0))
  -- t: [pl3, pl2, pl, ph, …, iw(26), kk(27), …, a(32)]
  (.note (.rem "\n(H, L) = t + p + Ll[j] with t = k + Lh[j] exact, by TwoSum and Fast2Sum.")
  <| .let_ "t" (.add64 (.sub64 (.cvt64 (v# 27)) (v# 32)) (l64TabIR L.Lh (v# 26)))
  -- tl: [t, pl3, pl2, pl, ph, …, iw(27)]
  (.let_ "tl" (l64TabIR L.Ll (v# 27))
  -- sh: [tl, t, pl3, pl2, pl, ph]
  (.let_ "sh" (.add64 (v# 1) (v# 5))
  -- bb: [sh, tl, t, pl3, pl2, pl, ph]
  (.let_ "bb" (.sub64 (v# 0) (v# 2))
  -- err: [bb, sh, tl, t, pl3, pl2, pl, ph]
  (.let_ "err" (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 7) (v# 0)))
  -- lo: [err, bb, sh, tl, t, pl3]
  (.let_ "lo" (.add64 (v# 0) (.add64 (v# 3) (v# 5)))
  -- H: [lo, err, bb, sh]
  (.let_ "H" (.add64 (v# 3) (v# 0))
  -- [H, lo, err, bb, sh]
  (.tcons (v# 0) (.tcons (.sub64 (v# 1) (.sub64 (v# 0) (v# 4))) .tnil))))))))))))))))))))))))
  ))))))))

/-! ## The program computes the model -/

theorem ddLog2IR_eval (L : L64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (ah al a : Binary64) (ρ : Env Γ) :
    (ddLog2IR L Q).evalP pool (.cons ah (.cons al (.cons a ρ))) =
      ((ddLog2 L Q ah al a).1, (ddLog2 L Q ah al a).2, ()) := by
  simp only [ddLog2IR, ddStepIR_eval, l64TabIR, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux]
  rfl

theorem ddLog2IR_fails (L : L64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (ah al a : Binary64) (ρ : Env Γ) :
    (ddLog2IR L Q).failsP pool (.cons ah (.cons al (.cons a ρ))) = false := by
  simp only [ddLog2IR, ddStepIR, l64TabIR, Exp.failsP, Bool.or_false]

end Mathri.Log2
