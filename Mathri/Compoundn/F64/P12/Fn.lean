/-
The binary64 `compoundn` within `2^12` ulp: the Lean model and the program of its core, on `x`
(finite, `-1 < x`) and the word `n` (nonzero), with `pow`'s `p12` kernels (`Mathri.Pow.p12Log`,
`Mathri.Exp2.e64p1F`):

    |x| < 2^-450 or |n| > 2^53   → the core of `compoundn_p0`, cold
    otherwise                    → `t = fma(nd, Lk, nd·ck)` and `2^t` by `exp2_p1`'s fast path
                                   (`exp2_p0` cold from `|t| = 1012` on), `nd = (double)n`

where `Lk + ck ≈ log2(1 + x)`:

    |x| < 2^-25   Lk = RN(h + l), (h, l) `log2p1_cr`'s small arm (`cnSm`), ck = 0
    otherwise     (X, T) with X + T = 1 + x (`Mathri.Log1p.log1pT`), c = RN(T/X) (0 from 2^1022),
                  Lk = `log2_p1`'s fast path on X (`p12Log`), ck = RN(c·K)
-/
module

public import Mathri.Compoundn.F64.Fn
public import Mathri.Pow.F64.P12.Fn

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2p1 (wKh wKl wK2 wK3)
open Mathri.Log2 (LQ64Words L64Words wMinN w2p52 lq64FastIR)
open Mathri.Exp2 (E64Words e64p1F)

/-! ## The models -/

/-- `(Lk, ck)`, `Lk + ck ≈ log2(1 + x)` for `2^-450 ≤ |x|`. -/
noncomputable def cqLK (P : LQ64Words) (x : Binary64) : Binary64 × Binary64 :=
  if decide ((absW x).toNat < (BitVec.ofNat 64 wSmall).toNat) then
    let h := x * d64 wKh
    let l := fmsN false x (d64 wKh) h + x * (d64 wKl + x * (d64 wK2 + x * d64 wK3))
    (h + l, d64 wZero64)
  else
    (p12Log P (word64 (Mathri.Log1p.log1pT x).1), cnC x * d64 wKh)

/-- The exponent `t = fma(nd, Lk, nd·ck)`. -/
noncomputable def cqT (P : LQ64Words) (x nd : Binary64) : Binary64 :=
  ExecFloat.Binary.fma nd (cqLK P x).1 (nd * (cqLK P x).2)

/-- The core below `|n| = 2^53`: `2^t` by `exp2_p1`, `nd = (double)n`. -/
noncomputable def cqMagS (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (x nd : Binary64) :
    Binary64 :=
  e64p1F W T (cqT P x nd)

/-- The words for which the fast path runs: `2^-450 ≤ |x|` and `|n| ≤ 2^53`. -/
def cqFast (x : Binary64) (n : BitVec 64) : Bool :=
  if decide ((absW x).toNat < (BitVec.ofNat 64 wTiny).toNat) then false else pqnSmall n

/-- **The core's word**: `(1 + x)^n` for a finite `x > -1` and `n ≠ 0`, below `2^63`. -/
noncomputable def cqMagW (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words)
    (E : E64Words) (x : Binary64) (n : BitVec 64) : BitVec 64 :=
  if cqFast x n then word64 (cqMagS P W T x (cvt64F n)) &&& 0x7fffffffffffffff#64
  else cnMagW false L E x n

/-! ## The programs -/

/-- `(Lk, ck)`, context `[ax, x, …]`. -/
def cqLKIR (P : LQ64Words) {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "(Lk, ck) with log2(1 + x) = Lk + ck nearly.") <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 wSmall)))
    -- h: [h, ax, x, …]
    (.note (.rem "|x| < 2^-25: the series of log2(1 + x).") <|
     .let_ "h" (.mul64 (v# 1) (.f64 wKh))
    -- l: [l, h, ax, x, …]
    (.let_ "l" (.add64 (fmsNIR false (v# 2) (.f64 wKh) (v# 0))
        (.mul64 (v# 2) (.add64 (.f64 wKl)
          (.mul64 (v# 2) (.add64 (.f64 wK2) (.mul64 (v# 2) (.f64 wK3)))))))
    (.tcons (.add64 (v# 1) (v# 0)) (.tcons (.f64 wZero64) .tnil))))
    -- [T, X, ax, x, …]
    (.note (.rem "\nOtherwise X + T = 1 + x; ck = T/(X ln 2) corrects log2(X).") <|
     .unpack (names := ["X", "T"]) Mathri.Log1p.log1pTIR
    -- c: [c, T, X, ax, x, …]
    (.let_ "c" (.div64 (.ite (.ult (v# 2) (.word 0x7fd0000000000000#64)) (v# 0) (.f64 wZero64)) (v# 1))
    -- ck: [ck, c, T, X, ax, x, …]
    (.let_ "ck" (.mul64 (v# 0) (.f64 wKh))
    -- wX: [wX, ck, c, T, X, …]
    (.note (.rem "log2(X); a subnormal X is scaled by 2^52 and 52 subtracted afterwards.") <|
     .let_ "wX" (.bits64 (v# 3))
    -- s: [s, wX, ck, …]
    (.let_ "s" (.ult (v# 0) (.word wMinN))
    -- x': [x', s, wX, ck, …]
    (.let_ "xp" (.ite (v# 0) (.mul64 (.ofBits64 (v# 1)) (.f64 w2p52)) (.ofBits64 (v# 1)))
    -- L': [L', x', s, wX, ck, …]
    (.let_ "Lp" (lq64FastIR P)
    -- Lk: [Lk, L', x', s, wX, ck, …]
    (.let_ "Lk" (.ite (v# 2) (.sub64 (v# 0) (.f64 wD52)) (v# 0))
    (.tcons (v# 0) (.tcons (v# 5) .tnil))))))))))

/-- The fast path, context `[x, nd]`. -/
def cqCoreIR (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) : Exp [.f64, .f64] .u64 :=
  -- ax: [ax, x, nd]
  .note (.rem "(1 + x)^n = 2^t with t = nd*(Lk + ck).") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  -- [ck, Lk, ax, x, nd]
  (.unpack (names := ["Lk", "ck"]) (cqLKIR P)
  -- p: [p, ck, Lk, ax, x, nd]
  (.note (.rem "t = fma(nd, Lk, nd*ck), then 2^t.") <|
   .let_ "p" (.mul64 (v# 4) (v# 0))
  -- t: [t, p, ck, Lk, ax, x, nd]
  (.let_ "t" (.fma64 (v# 5) (v# 2) (v# 0))
  (.and (.bits64 (pqExpIR W T)) (.word 0x7fffffffffffffff#64)))))

/-- The core, context `[n, x]`. -/
def cqMagIR (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words) (E : E64Words) :
    Exp [.u64, .f64] .u64 :=
  .note (.rem "Fast path for |x| >= 2^-450 and |n| <= 2^53; otherwise the FMA-free general") <|
  .note (.rem "core.") <|
  .ite (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
        (.word (BitVec.ofNat 64 wTiny)))
      (.bconst false) (.ult (.iadd (v# 0) (.word 0x20000000000000#64)) (.word 0x40000000000001#64)))
    (.call (ps := [.f64, .f64]) (params := ["nd", "x"]) "compoundn_core_p12_main" .hot (cqCoreIR P W T)
      (.tcons (.cvt64 (v# 0)) (.tcons (v# 1) .tnil)))
    (.call (ps := [.f64, .u64]) (params := ["x", "n"]) "compoundn_core_p12_big" .cold
      (cnMagWIR false L E) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- The call of the core on `(x, n)`. -/
def cqCallIR (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words) (E : E64Words)
    {Γ : List Ty} (x : Exp Γ .f64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.f64, .u64]) (params := ["x", "n"]) "compoundn_core_p12" .hot (cqMagIR P W T L E)
    (.tcons x (.tcons n .tnil))

/-! ## The programs compute the models -/

set_option maxRecDepth 100000 in
private theorem cqLKIR_eval (P : LQ64Words) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (cqLKIR P (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (absW x) (.cons x ρ)) =
      ((cqLK P x).1, (cqLK P x).2, ()) := by
  unfold cqLKIR cqLK
  by_cases hs : (absW x).toNat < (BitVec.ofNat 64 wSmall).toNat
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true hs, ite_true,
      fmsNIR_eval]
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_false hs,
      Bool.false_eq_true, ite_false, Mathri.Log1p.log1pTIR_eval, lq64FastIR_eval']
    unfold p12Log cnC
    simp [word64, ofW64]

set_option maxRecDepth 100000 in
private theorem cqCoreIR_eval (P : LQ64Words) (W : E64Words) (T : List (BitVec 64))
    (x nd : Binary64) :
    (cqCoreIR P W T).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons nd .nil)) =
      word64 (cqMagS P W T x nd) &&& 0x7fffffffffffffff#64 := by
  have hc := cqLKIR_eval P (Γ := [.f64]) x (.cons nd .nil)
  simp only [cqCoreIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, hc, pqExpIR_eval]
  unfold cqMagS cqT
  rfl

set_option maxRecDepth 100000 in
private theorem cqMagIR_eval (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words)
    (E : E64Words) (x : Binary64) (n : BitVec 64) :
    (cqMagIR P W T L E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      cqMagW P W T L E x n := by
  have hb : (Exp.call (ps := [.f64, .u64]) (params := ["x", "n"])
      "compoundn_core_p12_big" .cold (cnMagWIR false L E)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)) : Exp [.u64, .f64] .u64).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      cnMagW false L E x n := cnMagWIR_eval L E x n
  have hc : (Exp.call (ps := [.f64, .f64]) (params := ["nd", "x"])
      "compoundn_core_p12_main" .hot (cqCoreIR P W T)
      (.tcons (.cvt64 (v# 0)) (.tcons (v# 1) .tnil)) : Exp [.u64, .f64] .u64).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      word64 (cqMagS P W T x (cvt64F n)) &&& 0x7fffffffffffffff#64 :=
    cqCoreIR_eval P W T x (cvt64F n)
  unfold cqMagIR cqMagW
  generalize (Exp.call (ps := [.f64, .u64]) (params := ["x", "n"])
      "compoundn_core_p12_big" .cold (cnMagWIR false L E)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)) : Exp [.u64, .f64] .u64) = D at hb ⊢
  generalize (Exp.call (ps := [.f64, .f64]) (params := ["nd", "x"])
      "compoundn_core_p12_main" .hot (cqCoreIR P W T)
      (.tcons (.cvt64 (v# 0)) (.tcons (v# 1) .tnil)) : Exp [.u64, .f64] .u64) = C at hc ⊢
  simp only [Exp.evalP, Env.get] at hb hc ⊢
  rw [hb, hc]
  unfold cqFast pqnSmall
  rfl

theorem cqCallIR_ok (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words)
    (E : E64Words) : CnMagOK (fun x n => cqCallIR P W T L E x n) (cqMagW P W T L E) := by
  intro Γ x n ρ
  unfold cqCallIR
  rw [show ∀ (B : Exp [.u64, .f64] .u64),
      (Exp.call (ps := [.f64, .u64]) (params := ["x", "n"])
      "compoundn_core_p12" .hot B (.tcons x (.tcons n .tnil))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      B.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (.cons (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil)) from fun _ => rfl,
    cqMagIR_eval]

end Mathri.Compoundn
