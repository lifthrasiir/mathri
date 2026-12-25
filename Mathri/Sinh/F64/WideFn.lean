/-
The kernel of the first stages of `sinh_cr` and `cosh_cr` (`Mathri.Sinh.quickHF`) on the whole range,
`0 ≤ a ≤ 620`. There `tp ± tm` is exact only below 3.4; a Fast2Sum keeps what it rounds off:

    h = tp ∓ tm;  d = (tp - h) ∓ tm;  l = fma(tp, qp, fma(∓tm, qm, d))

`d` takes the place of the addend that the product `tm·qm` lacks, and so costs no latency. `tp ≥ tm` asks
for `a ≥ 0`: the programs run the kernel on `|x|`.
-/
module

public import Mathri.Sinh.F64.CR.HypQuickFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.F64 (d64)

/-- The word of 620. -/
def wWideHi : BitVec 64 := 0x4083600000000000#64

/-- `l` for `sinh`: `quickSh + wideSl ≈ sinh a`. -/
def wideSl (T : List (BitVec 64)) (a : Binary64) : Binary64 :=
  let p := quickHF T a
  ExecFloat.Binary.fma p.1.1 p.1.2
    (ExecFloat.Binary.fma (-p.2.1) p.2.2 ((p.1.1 - (p.1.1 - p.2.1)) - p.2.1))

/-- `l` for `cosh`: `quickHS + wideCl ≈ cosh a`. -/
def wideCl (T : List (BitVec 64)) (a : Binary64) : Binary64 :=
  let p := quickHF T a
  ExecFloat.Binary.fma p.1.1 p.1.2
    (ExecFloat.Binary.fma p.2.1 p.2.2 ((p.1.1 - (p.1.1 + p.2.1)) + p.2.1))

/-- What the kernel leaves in scope: `[l, h, S, …, a, x]`. -/
abbrev WideCtx : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64,
  .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64, .f64]

/-- The kernel of `sinh` or `cosh` on `a`, in the context `[a, x]`, then `k`, which finds `l`, `h` and
`S` in the variables 0, 1 and 2 and `x` in the variable 20. -/
def wideKerIR (sinh : Bool) (T : List (BitVec 64)) {τ : Ty} (k : Exp WideCtx τ) :
    Exp [.f64, .f64] τ :=
  -- s: [s, a, x]
  .note (.rem "e^a/2 and e^-a/2 from one reduction a = k log2/512 + r") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wQInv) (.f64 wQSHb))
  -- k: [k, s, a, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wQSHb))
  -- r: [r, k, s, a, x]
  (.let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 wQL2L) (.fma64 (.neg64 (v# 0)) (.f64 wQL2H) (v# 2)))
  -- v: [v, r, k, s, a, x]
  (.let_ "v" (.bits64 (v# 2))
    (quickTabIR T
    -- u: [u, lp, tp, i, v, r, k, s, a, x]
    (.note (.rem "v ends in n - 512, u = -1024 - v in -n - 512: tp, tm = 2^(+-n/512)/2") <|
    .let_ "u" (.isub (.word 0xfffffffffffffc00#64) (v# 3))
      (quickTabIR T
      -- r2: [r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.note (.rem "e^(+-r) - 1 = r^2 (e +- o) +- r: even part e, odd part o") <|
      .let_ "r2" (.mul64 (v# 8) (v# 8))
      -- e: [e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.let_ "e" (.fma64 (v# 0) (.f64 wQC4) (.f64 wQC2))
      -- o: [o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.let_ "o" (.mul64 (.f64 wQC3) (v# 10))
      -- qp: [qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.let_ "qp" (.fma64 (v# 2) (.add64 (v# 1) (v# 0)) (.add64 (v# 11) (.fma64 (v# 7) (v# 11) (v# 7))))
      -- qm: [qm, qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.let_ "qm" (.fma64 (v# 3) (.sub64 (v# 2) (v# 1))
          (.sub64 (.fma64 (.neg64 (v# 4)) (v# 12) (v# 4)) (v# 12)))
      -- S: [S, qm, qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.note (.rem "h + l: (tp + tp qp) - (tm + tm qm) for sinh, the sum of the two for cosh") <|
      .let_ "S" (.add64 (v# 10) (v# 6))
      -- h: [h, S, qm, qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.let_ "h" (if sinh then .sub64 (v# 11) (v# 7) else (v# 0))
      -- l: [l, h, S, qm, qp, o, e, r2, lm, tm, i', u, lp, tp, i, v, r, k, s, a, x]
      (.let_ "l" (.fma64 (v# 12) (v# 3)
          (if sinh then .fma64 (.neg64 (v# 8)) (v# 2) (.sub64 (.sub64 (v# 12) (v# 0)) (v# 8))
            else .fma64 (v# 8) (v# 2) (.add64 (.sub64 (v# 12) (v# 0)) (v# 8))))
        k))))))))))))))

end Mathri.Sinh
