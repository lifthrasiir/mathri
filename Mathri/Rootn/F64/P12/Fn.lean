/-
The binary64 `rootn` within `2^12` ulp: the Lean model and the program of its core, on the magnitude
word `ax` of `x` (finite, nonzero) and the word `n` (nonzero), with `pow`'s `p12` kernels
(`Mathri.Pow.pqMagS`):

    |n| ≤ 2^53    → t = log2 a / (double)n, then `exp2_p1`'s fast path on t
                    (`exp2_p0` cold from `|t| = 1012` on)
    otherwise     → the core of `rootn_p0`, cold.

`(double)n` is exact for `|n| ≤ 2^53`, so `t` is one rounding of `log2 a / n`.
-/
module

public import Mathri.Rootn.F64.Fn
public import Mathri.Pow.F64.P12.Fn

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Pow
open Mathri.Log2 (LQ64Words L64Words wMinN w2p52)
open Mathri.Exp2 (E64Words e64p1F)

/-- The core below `|n| = 2^53`: `2^(log2 a / n)` by `exp2_p1`, `nd = (double)n`. -/
def rqMagS (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (ax : BitVec 64) (nd : Binary64) :
    Binary64 :=
  e64p1F W T (p12Log P ax / nd)

/-- **The core's word**: `|x|^(1/n)` for the magnitude word `ax` of a finite nonzero `x` and
`n ≠ 0`, below `2^63`. -/
def rqMagW (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words) (E : E64Words)
    (ax n : BitVec 64) : BitVec 64 :=
  if pqnSmall n then word64 (rqMagS P W T ax (cvt64F n)) &&& 0x7fffffffffffffff#64
  else rtMagW false L E ax n

/-- The core below `2^53`, context `[nd, ax]`. -/
def rqCoreIR (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) : Exp [.f64, .u64] .u64 :=
  -- s: [nd, ax]; x': [s, nd, ax]; L': [x', s, nd, ax]; L: [L', x', s, nd, ax]
  .note (.rem "|x|^(1/n) = 2^t, t = log2|x|/nd with nd = (double)n exact") <|
  .note (.rem "Subnormal |x| is scaled by 2^52 first, and 52 is subtracted from the log") <|
  .let_ "s" (.ult (v# 1) (.word wMinN))
  (.let_ "xp" (.ite (v# 0) (.mul64 (.ofBits64 (v# 2)) (.f64 w2p52)) (.ofBits64 (v# 2)))
  (.let_ "Lp" (Mathri.Log2.lq64FastIR P)
  (.let_ "L" (.ite (v# 2) (.sub64 (v# 0) (.f64 wD52)) (v# 0))
  -- t: [L, L', x', s, nd, ax]
  (.let_ "t" (.div64 (v# 0) (v# 4))
  (.and (.bits64 (pqExpIR W T)) (.word 0x7fffffffffffffff#64))))))

/-- The core, context `[n, ax]`. -/
def rqMagIR (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words) (E : E64Words) :
    Exp [.u64, .u64] .u64 :=
  .note (.rem "|n| <= 2^53: fast core on (double)n; larger n take a cold general core") <|
  .ite (.ult (.iadd (v# 0) (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
    (.call (ps := [.u64, .f64]) (params := ["ax", "nd"]) "rootn_core_p12_main" .hot (rqCoreIR P W T)
      (.tcons (v# 1) (.tcons (.cvt64 (v# 0)) .tnil)))
    (.call (ps := [.u64, .u64]) (params := ["ax", "n"]) "rootn_core_p12_big" .cold
      (rtMagWIR false L E)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- The call of the core on `(ax, n)`. -/
def rqCallIR (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words) (E : E64Words)
    {Γ : List Ty} (ax : Exp Γ .u64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64]) (params := ["ax", "n"]) "rootn_core_p12" .hot (rqMagIR P W T L E)
    (.tcons ax (.tcons n .tnil))

/-! ## The programs compute the models -/

set_option maxRecDepth 100000 in
private theorem rqCoreIR_eval (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (ax : BitVec 64)
    (nd : Binary64) :
    (rqCoreIR P W T).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons nd (.cons ax .nil)) =
      word64 (rqMagS P W T ax nd) &&& 0x7fffffffffffffff#64 := by
  simp only [rqCoreIR, Exp.evalP, Env.get, lq64FastIR_eval', pqExpIR_eval]
  unfold rqMagS p12Log
  by_cases hs : ax.toNat < wMinN.toNat <;> simp [hs, word64, ofW64]

set_option maxRecDepth 100000 in
private theorem rqMagIR_eval (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words)
    (E : E64Words) (ax n : BitVec 64) :
    (rqMagIR P W T L E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ax .nil)) =
      rqMagW P W T L E ax n := by
  have hb : (Exp.call (ps := [.u64, .u64]) (params := ["ax", "n"]) "rootn_core_p12_big" .cold
    (rtMagWIR false L E)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)) : Exp [.u64, .u64] .u64).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ax .nil)) =
      rtMagW false L E ax n :=
    rtCallIR_ok false "rootn_core_p12_big" L E (Γ' := [.u64, .u64]) (v# 1) (v# 0)
      (.cons n (.cons ax .nil))
  have hc : (Exp.call (ps := [.u64, .f64]) (params := ["ax", "nd"]) "rootn_core_p12_main" .hot
    (rqCoreIR P W T)
      (.tcons (v# 1) (.tcons (.cvt64 (v# 0)) .tnil)) : Exp [.u64, .u64] .u64).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ax .nil)) =
      word64 (rqMagS P W T ax (cvt64F n)) &&& 0x7fffffffffffffff#64 :=
    (rqCoreIR_eval P W T ax (cvt64F n))
  unfold rqMagIR rqMagW
  generalize (Exp.call (ps := [.u64, .u64]) (params := ["ax", "n"]) "rootn_core_p12_big" .cold
    (rtMagWIR false L E)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)) : Exp [.u64, .u64] .u64) = D at hb ⊢
  generalize (Exp.call (ps := [.u64, .f64]) (params := ["ax", "nd"]) "rootn_core_p12_main" .hot
    (rqCoreIR P W T)
      (.tcons (v# 1) (.tcons (.cvt64 (v# 0)) .tnil)) : Exp [.u64, .u64] .u64) = C at hc ⊢
  simp only [Exp.evalP, Env.get] at hb hc ⊢
  rw [hb, hc]
  unfold pqnSmall
  rfl

theorem rqCallIR_ok (P : LQ64Words) (W : E64Words) (T : List (BitVec 64)) (L : L64Words)
    (E : E64Words) : PnMagOK (fun ax n => rqCallIR P W T L E ax n) (rqMagW P W T L E) := by
  intro Γ' ax n ρ
  unfold rqCallIR
  rw [show ∀ (B : Exp [.u64, .u64] .u64),
      (Exp.call (ps := [.u64, .u64]) (params := ["ax", "n"]) "rootn_core_p12" .hot B (.tcons ax
        (.tcons n .tnil))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      B.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (.cons (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil)) from fun _ => rfl,
    rqMagIR_eval]

end Mathri.Rootn
