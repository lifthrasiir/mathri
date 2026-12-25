/-
The core of the correctly rounded binary64 `rootn` as a MathriIR program (`rtcMagWIR`), on the
magnitude word `ax` of a finite nonzero `x` and the word of `n ≠ 0`; the shell is `rootn_p0`'s
(`Mathri.Rootn.rootnIR`):

    n = 1      → ax
    otherwise  → th, tl as `rootn_p0`'s (`Mathri.Rootn.rtTh`, `rtTl`), then `pow_cr`'s steps from
                 th, tl on (`Mathri.Pow.pcBodyW`: the overflow and underflow tests, the fast path
                 and Ziv's test), with the accurate path `rootn_accurate(W, n, ax)`

`rootn_accurate` (cold) computes `dw`, the word of `RN(|n|)`, and `qw`, that of
`q0 = 2/m` (`m` the significand of `RN(|n|)`: `q0 = RN(2^64/RN(|n|·2^sN))`), then calls
`rootn_accurate_word` (`Mathri.Rootn.rtAccIR`) on `W`, `n`, `dw`, `qw`: its word, with the flags of
its result, or, when it is `paUnd`, a failure reporting `|x|` and `RN(n)`.

The models are `rtcMagW`, `rtcMagFails`.
-/
module

public import Mathri.Rootn.F64.Fn
public import Mathri.Pow.F64.CR.FnN

@[expose] public section

namespace Mathri.Rootn

variable {nf : Bool}

open Mathri.Pow
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (l64KerN l64KerNIR l64KerNIR_eval L64Words wMinN w1076 w1024
  w2p52)
open Mathri.Exp2 (E64Words)

/-! ## The program -/

/-- `|n|`, `RN(|n|)` and `q0` before the accurate word, on `[ax, n, W]`: pushes `[q0, dN, N]`, then
`k`. -/
def rtQ0IR {t : Ty} (k : Exp [.f64, .f64, .u64, .u64, .u64, .u64] t) : Exp [.u64, .u64, .u64] t :=
  -- N: [ax, n, W]
  .note (.rem "N = |n|, dN = RN(N), q0 = 2/m with m the significand of dN") <|
  .let_ "N" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1)) (.isub (.word 0#64) (v# 1)) (v# 1))
  -- dN: [N, ax, n, W]
  (.let_ "dN" (.cvt64 (v# 0))
  -- q0 = 2/m: [dN, N, ax, n, W]
  (.let_ "q0" (.div64 (.f64 0x4000000000000000)
      (.ofBits64 (.or (.and (.bits64 (v# 0)) (.word 0xfffffffffffff#64))
          (.word 0x3ff0000000000000#64))))
  k))

/-- The accurate path's function, on `[ax, n, W]`: the word of `acc` on `W`, `n`, `dw`, `qw`, with
the flags of its result, or, when it is `paUnd`, a failure. -/
def rtAccBodyIR (nf : Bool) (acc : Exp [.u64, .u64, .u64, .u64] .u64) : Exp [.u64, .u64, .u64] .u64
    :=
  rtQ0IR
  -- aw: [q0, dN, N, ax, n, W]
  (.let_ "aw" (.call (ps := [.u64, .u64, .u64, .u64]) (params := ["qw", "dw", "n", "W"]) (if nf then
    "rootn_accurate_word_nofma" else
      "rootn_accurate_word") .dontCare acc
    (.tcons (.bits64 (v# 0)) (.tcons (.bits64 (v# 1)) (.tcons (v# 4) (.tcons (v# 5) .tnil)))))
  -- [aw, q0, dN, N, ax, n, W]
  (.note (.rem "wUnd means undecided: report |x| and n; else raise the flags of the result")
  (.ite (.eq (v# 0) (.word wUnd))
    (.fail (.tcons (.ofBits64 (v# 4)) (.tcons (.cvt64 (v# 5)) .tnil)))
    (.ite (.ult (.word 0x7fefffffffffffff#64) (v# 0))
      (.flag .overflow (.f64 0x7fe0000000000000) (v# 0))
      (.ite (.ult (v# 0) (.word 0x0010000000000001#64)) (.flag .underflow (.f64 1) (v# 0))
          (v# 0))))))

/-- The call of the accurate path on `W`, `n`, `ax`. -/
def rtAccIR' (nf : Bool) (acc : Exp [.u64, .u64, .u64, .u64] .u64) {Γ : List Ty} (W n ax : Exp Γ
    .u64) :
    Exp Γ .u64 :=
  .call (ps := [.u64, .u64, .u64]) (params := ["W", "n", "ax"]) (if nf then
    "rootn_accurate_nofma" else "rootn_accurate") .cold
      (rtAccBodyIR nf acc)
    (.tcons W (.tcons n (.tcons ax .tnil)))

/-- The steps from `th`, `tl` on, as `pow_cr`'s, on
`[tl, th, tl, p, th, nl, be, u, nh, ln, hn, l, h, x', a, n, ax]`. -/
def rtcBodyIR (nf : Bool) (acc : Exp [.u64, .u64, .u64, .u64] .u64) (E : E64Words) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64, .f64, .f64, .f64,
      .u64, .u64] .u64 :=
  .note (.rem "2^(th + tl) with the overflow and underflow tests, as in pow_cr") <|
  .ite (.lt64 (v# 1) (.f64 w1025))
    (.ite (.lt64 (.f64 wM1076) (v# 1))
      (.ite (.lt64 (.f64 wM1021) (v# 1))
        (.ite (.lt64 (v# 1) (.f64 w1023))
          -- [th, tl, th, …], then the kernel: [sb, fl, th', th, tl, th, …]
          (.note (.rem "\nFast path, then Ziv's test: if both ends of the error interval round") <|
          .note (.rem "to the") <|
          .note (.rem "same result it is correct, else the accurate path")
          (.let_ "" (v# 1)
          (.unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
          (.let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
          (.let_ "e" (.mul64 (v# 3)
              (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 4)) (.word 0x7fffffffffffffff#64)))
                  (.f64 wZ63)
                (.f64 wZ62)))
          (.let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
          -- ub: [lb, e, fl', sb, fl, th', th, tl, th, tl, p, th, nl, be, u, nh, ln, hn, l, h, x',
          -- a,
          -- n, ax]
          (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
          (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0)))
            (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 4) 12) 52))
            (rtAccIR' nf acc (pcWIR (v# 21) (v# 24)) (v# 23) (v# 24))))))))))
          (rtAccIR' nf acc (pcWIR (v# 13) (v# 16)) (v# 15) (v# 16)))
        (rtAccIR' nf acc (pcWIR (v# 13) (v# 16)) (v# 15) (v# 16)))
      (.flag .underflow (.f64 1) (.word 0#64)))
    (.flag .overflow (.f64 0x7fe0000000000000) (.word 0x7ff0000000000000#64))

/-- `th`, `tl` as `rootn_p0`'s (`rtMagIR`), context `[n, ax]`, then `k` on
`[tl, th, tl, p, th, nl, be, u, nh, ln, hn, l, h, x', a, n, ax]`. -/
def rtThTlIR (nf : Bool) (L : L64Words) {t : Ty}
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64, .f64, .f64,
      .f64, .u64, .u64] t) : Exp [.u64, .u64] t :=
  .note (.rem "th + tl = log2|x|/n in double-double, as in rootn_p0") <|
  .note (.rem "Subnormal |x| is scaled by 2^52; a is the matching exponent offset") <|
  .let_ "a" (.ite (.ult (v# 1) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ "xp" (.ite (.ult (v# 2) (.word wMinN)) (.mul64 (.ofBits64 (v# 2)) (.f64 w2p52)) (.ofBits64
      (v# 2)))
  (.unpack (names := ["h", "l"]) (l64KerNIR nf L)
  (.note (.rem "hn + ln ~ log2|x|")
  (.let_ "hn" (.add64 (v# 1) (v# 0))
  (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  (.note (.rem "\nn = nh + nl: nh = (double)n rounded, nl the exact rest (0 if |n| < 2^53)")
  (.let_ "nh" (.cvt64 (v# 6))
  (.let_ "u" (.bits64 (v# 0))
  (.let_ "be" (.and (.shr (v# 0) 52) (.word 0x7ff#64))
  (.let_ "nl" (.ite (.ult (.word 1075#64) (v# 0))
      (.cvt64 (.isub (v# 9)
        (.ite (.eq (.shr (v# 1) 63) (.word 1#64))
          (.isub (.word 0#64) (.shlv (.or (.and (v# 1) (.word 0xfffffffffffff#64))
            (.word 0x10000000000000#64)) (.isub (v# 0) (.word 1075#64))))
          (.shlv (.or (.and (v# 1) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
            (.isub (v# 0) (.word 1075#64))))))
      (.ofBits64 (.word 0#64)))
  (.note (.rem "\nth = hn/nh, tl = its error: ((hn - th*nh) + ln - th*nl)/nh")
  (.let_ "th" (.div64 (v# 5) (v# 3))
  (.let_ "p" (.mul64 (v# 0) (v# 4))
  (.let_ "tl" (.div64 (.add64 (.sub64 (.sub64 (v# 7) (v# 0)) (pdTPIR nf (v# 1) (v# 5) (v# 0)))
      (.sub64 (v# 6) (.mul64 (v# 1) (v# 2)))) (v# 5))
  (.let_ "" (v# 2)
  (.let_ "" (v# 1) k))))))))))))))))

/-- **The core of `rootn_cr`**, context `[n, ax]`. -/
def rtcMagWIR (nf : Bool) (acc : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) :
    Exp [.u64, .u64] .u64 :=
  .note (.rem "Correctly rounded |x|^(1/n) as a word; n = 1 is exact") <|
  .ite (.eq (v# 0) (.word 1#64)) (v# 1)
    (.and (rtThTlIR nf L (rtcBodyIR nf acc E)) (.word 0x7fffffffffffffff#64))

/-- The call of the core on `(ax, n)`, as the C function `name`. -/
def rtcCallIR (nf : Bool) (name : String) (acc : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words)
    (E : E64Words) {Γ : List Ty} (ax n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64]) (params := ["ax", "n"]) name .hot (rtcMagWIR nf acc L E) (.tcons ax
    (.tcons n .tnil))

/-! ## The models -/

/-- `RN(|n|)`, as the program computes it. -/
def rtDN (n : BitVec 64) : Binary64 :=
  cvt64F (if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then 0#64 - n else n)

/-- `q0 = 2/m`. -/
def rtQ0 (n : BitVec 64) : Binary64 :=
  d64 0x4000000000000000 /
    ofW64 ((word64 (rtDN n) &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64)

section
variable (pool : Nat → Binary32)

/-- The accurate word program on `W`, `n`. -/
def rtAccF (acc : Exp [.u64, .u64, .u64, .u64] .u64) (W n : BitVec 64) : BitVec 64 :=
  acc.evalP pool (.cons W (.cons n (.cons (word64 (rtDN n)) (.cons (word64 (rtQ0 n)) .nil))))

/-- The accurate path's word: `0` where it fails. -/
def rtAcW (acc : Exp [.u64, .u64, .u64, .u64] .u64) (W n : BitVec 64) : BitVec 64 :=
  if decide (rtAccF pool acc W n = wUnd) then 0#64 else rtAccF pool acc W n

/-- Where the accurate path fails. -/
def rtAcFails (acc : Exp [.u64, .u64, .u64, .u64] .u64) (W n : BitVec 64) : Bool :=
  decide (rtAccF pool acc W n = wUnd)

end

/-- **The core's word**. -/
def rtcMagW (nf : Bool) (L : L64Words) (E : E64Words) (acW : BitVec 64 → BitVec 64 → BitVec 64)
    (ax n : BitVec 64) : BitVec 64 :=
  if decide (n = 1#64) then ax
  else pcBodyW nf E (acW (pcWW ax) n) (rtTh nf L ax (cvt64F n)) (rtTl nf L ax (cvt64F n)
      (pnNl n)) &&&
    0x7fffffffffffffff#64

/-- **Where the core fails**. -/
def rtcMagFails (nf : Bool) (L : L64Words) (E : E64Words) (acF : BitVec 64 → BitVec 64 → Bool)
    (ax n : BitVec 64) : Bool :=
  if decide (n = 1#64) then false
  else pcBodyFails nf E (acF (pcWW ax) n) (rtTh nf L ax (cvt64F n)) (rtTl nf L ax (cvt64F n)
      (pnNl n))

/-! ## The program computes the models -/

private theorem ite_tf (c : Prop) [Decidable c] : (if c then true else false) = decide c := by
  by_cases h : c <;> simp [h]

section
variable (pool : Nat → Binary32)

set_option maxRecDepth 100000 in
private theorem rtcBodyIR_eval (acc : Exp [.u64, .u64, .u64, .u64] .u64) (E : E64Words)
    (tl th p th0 nl : Binary64) (be u : BitVec 64) (nh ln hn l h x' a : Binary64)
    (n ax : BitVec 64) :
    (rtcBodyIR nf acc E).evalP pool (.cons tl (.cons th (.cons tl (.cons p (.cons th0 (.cons nl
      (.cons be (.cons u (.cons nh (.cons ln (.cons hn (.cons l (.cons h (.cons x' (.cons a
      (.cons n (.cons ax .nil))))))))))))))))) =
      pcBodyW nf E (rtAcW pool acc
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64)) n)
        th tl := by
  unfold pcBodyW pcW pcLo pcHi pcWid pdFl rtAcW rtAccF rtQ0 rtDN
  simp only [rtcBodyIR, rtAccIR', rtAccBodyIR, rtQ0IR, pcWIR, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, pdEKIR_eval, ite_self, ofBits_abs, pdMAIR_eval]
  rfl

set_option maxRecDepth 100000 in
private theorem rtcBodyIR_fails {acc : Exp [.u64, .u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP pool ρ = false) (E : E64Words)
    (tl th p th0 nl : Binary64) (be u : BitVec 64) (nh ln hn l h x' a : Binary64)
    (n ax : BitVec 64) :
    (rtcBodyIR nf acc E).failsP pool (.cons tl (.cons th (.cons tl (.cons p (.cons th0 (.cons nl
      (.cons be (.cons u (.cons nh (.cons ln (.cons hn (.cons l (.cons h (.cons x' (.cons a
      (.cons n (.cons ax .nil))))))))))))))))) =
      pcBodyFails nf E (rtAcFails pool acc
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64)) n)
        th tl := by
  unfold pcBodyFails pcLo pcHi pcWid pdFl rtAcFails rtAccF rtQ0 rtDN
  simp only [rtcBodyIR, rtAccIR', rtAccBodyIR, rtQ0IR, pcWIR, Exp.failsP,
    Exp.evalP, Env.get, Env.pushT, List.reverseAux, pdEKIR_eval, pdEKIR_nf, hacc, ite_self,
    ofBits_abs, Bool.false_or, Bool.or_false, pdMAIR_eval, pdMAIR_fails]
  simp only [ite_tf, Bool.decide_eq_true]
  rfl

/-- The context after `rtThTlIR`: `[tl, th, tl, p, th, nl, be, u, nh, ln, hn, l, h, x', a, n,
ax]`. -/
def rtThTlEnv (nf : Bool) (L : L64Words) (ax n : BitVec 64) :
    Env [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64, .f64, .f64, .f64,
      .u64, .u64] :=
  let r := l64KerN nf L (pcX ax) (pcA ax)
  let hn := r.1 + r.2
  let nh := cvt64F n
  let th := rtTh nf L ax nh
  let tl := rtTl nf L ax nh (pnNl n)
  .cons tl (.cons th (.cons tl (.cons (th * nh) (.cons th (.cons (pnNl n)
    (.cons (word64 nh >>> 52 &&& 0x7ff#64) (.cons (word64 nh) (.cons nh (.cons ((r.1 - hn) + r.2)
    (.cons hn (.cons r.2 (.cons r.1 (.cons (pcX ax) (.cons (pcA ax) (.cons n (.cons ax
    .nil))))))))))))))))

set_option maxRecDepth 100000 in
theorem rtThTlIR_eval (L : L64Words) (ax n : BitVec 64) {t : Ty}
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64, .f64, .f64,
      .f64, .u64, .u64] t) :
    (rtThTlIR nf L k).evalP pool (.cons n (.cons ax .nil)) =
      k.evalP pool (rtThTlEnv nf L ax n) := by
  have hX : (if decide (ax.toNat < wMinN.toNat) = true then
      ExecFloat.Binary.ofNatBits ax.toNat * ExecFloat.Binary.ofNatBits w2p52
      else ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = pcX ax := rfl
  have hA : (if decide (ax.toNat < wMinN.toNat) = true then ExecFloat.Binary.ofNatBits w1076
      else ExecFloat.Binary.ofNatBits w1024 : Binary64) = pcA ax := rfl
  simp only [rtThTlIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdTPIR_eval]
  rw [hX, hA]
  unfold rtThTlEnv rtTl rtTh pdLn pdHn
  rw [pdLog_eq]
  rfl

set_option maxRecDepth 100000 in
theorem rtThTlIR_fails (L : L64Words) (ax n : BitVec 64) {t : Ty}
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64, .f64, .f64,
      .f64, .u64, .u64] t) :
    (rtThTlIR nf L k).failsP pool (.cons n (.cons ax .nil)) =
      k.failsP pool (rtThTlEnv nf L ax n) := by
  have hX : (if decide (ax.toNat < wMinN.toNat) = true then
      ExecFloat.Binary.ofNatBits ax.toNat * ExecFloat.Binary.ofNatBits w2p52
      else ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = pcX ax := rfl
  have hA : (if decide (ax.toNat < wMinN.toNat) = true then ExecFloat.Binary.ofNatBits w1076
      else ExecFloat.Binary.ofNatBits w1024 : Binary64) = pcA ax := rfl
  simp only [rtThTlIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    l64KerNIR_eval, l64KerNIR_nf, Bool.false_or, Bool.or_false, ite_self, pdTPIR_eval,
    pdTPIR_fails]
  rw [hX, hA]
  unfold rtThTlEnv rtTl rtTh pdLn pdHn
  rw [pdLog_eq]
  rfl

theorem rtcMagWIR_eval (acc : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words)
    (ax n : BitVec 64) :
    (rtcMagWIR nf acc L E).evalP pool (.cons n (.cons ax .nil)) =
      rtcMagW nf L E (rtAcW pool acc) ax n := by
  simp only [rtcMagWIR, Exp.evalP, Env.get, rtThTlIR_eval]
  unfold rtThTlEnv
  rw [rtcBodyIR_eval]
  unfold rtcMagW pcWW
  simp only [decide_eq_true_eq]

theorem rtcMagWIR_fails {acc : Exp [.u64, .u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP pool ρ = false) (L : L64Words) (E : E64Words) (ax n : BitVec 64) :
    (rtcMagWIR nf acc L E).failsP pool (.cons n (.cons ax .nil)) =
      rtcMagFails nf L E (rtAcFails pool acc) ax n := by
  simp only [rtcMagWIR, Exp.failsP, Exp.evalP, Env.get, rtThTlIR_fails, Bool.false_or,
    Bool.or_false]
  unfold rtThTlEnv
  rw [rtcBodyIR_fails pool hacc]
  unfold rtcMagFails pcWW
  simp only [decide_eq_true_eq]

end

end Mathri.Rootn
