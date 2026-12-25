/-
The core of the correctly rounded binary64 `pown` as a MathriIR program (`pncMagWIR`), on the
magnitude word `ax` of a finite nonzero `x` and the word of `n ≠ 0`:

    |n| ≤ 2^53     → `pow`'s core on `(ax, RN(n))` (`n` is exact), as the C function `pow_core_cr`
    otherwise      → `th`, `tl` as `p0`'s (`Mathri.Pow.pnMagWord`), then `pow`'s steps from
                     `th`, `tl` on (`Mathri.Pow.pcBodyW`), with the accurate path on
                     `Y = |n|`, `E = 1075` and the sign of `n` at `2048`

The accurate path of the second case is the cold C function `pown_accurate(W, n, ax, nh, nl)`: the
word of `acc` (`pow_accurate_int`, the integer path, shared with `pow`), or, when that is `paUnd`,
a failure that
reports `|x|`, `nh` and `nl` (`n = nh + nl`). There is no exact path: `x^n` is never a binary64 nor
a midpoint there unless it overflows or underflows far below `2^-1075`.

The models are `pncMagW`, `pncMagFails`; `pncBigIR_eval`, `pncBigIR_fails` prove that the second
case computes them.
-/
module

public import Mathri.Pow.F64.CR.FnEval
public import Mathri.Pow.F64.CoreN

@[expose] public section

namespace Mathri.Pow

open Mathri.Log2 (l64KerN l64KerNIR l64KerNIR_eval l64KerN_main)
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words e64Ker e64KerIR e64KerIR_eval)
open Mathri.Log2 (L64Words l64Ker l64KerIR l64KerIR_eval wMinN w1076 w1024 w2p52)

variable {nf : Bool}

/-! ## The program -/

/-- The accurate path's function for `pown`, on `[nl, nh, ax, n, W]`: the word of `acc` on `W`,
`|n|` and `1075` (`+ 2048` for `n < 0`), with the exception flags of its result, or, when it is
`paUnd`, a failure. -/
def pncAccBodyIR (acc : Exp [.u64, .u64, .u64] .u64) : Exp [.f64, .f64, .u64, .u64, .u64] .u64 :=
  -- aw: [nl, nh, ax, n, W]
  .note (.rem "The integer path on x's word, |n| and n's sign as the sign-exponent word.") <|
  .let_ "aw" (.call (ps := [.u64, .u64, .u64]) (params := ["ye", "ym", "xw"])
    "pow_accurate_int" .cold acc
    (.tcons (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 3)) (.word 3123#64) (.word 1075#64))
      (.tcons (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 3)) (.isub (.word 0#64) (v# 3)) (v# 3))
      (.tcons (v# 4) .tnil))))
  -- [aw, nl, nh, ax, n, W]
  (.note (.rem "Undecided marker: fail, reporting x and n.") <|
  .ite (.eq (v# 0) (.word wUnd))
    (.fail (.tcons (.ofBits64 (v# 3)) (.tcons (v# 2) (.tcons (v# 1) .tnil))))
    (.note (.rem "Raise the overflow or underflow exception that the result calls for.") <|
    .ite (.ult (.word 0x7fefffffffffffff#64) (v# 0))
      (.flag .overflow (.f64 0x7fe0000000000000) (v# 0))
      -- underflow at or below `2^-1022`: a result of `2^-1022` may be tiny after rounding
      (.ite (.ult (v# 0) (.word 0x0010000000000001#64)) (.flag .underflow (.f64 1) (v# 0)) (v# 0))))

/-- The call of `pown`'s accurate path on `W`, `n`, `ax`, `nh`, `nl`. -/
def pncAccIR (acc : Exp [.u64, .u64, .u64] .u64) {Γ : List Ty} (W n ax : Exp Γ .u64)
    (nh nl : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64, .u64, .f64, .f64]) (params := ["xw", "n", "ax", "nh", "nl"])
    "pown_accurate" .cold (pncAccBodyIR acc)
    (.tcons W (.tcons n (.tcons ax (.tcons nh (.tcons nl .tnil)))))

/-- The steps from `th`, `tl` on, as `pow`'s (`pcBodyIR`), on
`[tl, th, c, th0, nl, be, u, nh, ln, hn, l, h, x', a, n, ax]`. -/
def pncBodyIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (E : E64Words) :
    Exp [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64,
      .u64] .u64 :=
  .note (.rem "th >= 1025 overflows, th <= -1076 underflows to 0. The fast path covers") <|
  .note (.rem "-1021 < th < 1023; the accurate path covers the rest.") <|
  .ite (.lt64 (v# 1) (.f64 w1025))
    (.ite (.lt64 (.f64 wM1076) (v# 1))
      (.ite (.lt64 (.f64 wM1021) (v# 1))
        (.ite (.lt64 (v# 1) (.f64 w1023))
          -- [th, tl, th, …], then the kernel: [sb, fl, th', th, tl, th, …]
          (.note (.rem "2^th = 2^k*(thp + fl): the exponential kernel; then Ziv's test.") <|
          .let_ "" (v# 1)
          (.unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
          -- fl': [sb, fl, th', th, tl, …]
          (.let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
          -- e = th'·E: [fl', sb, fl, th', th, …]
          (.let_ "e" (.mul64 (v# 3)
              (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 4)) (.word 0x7fffffffffffffff#64))) (.f64 wZ63)
                (.f64 wZ62)))
          -- lb: [e, fl', sb, fl, th', …]
          (.let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
          -- ub: [lb, e, fl', sb, fl, th', th, tl, th, c, th0, nl, be, u, nh, ln, hn, l, h, x', a,
          -- n, ax]
          (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
          (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0)))
            (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 4) 12) 52))
            (pncAccIR acc (pcWIR (v# 20) (v# 23)) (v# 22) (v# 23) (v# 15) (v# 12)))))))))
          (pncAccIR acc (pcWIR (v# 12) (v# 15)) (v# 14) (v# 15) (v# 7) (v# 4)))
        (pncAccIR acc (pcWIR (v# 12) (v# 15)) (v# 14) (v# 15) (v# 7) (v# 4)))
      (.flag .underflow (.f64 1) (.word 0#64)))
    (.flag .overflow (.f64 0x7fe0000000000000) (.word 0x7ff0000000000000#64))

/-- The core for `|n| > 2^53`, context `[n, ax]`: `th`, `tl` as `p0`'s, then `pncBodyIR`. -/
def pncBigIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) :
    Exp [.u64, .u64] .u64 :=
  -- a: [n, ax]
  .note (.rem "Scale a subnormal x by 2^52; a is the exponent offset for the log2 kernel.") <|
  .let_ "a" (.ite (.ult (v# 1) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  -- x': [a, n, ax]
  (.let_ "xp" (.ite (.ult (v# 2) (.word wMinN)) (.mul64 (.ofBits64 (v# 2)) (.f64 w2p52)) (.ofBits64 (v# 2)))
  -- [x', a, n, ax]
  (.note (.rem "(h, l) is log2 x.") <|
  .unpack (names := ["h", "l"]) (l64KerNIR nf L)
  -- hn: [l, h, x', a, n, ax]
  (.let_ "hn" (.add64 (v# 1) (v# 0))
  -- ln: [hn, l, h, x', a, n, ax]
  (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- nh: [ln, hn, l, h, x', a, n, ax]
  (.note (.rem "n = nh + nl exactly: nh = RN(n), nl the rest.") <|
  .let_ "nh" (.cvt64 (v# 6))
  -- u: [nh, ln, hn, l, h, x', a, n, ax]
  (.let_ "u" (.bits64 (v# 0))
  -- be: [u, nh, ln, hn, l, h, x', a, n, ax]
  (.let_ "be" (.and (.shr (v# 0) 52) (.word 0x7ff#64))
  -- nl: [be, u, nh, ln, hn, l, h, x', a, n, ax]
  (.let_ "nl" (.ite (.ult (.word 1075#64) (v# 0))
      (.cvt64 (.isub (v# 9)
        (.ite (.eq (.shr (v# 1) 63) (.word 1#64))
          (.isub (.word 0#64) (.shlv (.or (.and (v# 1) (.word 0xfffffffffffff#64))
            (.word 0x10000000000000#64)) (.isub (v# 0) (.word 1075#64))))
          (.shlv (.or (.and (v# 1) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
            (.isub (v# 0) (.word 1075#64))))))
      (.ofBits64 (.word 0#64)))
  -- th0: [nl, be, u, nh, ln, hn, l, h, x', a, n, ax]
  (.note (.rem "th + tl = (nh + nl)*(h + l), the exponent of the result.") <|
  .let_ "th0" (.mul64 (v# 3) (v# 5))
  -- c: [th0, nl, be, u, nh, ln, hn, …]
  (.let_ "c" (.mul64 (v# 1) (v# 6))
  -- th: [c, th0, nl, be, u, nh, ln, hn, …]
  (.let_ "th" (.add64 (v# 1) (v# 0))
  -- tl: [th, c, th0, nl, be, u, nh, ln, hn, …]
  (.let_ "tl" (.add64 (.add64 (pdTPIR nf (v# 6) (v# 8) (v# 2)) (.mul64 (v# 6) (v# 7)))
    (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)))
  (pncBodyIR nf acc E)))))))))))))

/-- The whole core, context `[n, ax]`: `pow`'s core (the C function `powName`, with `pow`'s
accurate and exact paths `accP`, `ex`) for `|n| ≤ 2^53`, else `pncBigIR`. -/
def pncMagWIR (nf : Bool) (powName : String) (accP : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64)
    (acc : Exp [.u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) : Exp [.u64, .u64] .u64 :=
  .note (.rem "|n| <= 2^53: n is exact as a double, so use pow's core; else the long form.") <|
  .ite (.ult (.iadd (v# 0) (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
    (pcCallIR nf powName accP ex L E (v# 1) (.cvt64 (v# 0)))
    (.and (pncBigIR nf acc L E) (.word 0x7fffffffffffffff#64))

/-- The call of the core on `(ax, n)`, as the C function `name`. -/
def pncCallIR (nf : Bool) (name powName : String) (accP : Exp [.u64, .u64, .u64] .u64)
    (ex : Exp [.f64, .u64] .u64) (acc : Exp [.u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words)
    {Γ : List Ty} (ax : Exp Γ .u64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64]) (params := ["ax", "n"]) name .hot
    (pncMagWIR nf powName accP ex acc L E)
    (.tcons ax (.tcons n .tnil))

/-! ## The models -/

/-- `Y = |n|` as a word. -/
def pncY (n : BitVec 64) : BitVec 64 :=
  if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then 0#64 - n else n

/-- `E`: `1075`, plus `2048` for `n < 0`. -/
def pncE (n : BitVec 64) : BitVec 64 :=
  if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then 3123#64 else 1075#64

/-- `|n| ≤ 2^53`, as the program tests it. -/
def pncSmall (n : BitVec 64) : Bool :=
  decide ((n + 0x20000000000000#64).toNat < (0x40000000000001#64).toNat)

section
variable (pool : Nat → Binary32)

/-- The accurate path's word program on `W`, `|n|`, `E`. -/
def pncAccF (acc : Exp [.u64, .u64, .u64] .u64) (W n : BitVec 64) : BitVec 64 :=
  acc.evalP pool (.cons W (.cons (pncY n) (.cons (pncE n) .nil)))

/-- `pown`'s accurate path's word on `W`, `n`: `0` where it fails. -/
def pncAcW (acc : Exp [.u64, .u64, .u64] .u64) (W n : BitVec 64) : BitVec 64 :=
  if decide (pncAccF pool acc W n = wUnd) then 0#64 else pncAccF pool acc W n

/-- Where `pown`'s accurate path fails: its word is `paUnd`. -/
def pncAcFails (acc : Exp [.u64, .u64, .u64] .u64) (W n : BitVec 64) : Bool :=
  decide (pncAccF pool acc W n = wUnd)

end

/-- The core's word for `|n| > 2^53`. -/
def pncBigW (nf : Bool) (L : L64Words) (E : E64Words) (acW : BitVec 64 → BitVec 64 → BitVec 64)
    (ax n : BitVec 64) : BitVec 64 :=
  pcBodyW nf E (acW (pcWW ax) n) (pnTh nf L ax (cvt64F n) (pnNl n)) (pnTl nf L ax (cvt64F n) (pnNl n))

/-- Where the core fails for `|n| > 2^53`. -/
def pncBigFails (nf : Bool) (L : L64Words) (E : E64Words) (acF : BitVec 64 → BitVec 64 → Bool)
    (ax n : BitVec 64) : Bool :=
  pcBodyFails nf E (acF (pcWW ax) n) (pnTh nf L ax (cvt64F n) (pnNl n)) (pnTl nf L ax (cvt64F n) (pnNl n))

/-- The whole core's word, around `pow`'s core `powW`. -/
def pncMagW (nf : Bool) (L : L64Words) (E : E64Words) (powW : BitVec 64 → Binary64 → BitVec 64)
    (acW : BitVec 64 → BitVec 64 → BitVec 64) (ax n : BitVec 64) : BitVec 64 :=
  if pncSmall n then powW ax (cvt64F n) else pncBigW nf L E acW ax n &&& 0x7fffffffffffffff#64

/-- Where the whole core fails, around `pow`'s core's failures `powF`. -/
def pncMagFails (nf : Bool) (L : L64Words) (E : E64Words) (powF : BitVec 64 → Binary64 → Bool)
    (acF : BitVec 64 → BitVec 64 → Bool) (ax n : BitVec 64) : Bool :=
  if pncSmall n then powF ax (cvt64F n) else pncBigFails nf L E acF ax n

/-! ## The program computes the models -/

private theorem ite_tf (c : Prop) [Decidable c] : (if c then true else false) = decide c := by
  by_cases h : c <;> simp [h]

section
variable (pool : Nat → Binary32)

set_option maxRecDepth 100000 in
private theorem pncBodyIR_eval (acc : Exp [.u64, .u64, .u64] .u64) (E : E64Words)
    (tl th c th0 nl : Binary64) (be u : BitVec 64) (nh ln hn l h x' a : Binary64) (n ax : BitVec 64) :
    (pncBodyIR nf acc E).evalP pool (.cons tl (.cons th (.cons c (.cons th0 (.cons nl (.cons be
      (.cons u (.cons nh (.cons ln (.cons hn (.cons l (.cons h (.cons x' (.cons a (.cons n
      (.cons ax .nil)))))))))))))))) =
      pcBodyW nf E (pncAcW pool acc
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64)) n)
        th tl := by
  unfold pcBodyW pcW pcLo pcHi pcWid pdFl pncAcW pncAccF pncY pncE
  simp only [pncBodyIR, pncAccIR, pncAccBodyIR, pcWIR, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, pdEKIR_eval, ite_self, ofBits_abs, pdMAIR_eval]
  rfl

set_option maxRecDepth 100000 in
private theorem pncBodyIR_fails {acc : Exp [.u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (E : E64Words) (tl th c th0 nl : Binary64) (be u : BitVec 64) (nh ln hn l h x' a : Binary64)
    (n ax : BitVec 64) :
    (pncBodyIR nf acc E).failsP pool (.cons tl (.cons th (.cons c (.cons th0 (.cons nl (.cons be
      (.cons u (.cons nh (.cons ln (.cons hn (.cons l (.cons h (.cons x' (.cons a (.cons n
      (.cons ax .nil)))))))))))))))) =
      pcBodyFails nf E (pncAcFails pool acc
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64)) n)
        th tl := by
  unfold pcBodyFails pcLo pcHi pcWid pdFl pncAcFails pncAccF pncY pncE
  simp only [pncBodyIR, pncAccIR, pncAccBodyIR, pcWIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, pdEKIR_eval, pdEKIR_nf, hacc, ite_self, ofBits_abs, Bool.false_or,
    Bool.or_false, pdMAIR_eval, pdMAIR_fails]
  simp only [ite_tf, Bool.decide_eq_true]

set_option maxRecDepth 100000 in
theorem pncBigIR_eval (acc : Exp [.u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words)
    (ax n : BitVec 64) :
    (pncBigIR nf acc L E).evalP pool (.cons n (.cons ax .nil)) = pncBigW nf L E (pncAcW pool acc) ax n := by
  have hX : (if decide (ax.toNat < wMinN.toNat) = true then
      ExecFloat.Binary.ofNatBits ax.toNat * ExecFloat.Binary.ofNatBits w2p52
      else ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = pcX ax := rfl
  have hA : (if decide (ax.toNat < wMinN.toNat) = true then ExecFloat.Binary.ofNatBits w1076
      else ExecFloat.Binary.ofNatBits w1024 : Binary64) = pcA ax := rfl
  simp only [pncBigIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval, pdTPIR_eval]
  rw [pncBodyIR_eval, hX, hA]
  unfold pncBigW pnTl pnTh pnC pdTl pdLn pcWW pdTh pdHn
  rw [pdLog_eq]
  rfl

set_option maxRecDepth 100000 in
theorem pncBigIR_fails {acc : Exp [.u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (L : L64Words) (E : E64Words) (ax n : BitVec 64) :
    (pncBigIR nf acc L E).failsP pool (.cons n (.cons ax .nil)) =
      pncBigFails nf L E (pncAcFails pool acc) ax n := by
  have hX : (if decide (ax.toNat < wMinN.toNat) = true then
      ExecFloat.Binary.ofNatBits ax.toNat * ExecFloat.Binary.ofNatBits w2p52
      else ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = pcX ax := rfl
  have hA : (if decide (ax.toNat < wMinN.toNat) = true then ExecFloat.Binary.ofNatBits w1076
      else ExecFloat.Binary.ofNatBits w1024 : Binary64) = pcA ax := rfl
  simp only [pncBigIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    l64KerNIR_nf, Bool.false_or, Bool.or_false, ite_self, pdTPIR_eval, pdTPIR_fails]
  rw [pncBodyIR_fails pool hacc, hX, hA]
  unfold pncBigFails pnTl pnTh pnC pdTl pdLn pcWW pdTh pdHn
  rw [pdLog_eq]
  rfl

end

end Mathri.Pow
