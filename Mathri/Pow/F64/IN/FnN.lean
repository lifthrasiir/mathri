/-
The core of `pown_in` as a MathriIR program (`pncMagInWIR`), on the magnitude word `ax` of a finite
nonzero `x` and the word of `n ≠ 0`:

    |n| ≤ 2^53     → `pow_in`'s core on `(ax, RN(n))` (`n` is exact), as the C function
                     `pow_core_in`
    otherwise      → `th`, `tl` as `pown_cr`'s (`Mathri.Pow.pncBigIR`), then `pow_in`'s steps
                     from `th`, `tl` on (`Mathri.Pow.pcBodyInW`), with the interval accurate path
                     on `Y = |n|`, `E = 1075` and the sign of `n` at `2048`

The accurate path of the second case is the cold C function `pown_accurate_in(W, n, ax, nh, nl)`:
the word of `acc` (`pow_accurate_in_int`, the integer path, shared with `pow_in`)
when it is an enclosure, or, when
it names a binary64 near `x^n` (top bit set), a failure that reports `|x|`, `nh` and `nl`: no axiom
reaches `|n| > 2^53`.

The models are `pncMagInW`, `pncMagInFails`; `pncMagInWIR_eval`, `pncMagInWIR_fails` prove that the
program computes them.
-/
module

public import Mathri.Pow.F64.IN.FnEval
public import Mathri.Pow.F64.CR.FnN

@[expose] public section

namespace Mathri.Pow

open Mathri.Log2 (l64KerN l64KerNIR l64KerNIR_eval l64KerN_main)
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words absF e64Ker e64KerIR e64KerIR_eval)
open Mathri.Log2 (L64Words l64Ker l64KerIR l64KerIR_eval wMinN w1076 w1024 w2p52)

variable {nf : Bool}

/-! ## The program -/

/-- The interval accurate path's function for `pown`, on `[nl, nh, ax, n, W]`: the word of `acc`
on `W`, `|n|` and `1075` (`+ 2048` for `n < 0`), or, when its top bit is set, a failure. -/
def pncAccInBodyIR (acc : Exp [.u64, .u64, .u64] .u64) : Exp [.f64, .f64, .u64, .u64, .u64] .u64 :=
  -- aw: [nl, nh, ax, n, W]
  .note (.rem "The accurate path on W, with Y = |n| and E = 1075, plus 2048 for n < 0") <|
  .let_ "aw" (.call (ps := [.u64, .u64, .u64]) (params := ["ye", "ym", "xw"])
      "pow_accurate_in_int" .cold acc
    (.tcons (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 3)) (.word 3123#64) (.word 1075#64))
      (.tcons (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 3)) (.isub (.word 0#64) (v# 3)) (v# 3))
      (.tcons (v# 4) .tnil))))
  -- [aw, nl, nh, ax, n, W]
  (.note (.rem "\nTop bit of aw set: a binary64 lies near x^n,") <|
   .note (.rem "which is not checked here: fail") <|
   .ite (.ult (.word 0x7fffffffffffffff#64) (v# 0))
    (.fail (.tcons (.ofBits64 (v# 3)) (.tcons (v# 2) (.tcons (v# 1) .tnil))))
    (v# 0))

/-- The call of `pown_in`'s accurate path on `W`, `n`, `ax`, `nh`, `nl`. -/
def pncAccInIR (acc : Exp [.u64, .u64, .u64] .u64) {Γ : List Ty} (W n ax : Exp Γ .u64)
    (nh nl : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64, .u64, .f64, .f64]) (params := ["W", "n", "ax", "nh", "nl"])
    "pown_accurate_in" .cold (pncAccInBodyIR acc)
    (.tcons W (.tcons n (.tcons ax (.tcons nh (.tcons nl .tnil)))))

/-- The steps from `th`, `tl` on, as `pow_in`'s (`pcBodyInIR`), on
`[tl, th, c, th0, nl, be, u, nh, ln, hn, l, h, x', a, n, ax]`. -/
def pncBodyInIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (E : E64Words) :
    Exp [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64,
      .u64] .u64 :=
  .note (.rem "th >= 1025: [largest finite, inf]; th <= -1076: [0, 2^-1074].") <|
  .note (.rem "The fast path covers -1021 < th < 1023; the accurate path the rest") <|
  .ite (.lt64 (v# 1) (.f64 w1025))
    (.ite (.lt64 (.f64 wM1076) (v# 1))
      (.ite (.lt64 (.f64 wM1021) (v# 1))
        (.ite (.lt64 (v# 1) (.f64 w1023))
          -- [th, tl, th, …], then the kernel: [sb, fl, th', th, tl, th, …]
          (.let_ "" (v# 1)
          (.note (.rem "exp2 kernel on th: 2^th = 2^ie (thp + fl), ie held in sb above bit 12") <|
           .unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
          -- fl': [sb, fl, th', th, tl, …]
          (.note (.rem "Apply tl: 2^(th + tl) ~ 2^th (1 + tl log 2)") <|
           .let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
          -- y' = th' + fl': [fl', sb, fl, th', th, …]
          (.note (.rem "yp + d = thp + flp exactly;") <|
           .note (.rem "e = the error bound of the sum (width of Ziv's test)") <|
           .let_ "yp" (.add64 (v# 3) (v# 0))
          -- d = (th' - y') + fl': [y', fl', sb, fl, th', th, …]
          (.let_ "d" (.add64 (.sub64 (v# 4) (v# 0)) (v# 1))
          -- e = th'·E: [d, y', fl', sb, fl, th', th, …]
          (.let_ "e" (.mul64 (v# 5)
              (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64))) (.f64 wZ63)
                (.f64 wZ62)))
          -- [e, d, y', fl', sb, fl, th', th, tl, th, c, th0, nl, be, u, nh, ln, hn, l, h, x', a,
          -- n, ax]
          (.note (.rem "\nNo grid point within e: x^n is strictly inside one interval,") <|
           .note (.rem "yp or yp less one ulp") <|
           .ite (.lt64 (v# 0) (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))))
            (.isub (.iadd (.bits64 (v# 2)) (.shl (.shr (v# 4) 12) 52)) (.shr (.bits64 (v# 1)) 63))
            (pncAccInIR acc (pcWIR (v# 20) (v# 23)) (v# 22) (v# 23) (v# 15) (v# 12)))))))))
          (pncAccInIR acc (pcWIR (v# 12) (v# 15)) (v# 14) (v# 15) (v# 7) (v# 4)))
        (pncAccInIR acc (pcWIR (v# 12) (v# 15)) (v# 14) (v# 15) (v# 7) (v# 4)))
      (.word 0#64))
    (.word 0x7ff0000000000000#64)

/-- The core for `|n| > 2^53`, context `[n, ax]`: `th`, `tl` as `pown_cr`'s, then `pncBodyInIR`. -/
def pncBigInIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) :
    Exp [.u64, .u64] .u64 :=
  -- a: [n, ax]
  .note (.rem "|x|^n for |n| > 2^53. A subnormal |x| is") <|
  .note (.rem "scaled by 2^52 and the offset a adjusted") <|
  .let_ "a" (.ite (.ult (v# 1) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  -- x': [a, n, ax]
  (.let_ "xp" (.ite (.ult (v# 2) (.word wMinN)) (.mul64 (.ofBits64 (v# 2)) (.f64 w2p52)) (.ofBits64 (v# 2)))
  -- [x', a, n, ax]
  (.note (.rem "(h, l) ~ log2|x| as a double-double") <|
   .unpack (names := ["h", "l"]) (l64KerNIR nf L)
  -- hn: [l, h, x', a, n, ax]
  (.note (.rem "Renormalize: hn + ln = h + l") <| .let_ "hn" (.add64 (v# 1) (v# 0))
  -- ln: [hn, l, h, x', a, n, ax]
  (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- nh: [ln, hn, l, h, x', a, n, ax]
  (.note (.rem "\nSplit n = nh + nl exactly: nh = (binary64) n, nl = n - nh, from the integer") <|
   .note (.rem "significand of nh") <|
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
  (.note (.rem "\nProduct: th + tl ~ n log2|x|, with nl*hn added to") <|
   .note (.rem "the head and its rounding error to tl") <|
   .let_ "th0" (.mul64 (v# 3) (v# 5))
  -- c: [th0, nl, be, u, nh, ln, hn, …]
  (.let_ "c" (.mul64 (v# 1) (v# 6))
  -- th: [c, th0, nl, be, u, nh, ln, hn, …]
  (.let_ "th" (.add64 (v# 1) (v# 0))
  -- tl: [th, c, th0, nl, be, u, nh, ln, hn, …]
  (.let_ "tl" (.add64 (.add64 (pdTPIR nf (v# 6) (v# 8) (v# 2)) (.mul64 (v# 6) (v# 7)))
    (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)))
  (pncBodyInIR nf acc E)))))))))))))

/-- The whole core, context `[n, ax]`: `pow_in`'s core (the C function `powName`) for
`|n| ≤ 2^53`, else `pncBigInIR`. -/
def pncMagInWIR (nf : Bool) (powName : String) (accP acc : Exp [.u64, .u64, .u64] .u64)
    (L : L64Words) (E : E64Words) : Exp [.u64, .u64] .u64 :=
  .note (.rem "Core of the interval pown. |n| <= 2^53: n is exact as a binary64,") <|
  .note (.rem "use the pow core") <|
  .ite (.ult (.iadd (v# 0) (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
    (pcInCallIR nf powName accP L E (v# 1) (.cvt64 (v# 0)))
    -- `|x| = 1`: `1^n = 1` exactly, the only binary64 value of `x^n` for `|n| > 2^53`
    (.note (.rem "\n|n| > 2^53: |x| = 1 gives exactly 1") <|
     .ite (.eq (v# 1) (.word 0x3ff0000000000000#64)) (.word 0xbff0000000000000#64)
      (pncBigInIR nf acc L E))

/-- The call of the core on `(ax, n)`, as the C function `name`. -/
def pncInCallIR (nf : Bool) (name powName : String) (accP acc : Exp [.u64, .u64, .u64] .u64)
    (L : L64Words) (E : E64Words) {Γ : List Ty} (ax : Exp Γ .u64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64]) (params := ["ax", "n"]) name .hot (pncMagInWIR nf powName accP acc L E)
    (.tcons ax (.tcons n .tnil))

/-! ## The models -/

section
variable (pool : Nat → Binary32)

/-- `pown_in`'s accurate path's word on `W`, `n`: `0` where it fails. -/
def pncAcInW (acc : Exp [.u64, .u64, .u64] .u64) (W n : BitVec 64) : BitVec 64 :=
  if decide ((0x7fffffffffffffff#64).toNat < (pncAccF pool acc W n).toNat) then 0#64
  else pncAccF pool acc W n

/-- Where `pown_in`'s accurate path fails: its word has the top bit set. -/
def pncAcInFails (acc : Exp [.u64, .u64, .u64] .u64) (W n : BitVec 64) : Bool :=
  decide ((0x7fffffffffffffff#64).toNat < (pncAccF pool acc W n).toNat)

end

/-- The core's word for `|n| > 2^53`. -/
def pncBigInW (nf : Bool) (L : L64Words) (E : E64Words) (acW : BitVec 64 → BitVec 64 → BitVec 64)
    (ax n : BitVec 64) : BitVec 64 :=
  pcBodyInW nf E (acW (pcWW ax) n) (pnTh nf L ax (cvt64F n) (pnNl n)) (pnTl nf L ax (cvt64F n) (pnNl n))

/-- Where the core fails for `|n| > 2^53`. -/
def pncBigInFails (nf : Bool) (L : L64Words) (E : E64Words) (acF : BitVec 64 → BitVec 64 → Bool)
    (ax n : BitVec 64) : Bool :=
  pcBodyInFails nf E (acF (pcWW ax) n) (pnTh nf L ax (cvt64F n) (pnNl n)) (pnTl nf L ax (cvt64F n) (pnNl n))

/-- The whole core's word, around `pow_in`'s core `powW`. -/
def pncMagInW (nf : Bool) (L : L64Words) (E : E64Words) (powW : BitVec 64 → Binary64 → BitVec 64)
    (acW : BitVec 64 → BitVec 64 → BitVec 64) (ax n : BitVec 64) : BitVec 64 :=
  if pncSmall n then powW ax (cvt64F n)
  else if decide (ax = 0x3ff0000000000000#64) then 0xbff0000000000000#64
  else pncBigInW nf L E acW ax n

/-- Where the whole core fails, around `pow_in`'s core's failures `powF`. -/
def pncMagInFails (nf : Bool) (L : L64Words) (E : E64Words) (powF : BitVec 64 → Binary64 → Bool)
    (acF : BitVec 64 → BitVec 64 → Bool) (ax n : BitVec 64) : Bool :=
  if pncSmall n then powF ax (cvt64F n)
  else if decide (ax = 0x3ff0000000000000#64) then false
  else pncBigInFails nf L E acF ax n

/-! ## The program computes the models -/

private theorem ite_tf (c : Prop) [Decidable c] : (if c then true else false) = decide c := by
  by_cases h : c <;> simp [h]

section
variable (pool : Nat → Binary32)

set_option maxRecDepth 100000 in
private theorem pncBodyInIR_eval (acc : Exp [.u64, .u64, .u64] .u64) (E : E64Words)
    (tl th c th0 nl : Binary64) (be u : BitVec 64) (nh ln hn l h x' a : Binary64) (n ax : BitVec 64) :
    (pncBodyInIR nf acc E).evalP pool (.cons tl (.cons th (.cons c (.cons th0 (.cons nl (.cons be
      (.cons u (.cons nh (.cons ln (.cons hn (.cons l (.cons h (.cons x' (.cons a (.cons n
      (.cons ax .nil)))))))))))))))) =
      pcBodyInW nf E (pncAcInW pool acc
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64)) n)
        th tl := by
  unfold pcBodyInW pcFastInW pcWid pdFl pncAcInW pncAccF pncY pncE absF
  simp only [pncBodyInIR, pncAccInIR, pncAccInBodyIR, pcWIR, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, pdEKIR_eval, ofBits_abs, pdMAIR_eval]
  rfl

set_option maxRecDepth 100000 in
private theorem pncBodyInIR_fails {acc : Exp [.u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (E : E64Words) (tl th c th0 nl : Binary64) (be u : BitVec 64) (nh ln hn l h x' a : Binary64)
    (n ax : BitVec 64) :
    (pncBodyInIR nf acc E).failsP pool (.cons tl (.cons th (.cons c (.cons th0 (.cons nl (.cons be
      (.cons u (.cons nh (.cons ln (.cons hn (.cons l (.cons h (.cons x' (.cons a (.cons n
      (.cons ax .nil)))))))))))))))) =
      pcBodyInFails nf E (pncAcInFails pool acc
        (word64 x' ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64)) n)
        th tl := by
  unfold pcBodyInFails pcWid pdFl pncAcInFails pncAccF pncY pncE absF
  simp only [pncBodyInIR, pncAccInIR, pncAccInBodyIR, pcWIR, Exp.failsP, Exp.evalP, Env.get,
    Env.pushT, List.reverseAux, pdEKIR_eval, pdEKIR_nf, hacc, ite_self, ofBits_abs, Bool.false_or,
    Bool.or_false, pdMAIR_eval, pdMAIR_fails]
  simp only [ite_tf, Bool.decide_eq_true]

set_option maxRecDepth 100000 in
theorem pncBigInIR_eval (acc : Exp [.u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words)
    (ax n : BitVec 64) :
    (pncBigInIR nf acc L E).evalP pool (.cons n (.cons ax .nil)) =
      pncBigInW nf L E (pncAcInW pool acc) ax n := by
  have hX : (if decide (ax.toNat < wMinN.toNat) = true then
      ExecFloat.Binary.ofNatBits ax.toNat * ExecFloat.Binary.ofNatBits w2p52
      else ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = pcX ax := rfl
  have hA : (if decide (ax.toNat < wMinN.toNat) = true then ExecFloat.Binary.ofNatBits w1076
      else ExecFloat.Binary.ofNatBits w1024 : Binary64) = pcA ax := rfl
  simp only [pncBigInIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval, pdTPIR_eval]
  rw [pncBodyInIR_eval, hX, hA]
  unfold pncBigInW pnTl pnTh pnC pdTl pdLn pcWW pdTh pdHn
  rw [pdLog_eq]
  rfl

set_option maxRecDepth 100000 in
theorem pncBigInIR_fails {acc : Exp [.u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (L : L64Words) (E : E64Words) (ax n : BitVec 64) :
    (pncBigInIR nf acc L E).failsP pool (.cons n (.cons ax .nil)) =
      pncBigInFails nf L E (pncAcInFails pool acc) ax n := by
  have hX : (if decide (ax.toNat < wMinN.toNat) = true then
      ExecFloat.Binary.ofNatBits ax.toNat * ExecFloat.Binary.ofNatBits w2p52
      else ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = pcX ax := rfl
  have hA : (if decide (ax.toNat < wMinN.toNat) = true then ExecFloat.Binary.ofNatBits w1076
      else ExecFloat.Binary.ofNatBits w1024 : Binary64) = pcA ax := rfl
  simp only [pncBigInIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    l64KerNIR_nf, Bool.false_or, Bool.or_false, ite_self, pdTPIR_eval, pdTPIR_fails]
  rw [pncBodyInIR_fails pool hacc, hX, hA]
  unfold pncBigInFails pnTl pnTh pnC pdTl pdLn pcWW pdTh pdHn
  rw [pdLog_eq]
  rfl

end

end Mathri.Pow
