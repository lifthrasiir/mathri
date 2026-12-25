/-
The binary64 `sech`, `csch` and `coth` as MathriIR programs, and their Lean models, on the kernel of
the binary64 `exp` (`Mathri.Exp.efKer64F` with FMA, `Mathri.Exp.efnKer64` without):

    ax = |x|'s word, a = |x|
    sech   a < 26                 1/(S + L)              S + L ≈ cosh a
           a < 1075·log 2         2·e^-a                 `exp2`'s main path, one rounding
           otherwise              +0;  NaN for NaN
    csch   a ≤ 2^-1024            ±∞
           a < 2^-28              1/x
           a < 1/8                ±(1/a + a·P(a²))
           a < 26                 ±1/(S + L)             S + L ≈ sinh a
           a < 1075·log 2         ±2·e^-a
           otherwise              ±0;  NaN for NaN
    coth   like csch, but         ±(C + C')/(S + S')     C + C' ≈ cosh a, S + S' ≈ sinh a, a < 26
                                  ±1 from 26 on

`cosh a` and `sinh a` are the pairs `s + l` that `cosh_p0` and `sinh_p0` add last
(`chPairK`, `shPairK`: `Mathri.Sinh.chMidK`, `shMidK`), renormalized by Fast2Sum (`f2sF`). A quotient
of two pairs takes one division, its remainder by Dekker's product, and a second division
(`quotF`); its last addition is the only rounding that matters. `P` has the first six coefficients
of the Laurent series (`Mathri.Special.Sech.csP`, `ctP`).
-/
module

public import Mathri.Sinh.F64.SinhFn
public import Mathri.Sinh.F64.TanhFn
public import Mathri.Exp.F64.NoFma
public import Mathri.F64.TwoProd
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Sech

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.Sinh FloatLib.Floats
open Mathri.F64 (d64 wOne64 bits64 absW a64Sgn dkP dkPCall)

/-! ## The models -/

/-- `s + l` renormalized: `(RN(s + l), l - (RN(s + l) - s))`. -/
def f2sF (p : Binary64 × Binary64) : Binary64 × Binary64 :=
  (p.1 + p.2, p.2 - (p.1 + p.2 - p.1))

/-- `cosh a` as `s + l`. -/
def chPairK (ker : Ker64) (a : Binary64) : Binary64 × Binary64 :=
  let rp := ker a
  let rn := ker (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  (P + N, chErr P N (P + N) + (rp.2.1 * qp + rn.2.1 * qn))

/-- `sinh a` as `s + l`. -/
def shPairK (ker : Ker64) (a : Binary64) : Binary64 × Binary64 :=
  let rp := ker a
  let rn := ker (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  (P - N, P - (P - N) - N + (rp.2.1 * qp - rn.2.1 * qn))

/-- `(n + nl)/(S + L)`, the last addition with `c` added to the correction. -/
def quotF (n nl S L c : Binary64) : Binary64 :=
  let q := n / S
  let p := q * S
  q + ((n - p - dkP q S p + (nl - q * L)) / S + c)

/-- Horner's scheme on words. -/
def hornF (z : Binary64) : List ℕ → Binary64
  | [] => d64 0
  | [c] => d64 c
  | c :: c' :: cs => d64 c + z * hornF z (c' :: cs)

/-- `1/a + a·P(a²)`. -/
def polF (P : List ℕ) (a : Binary64) : Binary64 :=
  quotF (d64 wOne64) (d64 0) a (d64 0) (a * hornF (a * a) P)

/-- The words of `Mathri.Special.Sech.csP` and `Mathri.Special.Sech.ctP`. -/
def wCsP : List ℕ := [0xbfc5555555555555, 0x3f93e93e93e93e94, 0xbf60cbb766210cbb,
  0x3f2b85fca40e852d, 0xbef65f59e4611336, 0x3ec225c0d5895dfa]
def wCtP : List ℕ := [0x3fd5555555555555, 0xbf96c16c16c16c17, 0x3f61566abc011567,
  0xbf2bbd779334ef0b, 0x3ef66a8f2bf70ebe, 0xbec22805d644267f]

/-- `1/(s + l)`. -/
def recF (p : Binary64 × Binary64) : Binary64 :=
  quotF (d64 wOne64) (d64 0) (f2sF p).1 (f2sF p).2 (d64 0)

/-- `coth a`. -/
def cothMidK (ker : Ker64) (a : Binary64) : Binary64 :=
  quotF (f2sF (chPairK ker a)).1 (f2sF (chPairK ker a)).2 (f2sF (shPairK ker a)).1
    (f2sF (shPairK ker a)).2 (d64 0)

/-- The kernel of `2·e^-a`. -/
def bigKer (ker : Ker64) : Ker64 := fun a =>
  ((ker (-a)).1, (ker (-a)).2.1, (ker (-a)).2.2 + 0x1000#64)

/-- The word after that of the greatest binary64 below `1023·log 2`: below it, `2·e^-a` is
normal. -/
def wSubS : BitVec 64 := 0x408628b76e3a7b61#64

/-- `2·e^-a`. -/
def bigK (ker : Ker64) : Binary64 → Binary64 := e64MainG wSubS (bigKer ker)

/-- `1/8`, `2^-28`, the word after `2^-1024`, `26` and the least binary64 above `1075·log 2`. -/
def wPolyS : ℕ := 0x3fc0000000000000
def wTinyS : ℕ := 0x3e30000000000000
def wPoleS : ℕ := 0x0004000000000001
def wMidS : ℕ := 0x403a000000000000
def wZeroS : ℕ := 0x40874910d52d3052

/-- `sech` around its paths on `a = |x|`. -/
def sechG (mid big : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wMidS then mid (d64 (absW x).toNat)
  else if (absW x).toNat < wZeroS then big (d64 (absW x).toNat)
  else if (absW x).toNat < 0x7ff0000000000001 then d64 0
  else d64 F64.wNaN64

/-- `csch` and `coth` around their paths on `a = |x|`. -/
def poleG (pol mid big : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wPolyS then
    if (absW x).toNat < wTinyS then
      if (absW x).toNat < wPoleS then a64Sgn (d64 0x7ff0000000000000) x else d64 wOne64 / x
    else a64Sgn (pol (d64 (absW x).toNat)) x
  else if (absW x).toNat < wMidS then a64Sgn (mid (d64 (absW x).toNat)) x
  else if (absW x).toNat < 0x7ff0000000000001 then a64Sgn (big (d64 (absW x).toNat)) x
  else d64 F64.wNaN64

/-- `csch` past `26`. -/
def cschBigK (ker : Ker64) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < wZeroS then bigK ker a else d64 0

/-- `sech`. -/
def sechK64 (ker : Ker64) : Binary64 → Binary64 := sechG (fun a => recF (chPairK ker a)) (bigK ker)

/-- `csch`. -/
def cschK64 (ker : Ker64) : Binary64 → Binary64 :=
  poleG (polF wCsP) (fun a => recF (shPairK ker a)) (cschBigK ker)

/-- `coth`. -/
def cothK64 (ker : Ker64) : Binary64 → Binary64 :=
  poleG (polF wCtP) (cothMidK ker) (fun _ => d64 wOne64)

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- `(P, N, F, G)`: `P + F ≈ e^a/2`, `N + G ≈ e^-a/2`, on `a` on top of the context. -/
def hypIR (k : Ker64IR) : Exp (.f64 :: Γ) (.tup [.f64, .f64, .f64, .f64]) :=
  -- [sbp, flp, thp, a, …]
  .unpack k
  -- [na, sbp, flp, thp, a, …]
  (.let_ "na" (.neg64 (v# 3))
  -- [sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.unpack (names := ["thn", "fln", "sbn"]) k
  -- [qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "qp" (scaleIR (.f64 wHalf64) (v# 4))
  -- [qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "qn" (scaleIR (.f64 wHalf64) (v# 1))
  (.tcons (.mul64 (v# 8) (v# 1)) (.tcons (.mul64 (v# 4) (v# 0))
    (.tcons (.mul64 (v# 7) (v# 1)) (.tcons (.mul64 (v# 3) (v# 0)) .tnil))))))))

/-- `f2sF (s, l)` on `[l, s, …]`. -/
def f2sIR : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "" (.add64 (v# 1) (v# 0)) (.tcons (v# 0) (.tcons (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) .tnil))

/-- `f2sF (chPairK ker a)` on `[G, F, N, P, …]`. -/
def chNormIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [s, G, F, N, P, …]
  .let_ "s" (.add64 (v# 3) (v# 2))
  (.let_ "" (.add64 (.ite (.lt64 (v# 4) (v# 3)) (.sub64 (v# 4) (.sub64 (v# 0) (v# 3)))
      (.sub64 (v# 3) (.sub64 (v# 0) (v# 4)))) (.add64 (v# 2) (v# 1))) f2sIR)

/-- `f2sF (shPairK ker a)` on `[G, F, N, P, …]`. -/
def shNormIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "" (.sub64 (v# 3) (v# 2))
  (.let_ "" (.add64 (.sub64 (.sub64 (v# 4) (v# 0)) (v# 3)) (.sub64 (v# 2) (v# 1))) f2sIR)

/-- `quotF` of five expressions. -/
def quotIR (n nl S L c : Exp Γ .f64) : Exp Γ .f64 :=
  .unpack (.tcons n (.tcons nl (.tcons S (.tcons L (.tcons c .tnil)))))
  -- [q, c, L, S, nl, n, …]
  (.let_ "q" (.div64 (v# 4) (v# 2))
  -- [p, q, c, L, S, nl, n, …]
  (.let_ "p" (.mul64 (v# 0) (v# 3))
  (.add64 (v# 1) (.add64 (.div64 (.add64
      (.sub64 (.sub64 (v# 6) (v# 0)) (dkPCall (v# 1) (v# 4) (v# 0)))
      (.sub64 (v# 5) (.mul64 (v# 1) (v# 3)))) (v# 4)) (v# 2)))))

/-- Horner's scheme. -/
def hornIR (z : Exp Γ .f64) : List ℕ → Exp Γ .f64
  | [] => .f64 0
  | [c] => .f64 c
  | c :: c' :: cs => .add64 (.f64 c) (.mul64 z (hornIR z (c' :: cs)))

/-- `polF P a` on `a` on top of the context. -/
def polIR (P : List ℕ) : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.mul64 (v# 0) (v# 0))
  (quotIR (.f64 wOne64) (.f64 0) (v# 1) (.f64 0) (.mul64 (v# 1) (hornIR (v# 0) P)))

/-- `1/cosh a`, `1/sinh a` and `coth a`, on `a` on top of the context. -/
def sechMidIR (k : Ker64IR) : Exp (.f64 :: Γ) .f64 :=
  .unpack (hypIR k) (.unpack chNormIR (quotIR (.f64 wOne64) (.f64 0) (v# 1) (v# 0) (.f64 0)))
def cschMidIR (k : Ker64IR) : Exp (.f64 :: Γ) .f64 :=
  .unpack (hypIR k) (.unpack shNormIR (quotIR (.f64 wOne64) (.f64 0) (v# 1) (v# 0) (.f64 0)))
def cothMidIR (k : Ker64IR) : Exp (.f64 :: Γ) .f64 :=
  .unpack (hypIR k)
  -- [L, S, G, F, N, P, …]
  (.unpack shNormIR
  -- [G, F, N, P, L, S, …]
  (.unpack (names := ["P", "N", "F", "G"]) (ts := [.f64, .f64, .f64, .f64])
      (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) .tnil))))
  (.unpack chNormIR (quotIR (v# 1) (v# 0) (v# 7) (v# 6) (.f64 0)))))

/-- The kernel of `2·e^-a`. -/
def bigKerIR (k : Ker64IR) : Ker64IR := fun {_} =>
  .let_ "" (.neg64 (v# 0)) (.unpack k
    (.tcons (v# 2) (.tcons (v# 1) (.tcons (.iadd (v# 0) (.word 0x1000#64)) .tnil))))

/-- `2·e^-a`, on `a` on top of the context: `exp2`'s main path as a function. -/
def bigIR (nm : String) (k : Ker64IR) : Exp (.f64 :: Γ) .f64 :=
  .call (ps := [.f64, .u64, .u64, .f64]) nm .dontCare (e64MainIRG wSubS (bigKerIR k))
    (.tcons (v# 0) (.tcons (.bits64 (v# 0)) (.tcons (.bits64 (v# 0)) (.tcons (v# 0) .tnil))))

/-- `cschBigK`. -/
def cschBigIR (nm : String) (k : Ker64IR) : Exp (.f64 :: Γ) .f64 :=
  .ite (.ult (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wZeroS))) (bigIR nm k) (.f64 0)

end

/-- `sechG`. -/
def sechIRG (mid big : Exp [.f64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  -- [ax, x]
  (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wMidS))) (.let_ "" (.ofBits64 (v# 0)) mid)
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wZeroS))) (.let_ "" (.ofBits64 (v# 0)) big)
      (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64)) (.f64 0)
        (.ofBits64 (.word (BitVec.ofNat 64 F64.wNaN64))))))

/-- `poleG`. -/
def poleIRG (pol mid big : Exp [.f64, .u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wPolyS)))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTinyS)))
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wPoleS)))
        (.ite (.eq (v# 0) (.word 0#64))
          (.flag .divByZero (v# 2) (thSgnIR (.ofBits64 (.word 0x7ff0000000000000#64)) (v# 1)))
          (.flag .overflow (.f64 0x7fe0000000000000) (thSgnIR (.ofBits64 (.word 0x7ff0000000000000#64)) (v# 1))))
        (.div64 (.f64 wOne64) (v# 2)))
      (thSgnIR (.let_ "" (.ofBits64 (v# 0)) pol) (v# 1)))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wMidS)))
      (thSgnIR (.let_ "" (.ofBits64 (v# 0)) mid) (v# 1))
      (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
        (thSgnIR (.let_ "" (.ofBits64 (v# 0)) big) (v# 1))
        (.ofBits64 (.word (BitVec.ofNat 64 F64.wNaN64)))))))

/-- The programs, around the kernel program `k`; `nm` names the function of `2·e^-a` in the C. -/
def sechFn64 (k : Ker64IR) (nm name : String) : Fn1D := ⟨name, sechIRG (sechMidIR k) (bigIR nm k)⟩
def cschFn64 (k : Ker64IR) (nm name : String) : Fn1D :=
  ⟨name, poleIRG (polIR wCsP) (cschMidIR k) (cschBigIR nm k)⟩
def cothFn64 (k : Ker64IR) (name : String) : Fn1D :=
  ⟨name, poleIRG (polIR wCtP) (cothMidIR k) (.f64 wOne64)⟩

end Mathri.Special.Sech
