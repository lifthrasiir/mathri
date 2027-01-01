/-
**The binary64 `asin` and `acos` in every rounding mode, by selects only**: the kernel of `asin_p0` and `acos_p0` in
round-to-nearest (`Mathri.Atan.F64.P0.SqFn`), which has no table, with the faithful ending of every mode
(`Mathri.F64.fixDD`). The SPMD versions of every `_pN` run it outside round-to-nearest.

With `w = a²` below `1/2` and `w = (1 - a)/2`, exact, from there, `zh` the rounded `√w`,

    ku = K·(a or zh),  cr = K·(√w - zh) from w - zh² and 1/w (0 below 1/2)
    s + e = C + ku,  t = ku·w·P(w) + ((cr + Cl) + e),  fixDD s t

is a faithful `C + Cl + K·arcsin √w`.
-/
module

public import Mathri.Atan.F64.P0.SqFn
public import Mathri.Atan.F64.PnShell
public import Mathri.F64.ModeOut
public import Mathri.IR.SL.Mode

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-! ## The tail -/

/-- `P(w)` by Estrin's scheme (`Mathri.Atan.sqPoly`) and the sum: `s` is the value 4 before the last, `t`. -/
def sqvOps : List SL.Op := sl% [w, ku, ch, cl, cr] {
  w2 := w * w;
  w4 := w2 * w2;
  w8 := w4 * w4;
  p1 := fma(w, 0x3fa6db6db6c9e9d5, 0x3fb3333333334330);
  p3 := fma(w, 0x3f96e8b90ef777ed, 0x3f9f1c71cf68fa01);
  p5 := fma(w, 0x3f8c96a93ad30afb, 0x3f91c5053cada7e5);
  p7 := fma(w, 0x3f8311e0c873d024, 0x3f87c7a40ebde1d5);
  p9 := fma(w, 0xbf6030855ffc425a, 0x3f862c4c44a04ac0);
  p11 := fma(w, 0xbfa107631ede3a45, 0x3f9f388139d1c36b);
  q0 := fma(w2, p3, p1);
  q1 := fma(w2, p7, p5);
  q2 := fma(w2, p11, p9);
  r0 := fma(w4, q1, q0);
  r1 := fma(w4, 0x3fa344bdb3008580, q2);
  p := fma(w8, r1, r0);
  pp := fma(w, p, 0x3fc5555555555555);
  m := ku * w;
  (s, e) := ch + ku;
  c1 := cr + cl;
  c2 := c1 + e;
  t := fma(m, pp, c2); }

/-- The values of the tail in the mode `m`. -/
def sqvVals (m : Mode) (w ku ch cl cr : Binary64) : List Binary64 := SL.runM m sqvOps [cr, cl, ch, ku, w]

/-- The tail. -/
noncomputable def sqvTail (m : Mode) (w ku ch cl cr : Binary64) : Binary64 :=
  fixDD m ((sqvVals m w ku ch cl cr).getD 4 (SL.word 0)) ((sqvVals m w ku ch cl cr).getD 0 (SL.word 0))

/-- The tail, on `[cr, cl, ch, ku, w]`. -/
def sqvTailB : Exp [.f64, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "C + K*arcsin z in any rounding mode, C = ch + cl, ku = K*z, cr what ku lacks of it: the sum h + l") <|
  .note (.rem "of ch + ku and the rest, with arcsin z = z + z*w*P(w), w = z^2 (Estrin's scheme).") <|
  SL.compile (Γ := []) sqvOps 5 (.let_ "h" (SL.varIR _ 4) (.let_ "l" (SL.varIR (_ + 1) 1) fixDDIR))

/-! ## The models -/

/-- `2·(√w - zh)`, from `w` and `zh`, the rounded root. -/
noncomputable def sqvCorr (m : Mode) (w zh : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.fma (-zh) zh w m)
    (ExecFloat.Binary.mul zh (ExecFloat.Binary.div (d64 wOne64) w m) m) m

/-- `arcsin a` for `2^-26 ≤ a < 1`. -/
noncomputable def sqvAsinK (m : Mode) (a : Binary64) : Binary64 :=
  let lo := decide ((bits64 a).toNat < (0x3fe0000000000000#64).toNat)
  let wA := ExecFloat.Binary.mul a a m
  let wB := ExecFloat.Binary.mul (ExecFloat.Binary.sub (d64 wOne64) a m) (d64 wHalf64) m
  let zh := ExecFloat.Binary.sqrt wB m
  let k2 := ExecFloat.Binary.mul zh (d64 wMTwo64) m
  let nc := -(sqvCorr m wB zh)
  sqvTail m (if lo = true then wA else wB) (if lo = true then a else k2)
    (if lo = true then d64 wZero64 else d64 wPI2h) (if lo = true then d64 wZero64 else d64 wPI2l)
    (if lo = true then d64 wZero64 else nc)

/-- `arccos x` for `2^-55 ≤ a = |x| < 1`, from `a` and the word `ux` of `x`. -/
noncomputable def sqvAcosK (m : Mode) (a : Binary64) (ux : BitVec 64) : Binary64 :=
  let pos := decide (ux.toNat < (0x8000000000000000#64).toNat)
  let lo := decide ((bits64 a).toNat < (0x3fe0000000000000#64).toNat)
  let wA := ExecFloat.Binary.mul a a m
  let wB := ExecFloat.Binary.mul (ExecFloat.Binary.sub (d64 wOne64) a m) (d64 wHalf64) m
  let zh := ExecFloat.Binary.sqrt wB m
  let c := sqvCorr m wB zh
  let z2 := ExecFloat.Binary.mul zh (d64 wTwo64) m
  let na := -a
  let nz2 := -z2
  let nc := -c
  let kuA := if pos = true then na else a
  let kuB := if pos = true then z2 else nz2
  let crB := if pos = true then c else nc
  let chB := if pos = true then d64 wZero64 else d64 wPIh
  let clB := if pos = true then d64 wZero64 else d64 wPIl
  sqvTail m (if lo = true then wA else wB) (if lo = true then kuA else kuB)
    (if lo = true then d64 wPI2h else chB) (if lo = true then d64 wPI2l else clB)
    (if lo = true then d64 wZero64 else crB)

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- The tail as a call. -/
def sqvTailIR (w ku ch cl cr : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["w", "ku", "ch", "cl", "cr"])
    "sq_tail_any" .hot sqvTailB (.tcons w (.tcons ku (.tcons ch (.tcons cl (.tcons cr .tnil)))))

/-- `sqvCorr`, on `[zh, w]`. -/
def sqvCorrB : Exp [.f64, .f64] .f64 :=
  .note (.rem "2*(sqrt(w) - zh), zh the rounded root: (w - zh^2)*zh/w.") <|
    .let_ "q" (.div64 (.f64 wOne64) (v# 1))
  (.let_ "d" (.fma64 (.neg64 (v# 1)) (v# 1) (v# 2))
  (.mul64 (v# 0) (.mul64 (v# 2) (v# 1))))

def sqvCorrIR (w zh : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["w", "zh"]) "sq_corr_any" .hot sqvCorrB (.tcons w (.tcons zh .tnil))

/-- `arcsin a`, on `[a, …]`. -/
def sqvAsinKIR : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "arcsin a for 2^-26 <= a < 1: w = a^2 below 1/2, and from there arcsin a =") <|
  .note (.rem "pi/2 - 2*arcsin(sqrt(w)) with w = (1 - a)/2, exact. Both arms are computed and selected.") <|
    .let_ "lo" (.ult (.bits64 (v# 0)) (.word 0x3fe0000000000000#64))
  (.let_ "wA" (.mul64 (v# 1) (v# 1))
  (.let_ "wB" (.mul64 (.sub64 (.f64 wOne64) (v# 2)) (.f64 wHalf64))
  (.let_ "zh" (.sqrt64 (v# 0))
  (.let_ "k2" (.mul64 (v# 0) (.f64 wMTwo64))
  (.let_ "nc" (.neg64 (sqvCorrIR (v# 2) (v# 1)))
  -- [nc, k2, zh, wB, wA, lo, a]
  (.let_ "w" (.ite (v# 5) (v# 4) (v# 3))
  (.let_ "ku" (.ite (v# 6) (v# 7) (v# 2))
  (.let_ "ch" (.ite (v# 7) (.f64 wZero64) (.f64 wPI2h))
  (.let_ "cl" (.ite (v# 8) (.f64 wZero64) (.f64 wPI2l))
  (.let_ "cr" (.ite (v# 9) (.f64 wZero64) (v# 4))
  (sqvTailIR (v# 4) (v# 3) (v# 2) (v# 1) (v# 0))))))))))))

/-- `arccos x`, on `[a, ux, …]`. -/
def sqvAcosKIR : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .note (.rem "arccos x with a = |x|, pos: x >= 0. Below 1/2, pi/2 -+ arcsin a; from there 2*arcsin(sqrt(w))") <|
  .note (.rem "for x > 0 and pi minus it for x < 0, w = (1 - a)/2. All arms are computed and selected.") <|
    .let_ "pos" (.ult (v# 1) (.word 0x8000000000000000#64))
  (.let_ "lo" (.ult (.bits64 (v# 1)) (.word 0x3fe0000000000000#64))
  (.let_ "wA" (.mul64 (v# 2) (v# 2))
  (.let_ "wB" (.mul64 (.sub64 (.f64 wOne64) (v# 3)) (.f64 wHalf64))
  (.let_ "zh" (.sqrt64 (v# 0))
  (.let_ "c" (sqvCorrIR (v# 1) (v# 0))
  -- [c, zh, wB, wA, lo, pos, a]
  (.let_ "z2" (.mul64 (v# 1) (.f64 wTwo64))
  (.let_ "na" (.neg64 (v# 7))
  (.let_ "nz2" (.neg64 (v# 1))
  (.let_ "nc" (.neg64 (v# 3))
  -- [nc, nz2, na, z2, c, zh, wB, wA, lo, pos, a]
  (.let_ "kuA" (.ite (v# 9) (v# 2) (v# 10))
  (.let_ "kuB" (.ite (v# 10) (v# 4) (v# 2))
  (.let_ "crB" (.ite (v# 11) (v# 6) (v# 2))
  (.let_ "chB" (.ite (v# 12) (.f64 wZero64) (.f64 wPIh))
  (.let_ "clB" (.ite (v# 13) (.f64 wZero64) (.f64 wPIl))
  -- [clB, chB, crB, kuB, kuA, nc, nz2, na, z2, c, zh, wB, wA, lo, pos, a]
  (.let_ "w" (.ite (v# 13) (v# 12) (v# 11))
  (.let_ "ku" (.ite (v# 14) (v# 5) (v# 4))
  (.let_ "ch" (.ite (v# 15) (.f64 wPI2h) (v# 3))
  (.let_ "cl" (.ite (v# 16) (.f64 wPI2l) (v# 3))
  (.let_ "cr" (.ite (v# 17) (.f64 wZero64) (v# 6))
  (sqvTailIR (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)))))))))))))))))))))

end

/-- `asin` in any mode: `asin64IRk` with the test for `|x| < 2^-26` first, as nearly every input of those spread
over all exponents is there. -/
def asinSqvFn (name : String) : Fn1D := ⟨name,
  .note (.rem "|x| < 2^-26 gives x, |x| = 1 gives +-pi/2, |x| > 1 gives NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3e50000000000000#64)) (.flag .underflow (v# 2) (v# 2))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (a64SgnIR (.let_ "a" (.ofBits64 (v# 0)) sqvAsinKIR) (v# 1))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64)) (a64SgnIR (.f64 wPI2h) (v# 1))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))⟩

/-- `acos` in any mode: first `π/2 - x` below `2^-26`, which leaves the kernel the fewest inputs. -/
def acosSqvFn (name : String) : Fn1D := ⟨name,
  .note (.rem "|x| < 2^-26 gives pi/2 - x, x = 1 gives 0, x = -1 gives pi, |x| > 1 gives NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3e50000000000000#64))
    (.let_ "h" (.f64 wPI2h) (.let_ "l" (.sub64 (.f64 wPI2l) (v# 3)) fixDDIR))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.let_ "a" (.ofBits64 (v# 0)) (.let_ "ux" (v# 2) (.let_ "a" (v# 1) sqvAcosKIR)))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wPIh))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))⟩

end Mathri.Atan
