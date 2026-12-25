/-
The correctly rounded core of `rootnf` (`rfMag`), on `(|x|, n)`:

    m = powf's core on yd = 1/(double)n, with the tail Mathri.Rootn.rtTail
    m < 2^31            → m                       (RN(v), v = |x|^(1/n))
    otherwise            → rootnf_dec(|x|, n, c = m & 0x7fffffff)   (cold)

`rootnf_dec`: `|n| ≥ 2^32` gives `1.0`. Otherwise, with `M` the midpoint of the values of `c` and
`c + 1` as a binary64 (`wMid`: `(2c + 1)·2^-150` for a subnormal `c`, else the word
`(c << 29) + 0x3800000010000000`), the comparison `rootnf_cmp` (`Mathri.Rootn.rtCmpIR`) of
`log2|x|` with `n·log2 M` tells on which side of `M` the root lies (for `n < 0` the order turns):
`c + 1` above, `c` below.
-/
module

public import Mathri.Rootn.F32.CR.Tail
public import Mathri.Rootn.F32.CR.Cmp
public import Mathri.Rootn.F32.Fn

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats
open Mathri.Log2 (L64AccData)

/-- `2^-150` in binary64. -/
def w2m150 : Nat := 0x3690000000000000

/-- The word of the midpoint `M` above `c`'s value, as a binary64. -/
def wMid (c : BitVec 32) : BitVec 64 :=
  if decide (c.toNat < (0x800000#32).toNat) then
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (cvt64F (c.setWidth 64 + c.setWidth 64 + 1#64) * f64w w2m150))
  else c.setWidth 64 <<< 29 + 0x3800000010000000#64

def wMidIR {Γ : List Ty} (c : Exp Γ .u32) : Exp Γ .u64 :=
  .ite (.ult c (.word 0x800000#32))
    (.bits64 (.mul64 (.cvt64 (.iadd (.iadd (.zext c) (.zext c)) (.word 1#64))) (.f64 w2m150)))
    (.iadd (.shl (.zext c) 29) (.word 0x3800000010000000#64))

/-- The decoding step on `(|x|, n, c)`. -/
def rtDec (DL : L64AccData) (ax : BitVec 32) (n : BitVec 64) (c : BitVec 32) : BitVec 32 :=
  if decide ((n + 0xffffffff#64).toNat < (0x1ffffffff#64).toNat) then
    let r := (rtCmpIR DL [.u64, .u64, .u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF (ofW32 ax))))
        (.cons (wMid c) (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cvt64F n))) .nil)))
    if (if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then decide (r = 1#32)
      else decide (r = 2#32)) then c + 1#32 else c
  else 0x3f800000#32

/-- The decoding step, in the context `[c, n, ax]`. -/
def rtDecIR (DL : L64AccData) : Exp [.u32, .u64, .u32] .u32 :=
  .note (.rem "Exact decision between the binary32 words c and c + 1 for |x|^(1/n), by") <|
  .note (.rem "comparing") <|
  .note (.rem "log2(|x|) with n*log2(M), M the midpoint of their values. |n| >= 2^32 gives") <|
  .note (.rem "1.0.") <|
  .ite (.ult (.iadd (v# 1) (.word 0xffffffff#64)) (.word 0x1ffffffff#64))
    -- wm: [c, n, ax]; r: [wm, c, n, ax]
    (.let_ "wm" (wMidIR (v# 0))
    (.let_ "r" (rtCmpCall DL (.bits64 (.ext (.ofBits (v# 3)))) (v# 0) (.bits64 (.cvt64 (v# 2))))
    -- [r, wm, c, n, ax]
      (.ite (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 3)) (.eq (v# 0) (.word 1#32))
          (.eq (v# 0) (.word 2#32)))
        (.iadd (v# 2) (.word 1#32)) (v# 2))))
    (.word 0x3f800000#32)

theorem rtDecIR_eval (DL : L64AccData) (ax : BitVec 32) (n : BitVec 64) (c : BitVec 32) :
    (rtDecIR DL).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons c (.cons n (.cons ax .nil))) =
      rtDec DL ax n c := rfl

/-- The correctly rounded core. -/
def rfMag (DL : L64AccData) (lg : Binary32 → Binary64) (E : Mathri.Exp2.E2Words) (ax : BitVec 32)
    (n : BitVec 64) : BitVec 32 :=
  let m := pwMag lg E rtTail ax (ydOf n)
  if decide (m.toNat < (0x80000000#32).toNat) then m else rtDec DL ax n (m &&& 0x7fffffff#32)

/-- The core's body, in the context `[n, ax]`. -/
def rfMagBodyIR (DL : L64AccData) (lg : Exp [.u32, .f32] .f64) (E : Mathri.Exp2.E2Words) :
    Exp [.u64, .u32] .u32 :=
  -- m: [n, ax]
  .note (.rem "m ~ |x|^(1/n) by the core of powf on 1/(double)n; bit 31 set if it cannot round") <|
  .let_ "m" (pwCallIR "rootnf_core_cr" lg E rtTailIR (v# 1) (ydIR (v# 0)))
  -- [m, n, ax]
  (.ite (.ult (v# 0) (.word 0x80000000#32)) (v# 0)
    (.call (ps := [.u32, .u64, .u32]) (params := ["ax", "n", "c"]) "rootnf_dec_cr" .cold
      (rtDecIR DL)
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (.and (v# 0) (.word 0x7fffffff#32)) .tnil)))))

/-- The core, as the C function `rootnf_mag_cr` on `(|x|, n)`. -/
def rfMagIR (DL : L64AccData) (lg : Exp [.u32, .f32] .f64) (E : Mathri.Exp2.E2Words) {Γ : List Ty}
    (ax : Exp Γ .u32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  .call (ps := [.u32, .u64]) (params := ["ax", "n"]) "rootnf_mag_cr" .hot (rfMagBodyIR DL lg E)
    (.tcons ax (.tcons n .tnil))

theorem rfMagIR_ok (DL : L64AccData) {lg : Exp [.u32, .f32] .f64} {lgF : Binary32 → Binary64}
    (hlg : PwLogOK lg lgF) (E : Mathri.Exp2.E2Words) :
    RtMagOK (rfMagIR DL lg E) (rfMag DL lgF E) := by
  intro Γ' ax n ρ
  have hb : ∀ (a : BitVec 32) (k : BitVec 64),
      (rfMagBodyIR DL lg E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons k (.cons a .nil)) =
        rfMag DL lgF E a k := by
    intro a k
    unfold rfMagBodyIR rfMag
    simp only [Exp.evalP]
    rw [pwCallIR_ok "rootnf_core_cr" hlg E rtTail_ok]
    rfl
  exact hb _ _

end Mathri.Rootn
