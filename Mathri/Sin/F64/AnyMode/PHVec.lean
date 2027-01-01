/-
The Payne–Hanek reduction with FMA in binary64 arithmetic, in any rounding mode `m`: `|x| = xr·2^(16j - 1008)` with
`j` the exponent's upper bits, and `|x|·128/π` modulo `256` is `xr·(c0 + c1 + c2 + c3)`, the row `j` of `phfT`.

    xr·c0 = p0 + e0,  xr·c1 = p1 + e1,  xr·c2 = p2 + e2        (exact)

`p0` is a multiple of `256`; `e0` and `p1` lose their integer parts and `e1` and `p2` their multiples of `2^-51`, so
that the sums `h` and `l` are exact in every mode. `Mathri.Sin.phFM_spec` gives what `phRG_spec` gives for the
reduction on integers (`anPHFM`), at less than half its operations on a vector. Scalar code keeps the integers, whose
128-bit products are faster there.
-/
module

public import Mathri.Sin.F64.AnyMode.PhfData
public import Mathri.Sin.F64.AnyMode.PHF
public import Mathri.Sin.F64.FnIR
public import Mathri.F64.ModeNear

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 3000

/-- `1.5·2^52` and `1.5·2`. -/
def wPh52 : Nat := 0x4338000000000000
def wPh1 : Nat := 0x4008000000000000

/-- `(i, h, l, g)`: `xr·(c0 + c1 + c2 + c3)` is near `i + h + l + g` modulo `256`. -/
noncomputable def phfCore (m : Mode) (xr c0 c1 c2 c3 : Binary64) : BitVec 32 × Binary64 × Binary64 × Binary64 :=
  let C52 : Binary64 := ExecFloat.Binary.ofNatBits wPh52
  let C1 : Binary64 := ExecFloat.Binary.ofNatBits wPh1
  let p0 := ExecFloat.Binary.mul xr c0 m
  let e0 := ExecFloat.Binary.fma xr c0 (-p0) m
  let p1 := ExecFloat.Binary.mul xr c1 m
  let e1 := ExecFloat.Binary.fma xr c1 (-p1) m
  let p2 := ExecFloat.Binary.mul xr c2 m
  let e2 := ExecFloat.Binary.fma xr c2 (-p2) m
  let s0 := ExecFloat.Binary.add e0 C52 m
  let d0 := ExecFloat.Binary.sub e0 (ExecFloat.Binary.sub s0 C52 m) m
  let s1 := ExecFloat.Binary.add p1 C52 m
  let d1 := ExecFloat.Binary.sub p1 (ExecFloat.Binary.sub s1 C52 m) m
  let a1 := ExecFloat.Binary.sub (ExecFloat.Binary.add e1 C1 m) C1 m
  let a2 := ExecFloat.Binary.sub (ExecFloat.Binary.add p2 C1 m) C1 m
  let h0 := ExecFloat.Binary.add (ExecFloat.Binary.add d0 d1 m) (ExecFloat.Binary.add a1 a2 m) m
  let l := ExecFloat.Binary.add (ExecFloat.Binary.sub e1 a1 m) (ExecFloat.Binary.sub p2 a2 m) m
  let s := ExecFloat.Binary.add h0 (ExecFloat.Binary.ofNatBits wSh36) m
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s0)).setWidth 32 +
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s1)).setWidth 32 + (near36B s >>> 16).setWidth 32,
    ExecFloat.Binary.sub h0 (near36K m s) m, l, ExecFloat.Binary.add e2 (ExecFloat.Binary.mul xr c3 m) m)

/-- `(h + l + g)·π/128` as `rh + rl`. -/
noncomputable def phfEnd (m : Mode) (h l g : Binary64) : Binary64 × Binary64 :=
  let P1 : Binary64 := ExecFloat.Binary.ofNatBits wPCH
  let sv := ExecFloat.Binary.add h l m
  let lo := ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub h sv m) l m) g m
  let rh := ExecFloat.Binary.mul sv P1 m
  (rh, ExecFloat.Binary.add (ExecFloat.Binary.fma sv P1 (-rh) m)
    (ExecFloat.Binary.fma sv (ExecFloat.Binary.ofNatBits wP2) (ExecFloat.Binary.mul lo P1 m) m) m)

/-- The factor `xr` of the word `ax` of `|x|`. -/
noncomputable def phfX (ax : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((ax &&& 0xffffffffffffff#64) ||| 0x3f00000000000000#64).toNat

/-- Entry `k` of the row of `ax`. -/
noncomputable def phfC (ws : List (BitVec 64)) (ax : BitVec 64) (k : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (ws.getD (((ax >>> 56).setWidth 32 <<< 2 + k).toNat % ws.length) 0).toNat

/-- `(i, rh, rl)` from the word `ax` of `|x|`. -/
noncomputable def phFM (ws : List (BitVec 64)) (m : Mode) (ax : BitVec 64) : BitVec 32 × Binary64 × Binary64 :=
  let R := phfCore m (phfX ax) (phfC ws ax 0#32) (phfC ws ax 1#32) (phfC ws ax 2#32) (phfC ws ax 3#32)
  (R.1, phfEnd m R.2.1 R.2.2.1 R.2.2.2)

/-- `phFM` as the inline C function `trig64_phf`, in the context `[ax, …]`. -/
def phFIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.u64 :: Γ) (.tup [.u32, .f64, .f64]) :=
  .call (ps := [.u64]) (params := ["ax"]) "trig64_phf" .hot (
  .note (.rem "Payne-Hanek reduction in binary64. |x| = xr*2^(16*j - 1008), xr in [2^-15, 2) and j = ax >> 56; row j holds 128/pi*2^(16*j - 1008) modulo 2^75, plus 2^75, as c0 + c1 + c2 + c3.") <|
  .let_ "xr" (.ofBits64 (.or (.and (v# 0) (.word (0xffffffffffffff#64))) (.word (0x3f00000000000000#64)))) <|
  .let_ "j" (.shl (.trunc (.shr (v# 1) 56)) 2) <|
  .let_ "c0" (.ofBits64 (.table "" ws (v# 0))) <|
  .let_ "c1" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word 1#32)))) <|
  .let_ "c2" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word 2#32)))) <|
  .let_ "c3" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word 3#32)))) <|
  .note (.rem "The products xr*c0 = p0 + e0, xr*c1 = p1 + e1 and xr*c2 = p2 + e2, exactly; p0 is a multiple of 256, and drops out.") <|
  .let_ "p0" (.mul64 (v# 5) (v# 3)) <|
  .let_ "e0" (.fma64 (v# 6) (v# 4) (.neg64 (v# 0))) <|
  .let_ "p1" (.mul64 (v# 7) (v# 4)) <|
  .let_ "e1" (.fma64 (v# 8) (v# 5) (.neg64 (v# 0))) <|
  .let_ "p2" (.mul64 (v# 9) (v# 5)) <|
  .let_ "e2" (.fma64 (v# 10) (v# 6) (.neg64 (v# 0))) <|
  .note (.rem "Take the integers out of e0 and p1 (in the low bits of s0 and s1), and the multiples of 2^-51 out of e1 and p2. Every step is exact, in any rounding mode, down to l.") <|
  .let_ "s0" (.add64 (v# 4) (.f64 wPh52)) <|
  .let_ "d0" (.sub64 (v# 5) (.sub64 (v# 0) (.f64 wPh52))) <|
  .let_ "s1" (.add64 (v# 5) (.f64 wPh52)) <|
  .let_ "d1" (.sub64 (v# 6) (.sub64 (v# 0) (.f64 wPh52))) <|
  .let_ "a1" (.sub64 (.add64 (v# 6) (.f64 wPh1)) (.f64 wPh1)) <|
  .let_ "a2" (.sub64 (.add64 (v# 6) (.f64 wPh1)) (.f64 wPh1)) <|
  .let_ "h0" (.add64 (.add64 (v# 4) (v# 2)) (.add64 (v# 1) (v# 0))) <|
  .let_ "l" (.add64 (.sub64 (v# 9) (v# 2)) (.sub64 (v# 8) (v# 1))) <|
  .note (.rem "The nearest integer to h0, on the word b as in the reduction below 2^29.") <|
  .let_ "b" (.iadd (.bits64 (.add64 (v# 1) (.f64 wSh36))) (.word (0x8000#64))) <|
  .let_ "h" (.sub64 (v# 2) (.sub64 (.ofBits64 (.and (v# 0) (.word (0xffffffffffff0000#64)))) (.f64 wSh36))) <|
  .let_ "i" (.iadd (.iadd (.trunc (.bits64 (v# 9))) (.trunc (.bits64 (v# 7)))) (.trunc (.shr (v# 1) 16))) <|
  .note (.rem "The fraction h + l + (e2 + xr*c3) as sv + lo, and rh + rl = (sv + lo)*pi/128.") <|
  .let_ "sv" (.add64 (v# 1) (v# 3)) <|
  .let_ "lo" (.add64 (.add64 (.sub64 (v# 2) (v# 0)) (v# 4)) (.add64 (v# 12) (.mul64 (v# 23) (v# 18)))) <|
  .let_ "rh" (.mul64 (v# 1) (.f64 wPCH)) <|
  .let_ "rl" (.add64 (.fma64 (v# 2) (.f64 wPCH) (.neg64 (v# 0))) (.fma64 (v# 2) (.f64 wP2) (.mul64 (v# 1) (.f64 wPCH)))) <|
    (.tcons (v# 4) (.tcons (v# 1) (.tcons (v# 0) .tnil)))
  ) (.tcons (v# 0) .tnil)

set_option maxRecDepth 100000 in
theorem phFIR_evalM (ws : List (BitVec 64)) (m : Mode) {Γ : List Ty} (ax : BitVec 64) (ρ : Env Γ) :
    (phFIR ws (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) =
      ((phFM ws m ax).1, (phFM ws m ax).2.1, (phFM ws m ax).2.2, ()) := by
  simp only [phFIR, Exp.evalM, Env.pushT, Env.get, phFM, phfC, BitVec.add_zero]
  rfl

end Mathri.Sin
