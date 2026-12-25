/-
The accurate paths of the correctly rounded binary64 `2^x - 1` as cold C functions of the word of
`x` (MathriIR calls of straight-line word programs):

- `exp2m1_accurate_tiny`, `0 < |x| < 2^-53`: `gT0`, `gT1`, `gT2P`, `gT2N` behind tests on the word;
- `exp2m1_accurate_small`, `2^-53 ≤ |x| < 23/256`: the series, `gE2SP` or `gE2SN` by sign;
- `exp2m1_accurate`, `exp2m1_accurate_neg`: `expm1`'s on `exp2`'s `Y` (`gE2P`, `gE2N`).
-/
module

public import Mathri.Exp2m1.F64.CR.LinExp
public import Mathri.Exp2m1.F64.CR.LinSer
public import Mathri.Exp2m1.F64.CR.LinTiny
public import Mathri.Expm1.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 FloatLib.Floats
open Mathri.Expm1 (emLinIR)

/-- `2^-1021`: below it in magnitude, `gT0`. -/
def wT0 : BitVec 64 := 0x0020000000000000#64
/-- `2^-128`: below it in magnitude, `gT1`. -/
def wT1 : BitVec 64 := 0x37f0000000000000#64

/-- A tiny branch: the program `g` on the word `x` (under `|x|`). -/
def accTBr (g : ℕ → Gen ℕ) : Exp [.u64, .u64] .f64 := .let_ "ux" (v# 1) (emLinIR g [.u64, .u64, .u64])

/-- The body of `exp2m1_accurate_tiny`. -/
def accTIR : Exp [.u64] .f64 :=
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "0 < |x| < 2^-53: below 2^-1021 (subnormal result), below 2^-128, else by the") <|
  .note (.rem "sign of x") <|
    .ite (.ult (v# 0) (.word wT0)) (accTBr gT0)
    (.ite (.ult (v# 0) (.word wT1)) (accTBr gT1)
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (accTBr gT2P) (accTBr gT2N))))

/-- The body of `exp2m1_accurate_small`: the program of the sign of `x`. -/
def accSIR : Exp [.u64] .f64 :=
  .note (.rem "2^-53 <= |x| < 23/256: the series of e^|x*log 2|, one program per sign") <|
  .ite (.ult (v# 0) (.word 0x8000000000000000#64)) (emLinIR gE2SP [.u64]) (emLinIR gE2SN [.u64])

set_option compiler.extract_closed false in
/-- `exp2m1_accurate_tiny`, on the word on top of the context. -/
def accTCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "exp2m1_accurate_tiny" .cold accTIR (.tcons (v# 0) .tnil)

set_option compiler.extract_closed false in
/-- `exp2m1_accurate_small`, on the word on top of the context. -/
def accSCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "exp2m1_accurate_small" .cold accSIR (.tcons (v# 0) .tnil)

set_option compiler.extract_closed false in
/-- `exp2m1_accurate`, on the word on top of the context. -/
def accPCall (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "exp2m1_accurate" .cold (emLinIR (gE2P gRedY D) [.u64]) (.tcons (v# 0) .tnil)

set_option compiler.extract_closed false in
/-- `exp2m1_accurate_neg`, on the word on top of the context. -/
def accNCall (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "exp2m1_accurate_neg" .cold (emLinIR (gE2N gRedY D) [.u64]) (.tcons (v# 0) .tnil)

/-- The accurate paths as functions of the word. -/
def accTF (w : BitVec 64) : Binary64 :=
  (accTCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

def accSF (w : BitVec 64) : Binary64 :=
  (accSCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

def accPF (D : A64Data) (w : BitVec 64) : Binary64 :=
  (accPCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

def accNF (D : A64Data) (w : BitVec 64) : Binary64 :=
  (accNCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem accTCall_ir : AccIR accTCall accTF := fun _Γ ρ w =>
  (call_top _ "exp2m1_accurate_tiny" .cold accTIR w ρ).trans
    (call_top _ "exp2m1_accurate_tiny" .cold accTIR w .nil).symm

theorem accSCall_ir : AccIR accSCall accSF := fun _Γ ρ w =>
  (call_top _ "exp2m1_accurate_small" .cold accSIR w ρ).trans
    (call_top _ "exp2m1_accurate_small" .cold accSIR w .nil).symm

theorem accPCall_ir (D : A64Data) : AccIR (accPCall D) (accPF D) := fun _Γ ρ w =>
  (call_top _ "exp2m1_accurate" .cold (emLinIR (gE2P gRedY D) [.u64]) w ρ).trans
    (call_top _ "exp2m1_accurate" .cold (emLinIR (gE2P gRedY D) [.u64]) w .nil).symm

theorem accNCall_ir (D : A64Data) : AccIR (accNCall D) (accNF D) := fun _Γ ρ w =>
  (call_top _ "exp2m1_accurate_neg" .cold (emLinIR (gE2N gRedY D) [.u64]) w ρ).trans
    (call_top _ "exp2m1_accurate_neg" .cold (emLinIR (gE2N gRedY D) [.u64]) w .nil).symm

end Mathri.Exp2m1
