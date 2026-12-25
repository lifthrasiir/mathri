/-
The truncating accurate paths of the binary64 `exp2m1_in` as cold C functions of the word of `x`
(MathriIR calls of straight-line word programs), and their values on the word under the programs'
range conditions:

- `exp2m1_accurate_tiny_in`, `0 < |x| < 2^-53`: `gT0Z`, `gT1Z`, `gT2PZ`, `gT2NZ` behind tests on the
  word;
- `exp2m1_accurate_small_in`, `2^-53 ≤ |x| < 23/256`: the series, `gE2SPZ` or `gE2SNZ` by sign;
- `exp2m1_accurate_in`, `exp2m1_accurate_neg_in`: `expm1`'s on `exp2`'s `Y` (`gE2PZ`, `gE2NZ`).
-/
module

public import Mathri.Exp2m1.F64.IN.LinExp
public import Mathri.Exp2m1.F64.IN.LinSer
public import Mathri.Exp2m1.F64.IN.LinTiny
public import Mathri.Exp2m1.F64.CR.LinIR
import Mathri.Atan.F64.CR.LinAtan

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 FloatLib.Floats
open Mathri.Atan (arcS arcE arcOutZ prog_eval)
open Mathri.Expm1 (emAccPZW emAccNZW emLinIR)

set_option maxRecDepth 20000

/-- The body of `exp2m1_accurate_tiny`. -/
def accTZIR : Exp [.u64] .f64 :=
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "0 < |x| < 2^-53: below 2^-1021 (subnormal result), below 2^-128, else by the") <|
  .note (.rem "sign of x") <|
    .ite (.ult (v# 0) (.word wT0)) (accTBr gT0Z)
    (.ite (.ult (v# 0) (.word wT1)) (accTBr gT1Z)
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (accTBr gT2PZ) (accTBr gT2NZ))))

/-- The body of `exp2m1_accurate_small`: the program of the sign of `x`. -/
def accSZIR : Exp [.u64] .f64 :=
  .note (.rem "2^-53 <= |x| < 23/256: the series of e^|x*log 2|, one program per sign") <|
  .ite (.ult (v# 0) (.word 0x8000000000000000#64)) (emLinIR gE2SPZ [.u64]) (emLinIR gE2SNZ [.u64])

set_option compiler.extract_closed false in
/-- `exp2m1_accurate_tiny`, on the word on top of the context. -/
def accTZCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "exp2m1_accurate_tiny_in" .cold accTZIR (.tcons (v# 0) .tnil)

set_option compiler.extract_closed false in
/-- `exp2m1_accurate_small`, on the word on top of the context. -/
def accSZCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "exp2m1_accurate_small_in" .cold accSZIR (.tcons (v# 0) .tnil)

set_option compiler.extract_closed false in
/-- `exp2m1_accurate`, on the word on top of the context. -/
def accPZCall (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "exp2m1_accurate_in" .cold (emLinIR (gE2PZ gRedY D) [.u64]) (.tcons (v# 0) .tnil)

set_option compiler.extract_closed false in
/-- `exp2m1_accurate_neg`, on the word on top of the context. -/
def accNZCall (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "exp2m1_accurate_neg_in" .cold (emLinIR (gE2NZ gRedY D) [.u64]) (.tcons (v# 0) .tnil)

/-- The accurate paths as functions of the word. -/
def accTZF (w : BitVec 64) : Binary64 :=
  (accTZCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

def accSZF (w : BitVec 64) : Binary64 :=
  (accSZCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

def accPZF (D : A64Data) (w : BitVec 64) : Binary64 :=
  (accPZCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

def accNZF (D : A64Data) (w : BitVec 64) : Binary64 :=
  (accNZCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem accTZCall_ir : AccIR accTZCall accTZF := fun _Γ ρ w =>
  (call_top _ "exp2m1_accurate_tiny_in" .cold accTZIR w ρ).trans
    (call_top _ "exp2m1_accurate_tiny_in" .cold accTZIR w .nil).symm

theorem accSZCall_ir : AccIR accSZCall accSZF := fun _Γ ρ w =>
  (call_top _ "exp2m1_accurate_small_in" .cold accSZIR w ρ).trans
    (call_top _ "exp2m1_accurate_small_in" .cold accSZIR w .nil).symm

theorem accPZCall_ir (D : A64Data) : AccIR (accPZCall D) (accPZF D) := fun _Γ ρ w =>
  (call_top _ "exp2m1_accurate_in" .cold (emLinIR (gE2PZ gRedY D) [.u64]) w ρ).trans
    (call_top _ "exp2m1_accurate_in" .cold (emLinIR (gE2PZ gRedY D) [.u64]) w .nil).symm

theorem accNZCall_ir (D : A64Data) : AccIR (accNZCall D) (accNZF D) := fun _Γ ρ w =>
  (call_top _ "exp2m1_accurate_neg_in" .cold (emLinIR (gE2NZ gRedY D) [.u64]) w ρ).trans
    (call_top _ "exp2m1_accurate_neg_in" .cold (emLinIR (gE2NZ gRedY D) [.u64]) w .nil).symm

/-- **`exp2m1_accurate`** on the word `W` of `x`. -/
theorem accPZF_eval {D : A64Data} (hD : A64LinOK D = true) {W : BitVec 64}
    (hE : 967 ≤ W.toNat / 2 ^ 52 % 2048) (hE' : W.toNat / 2 ^ 52 % 2048 ≤ 1033)
    (hok : E2POK D (a64Red W.toNat)) :
    accPZF D W = ExecFloat.Binary.ofNatBits (emAccPZW D (a64Red W.toNat)) := by
  unfold accPZF accPZCall
  rw [call_top]
  exact prog_eval _ _ (word_cons_zero .nil W) (Nat.mod_lt _ (by norm_num)) fun xb => by
    rw [show ow W.toNat = W by simp [ow]]
    exact gE2PZ_spec _ hD (fun ρ₀ xb => gRedY_spec ρ₀ hE hE') hok

/-- **`exp2m1_accurate_neg`** on the word `W` of `x`. -/
theorem accNZF_eval {D : A64Data} (hD : A64LinOK D = true) {W : BitVec 64}
    (hE : 967 ≤ W.toNat / 2 ^ 52 % 2048) (hE' : W.toNat / 2 ^ 52 % 2048 ≤ 1033)
    (hok : E2NOK D (a64Red W.toNat)) :
    accNZF D W = ExecFloat.Binary.ofNatBits (emAccNZW D (a64Red W.toNat)) := by
  unfold accNZF accNZCall
  rw [call_top]
  exact prog_eval _ _ (word_cons_zero .nil W) (Mathri.Atan.arcOutZ_lt hok.v1 hok.v2 _) fun xb => by
    rw [show ow W.toNat = W by simp [ow]]
    exact gE2NZ_spec _ hD (fun ρ₀ xb => gRedY_spec ρ₀ hE hE') hok

/-- **`exp2m1_accurate_small`** on the word `w` of `x`. -/
theorem accSZF_eval {w : ℕ} (hok : E2SOK w) :
    accSZF (ow w) = ExecFloat.Binary.ofNatBits (e2AccSZW w) := by
  unfold accSZF accSZCall
  rw [call_top]
  have hw := ow_toNat hok.lt
  have hlt := Mathri.Atan.arcOutZ_lt hok.v1 hok.v2 (arcS w)
  by_cases hs : arcS w = true
  · have hlt' : ¬ w < 2 ^ 63 := by simpa [arcS] using hs
    have e : accSZIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow w) .nil) =
        (emLinIR gE2SNZ [.u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow w) .nil) := by
      simp only [accSZIR, Exp.evalP, Env.get, hw]
      split_ifs with h
      · exact absurd h (by simpa using hlt')
      · rfl
    rw [e]
    exact prog_eval _ _ (word_cons_zero .nil (ow w)) hlt fun xb => by
      rw [hw]; have := gE2SZ_spec (Γ₀ := [.u64]) (.cons (ow w) .nil) (xb := xb) hok
      rw [hs] at this; exact this
  · have hlt' : w < 2 ^ 63 := by simpa [arcS] using hs
    have e : accSZIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow w) .nil) =
        (emLinIR gE2SPZ [.u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow w) .nil) := by
      simp only [accSZIR, Exp.evalP, Env.get, hw]
      split_ifs with h
      · rfl
      · exact absurd (by simpa using hlt') h
    rw [e]
    exact prog_eval _ _ (word_cons_zero .nil (ow w)) hlt fun xb => by
      rw [hw]; have := gE2SZ_spec (Γ₀ := [.u64]) (.cons (ow w) .nil) (xb := xb) hok
      rw [Bool.eq_false_iff.2 hs] at this; exact this

private theorem letZ1 {g : ℕ → Gen ℕ} (ax W : BitVec 64) :
    (accTBr g).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (Env.cons (t := .u64) ax (.cons W .nil)) =
      (emLinIR g [.u64, .u64, .u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons W (.cons ax (.cons W .nil))) := rfl

private theorem tprogZ {g : ℕ → Gen ℕ} {ax : BitVec 64} {w v : ℕ} (hw : w < 2 ^ 64) (hv : v < 2 ^ 64)
    (hg : ∀ {Γ₀ : List Ty} (ρ₀ : Env Γ₀) xb, Spec ρ₀ (g xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow v))) :
    (accTBr g).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (Env.cons (t := .u64) ax (.cons (ow w) .nil)) = ExecFloat.Binary.ofNatBits v := by
  rw [letZ1]
  refine prog_eval _ _ (word_cons_zero _ (ow w)) hv fun xb => ?_
  rw [ow_toNat hw]
  exact hg (Env.cons (t := .u64) (ow w) (Env.cons (t := .u64) ax (Env.cons (t := .u64) (ow w) .nil))) xb

private theorem accTZIR_eval (W : BitVec 64) :
    accTZIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons W .nil) =
      let ax := W &&& 0x7fffffffffffffff#64
      let ρ := Env.cons (t := .u64) ax (.cons W .nil)
      if decide (ax.toNat < wT0.toNat) then (accTBr gT0Z).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ
      else if decide (ax.toNat < wT1.toNat) then
        (accTBr gT1Z).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ
      else if decide (W.toNat < (0x8000000000000000#64).toNat) then
        (accTBr gT2PZ).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ
      else (accTBr gT2NZ).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ := by
  unfold accTZIR
  repeat rw [Exp.evalP]
  rfl

private theorem axZ_eq {w : ℕ} (hw : w < 2 ^ 64) :
    (ow w &&& 0x7fffffffffffffff#64).toNat = w % 2 ^ 63 := by
  rw [BitVec.toNat_and, ow_toNat hw]
  exact Nat.and_two_pow_sub_one_eq_mod w 63

/-- **`exp2m1_accurate_tiny`** on the word `w` of `x`, `|x| < 2^-1021`. -/
theorem accTZF_eval0 {w : ℕ} (hw : w < 2 ^ 64) (ha : w % 2 ^ 63 < 2 ^ 53) :
    accTZF (ow w) = ExecFloat.Binary.ofNatBits (tw0Z w) := by
  unfold accTZF accTZCall
  rw [call_top]
  rw [accTZIR_eval]; dsimp only; rw [ite_eq_left (by rw [decide_eq_true_eq, axZ_eq hw]; exact ha)]
  exact tprogZ hw (tw0Z_lt w) fun ρ₀ _ => gT0Z_spec ρ₀ hw

/-- **`exp2m1_accurate_tiny`**, `2^-1021 ≤ |x| < 2^-128`. -/
theorem accTZF_eval1 {w : ℕ} (hok : TOutZOK w (tV0 w)) (ha0 : 2 ^ 53 ≤ w % 2 ^ 63)
    (ha1 : w % 2 ^ 63 < 0x37f0000000000000) :
    accTZF (ow w) = ExecFloat.Binary.ofNatBits (tw1Z w) := by
  have hw := hok.lt
  unfold accTZF accTZCall
  rw [call_top]
  rw [accTZIR_eval]; dsimp only; rw [ite_eq_right (by rw [decide_eq_true_eq, axZ_eq hw]; exact Nat.not_lt.2 ha0),
    ite_eq_left (by rw [decide_eq_true_eq, axZ_eq hw]; exact ha1)]
  exact tprogZ hw (lt_of_le_of_lt (Nat.sub_le _ _) (Mathri.Atan.arcOutZ_lt hok.v1 hok.v2 _))
    fun ρ₀ _ => gT1Z_spec ρ₀ hok

/-- **`exp2m1_accurate_tiny`**, `2^-128 ≤ |x| < 2^-53`. -/
theorem accTZF_eval2 {w : ℕ} (hok : T2ZOK w) (ha0 : 0x37f0000000000000 ≤ w % 2 ^ 63) :
    accTZF (ow w) = ExecFloat.Binary.ofNatBits (tw2Z w) := by
  have hw := hok.out.lt
  have hlt : tw2Z w < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.sub_le _ _) (Mathri.Atan.arcOutZ_lt hok.out.v1 hok.out.v2 (arcS w))
  unfold accTZF accTZCall
  rw [call_top]
  rw [accTZIR_eval]; dsimp only; rw [ite_eq_right (by rw [decide_eq_true_eq, axZ_eq hw]; rw [show wT0.toNat = 2 ^ 53 from rfl]; omega),
    ite_eq_right (by rw [decide_eq_true_eq, axZ_eq hw]; rw [show wT1.toNat = 0x37f0000000000000 from rfl]; omega)]
  by_cases hs : arcS w = true
  · have hlt' : ¬ w < 2 ^ 63 := by simpa [arcS] using hs
    rw [ite_eq_right (by rw [decide_eq_true_eq, ow_toNat hw]; simpa using hlt')]
    exact tprogZ hw hlt fun ρ₀ _ => gT2NZ_spec ρ₀ hok hs
  · have hlt' : w < 2 ^ 63 := by simpa [arcS] using hs
    rw [ite_eq_left (by rw [decide_eq_true_eq, ow_toNat hw]; simpa using hlt')]
    exact tprogZ hw hlt fun ρ₀ _ => gT2PZ_spec ρ₀ hok (Bool.eq_false_iff.2 hs)

end Mathri.Exp2m1
