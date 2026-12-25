/-
The accurate path of the correctly rounded binary64 `exp10m1`, the cold C function
`exp10m1_accurate` on the word `u` of `x`:

    |x| < 1/32        `gAS` on the word of `x·2^512` (exact), one program per sign
    x = 16            RN(10^16 + (-1)): 10^16 - 1 is a midpoint, outside the axiom
    x ≥ 1/32          `expm1`'s `gEmP` with `exp10`'s reduction (`I ≈ 2^148·log2 10`)
    x ≤ -1/32         `expm1`'s `gEmN` with `exp10`'s reduction
-/
module

public import Mathri.Exp10m1.F64.CR.AccS
public import Mathri.Exp10m1.F64.CR.LinPN
public import Mathri.Exp10.F64.Inst
public import Mathri.Exp2.F64.Data

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 FloatLib.Floats
open Mathri.Expm1 (emLinIR gEmP gEmN emAccPW emAccNW)
open Mathri.Atan (prog_eval arc_call_top)
open Mathri.Exp (ae64Red)

/-- `1/32`. -/
def w1o32 : BitVec 64 := 0x3fa0000000000000#64
/-- `2^512`. -/
def w2p512 : Nat := 0x5ff0000000000000
/-- `16`. -/
def w16 : BitVec 64 := 0x4030000000000000#64
/-- `10^16`. -/
def wE16 : Nat := 0x4341c37937e08000
/-- `-1`. -/
def wM1 : Nat := 0xbff0000000000000

/-- `RN(10^16 + (-1))`, inexact. -/
def acc16 : Exp [.u64, .u64] .f64 := .add64 (.f64 wE16) (.opq64 (.f64 wM1))

/-- The body of `exp10m1_accurate` around the word programs, on the word on top of `[_, ax, u]`. -/
def accBodyG (sp sn pp nn : Exp [.u64, .u64, .u64] .f64) : Exp [.u64] .f64 :=
  -- ax: [ax, u]
  .note (.rem "Accurate path of exp10m1, on the word u of x, by range of |x|.") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word w1o32))
    -- the word of `x·2^512`: [ws, ax, u]
    (.note (.rem "|x| < 1/32: integer series on the word of x*2^512") <|
      .note (.rem "(the scaling is exact), one program per sign.") <|
      .let_ "ws" (.bits64 (.mul64 (.ofBits64 (v# 1)) (.f64 w2p512)))
      (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) sp sn))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
      (.note (.rem "\nx >= 1/32: integer exp path. x = 16 apart: 10^16 - 1 is a midpoint") <|
        .note (.rem "between two doubles, so it is left to the rounding of 10^16 + (-1).") <|
        .ite (.eq (v# 1) (.word w16)) acc16 (.let_ "u" (v# 1) pp))
      (.note (.rem "\nx <= -1/32.") <|
        .let_ "u" (v# 1) nn)))

/-- The body of `exp10m1_accurate`. -/
abbrev accBody (I : ℕ) (D : A64Data) : Exp [.u64] .f64 :=
  accBodyG (emLinIR (gAS false) _) (emLinIR (gAS true) _) (emLinIR (gEmP I D) _) (emLinIR (gEmN I D) _)

private theorem and_mag {W : ℕ} (hW : W < 2 ^ 64) :
    (ow W &&& 0x7fffffffffffffff#64).toNat = W % 2 ^ 63 := by
  rw [show (0x7fffffffffffffff#64) = ow (2 ^ 63 - 1) from rfl, ow_and hW (by norm_num), ow_toNat (by omega)]

/-- The word of `x·2^512`, `x` of word `W`. -/
def wS (W : ℕ) : ℕ :=
  ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits W * ExecFloat.Binary.ofNatBits w2p512 : Binary64)

section
variable {sp sn pp nn : Exp [.u64, .u64, .u64] .f64} {W : ℕ} (hW : W < 2 ^ 64)
local notation "pl" => (fun w => ExecFloat.Binary.ofNatBits w : ℕ → Binary32)

include hW in
theorem accBodyG_S (ha : W % 2 ^ 63 < 0x3fa0000000000000) :
    (accBodyG sp sn pp nn).evalP pl (.cons (ow W) .nil) =
      (if W < 2 ^ 63 then sp else sn).evalP pl
        (.cons (ow (wS W)) (.cons (ow W &&& 0x7fffffffffffffff#64) (.cons (ow W) .nil))) := by
  have hm := and_mag hW
  have h1 : (ow W &&& 0x7fffffffffffffff#64).toNat < w1o32.toNat := by rw [hm]; exact ha
  unfold accBodyG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h1, ite_true]
  have hws : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits (ow W).toNat * ExecFloat.Binary.ofNatBits w2p512 : Binary64))) = ow (wS W) := by
    rw [ow_toNat hW]; rfl
  rw [hws]
  by_cases hs : W < 2 ^ 63
  · have : (ow W).toNat < (0x8000000000000000#64).toNat := by rw [ow_toNat hW]; exact hs
    simp only [this, ite_true, hs]
  · have : ¬ (ow W).toNat < (0x8000000000000000#64).toNat := by rw [ow_toNat hW]; exact hs
    simp only [this, ite_false, hs]

include hW in
theorem accBodyG_P (ha : 0x3fa0000000000000 ≤ W) (hs : W < 2 ^ 63) (h16 : W ≠ 0x4030000000000000) :
    (accBodyG sp sn pp nn).evalP pl (.cons (ow W) .nil) =
      pp.evalP pl (.cons (ow W) (.cons (ow W &&& 0x7fffffffffffffff#64) (.cons (ow W) .nil))) := by
  have hm := and_mag hW
  have h1 : ¬ (ow W &&& 0x7fffffffffffffff#64).toNat < w1o32.toNat := by
    rw [hm]; unfold w1o32; simp; omega
  have h2 : (ow W).toNat < (0x8000000000000000#64).toNat := by rw [ow_toNat hW]; exact hs
  have h3 : ¬ ow W = w16 := by
    intro h; apply h16; have := congrArg BitVec.toNat h; rwa [ow_toNat hW] at this
  unfold accBodyG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h1, h2, h3, ite_true, ite_false]

include hW in
theorem accBodyG_N (ha : 0x3fa0000000000000 ≤ W % 2 ^ 63) (hs : 2 ^ 63 ≤ W) :
    (accBodyG sp sn pp nn).evalP pl (.cons (ow W) .nil) =
      nn.evalP pl (.cons (ow W) (.cons (ow W &&& 0x7fffffffffffffff#64) (.cons (ow W) .nil))) := by
  have hm := and_mag hW
  have h1 : ¬ (ow W &&& 0x7fffffffffffffff#64).toNat < w1o32.toNat := by
    rw [hm]; unfold w1o32; simp; omega
  have h2 : ¬ (ow W).toNat < (0x8000000000000000#64).toNat := by rw [ow_toNat hW]; simp; omega
  unfold accBodyG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h1, h2, ite_false]

theorem accBodyG_16 :
    (accBodyG sp sn pp nn).evalP pl (.cons (ow 0x4030000000000000) .nil) = acc16.evalP pl
      (.cons (ow 0x4030000000000000 &&& 0x7fffffffffffffff#64) (.cons (ow 0x4030000000000000) .nil)) := by
  unfold accBodyG
  simp only [Exp.evalP, Env.get]
  rfl

end

set_option compiler.extract_closed false in
/-- `exp10m1_accurate`, on the word on top of the context. -/
def accCall (I : ℕ) (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "exp10m1_accurate" .cold (accBody I D) (.tcons (.var .zero) .tnil)

/-- `exp10m1_accurate` as a function of the word. -/
def accF (I : ℕ) (D : A64Data) (w : BitVec 64) : Binary64 :=
  (accCall I D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem accCall_ir (I : ℕ) (D : A64Data) : AccIR (accCall I D) (accF I D) := fun _Γ ρ w =>
  (arc_call_top _ "exp10m1_accurate" .cold (accBody I D) w ρ).trans
    (arc_call_top _ "exp10m1_accurate" .cold (accBody I D) w .nil).symm

/-- **`exp10m1_accurate` on `|x| < 1/32`**, `x` of word `W`. -/
theorem accF_S (I : ℕ) (D : A64Data) {W : ℕ} (hW : W < 2 ^ 64) (ha : W % 2 ^ 63 < 0x3fa0000000000000)
    (hok : ASOK (decide (2 ^ 63 ≤ W)) (wS W)) :
    accF I D (ow W) = ExecFloat.Binary.ofNatBits (asW (decide (2 ^ 63 ≤ W)) (wS W)) := by
  unfold accF accCall
  rw [arc_call_top, accBodyG_S hW ha]
  have hw := word_cons_zero (Γ := [.u64, .u64])
    (.cons (t := .u64) (ow W &&& 0x7fffffffffffffff#64) (.cons (t := .u64) (ow W) .nil)) (ow (wS W))
  have hlt := hok.lt
  by_cases hs : W < 2 ^ 63
  · have hd : decide (2 ^ 63 ≤ W) = false := by simp; omega
    rw [hd] at hok ⊢
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    exact prog_eval _ _ hw (asW_lt hok) fun xb => by rw [ow_toNat hlt]; exact gAS_spec _ false hok
  · have hd : decide (2 ^ 63 ≤ W) = true := by simp; omega
    rw [hd] at hok ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact prog_eval _ _ hw (asW_lt hok) fun xb => by rw [ow_toNat hlt]; exact gAS_spec _ true hok

/-- **`exp10m1_accurate` on `x ≥ 1/32`, `x ≠ 16`.** -/
theorem accF_P {I : ℕ} (hI : Mathri.Exp10.AE10Inst I) {D : A64Data} (hD : A64LinOK D = true) {W : ℕ}
    (ha : 0x3fa0000000000000 ≤ W) (hs : W < 2 ^ 63) (h16 : W ≠ 0x4030000000000000)
    (hok : EmP10OK I D W) :
    accF I D (ow W) = ExecFloat.Binary.ofNatBits (emAccPW D (ae64Red I W)) := by
  unfold accF accCall
  rw [arc_call_top, accBodyG_P hok.w ha hs h16]
  exact prog_eval _ _ (word_cons_zero _ (ow W)) (Nat.mod_lt _ (by norm_num)) fun xb => by
    rw [ow_toNat hok.w]; exact gEmP10_spec _ hI hD hok

/-- **`exp10m1_accurate` on `x ≤ -1/32`.** -/
theorem accF_N {I : ℕ} (hI : Mathri.Exp10.AE10Inst I) {D : A64Data} (hD : A64LinOK D = true) {W : ℕ}
    (ha : 0x3fa0000000000000 ≤ W % 2 ^ 63) (hs : 2 ^ 63 ≤ W) (hok : EmN10OK I D W) :
    accF I D (ow W) = ExecFloat.Binary.ofNatBits (emAccNW D (ae64Red I W)) := by
  unfold accF accCall
  rw [arc_call_top, accBodyG_N hok.w ha hs]
  exact prog_eval _ _ (word_cons_zero _ (ow W)) (Mathri.Atan.arcOut_lt hok.v1 hok.v2 _) fun xb => by
    rw [ow_toNat hok.w]; exact gEmN10_spec _ hI hD hok

/-- **`exp10m1_accurate` at `x = 16`.** -/
theorem accF_16 (I : ℕ) (D : A64Data) :
    accF I D (ow 0x4030000000000000) =
      ExecFloat.Binary.ofNatBits wE16 + ExecFloat.Binary.ofNatBits wM1 := by
  unfold accF accCall
  rw [arc_call_top, accBodyG_16]
  rfl

end Mathri.Exp10m1
