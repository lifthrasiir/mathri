/-
The binary64 `tan_in` without FMA in stages (`Mathri.NoFma.nfInFn`): the quotient `(q, ql)` of the pair
kernel (`nfTanPairZ`, within `103·2^-69`) and the neighbour test. The 0.3% of the inputs that fail it
run the program of `Mathri.Tan.F64.IN.NoFma`; those below `2^-27`, NaN and the infinities a short one,
`tanInTinyFn`, that gives the same ends.
-/
module

public import Mathri.Tan.F64.IN.NoFma
public import Mathri.Sin.F64.IN.NoFma.Nbr
import Mathri.Cos.F64.Lower
import Mathri.Tan.F64.CR.Acc
import Mathri.Sin.F64.CR.FastTable
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.F64 Mathri.IR FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- `53·2^52 + D`, `D = 104·2^38`. -/
def wNbrT : BitVec 64 := 0x03501a0000000000#64

theorem wNbrT_ok : NbrWidth wNbrT (104 * 2 ^ 38) (103 / 2 ^ 69) (1 / 2 ^ 48) where
  hK := by decide
  hD0 := by norm_num
  hD := by norm_num
  he0 := by norm_num
  he := by norm_num
  hq0 := by norm_num
  hq := by norm_num
  hw := by norm_num

private theorem nfIn_tan {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64NfKerPOK kp) :
    NfInOK 996 0#32 (nfTanPairZ kp) (103 / 2 ^ 69) (1 / 2 ^ 48) Real.tan := by
  intro x hx hlo
  rw [show (2 : ℝ) ^ (((996 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 27 by norm_num] at hlo
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfRed_ok hx hlo
  have hS := sin_lower27 hx hlo
  have hC := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have h := nfTanPairZ_spec hk hidx frh frl hh hl hrh0 hr hred hS hC
  have hC0 : (0 : ℝ) < |Real.cos (val x)| := lt_of_lt_of_le (by norm_num) hC
  have hS0 : (0 : ℝ) < |Real.sin (val x)| := lt_of_lt_of_le (by norm_num) hS
  unfold nfInHL
  rw [BitVec.add_zero]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_, ?_⟩
  · rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ hC0]
    have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (val x))
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 61)
    linarith only [this, hS]
  · rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ hC0]
    have := Real.abs_sin_le_one (val x)
    linarith only [this, hC]

theorem nfTanPairIR_ok {ws : List (BitVec 64)} (hw : tabRot ws = true) :
    PairKerIR (nfTanPairIR ws) (nfTanPairZ (c64FKPN true ws)) :=
  fun i rh rl => nfTanPairIR_eval hw i rh rl .nil

/-- `tan_in` below `2^-27`, on NaN and on the infinities: what `t64InFnG` does there. -/
def tanInTinyFn : Fn1DI :=
  ⟨"tan_in_tiny", .let_ "ux" (.bits64 (v# 0))
    (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
      (.ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
        (.note (.rem "tan x lies strictly beyond x, away from zero.") <|
         .let_ "x" (v# 2) (.let_ "e" (.bits64 (v# 0)) endsSIR))
        (.flag .invalid (v# 2)
          (.tcons (.ofBits64 (.word (0x7ff8000000000000#64)))
            (.tcons (.ofBits64 (.word (0x7ff8000000000000#64))) .tnil)))))⟩

private theorem tanInTiny_eq (x : Binary64) : tanInTinyFn.run x =
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x7ff0000000000000#64).toNat then
      endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
      ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) := by
  unfold tanInTinyFn Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, endsSIR_eval]
  split_ifs <;> rfl

/-- **There it is the whole program.** -/
private theorem tanInTiny_run (name : String) {x : Binary64}
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52 ∨
      2047 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    tanInTinyFn.run x = (nfT64InFn name).run x := by
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e40000000000000#64).toNat = 996 * 2 ^ 52 := rfl
  rw [tanInTiny_eq, nfT64InFn, t64InFnG_run (nfTanFastIR_eval (kerCall_eval _ (nfTanKerZInIR_eval T_rot)))]
  simp only [F64.word64_abs_toNat, c1, c2]
  rcases h with h | h
  · rw [ite_eq_left h]
  · rw [ite_eq_right (not_lt.2 h), ite_eq_right (not_lt.2 h)]

set_option compiler.extract_closed false in
/-- The binary64 `tan_in` without FMA, in stages. -/
def t64InNfFn (name : String) : Fn1DI :=
  nfInFn name 0x3e40000000000000#64 0#32 "tan_in_nf_hl" (nfTanPairIR Mathri.Sin.F64.TableData.T.ws)
    wNbrT "tan_in_tiny" .hot tanInTinyFn "tan_in_nf_full" (nfT64InFn "tan_in_nf_full")

/-- **The binary64 `tan_in` without FMA** (axiom `Mathri.TMD.tan_in_tmd`). -/
theorem t64InNfFn_spec (name : String) : TanSpec64In (t64InNfFn name).run := by
  have hs := nfT64InFn_spec "tan_in_nf_full"
  rw [show (t64InNfFn name).run = _ from
    funext (nfInFn_run (nfTanPairIR_ok T_rot) name _ _ _ _ _ _ _ _ _)]
  have key := nfInF_cases (lo := 0x3e40000000000000#64) (T0 := 996) rfl (by norm_num) (by norm_num)
    wNbrT_ok (nfIn_tan (nfFKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok))
    tanInTinyFn.run (nfT64InFn "tan_in_nf_full").run
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with ⟨h, ho⟩ | h | ⟨-, -, h⟩
    · rw [h, tanInTiny_run _ ho]; exact hs.1 x hx
    · rw [h]; exact hs.1 x hx
    · exact h
  · rcases key x with ⟨h, ho⟩ | h | ⟨h, -⟩
    · rw [h, tanInTiny_run _ ho]; exact hs.2.1 x hx
    · rw [h]; exact hs.2.1 x hx
    · exact absurd h hx
  · rcases key x with ⟨h, ho⟩ | h | ⟨-, h, -⟩
    · rw [h, tanInTiny_run _ ho]; exact hs.2.2 x hx h0
    · rw [h]; exact hs.2.2 x hx h0
    · exact absurd h0 h

end Mathri.Tan
