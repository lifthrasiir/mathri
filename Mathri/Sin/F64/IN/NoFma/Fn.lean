/-
The binary64 `sin_in` without FMA in stages (`Mathri.NoFma.nfInFn`): the pair `(s0, t)` of the kernel of
`mathri_sin_cr` without FMA (`nfCRKP`, within `41·2^-64`) and the neighbour test. The 4% of the inputs
that fail it, and those below `2^-26`, NaN and the infinities, run the program of
`Mathri.Sin.F64.IN.NoFma` with the pair kernel of `tan` without FMA (`c64FKPN true`, within `51·2^-69`)
and a test `11·2^-66` wide, which leaves about 0.2% to the accurate path.
-/
module

public import Mathri.Sin.F64.IN.NoFma
public import Mathri.Sin.F64.IN.NoFma.Nbr
public import Mathri.Sin.F64.CR.NoFma.Pair
public import Mathri.Sin.F64.CR.NoFma.PairIR
public import Mathri.Sin.F64.CR.NoFma.Retry
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.IN.Near

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin Mathri.F64 Mathri.IR FloatLib.Floats Formats.BinaryInterchange

/-! ## The pair kernel with the test of `sin_in` -/

set_option maxRecDepth 10000 in
private theorem nfZ_E88 : Fin64 (ExecFloat.Binary.ofNatBits wE88 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wE88 : Binary64) = 11 / 2 ^ 66 := by
  have := of_decodes (w := wE88) (q := 11 / 2 ^ 66) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The pair kernel with the test and the step toward zero, `e = 11·2^-66`. -/
def nfKerZP (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  zStep (ExecFloat.Binary.ofNatBits wE88) (c64FKPN true ws i rh rl).1 (c64FKPN true ws i rh rl).2

/-- **The pair kernel keeps the promise of a kernel of `sin_in` without FMA.** -/
theorem nfKerZP_ok {ws : List (BitVec 64)} (hk : C64NfKerPOK (c64FKPN true ws)) :
    NfKerZOK (nfKerZP ws) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  obtain ⟨fh, fl, hrel, hlr⟩ := hk hi frh frl hh hl hrh0 hX hr hred hlow
  obtain ⟨fE, vE⟩ := nfZ_E88
  have hs1 := Real.abs_sin_le_one X
  exact zStep_ok fh fl fE vE (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hrel (hlr.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hlow
    (by linarith only [hs1])

/-- The pair kernel of `sin_in`. In the context `[rl, rh, i, …]`. -/
def nfKerZPIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "h + l ~ sin x without FMA.") <|
  .unpack (names := ["h", "l"]) (nfFKPIR ws)
  (.note (.rem "y = RN(h + l), and d = (h - y) + l is the rest.") <|
   .let_ "y" (.add64 (v# 1) (v# 0))
  (.let_ "d" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  (.let_ "wd" (.bits64 (v# 0))
  (.let_ "wy" (.bits64 (v# 2))
    (.note (.rem "|d| above the error bound: y, or its neighbor toward zero if d points there, is the") <|
     .note (.rem "truncated result. Else NaN: the test failed.") <|
     .ite (.ult (.and (.bits64 (.mul64 (v# 5) (.f64 wE88))) (.word 0x7fffffffffffffff#64))
        (.and (v# 1) (.word 0x7fffffffffffffff#64)))
      (.ofBits64 (.isub (v# 0) (.shr (.xor (v# 1) (v# 0)) 63)))
      (.ofBits64 (.word 0x7ff8000000000000#64)))))))

theorem nfKerZPIR_eval (ws : List (BitVec 64)) : D1KerIR (nfKerZPIR ws) (nfKerZP ws) := by
  intro Γ i rh rl ρ
  simp only [nfKerZPIR, Exp.evalP, Env.pushT, nfFKPIR_eval]
  simp only [Env.get, mask_ofNat, decide_eq_true_eq, nfKerZP, zStep, stepZ]
  rfl

set_option compiler.extract_closed false in
/-- `sin_in` without FMA on the pair kernel: the fallback. -/
def s64InNfPairFn : Fn1DI :=
  s64InFnG "sin_in_nf_pair" (nfPHIR (kerCall "sin_in_nf_pair_kernel"
    (nfKerZPIR Mathri.Sin.F64.TableData.T.ws))) (accInCall _)

/-- **`sin_in` without FMA on the pair kernel** (axiom `Mathri.TMD.sin_in_tmd`). -/
theorem s64InNfPairFn_spec : SinSpec64In s64InNfPairFn.run :=
  s64InFnG_spec (nfFastZIR_eval (kerCall_eval _ (nfKerZPIR_eval _)))
    (nfFastZ_ok (nfKerZP_ok (nfFKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)))
    (fun ρ _ hw hx hlo => accInCall_eval _ ρ hw hx hlo) _

/-! ## The first stage -/

/-- `53·2^52 + D`, `D = 44·2^43`. -/
def wNbrS : BitVec 64 := 0x0351600000000000#64

theorem wNbrS_ok : NbrWidth wNbrS (44 * 2 ^ 43) (41 / 2 ^ 64) (1 / 2 ^ 10) where
  hK := by decide
  hD0 := by norm_num
  hD := by norm_num
  he0 := by norm_num
  he := by norm_num
  hq0 := by norm_num
  hq := by norm_num
  hw := by norm_num

theorem nfCRKPIR_ok (ws : List (BitVec 64)) : PairKerIR (nfCRKPIR ws) (nfCRKP ws) :=
  fun i rh rl => nfCRKPIR_eval ws i rh rl .nil

private theorem nfIn_sin {ws : List (BitVec 64)} (hk : NfKerPOK (nfCRKP ws)) :
    NfInOK 997 0#32 (nfCRKP ws) (41 / 2 ^ 64) (1 / 2 ^ 10) Real.sin := by
  intro x hx hlo
  rw [show (2 : ℝ) ^ (((997 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 26 by norm_num] at hlo
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfRed_ok hx (le_trans (by norm_num) hlo)
  have hlow := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
  have h := hk hidx frh frl hh hl hrh0 (X := val x) (r := val x - K * Real.pi / 128)
    (by congr 1; ring) hr hred hlow
  unfold nfInHL
  rw [BitVec.add_zero]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hlow, (Real.abs_sin_le_one _).trans (by norm_num)⟩

set_option compiler.extract_closed false in
/-- The binary64 `sin_in` without FMA, in stages. -/
def s64InNfFn (name : String) : Fn1DI :=
  nfInFn name 0x3e50000000000000#64 0#32 "sin_in_nf_hl" (nfCRKPIR Mathri.Sin.F64.TableData.T.ws)
    wNbrS "sin_in_nf_pair" .dontCare s64InNfPairFn "sin_in_nf_pair" s64InNfPairFn

/-- **The binary64 `sin_in` without FMA** (axiom `Mathri.TMD.sin_in_tmd`). -/
theorem s64InNfFn_spec (name : String) : SinSpec64In (s64InNfFn name).run := by
  have hs := s64InNfPairFn_spec
  rw [show (s64InNfFn name).run = _ from funext (nfInFn_run (nfCRKPIR_ok _) name _ _ _ _ _ _ _ _ _)]
  have key := nfInF_cases (lo := 0x3e50000000000000#64) (T0 := 997) rfl (by norm_num) (by norm_num)
    wNbrS_ok (nfIn_sin (nfCRKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok))
    s64InNfPairFn.run s64InNfPairFn.run
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with ⟨h, -⟩ | h | ⟨-, -, h⟩
    · rw [h]; exact hs.1 x hx
    · rw [h]; exact hs.1 x hx
    · exact h
  · rcases key x with ⟨h, -⟩ | h | ⟨h, -⟩
    · rw [h]; exact hs.2.1 x hx
    · rw [h]; exact hs.2.1 x hx
    · exact absurd h hx
  · rcases key x with ⟨h, -⟩ | h | ⟨-, h, -⟩
    · rw [h]; exact hs.2.2 x hx h0
    · rw [h]; exact hs.2.2 x hx h0
    · exact absurd h0 h

end Mathri.NoFma
