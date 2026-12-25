/-
The second kernel of the correctly rounded binary64 `sin`, `cos`, `sinpi` and `cospi` without FMA:
the pair kernel of `tan` (`c64FKPN true`, within `51·2^-69`) with a test of width `11·2^-66`. The first
kernel (`Mathri.NoFma.nfCRKer`) is within `41·2^-64` only and its test, of width `3·2^-60`, fails on
3.5% of the inputs. This one runs there, out of line, and leaves about 0.2% to the accurate path.
-/
module

public import Mathri.Sin.F64.CR.NoFma.Pair
public import Mathri.Sin.F64.CR.NoFma.PairIR

@[expose] public section

namespace Mathri.NoFma

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `11·2^-66 = 88·2^-69`, the width of the test. -/
def wE88 : ℕ := 0x3c06000000000000

private theorem wE88_val : Fin64 (ExecFloat.Binary.ofNatBits wE88 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wE88 : Binary64) = ((11 / 2 ^ 66 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

/-- The pair kernel without FMA at the table entry `i mod 256`, with its test. -/
def nfRetry (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  zivG wE88 (c64FKPN true ws i rh rl).1 (c64FKPN true ws i rh rl).2

/-- **The second kernel is correctly rounded or not finite**, on the reduction the first one takes. -/
theorem nfRetry_ok {ws : List (BitVec 64)} (hk : C64NfKerPOK (c64FKPN true ws)) {i : BitVec 32} {K : ℤ}
    {rh rl : Binary64} {X r : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh)
    (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) (hX : Real.sin X = Real.sin (K * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - r| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126) (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    ¬ Fin64 (nfRetry ws i rh rl) ∨
      (Fin64 (nfRetry ws i rh rl) ∧ val (nfRetry ws i rh rl) = Model.roundAt fmt (Real.sin X)) := by
  obtain ⟨fE, vE⟩ := wE88_val
  obtain ⟨fh, fl, hrel, hlr⟩ := hk hi frh frl hh hl hrh0 hX hr hred hlow
  exact zivG_ok (e := 11 / 2 ^ 66) fh fl fE (by rw [vE]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrel hlr hlow
    ((Real.abs_sin_le_one X).trans (by norm_num))

/-- The second kernel as a program on `[rl, rh, i]`. -/
def nfRetryIR (ws : List (BitVec 64)) : Exp [.f64, .f64, .u32] .f64 :=
  .note (.rem "Second kernel: the sine of the reduced argument as h + l, more accurate than the \
      first kernel, for the inputs its test rejects.") <|
  .unpack (names := ["h", "l"]) (nfFKPIR ws)
  -- e: [e, l, h, …]
  (.note (.rem "\nRounding test with e = h*11*2^-66: NaN unless h + (l - e) and h + (l + e) round \
      to the same double.") <|
    .let_ "e" (.mul64 (v# 1) (.f64 wE88))
  -- lb: [lb, e, l, h, …]
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  -- ub: [ub, lb, e, l, h, …]
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    (.ite (.ult (.word (0x0#64)) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
      (.ofBits64 (.word (0x7ff8000000000000#64))) (v# 1)))))

theorem nfRetryIR_eval (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) :
    (nfRetryIR ws).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons rl (.cons rh (.cons i .nil))) =
      nfRetry ws i rh rl := by
  simp only [nfRetryIR, Exp.evalP]
  rw [nfFKPIR_eval]
  simp only [Env.pushT, Env.get, nfRetry, zivG, decide_eq_true_eq]
  rfl

/-- The second kernel called out of line. -/
def nfRetryCall (ws : List (BitVec 64)) {Γ : List Ty} (i : Exp Γ .u32) (rh rl : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "sin_nf_retry" .cold (nfRetryIR ws)
    (.tcons i (.tcons rh (.tcons rl .tnil)))

theorem nfRetryCall_eval (ws : List (BitVec 64)) {Γ : List Ty} (i : Exp Γ .u32) (rh rl : Exp Γ .f64)
    (ρ : Env Γ) :
    (nfRetryCall ws i rh rl).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      nfRetry ws (i.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (rh.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (rl.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [nfRetryCall, Exp.evalP, Env.pushT]
  exact nfRetryIR_eval ws _ _ _

end Mathri.NoFma
