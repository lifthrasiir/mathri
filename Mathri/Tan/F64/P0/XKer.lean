/-
The kernel of the faithful binary64 `tan` with FMA (`fmTanKer`): the two parts of the FMA-free
correctly rounded kernel (`Mathri.NoFma.nfCRKP`, the C function `sin_nf_pair`) at the table entries
`k` and `k + 64`, divided as double-doubles with one FMA residual (`Mathri.Tan.fmTanQ`), rounded
once. It keeps `TanKerOK` (the reduction with FMA is more precise than the pair kernels ask), so
`mathri_tan_p0` runs it after the reductions with FMA (`Mathri.Tan.F64.P0.XInst`). The pair kernels
of `mathri_tan_cr`'s fast path, which `Mathri.Tan.tanKer` divides, are more precise than a faithful
`tan` needs, and cost more.
-/
module

public import Mathri.Tan.F64.P0.XQuot
public import Mathri.Tan.F64.Fn
public import Mathri.Sin.F64.CR.NoFma.FastKernelIR
public import Mathri.Sin.F64.NoFma.FnIR
import Mathri.Tan.F64.NoFma
import Mathri.Cos.F64.Fn

@[expose] public section

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The faithful kernel with FMA on the FMA-free pair kernels: `RN(q + ql)`. -/
def fmTanKer (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 :=
  let s := kp i rh rl
  let c := kp (i + 64#32) rh rl
  let r := fmTanQ s.1 s.2 c.1 c.2
  r.1 + r.2

set_option maxRecDepth 10000 in
/-- **The faithful kernel with FMA is within one ulp**, on the reductions with FMA. -/
theorem fmTanKer_ok {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : NfKerPOK kp) : TanKerOK (fmTanKer kp) 0 := by
  intro i K rh rl x hi frh frl hh hl hrh0 hr hred hS hC
  have hred' : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      1 / 2 ^ 69 * |x - K * Real.pi / 128| + 1 / 2 ^ 126 := by
    have := abs_nonneg (x - K * Real.pi / 128); linarith only [hred, this]
  obtain ⟨fs1, fs2, es, ls⟩ := hk (X := x) (r := x - K * Real.pi / 128) hi frh frl hh hl hrh0
    (by congr 1; ring) hr hred' hS
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (x + Real.pi / 2)| := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨fc1, fc2, ec, lc⟩ := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128)
    (idx_add64 hi) frh frl hh hl hrh0 (by congr 1; push_cast; ring) hr hred' hS'
  rw [Real.sin_add_pi_div_two] at ec lc
  obtain ⟨f1, f2, e⟩ := tqf_spec fs1 fs2 fc1 fc2 hS (Real.abs_sin_le_one x) hC
    (Real.abs_cos_le_one x) es ls ec lc
  rw [← Real.tan_eq_sin_div_cos] at e
  set p := fmTanQ (kp i rh rl).1 (kp i rh rl).2 (kp (i + 64#32) rh rl).1 (kp (i + 64#32) rh rl).2
  have hT : |Real.tan x| ≤ 2 ^ 61 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
    have := Real.abs_sin_le_one x
    calc |Real.sin x| ≤ 1 := this
      _ = 2 ^ 61 * (1 / 2 ^ 61) := by norm_num
      _ ≤ 2 ^ 61 * |Real.cos x| := by gcongr
  have hz : |val p.1 + val p.2| ≤ 2 ^ 62 := by
    have := abs_sub_abs_le_abs_sub (val p.1 + val p.2) (Real.tan x); nlinarith
  have fs : Fin64 (p.1 + p.2) := add_fin f1 f2 (hz.trans (by norm_num))
  unfold fmTanKer
  refine ⟨fs, ?_⟩
  rw [add_val fs, zpow_zero, one_mul]
  refine faithful (e.trans ?_)
  have := half_ulp64 (Real.tan x)
  have : 1 / 2 ^ 56 * |Real.tan x| ≤ 1 / 2 ^ 54 * |Real.tan x| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  linarith

/-- The faithful kernel with FMA as a program, in the context `[rl, rh, i, …]`:

    (sh, sl) = pair(i, rh, rl); (ch, cl) = pair(i + 64, rh, rl)
    q = sh / ch; t = fma(-q, ch, sh); t2 = (t + sl) - q·cl
    q + t2 / (ch + cl) -/
def fmTanKerIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  -- [sl, sh, rl, rh, i]
  .note (.rem "Faithful tan with FMA: q = sh/ch from the sine and cosine pairs, corrected by") <|
  .note (.rem "the") <|
  .note (.rem "residual, with one FMA for sh - q*ch. The cosine is the pair at index i + 64.") <|
  .unpack (names := ["sh", "sl"])
    (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "sin_nf_pair" .hot
      (nfCRKPIR ws (Γ := []))
    (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
  -- [cl, ch, sl, sh, rl, rh, i]
  (.unpack (names := ["ch", "cl"]) (Γ := .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
    (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "sin_nf_pair" .hot
      (nfCRKPIR ws (Γ := []))
      (.tcons (.iadd (v# 4) (.word 64#32))
        (.tcons (v# 3) (.tcons (v# 2) .tnil))))
    -- [q, cl, ch, sl, sh, …]
    (.let_ "q" (.div64 (v# 3) (v# 1))
    -- [t, q, cl, ch, sl, sh, …]
    (.let_ "t" (.fma64 (.neg64 (v# 0)) (v# 2) (v# 4))
    -- [t2, t, q, cl, ch, sl, sh, …]
    (.note (.rem "Residual t2 = (sh - q*ch) + sl - q*cl; the result is q + t2/(ch + cl).") <|
    .let_ "t2" (.sub64 (.add64 (v# 0) (v# 4)) (.mul64 (v# 1) (v# 2)))
      (.add64 (v# 2) (.div64 (v# 0) (.add64 (v# 4) (v# 3))))))))

set_option maxRecDepth 100000 in
theorem fmTanKerIR_eval (ws : List (BitVec 64)) : D1KerIR (fmTanKerIR ws) (fmTanKer (nfCRKP ws)) := by
  intro Γ i rh rl ρ
  simp only [fmTanKerIR, Exp.evalP, Env.get, Env.pushT, fmTanKer, fmTanQ]
  rfl

end Mathri.Tan
