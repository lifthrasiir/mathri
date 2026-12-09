/-
The faithful binary64 `sinpi`, `cospi` and `tanpi` without FMA: the program of `Mathri.Pi.ppFnK` with
the double-double `t·π/128` computed without FMA (`ppnDD`, `Mathri.Pi.F64.NoFma.Red`), on the kernels
of `sin` and `tan` without FMA, which ask the reduction for `2^-62` and `2^-69` relative (`nfKer`,
`nfTanKer`). Within `2^p` ulps for a kernel within `2^p` ulps, with no axiom (`ppnFnK_spec`).
-/
import Mathri.Pi.F64.NoFma.Red
import Mathri.Tan.F64.NoFma

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.IR Mathri.NoFma FloatLib.Floats Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The rest of the main path without FMA on the kernel program `kerIR`, in the context
`RestCtx`. -/
def ppnRestIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (fn : PiFn) :
    Exp RestCtx .f64 :=
  -- [p, i, t, …]
  .let_ (.mul64 (hiIR (.f64 wP1) 27) (hiIR (.var (.succ .zero)) 26)) <|
  -- [l, p, i, t, …]
  .let_ (.add64 (.add64 (.mul64 (hiIR (.f64 wP1) 27) (.sub64 (.var (.succ (.succ .zero))) (hiIR (.var (.succ (.succ .zero))) 26)))
      (.mul64 (.sub64 (.f64 wP1) (hiIR (.f64 wP1) 27)) (.var (.succ (.succ .zero))))) (.mul64 (.var (.succ (.succ .zero))) (.f64 wP2))) <|
  -- [i, l, p, i, t, …]
  .let_ (.var (.succ (.succ .zero))) <|
  -- [rh, i, l, p, i, t, …]
  .let_ (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))) <|
  -- [rl, rh, i, l, p, i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ (.add64 (.sub64 (.var (.succ (.succ (.succ .zero)))) (.var .zero)) (.var (.succ (.succ .zero)))) <|
  .ofBits64 (.xor (.bits64 kerIR) (ppSgnIR fn (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

set_option maxRecDepth 10000 in
theorem ppnRestIR_ok {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (fn : PiFn) :
    RestIROK (ppnRestIR kerIR fn) (ppRestT (ppKtD ppnDD ker) fn) := by
  intro i t kf y a2 n2 h a ax ux x
  cases fn <;>
  · simp only [ppnRestIR, ppSgnIR, hiIR, Exp.evalP, Env.get]
    rw [hk]
    unfold ppRestT ppKtD ppnDD hi hiWord ppSgn
    rfl

/-- The program without FMA on the kernel program `kerIR`. -/
def ppnFnK (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (fn : PiFn)
    (name : String) : Fn1D :=
  ⟨name, ppIRG fn (ppMainIRG fn (ppnRestIR kerIR fn)) (ppTinyIR fn)⟩

/-- **The binary64 `sinpi`, `cospi` and `tanpi` without FMA within `2^p` ulps**, on a kernel
program `kerIR` that keeps the promise `PPKerOKe` on a double-double within `2^-71` relative. -/
theorem ppnFnK_spec (fn : PiFn) {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hir : D1KerIR kerIR ker)
    (hk : PPKerOKe fn ker p (1 / 2 ^ 71) (1 / 2 ^ 180)) (hp : 0 ≤ p) (name : String) :
    PiSpec64 fn (ppnFnK kerIR fn name).run (some p) := by
  have e : (ppnFnK kerIR fn name).run = ppFT (ppKtD ppnDD ker) fn :=
    funext (ppIRG_run fn (ppnRestIR_ok hir fn) (ppTinyIR_ok fn) name)
  rw [e]
  exact ppFT_spec fn (ppKtD_ok ppnDD_ok hk) hp

/-- **`tanpi` on a `tan` kernel without FMA.** -/
theorem ppKerOKe_tanNf {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ}
    (hk : TanNfKerOK ker p) : PPKerOKe .tan ker p (1 / 2 ^ 71) (1 / 2 ^ 180) := by
  intro i K m rh rl A r hidx frh frl hh hl hrh0 hrb hred hX hS hC
  set x := Real.pi * A - m * (2 * Real.pi) with hx
  have hxr : x - K * Real.pi / 128 = r := by rw [hx, hX]; ring
  have hsx : Real.sin x = Real.sin (Real.pi * A) := by rw [hx, Real.sin_sub_int_mul_two_pi]
  have hcx : Real.cos x = Real.cos (Real.pi * A) := by rw [hx, Real.cos_sub_int_mul_two_pi]
  have htx : Real.tan x = Real.tan (Real.pi * A) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsx, hcx]
  have hr0 := abs_nonneg r
  have h := hk (i := i) (K := K) (x := x) hidx frh frl hh hl hrh0 (by rw [hxr]; exact hrb)
    (by rw [hxr]; linarith only [hred, hr0]) (by rw [hsx]; exact hS) (by rw [hcx]; exact hC)
  rw [htx] at h
  exact h

/-- The faithful `sinpi` without FMA, on the kernel `sin_nf_kernel` of `sin`. -/
def ppnSinFn (ws : List (BitVec 64)) (name : String) : Fn1D :=
  ppnFnK (kerCall "sin_nf_kernel" (nfKerIR ws)) .sin name

/-- The faithful `cospi` without FMA, on `sin_nf_kernel` at the entry `K + 64`. -/
def ppnCosFn (ws : List (BitVec 64)) (name : String) : Fn1D :=
  ppnFnK (Mathri.Cos.kerCallAt "sin_nf_kernel" (nfKerIR ws) 64#32) .cos name

/-- The faithful `tanpi` without FMA, on the kernel `tan_nf_kernel` of `tan`. -/
def ppnTanFn (ws : List (BitVec 64)) (name : String) : Fn1D :=
  ppnFnK (kerCall "tan_nf_kernel" (nfTanKerIR ws)) .tan name

/-- **The faithful binary64 `sinpi` without FMA**, on a table whose kernel is faithful. -/
theorem ppnSinFn_spec {ws : List (BitVec 64)} (hd : D1KerOK (nfKer ws) 0 (1 / 2 ^ 62)) (name : String) :
    PiSpec64 .sin (ppnSinFn ws name).run (some 0) :=
  ppnFnK_spec .sin (kerCall_eval _ (nfKerIR_eval ws)) (ppKerOKe_sin hd (by norm_num) (by norm_num))
    le_rfl name

/-- **The faithful binary64 `cospi` without FMA**, on a table whose kernel is faithful. -/
theorem ppnCosFn_spec {ws : List (BitVec 64)} (hd : D1KerOK (nfKer ws) 0 (1 / 2 ^ 62)) (name : String) :
    PiSpec64 .cos (ppnCosFn ws name).run (some 0) :=
  ppnFnK_spec .cos (Mathri.Cos.kerCallAt_eval _ _ (nfKerIR_eval ws))
    (ppKerOKe_cos hd (by norm_num) (by norm_num)) le_rfl name

/-- **The faithful binary64 `tanpi` without FMA**, on a table whose two parts keep their promise. -/
theorem ppnTanFn_spec {ws : List (BitVec 64)} (hk : NfKerPOK (nfCRKP ws)) (name : String) :
    PiSpec64 .tan (ppnTanFn ws name).run (some 0) :=
  ppnFnK_spec .tan (kerCall_eval _ (nfTanKerIR_eval ws)) (ppKerOKe_tanNf (nfTanKer_ok hk)) le_rfl name

end Mathri.Pi
