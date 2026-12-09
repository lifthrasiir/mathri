/-
The FMA-free variants of the correctly rounded binary64 `sinpi`, `cospi` and `tanpi`.

* `sinpi`, `cospi`: the program of `Mathri.Pi.F64.CR.Fn` with the double-double `t·π/128` computed
  without FMA (`ppnDD`, within `2^-71` relative) and the correctly rounded kernel of `sin` without
  FMA (`Mathri.NoFma.nfCRKer`, Ziv's test), which asks the reduction for `2^-69`; the accurate path
  when the test fails. Correctly rounded under the same axioms (`ppnCRFn_spec`).
* `tanpi`: the accurate path alone off the exact points, as for `tan`, whose correctly rounded kernel
  needs FMA (`ppTanAccCRFn_spec`). Slow: every input off the exact points takes the accurate path.
-/
import Mathri.Pi.F64.CR.Spec
import Mathri.Pi.F64.NoFma.Red
import Mathri.Sin.F64.CR.NoFma.FastKernelIR

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.TMD Mathri.NoFma FloatLib.Floats Formats.BinaryInterchange

set_option maxRecDepth 10000

/-! ## The programs -/

/-- The rest of the main path: the accurate path `acc` on the word `ux`. -/
def ppRestAcc (acc : BitVec 64 → Binary64) (ux : BitVec 64) (_ : BitVec 32) (_ : Binary64) :
    Binary64 := acc ux

/-- The rest as a program, for an accurate path program on the word on top of its context. -/
def ppRestAccIR (accIR : Exp (.u64 :: RestCtx) .f64) : Exp RestCtx .f64 :=
  -- [i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    accIR

theorem ppRestAccIR_ok {accIR : Exp (.u64 :: RestCtx) .f64} {acc : BitVec 64 → Binary64}
    (hacc : ∀ (w : BitVec 64) (ρ : Env RestCtx),
      accIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = acc w) :
    RestIROK (ppRestAccIR accIR) (ppRestAcc acc) := by
  intro i t kf y a2 n2 h a ax ux x
  simp only [ppRestAccIR, Exp.evalP, Env.get]
  rw [hacc]
  rfl

/-- The program of `tanpi`. -/
def ppTanAccCRIR : Exp [.f64] .f64 :=
  ppIRG .tan (ppMainIRG .tan (ppRestAccIR (accCallTP _))) (ppTinyCRIR false)

/-- The function an instance names. -/
def ppTanAccCRFn (name : String) : Fn1D := ⟨name, ppTanAccCRIR⟩

/-- The function as a model. -/
def ppTanAccCRF : Binary64 → Binary64 :=
  ppFG .tan (ppMainG .tan (ppRestAcc accFT)) (ppTinyCR false)

theorem ppTanAccCRFn_run (name : String) (x : Binary64) :
    (ppTanAccCRFn name).run x = ppTanAccCRF x :=
  ppIRG_run _ (ppRestAccIR_ok fun w ρ => accCallTP_top _ w ρ) (ppTinyCRIR_ok false) name x

/-! ## `sinpi` and `cospi` -/

/-- The context of the accurate path in the rest without FMA. -/
abbrev NAccCtx : List Ty := .u64 :: .f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: RestCtx

/-- The rest of a correctly rounded main path of `fn` without FMA, in the context `RestCtx`, on a
kernel program `kerIR` and an accurate path `accIR` on the word on top of its context. -/
def ppnRestCRIRK (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (fn : PiFn)
    (accIR : Exp NAccCtx .f64) : Exp RestCtx .f64 :=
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
  -- [k, rl, rh, i, l, p, i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ kerIR <|
  .ite (.ult (.and (.bits64 (.var .zero)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
    (.ofBits64 (.xor (.bits64 (.var .zero)) (ppSgnIR fn (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
    (.let_ (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))) accIR)

theorem ppnRestCRIRK_ok {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (fn : PiFn)
    {accIR : Exp NAccCtx .f64} {acc : BitVec 64 → Binary64}
    (hacc : ∀ (w : BitVec 64) (ρ : Env (.f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: RestCtx)),
      accIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = acc w) :
    RestIROK (ppnRestCRIRK kerIR fn accIR) (ppRestCRK (ppKtD ppnDD ker) fn acc) := by
  intro i t kf y a2 n2 h a ax ux x
  cases fn <;>
  · simp only [ppnRestCRIRK, ppSgnIR, hiIR, Exp.evalP, Env.get, decide_eq_true_eq]
    rw [hk, hacc]
    unfold ppRestCRK ppKtD ppnDD hi hiWord ppSgn
    rfl

/-- The correctly rounded kernel without FMA, as a call of `sin_nfcr_kernel` (at the entry `K + 64`
for `cospi`). -/
def nfcrKerIR (ws : List (BitVec 64)) (cos : Bool) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  if cos then Mathri.Cos.kerCallAt "sin_nfcr_kernel" (nfCRKerIR ws) 64#32
  else kerCall "sin_nfcr_kernel" (nfCRKerIR ws)

theorem nfcrKerIR_eval (ws : List (BitVec 64)) (cos : Bool) :
    D1KerIR (nfcrKerIR ws cos) (crKerG (nfCRKer ws) cos) := by
  cases cos
  · exact kerCall_eval _ (nfCRKerIR_eval ws)
  · exact Mathri.Cos.kerCallAt_eval _ _ (nfCRKerIR_eval ws)

/-- The program of `sinpi` (`cos = false`) or `cospi` without FMA. -/
def ppnCRIR (ws : List (BitVec 64)) (cos : Bool) : Exp [.f64] .f64 :=
  ppIRG (ppFnOf cos)
    (ppMainIRG (ppFnOf cos) (ppnRestCRIRK (nfcrKerIR ws cos) (ppFnOf cos) (accCallP cos _)))
    (ppTinyCRIR cos)

/-- The function an instance names. -/
def ppnCRFn (ws : List (BitVec 64)) (cos : Bool) (name : String) : Fn1D := ⟨name, ppnCRIR ws cos⟩

/-- **The correctly rounded binary64 `sinpi` and `cospi` without FMA** (axioms
`Mathri.TMD.sinpi_tmd`, `cospi_tmd`, `pix_tmd`), on any table whose kernel without FMA keeps its
promise. -/
theorem ppnCRFn_spec {ws : List (BitVec 64)} (hok : NfCRKerOK (nfCRKer ws)) (cos : Bool)
    (name : String) : PiSpec64 (ppFnOf cos) (ppnCRFn ws cos name).run none := by
  have e : (ppnCRFn ws cos name).run = ppCRFD ppnDD (nfCRKer ws) cos :=
    funext (ppIRG_run _ (ppnRestCRIRK_ok (nfcrKerIR_eval ws cos) _ fun w ρ => accCallP_top cos _ w ρ)
      (ppTinyCRIR_ok cos) name)
  rw [e]
  have hd : PPDDOK ppnDD (1 / 2 ^ 69) (1 / 2 ^ 126) :=
    PPDDOK.mono @ppnDD_ok (by norm_num) (by norm_num)
  cases cos
  · exact ⟨fun x hx hn => ppCRFD_acc hd hok false hx (fun ⟨n, h⟩ => hn n h),
      fun x hx _ hN => ppFG_sin_int _ _ ppTinyCR_zero hx hN,
      fun x hx => ppFG_nan _ _ _ hx⟩
  · exact ⟨fun x hx hn => ppCRFD_acc hd hok true hx (fun ⟨n, h⟩ => hn n h),
      fun x hx _ hN => ppFG_cos_half _ _ hx hN,
      fun x hx => ppFG_nan _ _ _ hx⟩

/-! ## `tanpi` -/

set_option maxHeartbeats 1000000 in
/-- **The correctly rounded `tanpi` off the zeros and poles.** -/
theorem ppTanAccCRF_acc {x : Binary64} (hx : Fin64 x) (hns : ¬ pifSpecial .tan (val x)) :
    Acc64 none (ppTanAccCRF x) (pifR .tan (val x)) := by
  have hfw := (fin_iff_word64 x).1 hx
  unfold ppTanAccCRF
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
  · obtain ⟨e, hs⟩ := ppFG_tiny _ _ _ hx ht
    rw [e]
    have h0 : val x ≠ 0 := fun h => hns ⟨0, by rw [h]; simp⟩
    rw [ppTinyCR_sin ht]
    obtain ⟨hf, hv⟩ := tinyWord_pix hx ht hs h0
    refine ⟨hf, ?_⟩
    rw [hv]
    exact (tiny_tanpi_rn hx hs h0).symm
  by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52
  · obtain ⟨e, haf, hav, hlo, hhi⟩ := ppFG_main _ _ _ hx (by omega) hm
    rw [e]
    have hnsA := pifSpecial_abs hns
    set a := absW x
    rw [← hav] at hlo hhi hnsA
    obtain ⟨hne, -⟩ := pp_ker_in haf hlo hhi
      (fun n h => hnsA ⟨n, by rw [← h]⟩)
    unfold ppMainG
    simp only [hne, ite_false]
    rw [ppRestAcc]
    unfold accFT
    rw [hav] at hlo hhi hnsA
    exact accCallTP_eval _ (.cons _ .nil) rfl hx
      (by rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact hlo) hhi hnsA
  · obtain ⟨-, hb⟩ := ppFG_big .tan (ppMainG .tan (ppRestAcc accFT)) (ppTinyCR false) hx
      (by omega)
    obtain ⟨N, hN, -⟩ := big_int hx hb
    exact absurd ⟨2 * N, by rw [hN]; push_cast; ring⟩ hns

/-- **The correctly rounded binary64 `tanpi` without FMA** (axioms `Mathri.TMD.tanpi_tmd`,
`pix_tmd`). -/
theorem ppTanAccCRFn_spec (name : String) : PiSpec64 .tan (ppTanAccCRFn name).run none := by
  rw [funext (ppTanAccCRFn_run name)]
  exact ⟨fun x hx hn => ppTanAccCRF_acc hx (fun ⟨n, h⟩ => hn n h),
    fun x hx _ hN => ppFG_tan_int _ _ ppTinyCR_zero hx hN,
    fun x hx _ hN => ppFG_tan_half _ _ hx hN,
    fun x hx => ppFG_nan _ _ _ hx⟩

end Mathri.Pi
