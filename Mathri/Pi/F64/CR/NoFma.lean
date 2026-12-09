/-
The FMA-free variants of the correctly rounded binary64 `sinpi`, `cospi` and `tanpi`: the program
of `Mathri.Pi.F64.CR.Fn` with the rest of its main path replaced by the accurate path alone.

    the shell, the exact points, the integers above 2^52 and the path below 2^-60 of `cr`
    elsewhere on [2^-60, 2^52): the accurate path on the word of x

Only the double-double `rh + rl` of the fast path needs FMA (`rl`); the reduction, the shell and
the integer paths do not. Correctly rounded under the same axioms (`ppAccCRFn_spec`,
`ppTanAccCRFn_spec`), and slow: every input off the exact points takes the accurate path.
-/
import Mathri.Pi.F64.CR.Spec

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.TMD FloatLib.Floats Formats.BinaryInterchange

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

/-- The program of `sinpi` (`cos = false`) or `cospi`. -/
def ppAccCRIR (cos : Bool) : Exp [.f64] .f64 :=
  ppIRG (ppFnOf cos) (ppMainIRG (ppFnOf cos) (ppRestAccIR (accCallP cos _))) (ppTinyCRIR cos)

/-- The function an instance names. -/
def ppAccCRFn (cos : Bool) (name : String) : Fn1D := ⟨name, ppAccCRIR cos⟩

/-- The function as a model. -/
def ppAccCRF (cos : Bool) : Binary64 → Binary64 :=
  ppFG (ppFnOf cos) (ppMainG (ppFnOf cos) (ppRestAcc (accF cos))) (ppTinyCR cos)

theorem ppAccCRFn_run (cos : Bool) (name : String) (x : Binary64) :
    (ppAccCRFn cos name).run x = ppAccCRF cos x :=
  ppIRG_run _ (ppRestAccIR_ok fun w ρ => accCallP_top cos _ w ρ) (ppTinyCRIR_ok cos) name x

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

set_option maxHeartbeats 4000000 in
/-- **The correctly rounded result off the zeros and poles.** -/
theorem ppAccCRF_acc (cos : Bool) {x : Binary64} (hx : Fin64 x)
    (hns : ¬ pifSpecial (ppFnOf cos) (val x)) :
    Acc64 none (ppAccCRF cos x) (pifR (ppFnOf cos) (val x)) := by
  have hfw := (fin_iff_word64 x).1 hx
  unfold ppAccCRF
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
  · obtain ⟨e, hs⟩ := ppFG_tiny _ _ _ hx ht
    rw [e]
    cases cos
    · have h0 : val x ≠ 0 := fun h => hns ⟨0, by rw [h]; simp⟩
      rw [ppTinyCR_sin ht]
      obtain ⟨hf, hv⟩ := tinyWord_pix hx ht hs h0
      refine ⟨hf, ?_⟩
      rw [hv]
      exact (tiny_sinpi_rn hx hs h0).symm
    · obtain ⟨hf, hv⟩ := one_decodes64
      refine ⟨hf, ?_⟩
      show val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = _
      rw [hv]
      have : |Real.pi * val x| < 1 / 2 ^ 27 := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        have := Real.pi_lt_four
        nlinarith [abs_nonneg (val x)]
      exact (Mathri.Cos.roundAt_cos_tiny64 this).symm
  by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52
  · obtain ⟨e, haf, hav, hlo, hhi⟩ := ppFG_main _ _ _ hx (by omega) hm
    rw [e]
    have hnsA := pifSpecial_abs hns
    set a := absW x
    rw [← hav] at hlo hhi hnsA
    by_cases hn2 : ∃ n : ℤ, 2 * val a = n
    · -- an exact point
      obtain ⟨n, hn⟩ := hn2
      rw [ppMainG_exact _ _ _ haf hlo hhi hn]
      have hd := ppPos_exact_acc (ppKer [] (ppFnOf cos)) (ppFnOf cos) haf hlo hhi hn hnsA
      rw [ppPos_exact (ppKer [] (ppFnOf cos)) _ haf hlo hhi hn] at hd
      set tab := (ppTab (ppFnOf cos)).getD (n % 4).toNat 0
      have htab : tab = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
          (ExecFloat.Binary.ofNatBits tab.toNat : Binary64)) := by
        rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact BitVec.isLt _),
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [htab]
      refine sgn_val _ (R := Model.roundAt fmt) (Model.roundAt_neg_nearest fmt) hx (by omega) hd.1 ?_
      rw [hd.2, hav, roundAt_of_onGrid (by rw [← hav, ← hd.2]; exact onGrid_val hd.1)]
    · -- the accurate path
      obtain ⟨hne, -⟩ := pp_ker_in haf hlo hhi (fun n h => hn2 ⟨n, h⟩)
      unfold ppMainG
      simp only [hne, ite_false]
      rw [ppRestAcc]
      unfold accF
      rw [hav] at hlo hhi hnsA
      exact accCallP_eval cos _ (.cons _ .nil) rfl hx
        (by rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact hlo) hhi hnsA
  · obtain ⟨e, hb⟩ := ppFG_big _ _ _ hx (by omega)
    rw [e]
    cases cos
    · obtain ⟨N, hN, -⟩ := big_int hx hb
      exact absurd ⟨N, hN⟩ hns
    · obtain ⟨hf, hv⟩ := ppBig_cos hx hb
      exact acc_none_grid hf hv

/-- **The correctly rounded binary64 `sinpi` and `cospi` without FMA** (axioms
`Mathri.TMD.sinpi_tmd`, `cospi_tmd`, `pix_tmd`). -/
theorem ppAccCRFn_spec (cos : Bool) (name : String) :
    PiSpec64 (ppFnOf cos) (ppAccCRFn cos name).run none := by
  rw [funext (ppAccCRFn_run cos name)]
  cases cos
  · exact ⟨fun x hx hn => ppAccCRF_acc false hx (fun ⟨n, h⟩ => hn n h),
      fun x hx _ hN => ppFG_sin_int _ _ ppTinyCR_zero hx hN,
      fun x hx => ppFG_nan _ _ _ hx⟩
  · exact ⟨fun x hx hn => ppAccCRF_acc true hx (fun ⟨n, h⟩ => hn n h),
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
