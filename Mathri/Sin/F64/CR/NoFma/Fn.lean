/-
The correctly rounded binary64 `sin` without FMA, with its fast path, as `Mathri.Sin.c64CRFnG`:
NaN for NaN and infinities, `x` itself below `2^-26` (`roundAt_sin_tiny64`), else the fast path
(`nfCRFast`: Payne–Hanek without FMA and the kernel `nfCRKer` with Ziv's test), and the accurate
path (`accIR`, integer arithmetic) when the fast path's result is not finite (the test failed).
Below 64 the fast path reduces by Cody–Waite without FMA instead (`nfCRFastC`, `nfCW_oks`).
It meets `SinSpec64CR`.
-/
module

public import Mathri.Sin.F64.CR.NoFma.FastKernelIR
public import Mathri.Sin.F64.NoFma.FnIR
public import Mathri.Sin.F64.CR.Fn
public import Mathri.Sin.F64.NoFma.FnCW
import Mathri.F64.Word
import Mathri.Sin.F64.Core

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

/-- The fast path for `2^-26 ≤ |x| < 2^1024`: Cody–Waite without FMA below 64, else `nfCRFast`. -/
def nfCRFastC (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x4050000000000000#64).toNat then
    ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (nfCWF x).1)).setWidth 32) (nfCWF x).2.1
      (nfCWF x).2.2
  else nfCRFast ker x

set_option maxRecDepth 10000 in
/-- **The fast path is correctly rounded or not finite.** -/
theorem nfCRFastC_spec {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : NfCRKerOK ker)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    ¬ Fin64 (nfCRFastC ker x) ∨
      (Fin64 (nfCRFastC ker x) ∧ val (nfCRFastC ker x) = Model.roundAt fmt (Real.sin (val x))) := by
  have c3 : (0x4050000000000000#64).toNat = 1029 * 2 ^ 52 := rfl
  have hfw := (fin_iff_word64 x).1 hx
  unfold nfCRFastC
  rw [F64.word64_abs_toNat, c3]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1029 * 2 ^ 52
  · simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1029) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1029 : ℕ) - 1023 : ℤ) = 64 by norm_num] at hhi
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ :=
      nfCW_oks hx (le_trans (by norm_num) hlo) hhi
    exact hk (cw_idx hidx) frh frl hh hl hrh0 (X := val x) (r := val x - K * Real.pi / 128)
      (by congr 1; ring) hr hred (d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx))
  · simp only [hc, ↓reduceIte]
    exact nfCRFast_spec hk hx hlo

/-- The whole program, for a kernel program `kerIR` and an accurate path `acc` whose context holds,
on top, the word of `x`. -/
def nfCRIRG (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.note (.rem "ax: the bits of |x|.") <| .let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
      (.ite (.ult (v# 0) (.word (0x3e50000000000000#64)))
        (.note (.rem "|x| < 2^-26: sin x rounds to x.")
          (.flag .underflow (v# 2) (v# 2)))
        (.note (.rem "\nFast path: Cody-Waite reduction below |x| = 64, else Payne-Hanek, then \
            the kernel with its rounding test; NaN when the test fails.") <|
          .let_ "y" (.ite (.ult (v# 0) (.word (0x4050000000000000#64))) (nfCWIR kerIR) (nfPHIR kerIR))
          (.ite (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
              (.word (0x7ff0000000000000#64)))
            (v# 0)
            (.note (.rem "The test failed: the accurate path, in integer arithmetic.")
              (.let_ "x1" (v# 2) acc)))))
      (.note (.rem "\nInfinity or NaN: the result is NaN.")
        (.flag .invalid (v# 2) (.ofBits64 (.word (0x7ff8000000000000#64)))))))

/-- The function of a kernel program and an accurate path. -/
def nfCRFnG (name : String) (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) : Fn1D :=
  ⟨name, nfCRIRG kerIR acc⟩

private theorem nfCRFnG_run {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (name : String)
    (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) (x : Binary64) :
    (nfCRFnG name kerIR acc).run x =
      let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let ax := ux &&& 0x7fffffffffffffff#64
      if ax.toNat < (0x7ff0000000000000#64).toNat then
        if ax.toNat < (0x3e50000000000000#64).toNat then x
        else
          let y := nfCRFastC ker x
          if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat <
              (0x7ff0000000000000#64).toNat then y
          else acc.evalP (fun w => ExecFloat.Binary.ofNatBits w)
            (.cons ux (.cons y (.cons ax (.cons ux (.cons x .nil)))))
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
  unfold nfCRFnG Fn1D.run Exp.eval nfCRIRG
  simp only [Exp.evalP, Env.get, nfPHIR_eval hk, decide_eq_true_eq]
  rw [nfCWIR_eval hk]
  rfl

set_option maxRecDepth 10000 in
/-- **The correctly rounded binary64 `sin` without FMA**, for a kernel program meaning a correctly
rounded kernel and an accurate path that is `RN(sin x)` on the word of `x`. -/
private theorem nfCRFnG_spec {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker)
    (hok : NfCRKerOK ker) {acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64}
    (hacc : ∀ (ρ : Env [.u64, .f64, .u64, .u64, .f64]) {x : Binary64},
      ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) → Fin64 x → 1 / 2 ^ 26 ≤ |val x| →
        Fin64 (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) ∧
          val (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) =
            Model.roundAt fmt (Real.sin (val x)))
    (name : String) : SinSpec64CR (nfCRFnG name kerIR acc).run := by
  have hax : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    intro x
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    rw [nfCRFnG_run hk]
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    simp only
    rw [hax, c1, c2]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
    · -- tiny: `RN(sin x) = x`
      simp only [ht, ↓reduceIte]
      refine ⟨hx, ?_⟩
      by_cases h0 : val x = 0
      · rw [h0, Real.sin_zero, Model.roundAt_zero]
      have := abs_lt_of_word hx (T := 997) (by norm_num) (by omega)
      rw [e26] at this
      exact (roundAt_sin_tiny64 (onGrid_val hx) h0 this).symm
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [e26] at hlo
    have hfast := nfCRFastC_spec hok hx hlo
    generalize nfCRFastC ker x = y at hfast ⊢
    rw [hax]
    by_cases hy : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 2047 * 2 ^ 52
    · simp only [hy, ↓reduceIte]
      have hyf : Fin64 y := (fin_iff_word64 y).2 (by have := toNatBits_lt64 y; omega)
      rcases hfast with h | h
      · exact absurd hyf h
      · exact h
    · simp only [hy, ↓reduceIte]
      exact hacc _ (word_cons_zero _ _) hx hlo
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    rw [nfCRFnG_run hk]
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    simp only
    rw [hax, c1]
    simp only [hf1, ↓reduceIte]
    decide
  · -- zeros
    rw [nfCRFnG_run hk]
    have hfw := (fin_iff_word64 x).1 hx
    have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 := by
      by_contra hc
      have := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
      rw [h0, abs_zero] at this
      have : (0 : ℝ) < 2 ^ ((997 : ℕ) - 1023 : ℤ) := two_zpow_pos _
      linarith
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    simp only
    rw [hax, c1, c2]
    simp only [hf1, ht, ↓reduceIte]

set_option compiler.extract_closed false in
/-- The function, on the faithful family's table. -/
def nfCRFn (name : String) : Fn1D :=
  nfCRFnG name (kerCall "sin_nfcr_kernel" (nfCRKerIR Mathri.Sin.F64.TableData.T.ws)) (accCall _)

/-- **The correctly rounded binary64 `sin` without FMA, with its fast path.** -/
theorem nfCRFn_spec (name : String) : SinSpec64CR (nfCRFn name).run :=
  nfCRFnG_spec (kerCall_eval _ (nfCRKerIR_eval _)) (nfCRKer_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)
    (fun ρ _ hw hx hlo => accCall_eval _ ρ hw hx hlo) name

end Mathri.NoFma
