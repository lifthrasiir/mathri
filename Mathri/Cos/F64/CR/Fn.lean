/-
The correctly rounded binary64 `cos`, as `Mathri.Sin.c64CRFnG` for `sin`: NaN for NaN and
infinities, `1` below `2^-27` (`roundAt_cos_tiny64`), else a fast path, and the accurate path
(`accCallC`) when the fast path's result is not finite (its test failed). It meets `CosSpec64CR`.

The program is generic in the fast path, a program on `[ax, ax, x]` that is correctly rounded or
not finite: the correctly rounded `sin` kernel run at the table entry `k + 64` behind the faithful
family's reductions (`c64CosFast`, with FMA), the same behind Payne–Hanek without FMA
(`Mathri.Cos.F64.CR.NoFma`), or none at all (`mathri_cos_cr_acc`).
-/
module

public import Mathri.Sin.F64.CR.Fn
public import Mathri.Cos.F64.Fn
public import Mathri.Cos.F64.CR.Acc
import Mathri.Cos.F64.Lower

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

/-- A fast path's promise: on a finite `x` with `|x| ≥ 2^-27`, a non-finite value or `RN(cos x)`. -/
def CosFastOK (F : Binary64 → Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
    ¬ Fin64 (F x) ∨ (Fin64 (F x) ∧ val (F x) = Model.roundAt fmt (Real.cos (val x)))

/-- A fast path program on `[ax, ax, x]` computes `F`. -/
def CosFastIR (fast : Exp [.u64, .u64, .f64] .f64) (F : Binary64 → Binary64) : Prop :=
  ∀ x : Binary64, fast.evalP (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons x .nil))) = F x

/-- The whole program, for a fast path `fast` on `[ax, ax, x]` and an accurate path `acc` whose
context holds, on top, the word of `x`. -/
def c64CosCRIRG (fast : Exp [.u64, .u64, .f64] .f64) (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) :
    Exp [.f64] .f64 :=
  .note (.rem "Correctly rounded cos(x). cos is even; ax is the word of |x|.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.let_ "a" (v# 0)
    (.ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
      (.note (.rem "\nNaN and infinities give NaN; below 2^-27 cos x rounds to 1") <|
       .ite (.ult (v# 0) (.word (0x3e40000000000000#64))) (.f64 wONE)
        (.note (.rem
       "\nFast path: the correctly rounded result, or not finite when its rounding test \
           failed") <|
         .let_ "y0" fast
          (.ite (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
              (.word (0x7ff0000000000000#64)))
            (v# 0)
            (.note (.rem "The test failed: the accurate path, on the word of x") <|
             .let_ "ux" (.bits64 (v# 3)) acc))))
      (.flag .invalid (v# 2) (.ofBits64 (.word (0x7ff8000000000000#64))))))

/-- The function of a fast path and an accurate path. -/
def c64CosCRFnG (name : String) (fast : Exp [.u64, .u64, .f64] .f64)
    (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) : Fn1D :=
  ⟨name, c64CosCRIRG fast acc⟩

private theorem c64CosCRFnG_run {fast : Exp [.u64, .u64, .f64] .f64} {F : Binary64 → Binary64}
    (hf : CosFastIR fast F) (name : String) (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64)
    (x : Binary64) :
    (c64CosCRFnG name fast acc).run x =
      let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let ax := ux &&& 0x7fffffffffffffff#64
      if ax.toNat < (0x7ff0000000000000#64).toNat then
        if ax.toNat < (0x3e40000000000000#64).toNat then ExecFloat.Binary.ofNatBits wONE
        else
          if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F x)) &&& 0x7fffffffffffffff#64).toNat <
              (0x7ff0000000000000#64).toNat then F x
          else acc.evalP (fun w => ExecFloat.Binary.ofNatBits w)
            (.cons ux (.cons (F x) (.cons ax (.cons ax (.cons x .nil)))))
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
  unfold c64CosCRFnG Fn1D.run Exp.eval c64CosCRIRG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hf]

set_option maxRecDepth 10000 in
/-- **The correctly rounded binary64 `cos`**, for a fast path that is correctly rounded or not
finite and an accurate path that is `RN(cos x)` on the word of `x`. -/
theorem c64CosCRFnG_spec {fast : Exp [.u64, .u64, .f64] .f64} {F : Binary64 → Binary64}
    (hf : CosFastIR fast F) (hF : CosFastOK F) {acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64}
    (hacc : ∀ (ρ : Env [.u64, .f64, .u64, .u64, .f64]) {x : Binary64},
      ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) → Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
        Fin64 (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) ∧
          val (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) =
            Model.roundAt fmt (Real.cos (val x)))
    (name : String) : CosSpec64CR (c64CosCRFnG name fast acc).run := by
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e40000000000000#64).toNat = 996 * 2 ^ 52 := rfl
  have e27 : (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    rw [c64CosCRFnG_run hf]
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    simp only
    rw [F64.word64_abs_toNat, c1, c2]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52
    · -- tiny: `RN(cos x) = 1`
      simp only [ht, ↓reduceIte]
      have := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
      rw [e27] at this
      obtain ⟨f1, v1⟩ := d5_one
      refine ⟨f1, ?_⟩
      rw [v1, roundAt_cos_tiny64 this]
      push_cast; rfl
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rw [e27] at hlo
    have hfast := hF hx hlo
    generalize F x = y at hfast ⊢
    rw [F64.word64_abs_toNat]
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
    rw [c64CosCRFnG_run hf]
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    simp only
    rw [F64.word64_abs_toNat, c1]
    simp only [hf1, ↓reduceIte]
    decide

/-! ## The fast path with FMA -/

/-- **A correctly rounded `sin` kernel at `K + 64` is a correctly rounded `cos` kernel.** -/
private theorem cosKerCR {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : C64KerOK ker)
    {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x t : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2 ^ 76) (htc : t ≤ 1 / 2 ^ 22 * |Real.cos x|)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + t) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      1 / 2 ^ 102 * |x - K * Real.pi / 128| + 1 / 2 ^ 51 * t)
    (hlow : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    ¬ Fin64 (ker (i + 64#32) rh rl) ∨
      (Fin64 (ker (i + 64#32) rh rl) ∧ val (ker (i + 64#32) rh rl) = Model.roundAt fmt (Real.cos x)) := by
  have h := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128) (idx_add64 hi) frh frl hh
    ht0 ht1 (by rwa [Real.sin_add_pi_div_two]) hl hrh0 (by congr 1; push_cast; ring) hr hred (by rwa [Real.sin_add_pi_div_two])
  rwa [Real.sin_add_pi_div_two] at h

/-- The fast path for `2^-27 ≤ |x| < 2^1024`: Cody–Waite below `2^30`, Payne–Hanek on `|x|`
above, then the kernel at `k + 64`. -/
def c64CosFast (cw : Binary64 → Binary64 × Binary64 × Binary64)
    (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x41d0000000000000#64).toNat then
    ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cw x).1)).setWidth 32 + 64#32) (cw x).2.1 (cw x).2.2
  else ker ((d1PHR x).1 + 64#32) (d1PHR x).2.1 (d1PHR x).2.2

set_option maxRecDepth 10000 in
/-- **The fast path is correctly rounded or not finite.** -/
private theorem c64CosFast_ok {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hcw : C64CWTOK cw) (hk : C64KerOK ker) :
    CosFastOK (c64CosFast cw ker) := by
  intro x hx hlo
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hlow := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  unfold c64CosFast
  rw [F64.word64_abs_toNat, c3]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52
  · -- Cody–Waite
    simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [e30] at hhi
    obtain ⟨K, t, hidx, frh, frl, hr, hh, ht0, ht1, hts, hl, hrh0, hred⟩ := hcw hx hlo hhi
    refine cosKerCR hk (K := K) ?_ frh frl hh ht0 ht1 (hts.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)) (by norm_num))) hl hrh0 hr hred hlow
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := toNatBits_lt64 (cw x).1
    omega
  -- Payne–Hanek, on `|x|`
  simp only [hc, ↓reduceIte]
  obtain ⟨hlo30, -, -⟩ := le_abs_of_word hx (T := 1053) (by norm_num) (by omega)
  rw [e30] at hlo30
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := d1PH_specT hx hlo30
  rw [← Real.cos_abs] at hlow ⊢
  exact cosKerCR hk hidx frh frl hh (by norm_num) (by norm_num) (by linarith only [hlow]) hl hrh0 hr
    (hred.trans (add_le_add le_rfl (by norm_num))) hlow

/-- The fast path as a program on `[ax, ax, x]`, for a kernel program. -/
def c64CosFastIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) :
    Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "Cody-Waite reduction below 2^30, else Payne-Hanek") <|
  .ite (.ult (v# 0) (.word (0x41d0000000000000#64))) (d1CWIR kerIR) (d1PHIR kerIR)

theorem c64CosFastIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR (fun i => ker (i + 64#32))) :
    CosFastIR (c64CosFastIR kerIR) (c64CosFast d1CWF ker) := by
  intro x
  unfold c64CosFastIR c64CosFast
  simp only [Exp.evalP, Env.get, d1PHIR_eval_ux hk, decide_eq_true_eq]
  rw [d1CWIR_eval hk]
  have hs : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat ≥
      (0x8000000000000000#64).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.not_le.2 (lt_of_le_of_lt Nat.and_le_right (by decide))
  simp only [not_le.1 hs, ↓reduceIte]

set_option compiler.extract_closed false in
/-- The function, on the faithful family's table: the kernel is the `sin` one, `sin_cr_kernel`,
printed once for both. -/
def c64CosCRFn (name : String) : Fn1D :=
  c64CosCRFnG name (c64CosFastIR (kerCallAt "sin_cr_kernel" (c64FKerIR Mathri.Sin.F64.TableData.T.ws) 64#32))
    (accCallC _)

/-- **The correctly rounded binary64 `cos` with its fast path.** -/
theorem c64CosCRFn_spec (name : String) : CosSpec64CR (c64CosCRFn name).run :=
  c64CosCRFnG_spec (c64CosFastIR_eval (kerCallAt_eval _ _ (c64FKerIR_eval _)))
    (c64CosFast_ok c64CWT_ok (c64FKer_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok))
    (fun ρ _ hw hx hlo => accCallC_eval _ ρ hw hx hlo) name

/-! ## The accurate path alone -/

/-- No fast path: a NaN, so that every input goes to the accurate path. -/
def noFastIR : Exp [.u64, .u64, .f64] .f64 := .ofBits64 (.word (0x7ff8000000000000#64))

private theorem noFastIR_eval :
    CosFastIR noFastIR (fun _ => ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) :=
  fun _ => rfl

private theorem noFast_ok : CosFastOK (fun _ => ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) :=
  fun _ _ => Or.inl (show ¬ Fin64 (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64)
    by decide)

set_option compiler.extract_closed false in
/-- The function with the accurate path only. -/
def c64CosAccFn (name : String) : Fn1D := c64CosCRFnG name noFastIR (accCallC _)

/-- **The correctly rounded binary64 `cos`** (accurate path only). -/
theorem c64CosAccFn_spec (name : String) : CosSpec64CR (c64CosAccFn name).run :=
  c64CosCRFnG_spec noFastIR_eval noFast_ok (fun ρ _ hw hx hlo => accCallC_eval _ ρ hw hx hlo) name

end Mathri.Cos
