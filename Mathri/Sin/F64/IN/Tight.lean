/-
The fast path of the binary64 `sin_in` and `cos_in` (`Mathri.Sin.F64.IN.Fast`) with a test `2^-69` wide in place
of `2^-62`: on the reductions of `sin` and `cos` the kernel is within `2^-70·|sin x|` (`c64FKPT_ok`), as the
second stage of `mathri_sin_cr` uses. The accurate path is then reached on about 0.004% of the inputs, not 0.4%:
nearly all of the inputs that the neighbour test of `Mathri.Sin.qkInFn` rejects stop here.
-/
module

public import Mathri.Sin.F64.IN.FastIR
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 10000

/-- `2^-69`. -/
def wZ69 : Nat := 0x3ba0000000000000

private theorem wZ69_spec : Fin64 (ExecFloat.Binary.ofNatBits wZ69 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wZ69 : Binary64) = 1 / 2 ^ 69 := by
  have := of_decodes (w := wZ69) (q := 1 / 2 ^ 69) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The kernel at the table entry `i mod 256`: the test and the step toward zero (`zStep`, `e = 2^-69`) on
`(h, l)` from `c64FKP`. -/
def c64FKerZT (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  zStep (ExecFloat.Binary.ofNatBits wZ69) (c64FKP ws i rh rl).1 (c64FKP ws i rh rl).2

/-- **The promise of the kernel**: as `C64KerZOK`, on a reduction as tight as `C64KerPTOK` asks. -/
def C64KerZTOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r t : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → 0 ≤ t → t ≤ 1 / 2 ^ 76 → t ≤ 1 / 2 ^ 22 * |Real.sin X| →
    |val rl| ≤ 1 / 2 ^ 51 * |val rh| + t → (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ 1 / 2 ^ 102 * |r| + 1 / 2 ^ 51 * t → 1 / 2 ^ 61 ≤ |Real.sin X| →
    ¬ Fin64 (ker i rh rl) ∨ TruncOK (ker i rh rl) (Real.sin X)

/-- The promise at `t = 2^-84`, as `C64KerOK.of_abs`. -/
theorem C64KerZTOK.of_abs {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : C64KerZTOK ker)
    {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256)
    (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 84) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hX : Real.sin X = Real.sin (K * Real.pi / 128 + r)) (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - r| ≤ 1 / 2 ^ 102 * |r| + 1 / 2 ^ 135) (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    ¬ Fin64 (ker i rh rl) ∨ TruncOK (ker i rh rl) (Real.sin X) :=
  hk hi frh frl hh (by norm_num) (by norm_num) (by linarith only [hlow]) hl hrh0 hX hr
    (hred.trans (add_le_add le_rfl (by norm_num))) hlow

/-- **The kernel keeps its promise.** -/
theorem c64FKerZT_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) : C64KerZTOK (c64FKerZT T.ws) := by
  intro i K rh rl X r t hi frh frl hh ht0 ht1 hts hl hrh0 hX hr hred hlow
  obtain ⟨fh, fl, hrel, hlr⟩ := c64FKPT_ok hok hcr hi frh frl hh ht0 ht1 hts hl hrh0 hX hr hred hlow
  obtain ⟨fE, vE⟩ := wZ69_spec
  have hs1 := Real.abs_sin_le_one X
  exact zStep_ok fh fl fE vE (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hrel (by linarith only [hlr, abs_nonneg (Real.sin X)]) hlow (by linarith only [hs1])

/-- **The fast path is a strict truncation of `sin x` or not finite.** -/
theorem c64FastZT_spec {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hcw : C64CWTOK cw) (hk : C64KerZTOK ker)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    ¬ Fin64 (c64FastG cw ker x) ∨ TruncOK (c64FastG cw ker x) (Real.sin (val x)) := by
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hlow := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
  unfold c64FastG
  rw [F64.word64_abs_toNat, c3, hux, c4]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52
  · -- Cody–Waite
    simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [e30] at hhi
    obtain ⟨K, t, hidx, frh, frl, hr, hh, ht0, ht1, hts, hl, hrh0, hred⟩ :=
      hcw hx (le_trans (by norm_num) hlo) hhi
    refine hk (K := K) ?_ frh frl hh ht0 ht1 (hts.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (by norm_num))) hl hrh0
      (r := val x - K * Real.pi / 128) (by congr 1; ring) hr hred hlow
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := toNatBits_lt64 (cw x).1
    omega
  -- Payne–Hanek
  simp only [hc, ↓reduceIte]
  obtain ⟨hlo30, hpos, hneg⟩ := le_abs_of_word hx (T := 1053) (by norm_num) (by omega)
  rw [e30] at hlo30
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := d1PH_specT hx hlo30
  have hlow' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact hlow
    · rw [Real.sin_neg, abs_neg]; exact hlow
  have hres := hk.of_abs hidx frh frl hh hl hrh0 (X := (|val x|))
    (r := |val x| - K * Real.pi / 128) (by congr 1; ring) hr hred hlow'
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · simp only [hs, ↓reduceIte]
    rw [abs_of_nonneg (hpos hs)] at hres
    exact hres
  · simp only [hs, ↓reduceIte]
    have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
    rw [hn, Real.sin_neg] at hres
    have hfn : ∀ y : Binary64, Fin64 (-y) ↔ Fin64 y := fun y => by
      unfold Fin64; rw [ExecFloat.Binary.isFinite_neg]
    rcases hres with h | h
    · left; rwa [hfn]
    · right
      have := truncOK_neg h
      rwa [neg_neg] at this

/-- The kernel as a program, in the context `[rl, rh, i, …]`. -/
def c64FKerZTIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "h + l ~ sin x, then the truncation with a tighter bound than the first kernel.") <|
  .unpack (names := ["h", "l"]) (c64FKPIR ws)
  (.note (.rem "y = RN(h + l), and d = (h - y) + l is the rest.") <|
   .let_ "y" (.add64 (v# 1) (v# 0))
  (.let_ "d" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  (.let_ "wd" (.bits64 (v# 0))
  (.let_ "wy" (.bits64 (v# 2))
    (.note (.rem "|d| above the error bound: y, or its neighbor toward zero if d points there, is the") <|
     .note (.rem "truncated result. Else NaN: the test failed.") <|
     .ite (.ult (.and (.bits64 (.mul64 (v# 5) (.f64 wZ69))) (.word 0x7fffffffffffffff#64))
        (.and (v# 1) (.word 0x7fffffffffffffff#64)))
      (.ofBits64 (.isub (v# 0) (.shr (.xor (v# 1) (v# 0)) 63)))
      (.ofBits64 (.word 0x7ff8000000000000#64)))))))

theorem c64FKerZTIR_eval (ws : List (BitVec 64)) : D1KerIR (c64FKerZTIR ws) (c64FKerZT ws) := by
  intro Γ i rh rl ρ
  simp only [c64FKerZTIR, Exp.evalP, Env.pushT, c64FKPIR_eval]
  simp only [Env.get, mask_ofNat, decide_eq_true_eq, c64FKerZT, zStep, stepZ]
  rfl

end Mathri.Sin
