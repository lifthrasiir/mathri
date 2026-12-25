/-
The binary64 `cos_in`: a strict enclosure of `cos x` (`CosSpec64In`), the base of `mathri_cos_cr`
in the directed rounding modes. As `Mathri.Sin.s64InIRG`:

    |x| < 2^-27        → endsSF(1, -|x|): `RN(cos x) = 1`, and `cos x - 1 < 0` unless `x = 0`
    the fast path      → z = RZ(cos x) when its test passes, else NaN: the `sin_in` kernel at the
                         table entry `k + 64` (`c64CosFast`)
    otherwise          → z = the cold accurate path (`accCInCall`), the exceptions first
    then               → endsSF(z, bits(z)), `[RZ, the next away from zero]`
    NaN, ±∞            → [NaN, NaN]

The program is generic in the fast path (a program on `[ax, ax, x]`, as `c64CosCRIRG`) and in the
accurate path.
-/
module

public import Mathri.Cos.F64.CR.Fn
public import Mathri.Cos.F64.IN.Acc
public import Mathri.Sin.F64.IN.Fn
public import Mathri.Cos.Spec
import Mathri.Cos.F64.Lower
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.SignBit

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

/-- A fast path's promise for `cos_in`: on a finite `x` with `|x| ≥ 2^-27`, a non-finite value or
a strict truncation of `cos x`. -/
def CosFastZOK (F : Binary64 → Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → ¬ Fin64 (F x) ∨ TruncOK (F x) (Real.cos (val x))

/-- The whole program, for a fast path `fast` on `[ax, ax, x]` and an accurate path `acc` whose
context holds, on top, the word of `x`. -/
def c64CosInIRG (fast : Exp [.u64, .u64, .f64] .f64) (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Enclosure of cos(x). cos is even; ax is the word of |x|.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.let_ "a" (v# 0)
    -- [ax, ax, x]
    (.ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
      (.ite (.ult (v# 0) (.word (0x3e40000000000000#64)))
        (.note (.rem
            "Below 2^-27: cos x is just below 1, and exactly 1 at 0. e is nonzero with its sign \
                bit set,\nso that the lower end is the number before c = 1 unless x = 0.") <|
         .let_ "c" (.f64 wONE) (.let_ "e" (.or (v# 1) (.word 0x8000000000000000#64)) endsSIR))
        (.note (.rem
            "\nFast path: cos x truncated toward zero, or not finite when its test failed") <|
         .let_ "y0" fast
          -- [y, ax, ax, x]
          (.let_ "y" (.ite (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
              (.word (0x7ff0000000000000#64)))
            (v# 0)
            (.note (.rem "The test failed: the accurate path, on the word of x") <|
             .let_ "ux" (.bits64 (v# 3)) acc))
          (.note (.rem
              "\ny is a strict truncation: the ends are y and its neighbor away from zero") <|
           .let_ "e" (.bits64 (v# 0)) endsSIR))))
      (.flag .invalid (v# 2)
        (.tcons (.ofBits64 (.word (0x7ff8000000000000#64)))
          (.tcons (.ofBits64 (.word (0x7ff8000000000000#64))) .tnil)))))

/-- The function of a fast path and an accurate path. -/
def c64CosInFnG (name : String) (fast : Exp [.u64, .u64, .f64] .f64)
    (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64) : Fn1DI :=
  ⟨name, c64CosInIRG fast acc⟩

set_option maxRecDepth 10000 in
private theorem c64CosInFnG_run {fast : Exp [.u64, .u64, .f64] .f64} {F : Binary64 → Binary64}
    (hf : CosFastIR fast F) (name : String) (acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64)
    (x : Binary64) :
    (c64CosInFnG name fast acc).run x =
      let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let ax := ux &&& 0x7fffffffffffffff#64
      if ax.toNat < (0x7ff0000000000000#64).toNat then
        if ax.toNat < (0x3e40000000000000#64).toNat then
          endsSF (ExecFloat.Binary.ofNatBits wONE) (ax ||| 0x8000000000000000#64)
        else
          let z := if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F x)) &&& 0x7fffffffffffffff#64).toNat <
              (0x7ff0000000000000#64).toNat then F x
            else acc.evalP (fun w => ExecFloat.Binary.ofNatBits w)
              (.cons ux (.cons (F x) (.cons ax (.cons ax (.cons x .nil)))))
          endsSF z (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z))
      else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) := by
  unfold c64CosInFnG Fn1DI.run Exp.eval c64CosInIRG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, endsSIR_eval]
  rw [hf]
  split_ifs <;> rfl

/-- `cos x < 1` on `0 < |x| < 2^-27`. -/
private theorem cos_lt_one_tiny {x : ℝ} (h0 : x ≠ 0) (hx : |x| < 1 / 2 ^ 27) : Real.cos x < 1 := by
  have hpi := Real.pi_gt_three
  have h1 := abs_lt.1 hx
  refine lt_of_le_of_ne (Real.cos_le_one x) fun h => h0 ?_
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith only [hpi, h1.1])
    (by linarith only [hpi, h1.2])).1 h

set_option maxRecDepth 10000 in
/-- **The binary64 `cos_in`**, for a fast path that keeps `CosFastZOK` and an accurate path that is
a strict truncation of `cos x` on the word of `x`. -/
theorem c64CosInFnG_spec {fast : Exp [.u64, .u64, .f64] .f64} {F : Binary64 → Binary64}
    (hf : CosFastIR fast F) (hF : CosFastZOK F) {acc : Exp [.u64, .f64, .u64, .u64, .f64] .f64}
    (hacc : ∀ (ρ : Env [.u64, .f64, .u64, .u64, .f64]) {x : Binary64},
      ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) → Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
        TruncOK (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) (Real.cos (val x)))
    (name : String) : CosSpec64In (c64CosInFnG name fast acc).run := by
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e40000000000000#64).toNat = 996 * 2 ^ 52 := rfl
  have e27 : (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    rw [c64CosInFnG_run hf]
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    simp only
    rw [word64_abs_toNat, c1, c2]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52
    · -- tiny: the ends around `1`
      simp only [ht, ↓reduceIte]
      obtain ⟨f1, v1⟩ := d5_one
      have v1' : val (ExecFloat.Binary.ofNatBits wONE : Binary64) = 1 := by rw [v1]; norm_num
      set e := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) |||
        0x8000000000000000#64 with he
      have hem : (e &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
        rw [he, mag_or_sign_mag64, word64_abs_toNat]
      have hsx := val_word_sign x hx
      by_cases h0 : val x = 0
      · have hz : e &&& 0x7fffffffffffffff#64 = 0 := by
          apply BitVec.eq_of_toNat_eq
          rw [hem, show (0 : BitVec 64).toNat = 0 from rfl]
          by_contra hc
          exact hsx.2.2.1 hc h0
        rw [endsSF_zero_mag _ hz, h0, Real.cos_zero]
        refine ⟨by rw [← v1']; exact encl_self f1, fun h => absurd rfl h,
          fun _ _ h => absurd h (by rw [v1']; norm_num), fun h => absurd h (by norm_num)⟩
      have hlt := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
      rw [e27] at hlt
      have hcos := cos_lt_one_tiny h0 hlt
      have hn : Nearest (ExecFloat.Binary.ofNatBits wONE) (Real.cos (val x)) :=
        nearest_of_rn (by rw [v1', roundAt_cos_tiny64 hlt])
      refine enclX_ends (endsOK_of_near f1 (by rw [v1']; norm_num) hn
        (by rw [sub_self, abs_zero, v1']; exact abs_pos.2 (by linarith only [hcos])) ⟨fun h => ?_,
          fun _ h => ?_, fun _ _ => by rw [v1']; linarith only [hcos]⟩)
      · exact absurd (by rw [← hem, h]; rfl) (fun h' => h0 (hsx.2.2.2 h'))
      · exact absurd h (by rw [he]; exact mag_or_sign_ge64 _)
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rw [e27] at hlo
    have hfast := hF hx hlo
    generalize F x = y at hfast ⊢
    rw [word64_abs_toNat]
    refine enclX_trunc ?_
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
    rw [c64CosInFnG_run hf]
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    simp only
    rw [word64_abs_toNat, c1]
    simp only [hf1, ↓reduceIte]
    exact ⟨by decide, by decide⟩

/-! ## The fast path with FMA -/

/-- **A `sin_in` kernel at `K + 64` is a `cos_in` kernel.** -/
private theorem cosKerZ {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : C64KerZOK ker)
    {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      1 / 2 ^ 102 * |x - K * Real.pi / 128| + 1 / 2 ^ 128)
    (hlow : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    ¬ Fin64 (ker (i + 64#32) rh rl) ∨ TruncOK (ker (i + 64#32) rh rl) (Real.cos x) := by
  have h := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128) (idx_add64 hi) frh frl hh hl hrh0
    (by congr 1; push_cast; ring) hr hred (by rwa [Real.sin_add_pi_div_two])
  rwa [Real.sin_add_pi_div_two] at h

set_option maxRecDepth 10000 in
/-- **The fast path is a strict truncation of `cos x` or not finite.** -/
theorem c64CosFastZ_ok {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hcw : C64CWOK cw) (hk : C64KerZOK ker) :
    CosFastZOK (c64CosFast cw ker) := by
  intro x hx hlo
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hlow := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  unfold c64CosFast
  rw [word64_abs_toNat, c3]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52
  · -- Cody–Waite
    simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [e30] at hhi
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := hcw hx hlo hhi
    refine cosKerZ hk (K := K) ?_ frh frl hh hl hrh0 hr hred hlow
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := toNatBits_lt64 (cw x).1
    omega
  -- Payne–Hanek, on `|x|`
  simp only [hc, ↓reduceIte]
  obtain ⟨hlo30, -, -⟩ := le_abs_of_word hx (T := 1053) (by norm_num) (by omega)
  rw [e30] at hlo30
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := d1PH_spec hx hlo30
  rw [← Real.cos_abs] at hlow ⊢
  exact cosKerZ hk hidx frh frl hh hl hrh0 hr hred hlow

/-- **A tight `sin_in` kernel at `K + 64` is a `cos_in` kernel.** -/
private theorem cosKerZT {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : C64KerZTOK ker)
    {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x t : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2 ^ 76) (hts : t ≤ 1 / 2 ^ 22 * |Real.cos x|)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + t) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      1 / 2 ^ 102 * |x - K * Real.pi / 128| + 1 / 2 ^ 51 * t)
    (hlow : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    ¬ Fin64 (ker (i + 64#32) rh rl) ∨ TruncOK (ker (i + 64#32) rh rl) (Real.cos x) := by
  have h := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128) (idx_add64 hi) frh frl hh ht0 ht1
    (by rwa [Real.sin_add_pi_div_two]) hl hrh0 (by congr 1; push_cast; ring) hr hred
    (by rwa [Real.sin_add_pi_div_two])
  rwa [Real.sin_add_pi_div_two] at h

set_option maxRecDepth 10000 in
/-- **The fast path with the tight test is a strict truncation of `cos x` or not finite.** -/
theorem c64CosFastZT_ok {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hcw : C64CWTOK cw) (hk : C64KerZTOK ker) :
    CosFastZOK (c64CosFast cw ker) := by
  intro x hx hlo
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hlow := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  unfold c64CosFast
  rw [word64_abs_toNat, c3]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52
  · -- Cody–Waite
    simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [e30] at hhi
    obtain ⟨K, t, hidx, frh, frl, hr, hh, ht0, ht1, hts, hl, hrh0, hred⟩ := hcw hx hlo hhi
    refine cosKerZT hk (K := K) ?_ frh frl hh ht0 ht1 (hts.trans (mul_le_mul_of_nonneg_left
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
  exact cosKerZT hk hidx frh frl hh (t := 1 / 2 ^ 84) (by norm_num) (by norm_num)
    (by linarith only [hlow]) hl hrh0 hr (hred.trans (add_le_add le_rfl (by norm_num))) hlow

set_option compiler.extract_closed false in
/-- The function, on the faithful family's table: the kernel is the `sin_in` one, `sin_in_tight_kernel`,
printed once for both. -/
def c64CosInFn (name : String) : Fn1DI :=
  c64CosInFnG name
    (c64CosFastIR (kerCallAt "sin_in_tight_kernel" (c64FKerZTIR Mathri.Sin.F64.TableData.T.ws) 64#32))
    (accCInCall _)

/-- **The binary64 `cos_in`** (axiom `Mathri.TMD.cos_in_tmd`). -/
theorem c64CosInFn_spec (name : String) : CosSpec64In (c64CosInFn name).run :=
  c64CosInFnG_spec (c64CosFastIR_eval (kerCallAt_eval _ _ (c64FKerZTIR_eval _)))
    (c64CosFastZT_ok c64CWT_ok (c64FKerZT_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok))
    (fun ρ _ hw hx hlo => accCInCall_eval _ ρ hw hx hlo) name

end Mathri.Cos
