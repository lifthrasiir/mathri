/-
The tail of `rootnf_cr`: Ziv's test on `E`, else the word of `RN32(E·(1 - 2^-39))` with the sign
bit set, for the cold decoding step.

    lo = RN32(E·(1 - 2^-39)),  hi = RN32(E·(1 + 2^-39))      (products in binary64)
    lo = hi        → hi
    otherwise      → lo | 0x80000000

With `E` within `2^-40·R` of `R = |x|^(1/n)` (the core's `2^-41` and `yd`'s `2^-42`), the products
lie below and above `R`: when the words agree, `hi` is `RN(R)` (`rt_ziv`); otherwise `lo`'s value
is `RN(p)` for a `p ≤ R` within `2^-38·R` of `R` (`rtTail_spec`), which `Mathri.Rootn.bracket`
turns into the choice between `lo` and `lo + 1` at their midpoint.
-/
module

public import Mathri.Pow.F32.P0.Spec
public import Mathri.Rootn.F32.CR.Grid
import Mathri.Atan2.F32.CR.Ziv

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-- `1 - 2^-39` and `1 + 2^-39` in binary64. -/
def wRlo : Nat := 0x3fefffffffffc000
def wRhi : Nat := 0x3ff0000000002000

/-- The tail of `rootnf_cr`. -/
def rtTail (e _yd : Binary64) (_ax : BitVec 32) : BitVec 32 :=
  let lo := wordOf (rndF (e * f64w wRlo))
  let hi := wordOf (rndF (e * f64w wRhi))
  if decide (hi = lo) then hi else lo ||| 0x80000000#32

/-- The tail, in the context `[E, yd, ax, …]`. -/
def rtTailIR {Γ : List Ty} : Exp (PwTailCtx Γ) .u32 :=
  -- lo: [E, yd, ax, …]
  .note (.rem "Round E(1 - 2^-39) and E(1 + 2^-39): if both give the same float, that is") <|
  .note (.rem "the") <|
  .note (.rem "result; else return lo with bit 31 set, to be decided exactly") <|
  .let_ "lo" (.bits (.rnd (.mul64 (v# 0) (.f64 wRlo))))
  -- hi: [lo, E, yd, ax, …]
  (.let_ "hi" (.bits (.rnd (.mul64 (v# 1) (.f64 wRhi))))
  -- [hi, lo, E, yd, ax, …]
  (.ite (.expect (.eq (v# 0) (v# 1)) true) (v# 0) (.or (v# 1) (.word 0x80000000#32))))

theorem rtTail_ok : PwTailOK (fun w => ExecFloat.Binary.ofNatBits w) rtTailIR rtTail := by
  intro Γ' e yd ax ρ
  rfl

theorem wRlo_spec : Fin64 (f64w wRlo) ∧ val (f64w wRlo) = 1 - 1 / 2 ^ 39 := by
  obtain ⟨f, v⟩ := of_decodes (w := wRlo) (q := 549755813887 / 549755813888) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem wRhi_spec : Fin64 (f64w wRhi) ∧ val (f64w wRhi) = 1 + 1 / 2 ^ 39 := by
  obtain ⟨f, v⟩ := of_decodes (w := wRhi) (q := 549755813889 / 549755813888) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- `e·c` for `c = 1 ± 2^-39`: finite, and within `u` (relative) and `η` of `val e · c`. -/
theorem pmul {e c : Binary64} (he : Fin64 e) (hc : Fin64 c) {cv : ℝ} (hcv : val c = cv)
    (hc0 : 0 < cv) (hc2 : cv ≤ 2) (he0 : 0 ≤ val e) (he1 : val e ≤ 2 ^ 131) :
    Fin64 (e * c) ∧ val e * cv - (u * (val e * cv) + η) ≤ val (e * c) ∧
      val (e * c) ≤ val e * cv + (u * (val e * cv) + η) := by
  have hp0 : 0 ≤ val e * cv := mul_nonneg he0 hc0.le
  have hf : Fin64 (e * c) := mul_fin he hc (by
    rw [hcv, abs_of_nonneg hp0]
    have : val e * cv ≤ 2 ^ 131 * 2 := mul_le_mul he1 hc2 hc0.le (by norm_num)
    linarith only [this, show (2 : ℝ) ^ 131 * 2 ≤ 2 ^ (1023 : ℤ) by norm_num])
  have hr := roundAt_err (val e * cv)
  rw [← hcv, ← mul_val hf, hcv, abs_of_nonneg hp0] at hr
  rw [abs_le] at hr
  exact ⟨hf, by linarith only [hr.1], by linarith only [hr.2]⟩

theorem inf32_not_fin : ¬ F32.Fin32 (ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) := by
  unfold F32.Fin32; decide +kernel

theorem word_or_sign {c : ℕ} (hc : c < 2 ^ 31) :
    (BitVec.ofNat 32 c ||| 0x80000000#32).toNat = c + 2 ^ 31 := by
  set w := BitVec.ofNat 32 c
  have hw : w.toNat = c := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hm : w &&& 0x7fffffff#32 = w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have h := Mathri.F32.magAnd_or_sign w
  rw [hm, Mathri.F32.xor_sign_eq_add w (by omega)] at h
  rw [h, BitVec.toNat_add, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  omega

/-- **The tail.** With `E` within `2^-40·R` of `R ∈ [2^-160, 2^130]`: either a word below `2^31`
that is `RN(R)`, or `c + 2^31` where `c`, below the word of `+∞`, has the value `RN(p)` for some
`p ≤ R` within `2^-38·R` of `R`. -/
theorem rtTail_spec {e : Binary64} (hef : Fin64 e) {R : ℝ} (hR0 : 1 / 2 ^ 160 ≤ R)
    (hR1 : R ≤ 2 ^ 130) (he : |val e - R| ≤ 1 / 2 ^ 40 * R) (yd : Binary64) (ax : BitVec 32) :
    ((rtTail e yd ax).toNat < 2 ^ 31 ∧ RN32 (ofW32 (rtTail e yd ax)) R) ∨
      ∃ c : ℕ, ∃ p : ℝ, c < 0x7f800000 ∧ (rtTail e yd ax).toNat = c + 2 ^ 31 ∧
        F32.wordVal c = Model.roundAt F32.fmt p ∧ p ≤ R ∧ R * (1 - 1 / 2 ^ 38) ≤ p := by
  obtain ⟨fL, vL⟩ := wRlo_spec
  obtain ⟨fH, vH⟩ := wRhi_spec
  have he' := abs_le.1 he
  have he0 : 0 ≤ val e := by linarith only [he'.1, hR0]
  have he1 : val e ≤ 2 ^ 131 := by nlinarith only [he'.2, hR1, hR0]
  obtain ⟨mL, lL, uL⟩ := pmul hef fL vL (by norm_num) (by norm_num) he0 he1
  obtain ⟨mH, lH, uH⟩ := pmul hef fH vH (by norm_num) (by norm_num) he0 he1
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hu] at lL uL lH uH
  -- below and above `R`
  have hlo : val (e * f64w wRlo) ≤ R := by
    have h1 : val e * (1 - 1 / 2 ^ 39) ≤ R * (1 + 1 / 2 ^ 40) * (1 - 1 / 2 ^ 39) :=
      mul_le_mul_of_nonneg_right (by linarith only [he'.2]) (by norm_num)
    nlinarith only [uL, h1, hη, hR0]
  have hlo2 : R * (1 - 1 / 2 ^ 38) ≤ val (e * f64w wRlo) := by
    have h1 : R * (1 - 1 / 2 ^ 40) * (1 - 1 / 2 ^ 39) ≤ val e * (1 - 1 / 2 ^ 39) :=
      mul_le_mul_of_nonneg_right (by linarith only [he'.1]) (by norm_num)
    nlinarith only [lL, h1, hη, hR0]
  have hhi : R ≤ val (e * f64w wRhi) := by
    have h1 : R * (1 - 1 / 2 ^ 40) * (1 + 1 / 2 ^ 39) ≤ val e * (1 + 1 / 2 ^ 39) :=
      mul_le_mul_of_nonneg_right (by linarith only [he'.1]) (by norm_num)
    nlinarith only [lH, h1, hη, hR0]
  have hR0' : 0 < R := lt_of_lt_of_le (by norm_num) hR0
  have hlo0 : 0 < val (e * f64w wRlo) := lt_of_lt_of_le (by nlinarith only [hR0']) hlo2
  have hhi0 : 0 < val (e * f64w wRhi) := lt_of_lt_of_le hR0' hhi
  unfold rtTail
  dsimp only
  by_cases hp : wordOf (rndF (e * f64w wRhi)) = wordOf (rndF (e * f64w wRlo))
  · -- Ziv's test passes
    left
    rw [ite_eq_left (decide_eq_true hp)]
    have hw : (wordOf (rndF (e * f64w wRhi))).toNat =
        ExecFloat.Binary.toNatBits (rndF (e * f64w wRhi)) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (F32.bits32_lt _)
    have hofw : ofW32 (wordOf (rndF (e * f64w wRhi))) = rndF (e * f64w wRhi) := by
      show ExecFloat.Binary.ofNatBits (wordOf (rndF (e * f64w wRhi))).toNat = _
      rw [hw]; exact ExecFloat.Binary.ofNatBits_toNatBits _
    rw [hofw, hw]
    have hwe := Mathri.Atan2.val_of_word_eq hp
    refine ⟨rnd_bits_pos mH hhi0, fun hR => ?_, fun hR => ?_⟩
    · rw [abs_of_pos hR0', ovf32_eq] at hR
      obtain ⟨zL, zLv⟩ := rnd_spec_ovf mL hlo0.le (by linarith only [hlo, hR])
      by_cases hH : val (e * f64w wRhi) < 340282356779733661637539395458142568448
      · obtain ⟨zH, zHv⟩ := rnd_spec_ovf mH hhi0.le hH
        refine ⟨zH, le_antisymm ?_ (zHv ▸ Model.roundAt_mono _ hhi)⟩
        rw [hwe, zLv]; exact Model.roundAt_mono _ hlo
      · exfalso
        have hi := rnd_inf mH (not_lt.1 hH)
        rw [← hwe, hi] at zL
        exact inf32_not_fin zL
    · rw [abs_of_pos hR0', ovf32_eq] at hR
      rw [rnd_inf mH (by linarith only [hR, hhi])]
      unfold infOf32; rw [ite_eq_right (not_lt.2 hR0'.le)]
  · right
    rw [ite_eq_right (by simpa using hp)]
    -- `lo` is finite: otherwise both are `+∞`
    have hL : val (e * f64w wRlo) < 340282356779733661637539395458142568448 := by
      by_contra h
      rw [not_lt] at h
      exact hp (by rw [rnd_inf mL h, rnd_inf mH (by linarith only [h, hlo, hhi])])
    obtain ⟨zL, zLv⟩ := rnd_spec_ovf mL hlo0.le hL
    have hb := rnd_bits_pos mL hlo0
    set c := ExecFloat.Binary.toNatBits (rndF (e * f64w wRlo)) with hcd
    have hfw := (F32.fin_iff_word _).1 zL
    rw [← hcd] at hfw
    have hc : c < 0x7f800000 := by omega
    refine ⟨c, val (e * f64w wRlo), hc, word_or_sign hb, ?_, hlo, hlo2⟩
    rw [← zLv, F32.val_eq_wordVal zL hb]

end Mathri.Rootn
