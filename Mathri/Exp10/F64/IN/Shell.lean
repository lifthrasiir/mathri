/-
The shell of `exp10_in` (`Mathri.Exp2.e64InShellG` with the words of `exp10`) against
`x·log2 10`: `[MAX, +∞]` from `1024` up, `[+0, 2^-1074]` below `-1074`, `endsF(1, x)` for
`|x| < 2^-56`, and the main path between (`e10InShell_fin`), each end strict; and the word `wSubInT`
that tests `x·log2 10 ≥ -1021` for the fast path.

`e64InShellG_fin` and `e64InShellG_special` are copies of the private lemmas of
`Mathri.Exp.F64.IN.Spec`, for any thresholds and main path.
-/
module

public import Mathri.Exp10.F64.IN.Fn
public import Mathri.Exp10.F64.Spec
public import Mathri.Exp2.F64.IN.Spec
public import Mathri.F64.Directed
import Mathri.Exp10.F64.CR.Spec
import Mathri.Exp.F64.Spec
import Mathri.Exp2.F64.Spec
import Mathri.F64.Bits
import Mathri.F64.Ends
import Mathri.F64.EndsX
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (word_le)

set_option maxRecDepth 100000

/-! ## The ends against `log2 10` -/

private theorem L_pos' : 0 < Real.log 10 / Real.log 2 := div_pos log10_pos Mathri.Real.log2_pos

private theorem mul_L_ge' {c a : ℝ} (hc : 0 ≤ c)
    (h : a ≤ c * (((ln10Lo / Mathri.Real.ln2Hi : ℚ)) : ℝ)) : a ≤ c * (Real.log 10 / Real.log 2) :=
  h.trans (mul_le_mul_of_nonneg_left log2_10_lohi.1 hc)

private theorem mul_L_le' {c a : ℝ} (hc : 0 ≤ c)
    (h : c * (((ln10Hi / Mathri.Real.ln2Lo : ℚ)) : ℝ) ≤ a) : c * (Real.log 10 / Real.log 2) ≤ a :=
  (mul_le_mul_of_nonneg_left log2_10_lohi.2 hc).trans h

private theorem mono_L {a b : ℝ} (h : a ≤ b) :
    a * (Real.log 10 / Real.log 2) ≤ b * (Real.log 10 / Real.log 2) :=
  mul_le_mul_of_nonneg_right h L_pos'.le

private theorem wordAbs_loInT : wordAbs 0x407434e6420f4373 = 5687663089632115 / 2 ^ 44 := by
  unfold wordAbs; norm_num
private theorem wordAbs_loInT' : wordAbs 0x407434e6420f4374 = 5687663089632116 / 2 ^ 44 := by
  unfold wordAbs; norm_num
private theorem wordAbs_subInT : wordAbs 0x407335a042230263 = 5406986978132579 / 2 ^ 44 := by
  unfold wordAbs; norm_num
private theorem wordAbs_subInT' : wordAbs 0x407335a042230264 = 5406986978132580 / 2 ^ 44 := by
  unfold wordAbs; norm_num

private theorem loInT_le : (5687663089632115 : ℝ) / 2 ^ 44 * (Real.log 10 / Real.log 2) ≤ 1074 :=
  mul_L_le' (by norm_num) (by unfold ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num)
private theorem loInT_gt : 1074 < (5687663089632116 : ℝ) / 2 ^ 44 * (Real.log 10 / Real.log 2) :=
  lt_of_lt_of_le (by norm_num : (1074 : ℝ) < 1074 + 1 / 2 ^ 50) (mul_L_ge' (by norm_num)
    (by unfold ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num))
private theorem subInT_le : (5406986978132579 : ℝ) / 2 ^ 44 * (Real.log 10 / Real.log 2) ≤ 1021 :=
  mul_L_le' (by norm_num) (by unfold ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num)
private theorem subInT_gt : 1021 < (5406986978132580 : ℝ) / 2 ^ 44 * (Real.log 10 / Real.log 2) :=
  lt_of_lt_of_le (by norm_num : (1021 : ℝ) < 1021 + 1 / 2 ^ 50) (mul_L_ge' (by norm_num)
    (by unfold ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num))

private theorem c_loInT : wLoInT.toNat = 2 ^ 63 + 0x407434e6420f4373 + 1 := rfl
private theorem c_subInT : wSubInT.toNat = 2 ^ 63 + 0x407335a042230263 + 1 := rfl

/-! ## The shell, for any thresholds -/

/-- **The shell of `_in` on finite inputs**, in terms of the word of `x` (a copy of the private
`Mathri.Exp.e64InShellG_fin`). -/
theorem e64InShellG_fin (hi lo : BitVec 64) (main : Binary64 → Binary64 × BitVec 64) {x : Binary64}
    (hx : Fin64 x) (hhi : 967 * 2 ^ 52 ≤ hi.toNat) (hhi' : hi.toNat ≤ 2 ^ 63)
    (hlo : 2 ^ 63 + hi.toNat ≤ lo.toNat) :
    (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ lo.toNat ≤ ExecFloat.Binary.toNatBits x ∧
        e64InShellG hi lo main x = (d64 0, d64 1)) ∨
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ hi.toNat ≤ ExecFloat.Binary.toNatBits x ∧
        e64InShellG hi lo main x = (ExecFloat.Binary.ofNatBits wMax64.toNat,
          ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)) ∨
      (|val x| < 1 / 2 ^ 56 ∧
        e64InShellG hi lo main x = endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∨
      (1 / 2 ^ 56 ≤ |val x| ∧
        (ExecFloat.Binary.toNatBits x < 2 ^ 63 → ExecFloat.Binary.toNatBits x < hi.toNat) ∧
        (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x → ExecFloat.Binary.toNatBits x < lo.toNat) ∧
        e64InShellG hi lo main x = endsF (main x).1 (main x).2) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  unfold e64InShellG
  simp only [word64_toNat, word64_abs_toNat, c_inf, c_sign, c_tiny, hf, ite_true]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 967 * 2 ^ 52
  · have hlt := (word_cmp hx (c := 967 * 2 ^ 52) (by norm_num)).1 ht
    rw [wordAbs_tiny] at hlt
    right; right; left
    refine ⟨hlt, ?_⟩
    have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat := by omega
    simp only [ht, h1, ite_true]
  · have hge := word_ge hx (c := 967 * 2 ^ 52) (by norm_num) ht
    rw [wordAbs_tiny] at hge
    by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat
    · right; right; right
      exact ⟨hge, fun h => by omega, fun h => by omega, by simp only [h1, ht, ite_true, ite_false]⟩
    · by_cases h2 : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · right; left
        exact ⟨h2, by omega, by simp only [h1, h2, ite_true, ite_false]⟩
      · by_cases h3 : ExecFloat.Binary.toNatBits x < lo.toNat
        · right; right; right
          exact ⟨hge, fun h => absurd h h2, fun _ => h3,
            by simp only [h1, h2, h3, ht, ite_true, ite_false]⟩
        · left
          exact ⟨by omega, by omega, by simp only [h1, h2, h3, ite_false]⟩

/-- **The shell of `_in` on the non-finite inputs** (a copy of the private
`Mathri.Exp.e64InShellG_special`). -/
theorem e64InShellG_special (hi lo : BitVec 64) (main : Binary64 → Binary64 × BitVec 64) :
    (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (e64InShellG hi lo main x).1 = true ∧
        ExecFloat.Binary.isNaN (e64InShellG hi lo main x).2 = true) ∧
    e64InShellG hi lo main inf64 = (inf64, inf64) ∧
    e64InShellG hi lo main ninf64 = (zero64, zero64) := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hnf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hw := toNatBits_lt64 x
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      intro h
      exact hnf ((fin_iff_word64 x).2 (by omega))
    have hne : ∀ c : BitVec 64, (ExecFloat.Binary.ofNatBits c.toNat : Binary64).isNaN = false →
        ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word64_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold e64InShellG
    simp only [word64_abs_toNat, c_inf, hlt, hne 0x7ff0000000000000#64 (by decide),
      hne 0xfff0000000000000#64 (by decide), ite_false]
    decide
  · unfold e64InShellG inf64; simp +decide only [ite_true, ite_false]
  · unfold e64InShellG ninf64 zero64; simp +decide only [ite_true, ite_false]

/-! ## The shell of `exp10_in` -/

private theorem loInT_ok : 2 ^ 63 + wHiT64.toNat ≤ wLoInT.toNat := by rw [c_loInT, c_hiT]; omega

/-- **The shell of `exp10_in` on finite inputs**, against `X = x·log2 10`. -/
theorem e10InShell_fin (main : Binary64 → Binary64 × BitVec 64) {x : Binary64} (hx : Fin64 x) :
    (1024 ≤ val x * (Real.log 10 / Real.log 2) ∧ e64InShellG wHiT64 wLoInT main x =
        (ExecFloat.Binary.ofNatBits wMax64.toNat, ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)) ∨
      (val x * (Real.log 10 / Real.log 2) < -1074 ∧ e64InShellG wHiT64 wLoInT main x = (d64 0, d64 1)) ∨
      (|val x| < 1 / 2 ^ 56 ∧
        e64InShellG wHiT64 wLoInT main x = endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∨
      (-1074 ≤ val x * (Real.log 10 / Real.log 2) ∧
        val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45 ∧ 1 / 2 ^ 56 ≤ |val x| ∧
        e64InShellG wHiT64 wLoInT main x = endsF (main x).1 (main x).2) := by
  have hw := toNatBits_lt64 x
  have hL := L_pos'
  rcases e64InShellG_fin wHiT64 wLoInT main hx hiT_ok.1 hiT_ok.2 loInT_ok with
    ⟨hn, hl, he⟩ | ⟨hp, hh, he⟩ | h | ⟨ht, hp, hn, he⟩
  · right; left
    rw [c_loInT] at hl
    have hb := word_ge hx (c := 0x407434e6420f4374) (by norm_num) (by omega)
    rw [wordAbs_loInT'] at hb
    have := (sign_word hx (by omega)).2 hn
    rw [abs_of_neg this] at hb
    have := mono_L (show val x ≤ -((5687663089632116 : ℝ) / 2 ^ 44) by linarith only [hb])
    rw [neg_mul] at this
    exact ⟨by linarith only [this, loInT_gt], he⟩
  · left
    rw [c_hiT] at hh
    have hb := word_ge hx (c := 0x40734413509f79ff) (by norm_num) (by omega)
    rw [wordAbs_hiT] at hb
    have := (sign_word hx (by omega)).1 hp
    rw [abs_of_pos this] at hb
    exact ⟨le_trans hiT_ge (mono_L hb), he⟩
  · right; right; left; exact h
  · right; right; right
    have h0 := word_normal ht
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := hp hs
      rw [c_hiT] at this
      have hb := word_le hx (c := 0x40734413509f79fe) (by norm_num) (by omega)
      rw [wordAbs_hiT'] at hb
      have hpos := (sign_word hx h0).1 hs
      rw [abs_of_pos hpos] at hb
      have := mul_pos hpos hL
      exact ⟨by linarith only [this], le_trans (mono_L hb) hiT_le, ht, he⟩
    · have := hn (by omega)
      rw [c_loInT] at this
      have hb := word_le hx (c := 0x407434e6420f4373) (by norm_num) (by omega)
      rw [wordAbs_loInT] at hb
      have hneg := (sign_word hx h0).2 (by omega)
      rw [abs_of_neg hneg] at hb
      have := mono_L (show -((5687663089632115 : ℝ) / 2 ^ 44) ≤ val x by linarith only [hb])
      rw [neg_mul] at this
      have := mul_neg_of_neg_of_pos hneg hL
      exact ⟨by linarith only [this, loInT_le, ‹-(5687663089632115 / 2 ^ 44 * (Real.log 10 / Real.log 2)) ≤ _›],
        by linarith only [this], ht, he⟩

/-! ## The ends of the shell -/

/-- `10^x ≥ 2^-1074` from `x·log2 10 ≥ -1074`. -/
theorem exp10_ge_min {x : ℝ} (h : -1074 ≤ x * (Real.log 10 / Real.log 2)) :
    (2 : ℝ) ^ (-1074 : ℤ) ≤ |(10 : ℝ) ^ x| := by
  rw [abs_of_pos (exp10_pos x), exp10_eq_two_rpow, ← Mathri.Real.two_rpow_int]
  exact Mathri.Real.two_rpow_le (by push_cast; exact h)

/-- `endsF(1, x)` encloses `10^x` strictly for `|x| < 2^-56`: `[1, 1]` at `x = ±0`. -/
theorem encl_tinyT {x : Binary64} (hx : Fin64 x) (ht : |val x| < 1 / 2 ^ 56) :
    EnclX (endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).1
      (endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).2 ((10 : ℝ) ^ val x) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have he : (2 : ℝ) ^ (-1074 : ℤ) ≤ |(10 : ℝ) ^ val x| := by
    rw [abs_of_pos (exp10_pos _)]
    have h2 := (abs_lt.1 ht).1
    have h1 : (10 : ℝ) ^ (-1 : ℝ) ≤ (10 : ℝ) ^ val x :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h2])
    have h3 : (2 : ℝ) ^ (-1074 : ℤ) ≤ (10 : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      rw [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by rw [zpow_neg]; norm_num]
      rw [div_le_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv]
      rw [le_div_iff₀ (by norm_num)]
      norm_num
      exact le_trans (by norm_num : (10 : ℝ) ≤ 2 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [h1, h3]
  refine enclX_rn f1 (by rw [v1]; norm_num) (by rw [v1, roundAt_exp10_tiny64 ht]) ?_ he
  rw [v1]
  refine signW_bits hx (fun h0 => by rw [h0, Real.rpow_zero, sub_self]) (fun hp => ?_) (fun hn => ?_)
  · have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 10) hp; linarith only [this]
  · have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 10) hn; linarith only [this]

/-- `[MAX, +∞]` encloses `10^x` strictly from `x·log2 10 ≥ 1024` up. -/
theorem encl_maxT {x : ℝ} (h : 1024 ≤ x * (Real.log 10 / Real.log 2)) :
    EnclX (ExecFloat.Binary.ofNatBits wMax64.toNat) (ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)
      ((10 : ℝ) ^ x) := by
  rw [exp10_eq_two_rpow]
  exact enclX_max64 h

/-- `[+0, 2^-1074]` encloses `10^x` strictly below `x·log2 10 = -1074`. -/
theorem encl_minT {x : ℝ} (h : x * (Real.log 10 / Real.log 2) < -1074) :
    EnclX (d64 0) (d64 1) ((10 : ℝ) ^ x) := by
  rw [exp10_eq_two_rpow]
  exact enclX_min h

/-! ## The test of the fast path -/

/-- The test `ux < wSubInT` is `x·log2 10 ≥ -1021`. -/
theorem wordT_subIn_iff {x : Binary64} (hx : Fin64 x) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    ExecFloat.Binary.toNatBits x < wSubInT.toNat ↔ -1021 ≤ val x * (Real.log 10 / Real.log 2) := by
  have hL := L_pos'
  rw [c_subInT]
  have h0 := word_normal htiny
  have hw := toNatBits_lt64 x
  constructor
  · intro hs
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := (sign_word hx h0).1 hp
      have := mul_pos this hL; linarith only [this]
    · have hn := (sign_word hx h0).2 (by omega)
      have hb := word_le hx (c := 0x407335a042230263) (by norm_num) (by omega)
      rw [wordAbs_subInT, abs_of_neg hn] at hb
      have := mono_L (show -((5406986978132579 : ℝ) / 2 ^ 44) ≤ val x by linarith only [hb])
      rw [neg_mul] at this
      linarith only [this, subInT_le]
  · intro hl
    by_contra hs
    have hb := word_ge hx (c := 0x407335a042230264) (by norm_num) (by omega)
    have hn := (sign_word hx h0).2 (by omega)
    rw [wordAbs_subInT', abs_of_neg hn] at hb
    have := mono_L (show val x ≤ -((5406986978132580 : ℝ) / 2 ^ 44) by linarith only [hb])
    rw [neg_mul] at this
    linarith only [this, subInT_gt, hl]

end Mathri.Exp10
