/-
The binary64 `exp`'s `p0` (`Mathri.Exp.efF64`) is faithful (`efF64_spec`).

The shell of `exp2` (`Mathri.Exp2.e64ShellG`) runs with the words of `exp`'s ends: the least binary64
above `1024·log 2`, and that above `1075·log 2` (negated). Below the first, `x/log 2 ≤ 1024 - 2^-45`;
below the second, `x > -1075·log 2`; the word `wSubE64` tests `x ≥ -1022·log 2`. Each is a rational
comparison against the enclosure of `log 2` (`hiE_ge` … `subE_gt`). On `x/log 2` the kernel keeps
`exp2`'s promise (`Mathri.Exp.efKer64_spec`), and `exp2`'s main path is faithful on `2^(x/log 2)`,
which is `e^x`.
-/
module

public import Mathri.Exp.F64.Kernel
public import Mathri.Exp.Spec
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The ends against `log 2` -/

theorem ln2_lo_le : (Mathri.Real.ln2Lo : ℝ) ≤ Real.log 2 := Mathri.Real.ln2_mem.1
theorem ln2_hi_ge : Real.log 2 ≤ (Mathri.Real.ln2Hi : ℝ) := Mathri.Real.ln2_mem.2

theorem wordAbs_hiE : wordAbs 0x40862e42fefa39f0 = 6243314768165360 / 2 ^ 43 := by
  unfold wordAbs; norm_num
theorem wordAbs_hiE' : wordAbs 0x40862e42fefa39ef = 6243314768165359 / 2 ^ 43 := by
  unfold wordAbs; norm_num
theorem wordAbs_loE : wordAbs 0x40874910d52d3052 = 6554261109157970 / 2 ^ 43 := by
  unfold wordAbs; norm_num
theorem wordAbs_loE' : wordAbs 0x40874910d52d3051 = 6554261109157969 / 2 ^ 43 := by
  unfold wordAbs; norm_num
private theorem wordAbs_subE : wordAbs 0x4086232bdd7abcd2 = 6231120794008786 / 2 ^ 43 := by
  unfold wordAbs; norm_num
private theorem wordAbs_subE' : wordAbs 0x4086232bdd7abcd3 = 6231120794008787 / 2 ^ 43 := by
  unfold wordAbs; norm_num

theorem hiE_ge : 1024 * Real.log 2 ≤ (6243314768165360 : ℝ) / 2 ^ 43 := by
  have h : (1024 * Mathri.Real.ln2Hi : ℚ) ≤ 6243314768165360 / 2 ^ 43 := by
    unfold Mathri.Real.ln2Hi; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; linarith only [this, ln2_hi_ge]
theorem hiE_le : (6243314768165359 : ℝ) / 2 ^ 43 ≤ (1024 - 1 / 2 ^ 45) * Real.log 2 := by
  have h : (6243314768165359 / 2 ^ 43 : ℚ) ≤ (1024 - 1 / 2 ^ 45) * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; linarith only [this, ln2_lo_le]
theorem loE_ge : 1075 * Real.log 2 ≤ (6554261109157970 : ℝ) / 2 ^ 43 := by
  have h : (1075 * Mathri.Real.ln2Hi : ℚ) ≤ 6554261109157970 / 2 ^ 43 := by
    unfold Mathri.Real.ln2Hi; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; linarith only [this, ln2_hi_ge]
private theorem loE_lt : (6554261109157969 : ℝ) / 2 ^ 43 < 1075 * Real.log 2 := by
  have h : (6554261109157969 / 2 ^ 43 : ℚ) < 1075 * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  have := (Rat.cast_lt (K := ℝ)).2 h; push_cast at this; linarith only [this, ln2_lo_le]
private theorem subE_le : (6231120794008786 : ℝ) / 2 ^ 43 ≤ 1022 * Real.log 2 := by
  have h : (6231120794008786 / 2 ^ 43 : ℚ) ≤ 1022 * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; linarith only [this, ln2_lo_le]
private theorem subE_gt : 1022 * Real.log 2 < (6231120794008787 : ℝ) / 2 ^ 43 := by
  have h : (1022 * Mathri.Real.ln2Hi : ℚ) < 6231120794008787 / 2 ^ 43 := by
    unfold Mathri.Real.ln2Hi; norm_num
  have := (Rat.cast_lt (K := ℝ)).2 h; push_cast at this; linarith only [this, ln2_hi_ge]

theorem c_hiE : wHiE64.toNat = 0x40862e42fefa39f0 := rfl
private theorem c_loE : wLoE64.toNat = 2 ^ 63 + 0x40874910d52d3052 := rfl
private theorem c_subE : wSubE64.toNat = 2 ^ 63 + 0x4086232bdd7abcd2 + 1 := rfl

theorem hiE_ok : 967 * 2 ^ 52 ≤ wHiE64.toNat ∧ wHiE64.toNat ≤ 2 ^ 63 := by rw [c_hiE]; omega
private theorem loE_ok : 2 ^ 63 + wHiE64.toNat ≤ wLoE64.toNat := by rw [c_loE, c_hiE]; omega

/-- At most the word `c`, at most its magnitude. -/
theorem word_le {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ c) : |val x| ≤ wordAbs c := by
  obtain ⟨h1, h2, -⟩ := word_cmp hx hc
  rcases lt_or_eq_of_le h with h' | h'
  · exact (h1 h').le
  · exact (h2 h').le

/-! ## The shell -/

set_option maxRecDepth 100000 in
/-- **The shell on finite inputs below `1024·log 2`.** -/
theorem efShell_fin (main : Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    (hhi : val x < 1024 * Real.log 2) :
    (val x ≤ -1075 * Real.log 2 ∧ e64ShellG wHiE64 wLoE64 main x = zero64) ∨
      (|val x| < 1 / 2 ^ 56 ∧ e64ShellG wHiE64 wLoE64 main x = d64 wOne64) ∨
      (-1075 * Real.log 2 < val x ∧ val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2 ∧
        1 / 2 ^ 56 ≤ |val x| ∧ e64ShellG wHiE64 wLoE64 main x = main x) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  have hL := Mathri.Real.log2_pos
  rcases e64ShellG_fin wHiE64 wLoE64 main hx hiE_ok.1 hiE_ok.2 loE_ok with
    ⟨hn, hl, he⟩ | ⟨hp, hh, -⟩ | h | ⟨ht, hp, hn, he⟩
  · left
    rw [c_loE] at hl
    have hb := word_ge hx (c := 0x40874910d52d3052) (by norm_num) (by omega)
    rw [wordAbs_loE] at hb
    have := (sign_word hx (by omega)).2 hn
    rw [abs_of_neg this] at hb
    exact ⟨by linarith only [hb, loE_ge], he⟩
  · exfalso
    rw [c_hiE] at hh
    have hb := word_ge hx (c := 0x40862e42fefa39f0) (by norm_num) (by omega)
    rw [wordAbs_hiE] at hb
    have := (sign_word hx (by omega)).1 hp
    rw [abs_of_pos this] at hb; linarith only [hb, hiE_ge, hhi]
  · right; left; exact h
  · right; right
    have h0 := word_normal ht
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := hp hs
      rw [c_hiE] at this
      have hb := word_le hx (c := 0x40862e42fefa39ef) (by norm_num) (by omega)
      rw [wordAbs_hiE'] at hb
      have hpos := (sign_word hx h0).1 hs
      rw [abs_of_pos hpos] at hb
      refine ⟨by linarith only [hpos, hL], by linarith only [hb, hiE_le], ht, he⟩
    · have := hn (by omega)
      rw [c_loE] at this
      have hb := word_le hx (c := 0x40874910d52d3051) (by norm_num) (by omega)
      rw [wordAbs_loE'] at hb
      have hneg := (sign_word hx h0).2 (by omega)
      rw [abs_of_neg hneg] at hb
      refine ⟨by linarith only [hb, loE_lt], by nlinarith only [hneg, hL], ht, he⟩

set_option maxRecDepth 100000 in
/-- **The ends and the non-finite inputs**, for any main path. -/
theorem efShell_ends (main : Binary64 → Binary64) : ExpSpecEnds64 (e64ShellG wHiE64 wLoE64 main) := by
  obtain ⟨hn, hi, hni⟩ := e64ShellG_special wHiE64 wLoE64 main
  have hL : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, hn, hi, hni⟩
  · have hw := toNatBits_lt64 x
    have hxp : 0 < val x := by linarith only [h, hL]
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      word_normal (by rw [abs_of_pos hxp]; linarith only [h, hL])
    rcases e64ShellG_fin wHiE64 wLoE64 main hx hiE_ok.1 hiE_ok.2 loE_ok with
      ⟨hn, -, -⟩ | ⟨-, -, he⟩ | ⟨ht, -⟩ | ⟨-, hp, -, -⟩
    · have := (sign_word hx h0).2 hn
      linarith only [this, hxp]
    · exact he
    · rw [abs_of_pos hxp] at ht; linarith only [ht, h, hL]
    · have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
        by_contra hc
        have := (sign_word hx h0).2 (by omega); linarith only [this, hxp]
      have := hp hs
      rw [c_hiE] at this
      have hb := word_le hx (c := 0x40862e42fefa39ef) (by norm_num) (by omega)
      rw [wordAbs_hiE', abs_of_pos hxp] at hb; linarith only [hb, hiE_le, h, hL]
  · have hw := toNatBits_lt64 x
    have hxn : val x < 0 := by linarith only [h, hL]
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      word_normal (by rw [abs_of_neg hxn]; linarith only [h, hL])
    have hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra hc
      have := (sign_word hx h0).1 (by omega); linarith only [this, hxn]
    rcases e64ShellG_fin wHiE64 wLoE64 main hx hiE_ok.1 hiE_ok.2 loE_ok with
      ⟨-, -, he⟩ | ⟨hp, -, -⟩ | ⟨ht, -⟩ | ⟨-, -, hn, -⟩
    · exact he
    · omega
    · rw [abs_of_neg hxn] at ht; linarith only [ht, h, hL]
    · have := hn hs
      rw [c_loE] at this
      have hb := word_le hx (c := 0x40874910d52d3051) (by norm_num) (by omega)
      rw [wordAbs_loE', abs_of_neg hxn] at hb; linarith only [hb, loE_lt, h]

/-- The word `wSubE64` tests `x/log 2 ≥ -1022`. -/
theorem wordE_sub_iff {x : Binary64} (hx : Fin64 x) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    ExecFloat.Binary.toNatBits x < wSubE64.toNat ↔ -1022 ≤ val x / Real.log 2 := by
  have hL := Mathri.Real.log2_pos
  rw [le_div_iff₀ hL, c_subE]
  have h0 := word_normal htiny
  have hw := toNatBits_lt64 x
  constructor
  · intro hs
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := (sign_word hx h0).1 hp; linarith only [this, hL]
    · have hn := (sign_word hx h0).2 (by omega)
      have hb := word_le hx (c := 0x4086232bdd7abcd2) (by norm_num) (by omega)
      rw [wordAbs_subE, abs_of_neg hn] at hb; linarith only [hb, subE_le]
  · intro hl
    by_contra hs
    have hb := word_ge hx (c := 0x4086232bdd7abcd3) (by norm_num) (by omega)
    have hn := (sign_word hx h0).2 (by omega)
    rw [wordAbs_subE', abs_of_neg hn] at hb; linarith only [hb, subE_gt, hl]

/-! ## `p0` -/

private theorem exp_le_m1075 {X : ℝ} (h : X ≤ -1075 * Real.log 2) : Real.exp X ≤ 2 ^ (-1075 : ℤ) := by
  calc Real.exp X ≤ Real.exp (-1075 * Real.log 2) := Real.exp_le_exp.2 h
    _ = 2 ^ (-1075 : ℤ) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf

/-- What `p0` and `cr` need of a kernel: `E64KerOK` on `x/log 2` for every input the shell leaves. -/
def EfKerGood (ker : Ker64) : Prop :=
  ∀ x : Binary64, Fin64 x → -1075 * Real.log 2 < val x → val x < 1024 * Real.log 2 →
    E64KerOK (val x / Real.log 2) (ker x)

set_option maxRecDepth 100000 in
/-- **`p0` is faithful**, around any kernel that meets `E64KerOK`. -/
theorem efFG_spec {ker : Ker64} (hK : EfKerGood ker) :
    ExpSpec64 (e64ShellG wHiE64 wLoE64 (e64MainG wSubE64 ker)) 0 := by
  refine ⟨fun x hx hhi => ?_, efShell_ends _⟩
  rw [zpow_zero, one_mul]
  have hu := ulp64_ge_min (Real.exp (val x))
  have h0 := Real.exp_pos (val x)
  have hL := Mathri.Real.log2_pos
  rcases efShell_fin (e64MainG wSubE64 ker) hx hhi with
    ⟨hl, he⟩ | ⟨ht, he⟩ | ⟨hl, hX, ht, he⟩
  · rw [he]
    obtain ⟨fz, vz⟩ := zero64_spec
    refine ⟨fz, ?_⟩
    rw [vz, zero_sub, abs_neg, abs_of_pos h0]
    have := exp_le_m1075 hl
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  · rw [he]
    obtain ⟨f1, v1⟩ := wOne64_spec
    refine ⟨f1, ?_⟩
    have ht' : |Real.exp (val x) - 1| ≤ 1 / 2 ^ 55 := by
      have := Real.abs_exp_sub_one_le (x := val x) (by linarith only [ht])
      linarith only [this, ht]
    have hg := ulp_ge (Real.exp (val x))
    rw [abs_of_pos h0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
    rw [v1, abs_sub_comm]
    refine ht'.trans ?_
    have := abs_le.1 ht'
    linarith only [this.1, hg]
  · rw [he]
    have hlo : -1075 < val x / Real.log 2 := by rw [lt_div_iff₀ hL]; exact hl
    have hhi' : val x / Real.log 2 ≤ 1024 - 1 / 2 ^ 45 := by rw [div_le_iff₀ hL]; exact hX
    have := e64MainG_spec (hK x hx hl hhi) hlo hhi' (wordE_sub_iff hx ht)
    rwa [← Mathri.Real.exp_eq_two_rpow] at this

/-- **`p0` is faithful.** -/
theorem efF64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) : ExpSpec64 (efF64 E) 0 :=
  efFG_spec fun _ hx hl hhi => efKer64_spec hI hx hl hhi

/-- **`p0` as a program is faithful.** -/
theorem efFn64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (name : String) :
    ExpSpec64 (efFn64 E name).run 0 := by
  rw [show (efFn64 E name).run = efF64 E from funext (efFn64_run E name)]
  exact efF64_spec hI

end Mathri.Exp
