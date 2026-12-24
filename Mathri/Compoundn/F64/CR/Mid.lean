/-
What the proofs of both binary64 `compoundn` cores share: the words of the accurate path
(`cn_words`), the midpoint of the exact check (`cnEqMid_iff`) with the rounding next to it, and
`log1pT`'s pair.
-/
module

public import Mathri.Compoundn.Spec
public import Mathri.Compoundn.F64.CR.Fn
public import Mathri.Compoundn.F64.CR.Acc
public import Mathri.F64.Cell
public import Mathri.Pow.F64.CR.ShellN
import Mathri.Compoundn.F64.P0.Spec
import Mathri.Log1p.F64.P0.Red
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.CR.Edge
import Mathri.Pow.F64.CR.ExactRound
import Mathri.Pow.F64.Split
import Mathri.Rootn.F64.IN.PowEq
import Mathri.F64.Interval
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Ovf
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Compoundn

variable {nf : Bool}

open Mathri.Pow Mathri.Rootn Mathri.IR Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK l64AccW l64AccRed l64W l64Pre
  l64AccLin_pre)
open Mathri.Exp2 (E64Words E64Inst)

set_option exponentiation.threshold 2000

/-! ## The words of the accurate path -/

set_option linter.unusedVariables false in
/-- **The words of `compoundn_accurate`**: `log1pT`'s pair and `q0 = 2/m` are `CnWords`. -/
theorem cn_words {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) :
    CnWords x (word64 (Mathri.Log1p.log1pT x).1).toNat (word64 (Mathri.Log1p.log1pT x).2).toNat
      (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat := by
  have hw : ∀ y : Binary64, (word64 y).toNat = ExecFloat.Binary.toNatBits y := fun y => by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 y)]
  refine ⟨hw _, hw _, ?_⟩
  rw [hw, hw]
  set X := (Mathri.Log1p.log1pT x).1 with hX
  set f := ExecFloat.Binary.toNatBits X % 2 ^ 52 with hf
  have hf52 : f < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have hmx : cnMx (ExecFloat.Binary.toNatBits X) = 2 ^ 52 + f := rfl
  -- the mantissa `M` of `X`, in `[1, 2)`
  set M : Binary64 := ofW64 ((word64 X &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64) with hM
  have hMb : ExecFloat.Binary.toNatBits M = 2 ^ 52 * 1023 + f := by
    rw [hM, toNatBits_ofW64, BitVec.toNat_or, BitVec.toNat_and,
      show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hw,
      ← hf, show (0x3ff0000000000000#64).toNat = 2 ^ 52 * 1023 from rfl, Nat.lor_comm,
      ← Nat.two_pow_add_eq_or_of_lt hf52]
  have hMf : Fin64 M := fin_of_magword (by rw [hMb]; omega)
  have hMv : val M = ((2 ^ 52 + f : ℕ) : ℝ) / 2 ^ 52 := by
    rw [val_word hMf (by rw [hMb]; omega), hMb]
    have e1 : (2 ^ 52 * 1023 + f) % 2 ^ 63 = 2 ^ 52 * 1023 + f := Nat.mod_eq_of_lt (by omega)
    have e2 : (2 ^ 52 * 1023 + f) % 2 ^ 52 = f := by omega
    have e3 : (2 ^ 52 * 1023 + f) / 2 ^ 52 = 1023 := by omega
    rw [ite_eq_left (by omega), one_mul, e1]
    unfold wordAbs
    rw [e2, e3, show (((1023 : ℕ) : ℤ) - 1075) = -((52 : ℕ) : ℤ) by norm_num, zpow_neg,
      zpow_natCast, div_eq_mul_inv]
  have hm1 : 1 ≤ val M := by
    rw [hMv, le_div_iff₀ (by positivity)]; push_cast
    linarith only [(Nat.cast_nonneg f : (0 : ℝ) ≤ (f : ℝ))]
  have hm2 : val M < 2 := by
    rw [hMv, div_lt_iff₀ (by positivity)]
    have : (f : ℝ) < 2 ^ 52 := by exact_mod_cast hf52
    push_cast; linarith only [this]
  have h2w : ExecFloat.Binary.toNatBits (d64 0x4000000000000000) = 0x4000000000000000 := by
    rw [d64, toNatBits_ofNatBits64 _ (by norm_num)]
  have f2 : Fin64 (d64 0x4000000000000000) := fin_of_magword (by rw [h2w]; norm_num)
  have v2 : val (d64 0x4000000000000000) = 2 := by
    rw [val_eq_wordVal f2 (by rw [h2w]; norm_num), h2w]
    unfold wordVal wordAbs; norm_num
  have hm0 : 0 < val M := by linarith only [hm1]
  have hz1 : 1 ≤ 2 / val M := by rw [le_div_iff₀ hm0]; linarith only [hm2]
  have hz2 : 2 / val M ≤ 2 := by rw [div_le_iff₀ hm0]; linarith only [hm1]
  have habs : |val (d64 0x4000000000000000) / val M| ≤ 2 ^ 64 := by
    rw [v2, abs_of_nonneg (by linarith only [hz1])]
    exact hz2.trans (by norm_num)
  obtain ⟨fq, vq⟩ := div_ok f2 hMf hm0.ne' habs
  rw [v2] at vq
  have eq0 : cnQ0 X = d64 0x4000000000000000 / M := rfl
  rw [eq0]
  set q := d64 0x4000000000000000 / M with hq
  have hg1 : OnGrid (1 : ℝ) := by
    simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
  have hg2 : OnGrid (2 : ℝ) := by
    simpa using onGrid_of_int 2 0 (by norm_num) (by norm_num)
  have q1 : 1 ≤ val q := by
    rw [vq]; have := Model.roundAt_mono fmt hz1; rwa [roundAt_of_onGrid hg1] at this
  have q2 : val q ≤ 2 := by
    rw [vq]; have := Model.roundAt_mono fmt hz2; rwa [roundAt_of_onGrid hg2] at this
  have hqs : ExecFloat.Binary.toNatBits q < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign q fq).2.1 (not_lt.1 hc)
    linarith only [this, q1]
  have vw := val_eq_wordVal fq hqs
  have w1 : wordVal 0x3ff0000000000000 = 1 := by unfold wordVal wordAbs; norm_num
  have w2 : wordVal 0x4000000000000000 = 2 := by unfold wordVal wordAbs; norm_num
  have lo : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits q := by
    by_contra hc
    have := wordVal_lt (not_le.1 hc)
    rw [w1, ← vw] at this
    linarith only [this, q1]
  have hi : ExecFloat.Binary.toNatBits q ≤ 0x4000000000000000 := by
    by_contra hc
    have := wordVal_lt (not_le.1 hc)
    rw [w2, ← vw] at this
    linarith only [this, q2]
  have hqa : val q = wordAbs (ExecFloat.Binary.toNatBits q) := by
    rw [vw, wordVal, ite_eq_right (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  have e : ((2 ^ 52 + ExecFloat.Binary.toNatBits q % 2 ^ 52 : ℕ) : ℝ) *
      2 ^ ((ExecFloat.Binary.toNatBits q / 2 ^ 52 : ℕ) : ℤ) / 2 ^ (1075 : ℤ) = val q := by
    rw [hqa, wordAbs, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), mul_div_assoc]
  have eD : val q * ((cnMx (ExecFloat.Binary.toNatBits X) * 2 ^ 11 : ℕ) : ℝ) / 2 ^ 64 =
      val q * val M / 2 := by
    rw [hmx, hMv]; push_cast; ring
  rw [e, eD]
  have herr : |val q - 2 / val M| ≤ 1 / 2 ^ 53 * (2 / val M) + 1 / 2 ^ 1000 := by
    have h := roundAt_err (2 / val M)
    rw [← vq, abs_of_nonneg (by linarith only [hz1] : (0 : ℝ) ≤ 2 / val M), u_eq] at h
    have hη := η_le
    have h9 : (1 : ℝ) / 9007199254740992 = 1 / 2 ^ 53 := by norm_num
    rw [h9] at h
    linarith only [h, hη]
  have hid : val q * val M / 2 - 1 = (val q - 2 / val M) * (val M / 2) := by
    field_simp
  rw [hid, abs_mul, abs_of_pos (by linarith only [hm0] : 0 < val M / 2)]
  have hb : 1 / 2 ^ 53 * (2 / val M) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 51 := by
    have : 1 / 2 ^ 53 * (2 / val M) ≤ 1 / 2 ^ 53 * 2 :=
      mul_le_mul_of_nonneg_left hz2 (by positivity)
    have h2 : (1 : ℝ) / 2 ^ 53 * 2 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 51 := by norm_num
    linarith only [this, h2]
  have h1' : val M / 2 ≤ 1 := by linarith only [hm2]
  calc |val q - 2 / val M| * (val M / 2) ≤ |val q - 2 / val M| * 1 :=
        mul_le_mul_of_nonneg_left h1' (abs_nonneg _)
    _ ≤ 1 / 2 ^ 51 := by rw [mul_one]; exact herr.trans hb

/-! ## The grid around a word -/

/-- The word `v` below `0x7ff0…` of a positive number as `eb·2^52 + P`, with the 54-bit grid of
its cell: `g54 (2v + j) = (2P + j)·2^(eb - 1075)`, `j ≤ 2`. -/
theorem cell_repr {v : ℕ} (hv : v < 0x7ff0000000000000) :
    ∃ P eb : ℕ, P < 2 ^ 53 ∧ eb ≤ 2045 ∧ (2 ^ 52 ≤ P ∨ eb = 0) ∧ v = eb * 2 ^ 52 + P ∧
      ∀ j ≤ 2, g54 (2 * v + j) = ((2 * P + j : ℕ) : ℝ) * (2 : ℝ) ^ ((eb : ℤ) - 1075) := by
  obtain ⟨eb, heb⟩ : ∃ eb, eb = v / 2 ^ 52 - 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = v - eb * 2 ^ 52 := ⟨_, rfl⟩
  have h1 : v = eb * 2 ^ 52 + P := by omega
  have h2 : P < 2 ^ 53 := by omega
  have h3 : 2 ^ 52 ≤ P ∨ eb = 0 := by omega
  have h4 : eb ≤ 2045 := by omega
  refine ⟨P, eb, h2, h4, h3, h1, fun j hj => ?_⟩
  have en : 2 * v + j = eb * 2 ^ 53 + (2 * P + j) := by omega
  have hm : 2 * P + j ≤ 2 ^ 54 := by omega
  unfold g54
  rw [en]
  split_ifs with h
  · have e0 : eb = 0 := by omega
    subst e0
    simp
  · rcases lt_trichotomy (2 * P + j) (2 ^ 54) with hc | hc | hc
    · have hge : 2 ^ 53 ≤ 2 * P + j := by
        rcases h3 with h3 | h3
        · omega
        · subst h3; omega
      have d : (eb * 2 ^ 53 + (2 * P + j)) / 2 ^ 53 = eb + 1 := by omega
      have m : 2 ^ 53 + (eb * 2 ^ 53 + (2 * P + j)) % 2 ^ 53 = 2 * P + j := by omega
      rw [d, m, show (((eb + 1 : ℕ) : ℤ) - 1076) = (eb : ℤ) - 1075 by push_cast; ring]
    · have d : (eb * 2 ^ 53 + (2 * P + j)) / 2 ^ 53 = eb + 2 := by omega
      have m : 2 ^ 53 + (eb * 2 ^ 53 + (2 * P + j)) % 2 ^ 53 = 2 ^ 53 := by omega
      rw [d, m, hc, show (((eb + 2 : ℕ) : ℤ) - 1076) = ((eb : ℤ) - 1075) + 1 by push_cast; ring,
        zpow_add_one₀ (by norm_num)]
      push_cast; ring
    · omega

/-- `g54 (2w) = wordVal w`, up to the word of `+∞`. -/
theorem g54_two {w : ℕ} : g54 (2 * w) = wordVal w := by
  unfold g54 wordVal
  by_cases h : w < 2 ^ 52
  · rw [ite_eq_left (show 2 * w < 2 ^ 53 by omega), ite_eq_left h,
      show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    push_cast; ring
  · have d : 2 * w / 2 ^ 53 = w / 2 ^ 52 := by omega
    have m : 2 ^ 53 + 2 * w % 2 ^ 53 = 2 * (2 ^ 52 + w % 2 ^ 52) := by omega
    rw [ite_eq_right (show ¬ 2 * w < 2 ^ 53 by omega), ite_eq_right h, d, m]
    unfold wordAbs
    rw [show (((w / 2 ^ 52 : ℕ) : ℤ) - 1075) = (((w / 2 ^ 52 : ℕ) : ℤ) - 1076) + 1 by ring,
      zpow_add_one₀ (by norm_num), Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- The word of `+∞` is `2^1024` on the grid. -/
theorem wordVal_inf : wordVal 0x7ff0000000000000 = (2 : ℝ) ^ (1024 : ℤ) := by
  unfold wordVal wordAbs
  norm_num

/-- A word below `0x7ff0…` is its grid value. -/
theorem val_nat_word {w : ℕ} (hw : w < 0x7ff0000000000000) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w : Binary64) = wordVal w := by
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w :=
    toNatBits_ofNatBits64 w (by omega)
  have f : Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) :=
    fin_of_magword (by rw [hb, Nat.mod_eq_of_lt (by omega)]; exact hw)
  exact ⟨f, by rw [val_eq_wordVal f (by rw [hb]; omega), hb]⟩

/-! ## The midpoint of the exact check -/

theorem peMW_toNat {w : BitVec 64} (hw : w.toNat < 2 ^ 63) :
    (peMW w).toNat = w.toNat % 2 ^ 52 + (if w.toNat / 2 ^ 52 = 0 then 0 else 2 ^ 52) := by
  have hf : w.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have hs : (w >>> 52).toNat = w.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have ha : (w &&& 0xfffffffffffff#64).toNat = w.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  unfold peMW
  rw [BitVec.toNat_or, ha, hs]
  by_cases h : w.toNat / 2 ^ 52 = 0
  · rw [ite_eq_left h, ite_eq_left (decide_eq_true (by omega : w.toNat / 2 ^ 52 < 1))]
    rw [show (0#64).toNat = 0 from rfl, Nat.or_zero, Nat.add_zero]
  · rw [ite_eq_right h, ite_eq_right (by simp; omega)]
    rw [show (0x10000000000000#64).toNat = 2 ^ 52 * 1 from rfl, Nat.lor_comm,
      ← Nat.two_pow_add_eq_or_of_lt hf]
    omega

theorem beW_toNat (w : BitVec 64) : (beW w).toNat = max (w.toNat / 2 ^ 52) 1 := by
  have hs : (w >>> 52).toNat = w.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold beW
  split_ifs with h
  · rw [decide_eq_true_iff, hs] at h
    rw [show (1#64).toNat = 1 from rfl]; omega
  · rw [decide_eq_true_iff, hs] at h
    rw [hs]; omega

theorem wordVal_pe {w : ℕ} (hw : w ≤ 0x7ff0000000000000) :
    wordVal w = ((w % 2 ^ 52 + (if w / 2 ^ 52 = 0 then 0 else 2 ^ 52) : ℕ) : ℝ) *
      (2 : ℝ) ^ (((max (w / 2 ^ 52) 1 : ℕ) : ℤ) - 1075) := by
  unfold wordVal wordAbs
  by_cases h : w < 2 ^ 52
  · have e : w / 2 ^ 52 = 0 := by omega
    rw [ite_eq_left h, ite_eq_left e, e, Nat.add_zero, Nat.mod_eq_of_lt h,
      show (((max 0 1 : ℕ) : ℤ) - 1075) = -1074 by norm_num]
  · have e : w / 2 ^ 52 ≠ 0 := by omega
    rw [ite_eq_right h, ite_eq_right e, show max (w / 2 ^ 52) 1 = w / 2 ^ 52 by omega,
      Nat.add_comm (w % 2 ^ 52)]

/-- **The midpoint of the exact check**, below the word `u`: its integer significand and
exponent are in `powEqIR`'s range, and its value is the mean of the words `u - 1` and `u`. -/
theorem mid_spec {u : BitVec 64} (h1 : 1 ≤ u.toNat) (h2 : u.toNat ≤ 0x7ff0000000000000) :
    0 < (midMW u).toNat ∧ (midMW u).toNat < 2 ^ 55 ∧ 2096 ≤ (midEW u).toNat ∧
      (midEW u).toNat ≤ 6096 ∧
      ((midMW u).toNat : ℝ) * (2 : ℝ) ^ (((midEW u).toNat : ℤ) - 4096) =
        (wordVal (u.toNat - 1) + wordVal u.toNat) / 2 := by
  have hv : (u - 1#64).toNat = u.toNat - 1 := by
    have := u.isLt
    rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
  have hu63 : u.toNat < 2 ^ 63 := by omega
  have hv63 : (u - 1#64).toNat < 2 ^ 63 := by omega
  set a := u.toNat with ha
  set ea := max (a / 2 ^ 52) 1 with hea
  set eb := max ((a - 1) / 2 ^ 52) 1 with heb
  set Ma := a % 2 ^ 52 + (if a / 2 ^ 52 = 0 then 0 else 2 ^ 52) with hMa
  set Mb := (a - 1) % 2 ^ 52 + (if (a - 1) / 2 ^ 52 = 0 then 0 else 2 ^ 52) with hMb
  have hbu : (beW u).toNat = ea := by rw [beW_toNat]
  have hbv : (beW (u - 1#64)).toNat = eb := by rw [beW_toNat, hv]
  have hpu : (peMW u).toNat = Ma := by rw [peMW_toNat hu63]
  have hpv : (peMW (u - 1#64)).toNat = Mb := by rw [peMW_toNat hv63, hv]
  have hbound : eb ≤ ea ∧ ea ≤ eb + 1 ∧ ea ≤ 2047 ∧ 1 ≤ eb ∧ (ea = eb + 1 → Ma = 2 ^ 52) ∧
      Ma < 2 ^ 53 ∧ Mb < 2 ^ 53 ∧ 0 < Ma := by
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · intro h
      rw [hMa, ite_eq_right (by omega)]; omega
    · rw [hMa]; split_ifs <;> omega
    · rw [hMb]; split_ifs <;> omega
    · rw [hMa]; split_ifs <;> omega
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hbound
  have hd : (beW u - beW (u - 1#64)).toNat = ea - eb := by
    rw [BitVec.toNat_sub, hbu, hbv]; omega
  have hsh : Ma * 2 ^ (ea - eb) ≤ 2 ^ 53 := by
    rcases Nat.eq_or_lt_of_le b1 with h | h
    · rw [show ea - eb = 0 by omega, pow_zero, mul_one]; omega
    · rw [show ea - eb = 1 by omega, b5 (by omega)]; norm_num
  have hM : (midMW u).toNat = Mb + Ma * 2 ^ (ea - eb) := by
    unfold midMW
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hd, hpu, hpv, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : ea - eb < 64),
      Nat.mod_eq_of_lt (by omega : Ma * 2 ^ (ea - eb) < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hE : (midEW u).toNat = eb + 3020 := by
    unfold midEW
    rw [BitVec.toNat_add, hbv, show (3020#64).toNat = 3020 from rfl]; omega
  refine ⟨?_, by omega, by omega, by omega, ?_⟩
  · have : 0 < Ma * 2 ^ (ea - eb) := Nat.mul_pos b8 (by positivity)
    omega
  have va := wordVal_pe (w := a) h2
  have vb := wordVal_pe (w := a - 1) (by omega)
  rw [← hea, ← hMa] at va
  rw [← heb, ← hMb] at vb
  have e1 : (((midEW u).toNat : ℤ) - 4096) = ((eb : ℤ) - 1075) - 1 := by
    rw [hE]; push_cast; ring
  have e2 : (2 : ℝ) ^ ((ea : ℤ) - 1075) = 2 ^ ((eb : ℤ) - 1075) * 2 ^ (ea - eb) := by
    rw [show ((ea : ℤ) - 1075) = ((eb : ℤ) - 1075) + ((ea - eb : ℕ) : ℤ) by omega,
      zpow_add₀ (by norm_num), zpow_natCast]
  rw [va, vb, e2, e1, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, hM]
  push_cast; ring

/-- The exact check on the midpoint below `u`, for a positive `B`. -/
theorem cnEqMid_iff (pool : ℕ → Binary32) {B : Binary64} (hB : Fin64 B) (hpos : 0 < val B)
    {n u : BitVec 64} (hn : n ≠ 0) (h1 : 1 ≤ u.toNat) (h2 : u.toNat ≤ 0x7ff0000000000000) :
    cnEqMid pool (powEqIR _) (word64 B) n u = true ↔
      val B ^ n.toInt = (wordVal (u.toNat - 1) + wordVal u.toNat) / 2 := by
  obtain ⟨m0, m1, e0, e1, hval⟩ := mid_spec h1 h2
  have hw : (word64 B).toNat = ExecFloat.Binary.toNatBits B := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 B)]
  have hs : ExecFloat.Binary.toNatBits B < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign B hB).2.1 (not_lt.1 hc)
    linarith only [this, hpos]
  have hz : ExecFloat.Binary.toNatBits B ≠ 0 := by
    intro e
    have := (val_word_sign B hB).2.2.2 (by omega)
    linarith only [this, hpos]
  have hn' : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hev := powEqIR_eval (Γ := [.u64, .u64, .u64, .u64]) pool
    (.cons (word64 B) (.cons n (.cons (midMW u) (.cons (midEW u) .nil))))
    (Lin.word_cons_zero _ _) (by rw [Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [hw]; exact hs) (by rw [hw]; exact hz) m0 m1 e0 e1
  unfold cnEqMid
  rw [hev, hw, ← hval]
  rw [decide_eq_true_iff]
  have := powEqM_spec hB hpos hn' m0 m1 (((midEW u).toNat : ℤ) - 4096)
  rw [← this]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-! ## Rounding next to a midpoint -/

/-- `(1 + x)^n` just above the midpoint below the word `u` rounds to `u`. -/
theorem rn_up {u : ℕ} {R : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 0x7ff0000000000000)
    (hlo : g54 (2 * (u - 1) + 1) < R) (hR : |R - g54 (2 * (u - 1) + 1)| < R / 2 ^ 248) :
    RN64 (ExecFloat.Binary.ofNatBits u) R := by
  obtain ⟨P, eb, hP, heb, hPe, hv, hg⟩ := cell_repr (v := u - 1) (by omega)
  set e : ℝ := (2 : ℝ) ^ ((eb : ℤ) - 1075) with he
  have he0 : 0 < e := zpow_pos (by norm_num) _
  have g1 := hg 1 (by norm_num)
  have g2 := hg 2 le_rfl
  rw [show 2 * (u - 1) + 2 = 2 * u by omega] at g2
  set G := g54 (2 * (u - 1) + 1) with hG
  have hG0 : 0 < G := by rw [g1]; positivity
  have hsep : g54 (2 * u) - G = e := by rw [g2, g1]; push_cast; ring
  have hGe : G / 2 ^ 54 ≤ e := by
    have hc : ((2 * P + 1 : ℕ) : ℝ) ≤ 2 ^ 54 := by
      exact_mod_cast (show 2 * P + 1 ≤ 2 ^ 54 by omega)
    rw [div_le_iff₀ (by positivity), g1, mul_comm e]
    exact mul_le_mul_of_nonneg_right hc he0.le
  have hup : R < g54 (2 * u) := cn_side_cell hG0 hR (by linarith only [hsep, he0])
    (by rw [ge_iff_le, hsep]; exact hGe) hlo
  have hR0 : 0 < R := hG0.trans hlo
  by_cases hu : u = 0x7ff0000000000000
  · have hovf : ovf64 ≤ R := by
      have : G = ovf64 := by
        have hP2 : P = 2 ^ 53 - 1 := by omega
        have he2 : eb = 2045 := by omega
        rw [g1, he, hP2, he2, ovf64_def]; norm_num
      linarith only [this, hlo]
    rw [hu]; exact rn64_inf hovf
  have hlt : u < 0x7ff0000000000000 := by omega
  obtain ⟨fu, vu⟩ := val_nat_word hlt
  have hcell : Model.roundAt fmt R = g54 (2 * u) := by
    have h := roundAt_cell .nearest (2 * (u - 1) + 1) (z := R) (hG ▸ hlo)
      (by rw [show 2 * (u - 1) + 1 + 1 = 2 * u by omega]; exact hup)
    rwa [show cellSel .nearest (2 * (u - 1) + 1) = 2 * u by
      show 2 * (u - 1) + 1 + (2 * (u - 1) + 1) % 2 = 2 * u; omega] at h
  have hov : R < ovf64 := by
    have h3 : wordVal u ≤ wordVal 0x7fefffffffffffff := by
      rcases Nat.eq_or_lt_of_le (show u ≤ 0x7fefffffffffffff by omega) with h | h
      · rw [h]
      · exact (wordVal_lt h).le
    have h4 : wordVal 0x7fefffffffffffff < ovf64 := by
      rw [ovf64_def]; unfold wordVal wordAbs; norm_num
    rw [g54_two] at hup
    linarith only [hup, h3, h4]
  exact rn64_fin hR0.le hov fu (by rw [vu, hcell, g54_two])

/-- `(1 + x)^n` just below the midpoint below the word `u` rounds to `u - 1`. -/
theorem rn_down {u : ℕ} {R : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 0x7ff0000000000000)
    (hhi : R < g54 (2 * (u - 1) + 1)) (hR : |R - g54 (2 * (u - 1) + 1)| < R / 2 ^ 248) :
    RN64 (ExecFloat.Binary.ofNatBits (u - 1)) R := by
  obtain ⟨P, eb, hP, heb, hPe, hv, hg⟩ := cell_repr (v := u - 1) (by omega)
  set e : ℝ := (2 : ℝ) ^ ((eb : ℤ) - 1075) with he
  have he0 : 0 < e := zpow_pos (by norm_num) _
  have g0 := hg 0 (by norm_num)
  have g1 := hg 1 (by norm_num)
  rw [Nat.add_zero, Nat.add_zero] at g0
  set G := g54 (2 * (u - 1) + 1) with hG
  have hG0 : 0 < G := by rw [g1]; positivity
  have hsep : G - g54 (2 * (u - 1)) = e := by rw [g1, g0]; push_cast; ring
  have hGe : G / 2 ^ 54 ≤ e := by
    have hc : ((2 * P + 1 : ℕ) : ℝ) ≤ 2 ^ 54 := by
      exact_mod_cast (show 2 * P + 1 ≤ 2 ^ 54 by omega)
    rw [div_le_iff₀ (by positivity), g1, mul_comm e]
    exact mul_le_mul_of_nonneg_right hc he0.le
  have hR0 : 0 < R := by
    by_contra hc
    have hc' := not_lt.1 hc
    have : R / 2 ^ 248 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc' (by positivity)
    linarith only [this, hR, abs_nonneg (R - G)]
  have hlo : g54 (2 * (u - 1)) < R := by
    have h1' := (abs_lt.1 hR).1
    have h3 : R / 2 ^ 248 ≤ G / 2 ^ 248 := by
      exact div_le_div_of_nonneg_right hhi.le (by positivity)
    have h4 : G / 2 ^ 248 < G / 2 ^ 54 :=
      div_lt_div_of_pos_left hG0 (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))
    linarith only [h1', h3, h4, hsep, hGe]
  obtain ⟨fv, vv⟩ := val_nat_word (w := u - 1) (by omega)
  have hcell : Model.roundAt fmt R = g54 (2 * (u - 1)) := by
    have h := roundAt_cell .nearest (2 * (u - 1)) (z := R) hlo hhi
    rwa [show cellSel .nearest (2 * (u - 1)) = 2 * (u - 1) by
      show 2 * (u - 1) + 2 * (u - 1) % 2 = 2 * (u - 1); omega] at h
  have hov : R < ovf64 := by
    have h3 : G ≤ ovf64 := by
      have hc : ((2 * P + 1 : ℕ) : ℝ) ≤ 18014398509481983 := by
        exact_mod_cast (show 2 * P + 1 ≤ 18014398509481983 by omega)
      have hpw : e ≤ 2 ^ (970 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h4 := mul_le_mul hc hpw he0.le (by norm_num)
      rw [g1, ovf64_def]
      refine h4.trans (le_of_eq ?_)
      norm_num
    linarith only [hhi, h3]
  exact rn64_fin hR0.le hov fv (by rw [vv, hcell, g54_two])

/-- A midpoint rounds to the even word of its two. -/
theorem rn_tie {u : ℕ} (h1 : 1 ≤ u) (h2 : u ≤ 0x7ff0000000000000) :
    RN64 (ExecFloat.Binary.ofNatBits (if u % 2 = 0 then u else u - 1))
      (g54 (2 * (u - 1) + 1)) := by
  obtain ⟨P, eb, hP, heb, hPe, hv, hg⟩ := cell_repr (v := u - 1) (by omega)
  have e : (if u % 2 = 0 then u else u - 1) = eb * 2 ^ 52 + (P + P % 2) := by
    split_ifs <;> omega
  rw [e, hg 1 (by norm_num)]
  push_cast
  exact px_round hP heb hPe

/-- An odd number times a power of two, uniquely. -/
theorem odd_two_zpow_inj {a b : ℕ} (ha : Odd a) (hb : Odd b) {i j : ℤ}
    (h : (a : ℝ) * 2 ^ i = (b : ℝ) * 2 ^ j) : a = b := by
  have key : ∀ (c d : ℕ), Odd c → ∀ k : ℕ, c = d * 2 ^ k → c = d := by
    intro c d hc k e
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using e
    · have : Even c := by
        rw [e]; exact Even.mul_left ((Nat.even_pow' hk.ne').2 even_two) _
      exact absurd this (Nat.not_even_iff_odd.2 hc)
  rcases le_total i j with hij | hij
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = i + k := ⟨(j - i).toNat, by omega⟩
    rw [hk, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, ← mul_assoc,
      mul_right_comm] at h
    have h2 := mul_right_cancel₀ (zpow_ne_zero i two_ne_zero) h
    exact key a b ha k (by exact_mod_cast h2)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i = j + k := ⟨(i - j).toNat, by omega⟩
    rw [hk, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, ← mul_assoc,
      mul_right_comm] at h
    have h2 := mul_right_cancel₀ (zpow_ne_zero j two_ne_zero) h
    exact (key b a hb k (by exact_mod_cast h2.symm)).symm

/-! ## The inputs -/

/-- `|x| ≥ 2^-126` from the test of the tiny rule. -/
theorem big_of_word {x : Binary64} (hx : Fin64 x)
    (ht : ¬ (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126) :
    1 / 2 ^ 126 ≤ |val x| ∧ 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  rw [ax_toNatD] at ht
  have hw : wordAbs wTiny126 = 1 / 2 ^ 126 := by unfold wordAbs wTiny126; norm_num
  have k := word_cmp hx (c := wTiny126) (by unfold wTiny126; norm_num)
  rw [hw] at k
  refine ⟨?_, le_trans (by unfold wTiny126; norm_num) (not_lt.1 ht)⟩
  rcases Nat.lt_or_ge wTiny126 (ExecFloat.Binary.toNatBits x % 2 ^ 63) with c | c
  · exact (k.2.2 c).le
  · exact (k.2.1 (le_antisymm c (not_lt.1 ht))).ge

theorem small_of_word {x : Binary64} (hx : Fin64 x)
    (ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126) : |val x| < 1 / 2 ^ 126 := by
  rw [ax_toNatD] at ht
  have hw : wordAbs wTiny126 = 1 / 2 ^ 126 := by unfold wordAbs wTiny126; norm_num
  have k := (word_cmp hx (c := wTiny126) (by unfold wTiny126; norm_num)).1 ht
  rwa [hw] at k

/-- `X > 0` and `X + T = 1 + x` for `|x| ≥ 2^-126`. -/
theorem xt_spec {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (Mathri.Log1p.log1pT x).1 ∧ Fin64 (Mathri.Log1p.log1pT x).2 ∧
      val (Mathri.Log1p.log1pT x).1 + val (Mathri.Log1p.log1pT x).2 = 1 + val x ∧
      1 / 2 ^ 53 ≤ val (Mathri.Log1p.log1pT x).1 := by
  have hd := (cn_dom_iff x).1 ⟨hx, h1⟩
  have h2 := (Mathri.Log2p1.lp64_dom_of_word (x := x) (by omega) (word_fin hx)).2
  obtain ⟨a, b, c, d, -⟩ := Mathri.Log1p.log1pT_spec hx h2 hn
  exact ⟨a, b, c, d⟩

/-- The midpoint below the word `u` on the grid. -/
theorem g54_mid {u : ℕ} (h1 : 1 ≤ u) (h2 : u ≤ 0x7ff0000000000000) :
    g54 (2 * (u - 1) + 1) = (wordVal (u - 1) + wordVal u) / 2 := by
  obtain ⟨P, eb, -, -, -, -, hg⟩ := cell_repr (v := u - 1) (by omega)
  have g0 := hg 0 (by norm_num)
  have g1 := hg 1 (by norm_num)
  have g2 := hg 2 le_rfl
  rw [Nat.add_zero, Nat.add_zero, g54_two] at g0
  rw [show 2 * (u - 1) + 2 = 2 * u by omega, g54_two] at g2
  rw [g0, g1, g2]; push_cast; ring

/-- `RN(1 + x)` for a finite `x > -1`. -/
theorem one_add_spec {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) :
    Fin64 (d64 0x3ff0000000000000 + x) ∧
      val (d64 0x3ff0000000000000 + x) = Model.roundAt fmt (1 + val x) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have f1' : Fin64 (d64 0x3ff0000000000000) := f1
  have v1' : val (d64 0x3ff0000000000000) = 1 := v1
  obtain ⟨d, hd, hdv⟩ := add_dyadic f1' hx
  rw [v1'] at hdv
  set M : ℝ := (Model.posMaxFinite fmt).toReal with hM
  have hMv : M = 9007199254740991 * 2 ^ (971 : ℤ) := posMax_eq
  have hmax : Model.roundAt fmt (M + 1) = M := by
    have e0 : g54 (2 * 0x7fefffffffffffff) = M := by
      rw [g54_two, hMv]; unfold wordVal wordAbs; norm_num
    have e1 : g54 (2 * 0x7fefffffffffffff + 1) = M + 2 ^ (970 : ℤ) := by
      rw [g54_mid (u := 0x7ff0000000000000) (by norm_num) le_rfl, hMv, wordVal_inf]
      unfold wordVal wordAbs; norm_num
    have h := roundAt_cell .nearest (2 * 0x7fefffffffffffff) (z := M + 1)
      (by rw [e0]; linarith only []) (by
        rw [e1]
        have : (1 : ℝ) < 2 ^ (970 : ℤ) := one_lt_zpow₀ (by norm_num) (by norm_num)
        linarith only [this])
    rwa [show cellSel .nearest (2 * 0x7fefffffffffffff) = 2 * 0x7fefffffffffffff by rfl,
      e0] at h
  have hxM : val x ≤ M := (le_abs_self _).trans (abs_val_le_max hx)
  have hle : |Model.roundAt fmt d.toReal| ≤ M := by
    rw [hdv, abs_of_nonneg (roundAt_nonneg (by linarith only [h1]))]
    have := Model.roundAt_mono fmt (show 1 + val x ≤ M + 1 by linarith only [hxM])
    rwa [hmax] at this
  obtain ⟨h2, -⟩ := (Model.roundDyadic_spec fmt d).1 hle
  have hf : Fin64 (d64 0x3ff0000000000000 + x) := by
    unfold Fin64 ExecFloat.Binary.isFinite; rw [hd]; exact h2
  exact ⟨hf, by rw [add_val hf, v1']⟩

/-- A binary64 of magnitude at least `2^53` is an even integer. -/
theorem even_of_onGrid {v : ℝ} (hv : OnGrid v) (hb : (2 : ℝ) ^ 53 ≤ v) : ∃ z : ℤ, v = 2 * z := by
  obtain ⟨mv, ev, rfl, hmv, -⟩ := hv
  have hev : 1 ≤ ev := by
    by_contra hc'
    have p1 : (2 : ℝ) ^ ev ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have p2 : (mv : ℝ) < 2 ^ 53 := by
      have : mv < 2 ^ 53 := lt_of_le_of_lt (le_abs_self _) hmv
      exact_mod_cast this
    have p0 : (0 : ℝ) < 2 ^ ev := zpow_pos (by norm_num) _
    have p3 : (0 : ℝ) < mv := by
      have : (0 : ℝ) < (mv : ℝ) * 2 ^ ev := lt_of_lt_of_le (by norm_num) hb
      exact pos_of_mul_pos_left this p0.le
    have := mul_le_of_le_one_right p3.le p1
    linarith only [this, p2, hb]
  refine ⟨mv * 2 ^ (ev - 1).toNat, ?_⟩
  have q : (2 : ℝ) ^ ev = 2 * 2 ^ (ev - 1).toNat := by
    rw [← zpow_natCast, ← zpow_one_add₀ (by norm_num)]; congr 1; omega
  rw [q]; push_cast; ring

/-- Below `2^53`, `X = RN(1 + x)`. -/
theorem log1pT_round {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (hx52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hsm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000) :
    val (Mathri.Log1p.log1pT x).1 = Model.roundAt fmt (1 + val x) := by
  obtain ⟨fX, -, -, -⟩ := xt_spec hx h1 hx52
  obtain ⟨f1, v1⟩ := wOne64_spec
  revert fX
  unfold Mathri.Log1p.log1pT
  dsimp only
  rw [sp64_absW]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000
  · simp only [hs, hsm, ↓reduceIte]
    intro fX
    rw [add_val fX, v1]
  · simp only [hs, hsm, ↓reduceIte]
    intro fX
    rw [add_val fX, v1, add_comm]

/-- From `2^53` on, `X = x` and `T = 1`, and `x > 0`. -/
theorem log1pT_hi {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (hsm : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000) :
    (Mathri.Log1p.log1pT x).1 = x ∧ val (Mathri.Log1p.log1pT x).2 = 1 ∧ 2 ^ 53 ≤ val x := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have a : (2 : ℝ) ^ 53 ≤ |val x| := by
    have hw : wordAbs 0x4340000000000000 = 2 ^ 53 := by unfold wordAbs; norm_num
    have c := word_cmp hx (c := 0x4340000000000000) (by norm_num)
    rw [hw] at c
    rcases Nat.lt_or_ge 0x4340000000000000 (ExecFloat.Binary.toNatBits x % 2 ^ 63) with d | d
    · exact (c.2.2 d).le
    · exact (c.2.1 (le_antisymm d (not_lt.1 hsm))).ge
  have b : (2 : ℝ) ^ 53 ≤ val x := by
    rcases le_abs.1 a with a | a
    · exact a
    · have : (1 : ℝ) < 2 ^ 53 := by norm_num
      linarith only [a, h1, this]
  unfold Mathri.Log1p.log1pT
  dsimp only
  rw [sp64_absW]
  simp only [hsm, ↓reduceIte]
  exact ⟨trivial, v1, b⟩

/-- `1 + x` is below the word after `X` when `T > 0`, above the one before it when `T < 0`. -/
theorem log1pT_side {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (hx52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) {v : ℕ}
    (hv : ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1 = v)
    (hv0 : v < 0x7ff0000000000000) :
    (v + 1 = 0x7ff0000000000000 ∨ 1 + val x < wordVal (v + 1)) ∧
      (1 ≤ v → wordVal (v - 1) < 1 + val x) := by
  obtain ⟨fX, -, -, hX⟩ := xt_spec hx h1 hx52
  have hXpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by positivity) hX
  have hXs : ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1 < 2 ^ 63 := by omega
  have hXv : val (Mathri.Log1p.log1pT x).1 = wordVal v := by
    rw [val_eq_wordVal fX hXs, hv]
  have hgr : ∀ w, w < 0x7ff0000000000000 → OnGrid (wordVal w) := fun w hw => by
    obtain ⟨f, e⟩ := val_nat_word hw
    rw [← e]; exact onGrid_val f
  by_cases hsm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000
  · have hr := log1pT_round hx h1 hx52 hsm
    rw [hXv] at hr
    constructor
    · by_cases ht : v + 1 = 0x7ff0000000000000
      · exact Or.inl ht
      right
      by_contra hc
      have := Model.roundAt_mono fmt (not_lt.1 hc)
      rw [roundAt_of_onGrid (hgr _ (by omega)), ← hr] at this
      exact absurd this (not_le.2 (wordVal_lt (by omega)))
    · intro h1v
      by_contra hc
      have := Model.roundAt_mono fmt (not_lt.1 hc)
      rw [roundAt_of_onGrid (hgr _ (by omega)), ← hr] at this
      exact absurd this (not_le.2 (wordVal_lt (by omega)))
  · obtain ⟨e1, -, b⟩ := log1pT_hi hx h1 hsm
    have hxv : val x = wordVal v := by rw [← e1, hXv]
    constructor
    · by_cases ht : v + 1 = 0x7ff0000000000000
      · exact Or.inl ht
      right
      obtain ⟨z1, a1⟩ := even_of_onGrid (hgr v hv0) (by rw [← hxv]; exact b)
      have hlt := wordVal_lt (show v < v + 1 by omega)
      obtain ⟨z2, a2⟩ := even_of_onGrid (hgr (v + 1) (by omega))
        (by rw [hxv] at b; exact b.trans hlt.le)
      have hz : z1 < z2 := by
        have : (z1 : ℝ) < z2 := by linarith only [hlt, a1, a2]
        exact_mod_cast this
      have : (z1 : ℝ) + 1 ≤ z2 := by exact_mod_cast hz
      linarith only [this, a1, a2, hxv]
    · intro h1v
      have := wordVal_lt (show v - 1 < v by omega)
      linarith only [this, hxv]

/-- **The reduction's bound** of `gCnLog` on `X`. -/
theorem cn_log_pre {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hRn : D.Rn = DL.Rn) {x : Binary64}
    (hx : Fin64 x) (h1 : -1 < val x) (hx52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    (l64W ((l64AccRed (word64 (Mathri.Log1p.log1pT x).1).toNat).2.2 *
      D.Rn.getD (l64AccRed (word64 (Mathri.Log1p.log1pT x).1).toNat).2.1 0)).1 ≤ 2 ^ 120 := by
  obtain ⟨fX, -, -, hX⟩ := xt_spec hx h1 hx52
  have hXpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by positivity) hX
  set X := (Mathri.Log1p.log1pT x).1 with hXdef
  have hXs : ExecFloat.Binary.toNatBits X < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign X fX).2.1 (not_lt.1 hc)
    linarith only [this, hXpos]
  have hXn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits X := by
    by_contra hc
    have h3 := wordVal_lt (not_le.1 hc)
    have h4 : wordVal (2 ^ 52) = 1 / 2 ^ 1022 := by unfold wordVal wordAbs; norm_num
    rw [h4, ← val_eq_wordVal fX hXs] at h3
    have h5 : (1 : ℝ) / 2 ^ 1022 ≤ 1 / 2 ^ 53 := by norm_num
    linarith only [h3, h5, hX]
  have hw : (word64 X).toNat = ExecFloat.Binary.toNatBits X := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 X)]
  have hAcc : l64AccW X = (word64 X).toNat := by
    unfold l64AccW l64Pre
    rw [ite_eq_right (by rw [hw]; exact not_lt.2 (by
      rw [show Mathri.Log2.wMinN.toNat = 2 ^ 52 from rfl]; exact hXn))]
    dsimp only
    rw [BitVec.or_zero]
  have := (l64AccLin_pre hI hDL fX hXpos).1
  rw [hAcc, ← hRn] at this
  exact this

/-- Where `R` is just above the word `v`, it is below the next one. -/
theorem near_up {v : ℕ} (hv : v < 0x7ff0000000000000) {R : ℝ} (hlo : wordVal v < R)
    (hR : R - wordVal v < R / 2 ^ 248) : v + 1 = 0x7ff0000000000000 ∨ R < wordVal (v + 1) := by
  refine Or.inr ?_
  obtain ⟨P, eb, hP, -, -, -, hg⟩ := cell_repr (v := v) hv
  have g0 := hg 0 (by norm_num)
  have g2 := hg 2 le_rfl
  rw [Nat.add_zero, Nat.add_zero, g54_two] at g0
  rw [show 2 * v + 2 = 2 * (v + 1) by ring, g54_two] at g2
  set e : ℝ := (2 : ℝ) ^ ((eb : ℤ) - 1075) with he
  have he0 : 0 < e := zpow_pos (by norm_num) _
  have hb : wordVal v ≤ 18014398509481984 * e := by
    rw [g0]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 2 * P ≤ 18014398509481984 by omega)) he0.le
  have h2 : wordVal (v + 1) = wordVal v + 2 * e := by rw [g0, g2]; push_cast; ring
  have h3 : R / 2 ^ 248 ≤ R / 2 ^ 55 * (1 / 2) := by
    have h0 : 0 ≤ R := by
      have : (0 : ℝ) ≤ wordVal v := by rw [g0]; positivity
      linarith only [this, hlo]
    rw [div_mul_eq_mul_div, mul_one_div, div_div]
    exact div_le_div_of_nonneg_left h0 (by positivity) (by norm_num)
  have h4 : (R : ℝ) / 2 ^ 55 * (1 / 2) = R / 72057594037927936 := by ring
  linarith only [hR, h3, h4, hb, h2, he0, hlo]

/-- Where `R` is just below the word `v`, it is above the one before. -/
theorem near_dn {v : ℕ} (hv0 : 1 ≤ v) (hv : v ≤ 0x7ff0000000000000) {R : ℝ} (hhi : R < wordVal v)
    (hR : wordVal v - R < R / 2 ^ 248) : wordVal (v - 1) < R := by
  obtain ⟨P, eb, hP, -, -, -, hg⟩ := cell_repr (v := v - 1) (by omega)
  have g0 := hg 0 (by norm_num)
  have g2 := hg 2 le_rfl
  rw [Nat.add_zero, Nat.add_zero, g54_two] at g0
  rw [show 2 * (v - 1) + 2 = 2 * v by omega, g54_two] at g2
  set e : ℝ := (2 : ℝ) ^ ((eb : ℤ) - 1075) with he
  have he0 : 0 < e := zpow_pos (by norm_num) _
  have hb : wordVal v ≤ 18014398509481984 * e := by
    rw [g2]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 2 * P + 2 ≤ 18014398509481984 by omega)) he0.le
  have h2 : wordVal v = wordVal (v - 1) + 2 * e := by rw [g0, g2]; push_cast; ring
  have h0 : 0 ≤ R := by
    by_contra hc
    have : R / 2 ^ 248 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 hc))
      (by positivity)
    linarith only [this, hR, hhi]
  have h3 : R / 2 ^ 248 ≤ R / 72057594037927936 :=
    div_le_div_of_nonneg_left h0 (by positivity) (by norm_num)
  linarith only [hR, h3, hb, h2, he0, hhi]

/-- `(1 + x)^n` is a midpoint only where `1 + x` is a binary64, for `n ∈ {-2, -1, 2}`. -/
theorem cn_exact_T0 {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (hx52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) {n : ℤ}
    (hn : n = -1 ∨ n = 2 ∨ n = -2) {P : ℕ} (hP : P < 2 ^ 53) {f : ℤ}
    (h : (1 + val x) ^ n = ((2 * P + 1 : ℕ) : ℝ) * 2 ^ f) :
    val (Mathri.Log1p.log1pT x).2 = 0 := by
  have hx1 : 0 < 1 + val x := by linarith only [h1]
  obtain ⟨mx, ex, hv, hmx, hex⟩ := onGrid_val hx
  -- `1 + x = N·2^-1074`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 + val x = (N : ℝ) * 2 ^ (-1074 : ℤ) := by
    set z : ℤ := 2 ^ 1074 + mx * 2 ^ (ex + 1074).toNat with hz
    have e : 1 + val x = (z : ℝ) * 2 ^ (-1074 : ℤ) := by
      have a : (2 : ℝ) ^ ex = 2 ^ (ex + 1074).toNat * 2 ^ (-1074 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
      have b : (2 : ℝ) ^ (1074 : ℕ) * 2 ^ (-1074 : ℤ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      rw [hz]; push_cast; rw [hv, a]
      linear_combination (-1 : ℝ) * b
    have z0 : 0 ≤ z := by
      have : (0 : ℝ) < (z : ℝ) * 2 ^ (-1074 : ℤ) := e ▸ hx1
      have := pos_of_mul_pos_left this (zpow_pos (by norm_num) _).le
      exact_mod_cast this.le
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le z0
    exact ⟨N, by rw [e, hN, Int.cast_natCast]⟩
  have hN0 : N ≠ 0 := by
    intro e; rw [e] at hN; simp at hN; linarith only [hN, hx1]
  obtain ⟨j, m, hm, hNm⟩ := Nat.exists_eq_two_pow_mul_odd hN0
  set k : ℤ := (j : ℤ) - 1074 with hk
  have hy : 1 + val x = (m : ℝ) * 2 ^ k := by
    rw [hN, hNm, hk, show (j : ℤ) - 1074 = (j : ℤ) + -1074 by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    push_cast; ring
  have hQ : Odd (2 * P + 1) := ⟨P, rfl⟩
  have hsq : ((m : ℝ) * 2 ^ k) ^ (2 : ℤ) = ((m ^ 2 : ℕ) : ℝ) * 2 ^ (k * 2) := by
    rw [mul_zpow, ← zpow_mul, zpow_two, Nat.cast_pow, pow_two]
  have hm53 : m < 2 ^ 53 := by
    rw [hy] at h
    rcases hn with rfl | rfl | rfl
    · have e : ((m * (2 * P + 1) : ℕ) : ℝ) * 2 ^ (k + f) = ((1 : ℕ) : ℝ) * 2 ^ (0 : ℤ) := by
        have m0 : (m : ℝ) * 2 ^ k ≠ 0 := by rw [← hy]; exact hx1.ne'
        rw [zpow_neg_one] at h
        have := mul_inv_cancel₀ m0
        rw [h] at this
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_mul, Nat.cast_one, zpow_zero]
        linear_combination this
      have := odd_two_zpow_inj (hm.mul hQ) odd_one e
      have := (mul_eq_one.1 this).1
      omega
    · rw [hsq] at h
      have := odd_two_zpow_inj hm.pow hQ h
      have h2 : m < 2 ^ 27 := by
        by_contra hc
        have := Nat.pow_le_pow_left (not_lt.1 hc) 2
        omega
      omega
    · have e : ((m ^ 2 * (2 * P + 1) : ℕ) : ℝ) * 2 ^ (k * 2 + f) = ((1 : ℕ) : ℝ) * 2 ^ (0 : ℤ) := by
        have m0 : (m : ℝ) * 2 ^ k ≠ 0 := by rw [← hy]; exact hx1.ne'
        rw [zpow_neg] at h
        have := mul_inv_cancel₀ (zpow_ne_zero 2 m0)
        rw [h, hsq] at this
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_mul, Nat.cast_one, zpow_zero]
        linear_combination this
      have := odd_two_zpow_inj (hm.pow.mul hQ) odd_one e
      have h2 := (mul_eq_one.1 this).1
      have h3 := Nat.pow_eq_one.1 h2
      omega
  have hg : OnGrid (1 + val x) := by
    have := onGrid_of_int (m : ℤ) k (by rw [Nat.abs_cast]; exact_mod_cast hm53) (by omega)
    rwa [Int.cast_natCast, ← hy] at this
  obtain ⟨fX, fT, hsum, -⟩ := xt_spec hx h1 hx52
  have hsm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000 := by
    by_contra hc
    have a : (2 : ℝ) ^ 53 ≤ |val x| := by
      have hw : wordAbs 0x4340000000000000 = 2 ^ 53 := by unfold wordAbs; norm_num
      have c := word_cmp hx (c := 0x4340000000000000) (by norm_num)
      rw [hw] at c
      rcases Nat.lt_or_ge 0x4340000000000000 (ExecFloat.Binary.toNatBits x % 2 ^ 63) with d | d
      · exact (c.2.2 d).le
      · exact (c.2.1 (le_antisymm d (not_lt.1 hc))).ge
    have b : (2 : ℝ) ^ 53 ≤ val x := by
      rcases le_abs.1 a with a | a
      · exact a
      · have : (1 : ℝ) < 2 ^ 53 := by norm_num
        linarith only [a, h1, this]
    obtain ⟨z1, e1⟩ := even_of_onGrid (onGrid_val hx) b
    obtain ⟨z2, e2⟩ := even_of_onGrid hg (by linarith only [b])
    have : (1 : ℤ) = 2 * z2 - 2 * z1 := by
      have : (1 : ℝ) = 2 * z2 - 2 * z1 := by linarith only [e1, e2]
      exact_mod_cast this
    omega
  have hXr := log1pT_round hx h1 hx52 hsm
  rw [roundAt_of_onGrid hg] at hXr
  linarith only [hsum, hXr]

end Mathri.Compoundn
