/-
The words of `cbrtf`'s reduction (`Mathri.Cbrt.F32.Fn`): `x` in binary64 has the word `w`, with the
exponent field `E ∈ [874, 1150]`, the fraction `F` (29 low zero bits) and
`|x| = (1 + F/2^52)·2^(E - 1023)` (`dec`); then, for `n = E - 573 = 3q + i`,

* `cbSig` is `1 + F/2^52` (`cbSig_spec`);
* `cbR` is `R[j]`, `j = ⌊F/2^45⌋` (`cbR_eq`);
* `cbScale` is `±G[128i + j]·2^(q - 150)`, the sign of `x` (`cbScale_spec`).
-/
module

public import Mathri.Cbrt.F32.Fn
public import Mathri.Cbrt.F32.Word
import Mathri.F64.Bits
import Mathri.F64.SignBit
import Mathri.F32.Grid
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- Disjoint bits: `f ||| k·2^n = f + k·2^n` for `f < 2^n`. -/
theorem or_add {f n : ℕ} (k : ℕ) (h : f < 2 ^ n) : f ||| k * 2 ^ n = f + k * 2 ^ n := by
  rw [Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
  ring

/-- **A normal word with a sign** `s ∈ {0, 2^63}`. -/
theorem ofWord_val {v s : ℕ} (hv : v < 2 ^ 63) (hE : 1 ≤ v / 2 ^ 52) (hE' : v / 2 ^ 52 ≤ 2046)
    (hs : s = 0 ∨ s = 2 ^ 63) :
    Fin64 (ExecFloat.Binary.ofNatBits (v + s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (v + s) : Binary64) = (if s = 0 then 1 else -1) * wordAbs v := by
  have hb := toNatBits_ofNatBits_lt (v + s) (by omega)
  have hf : Fin64 (ExecFloat.Binary.ofNatBits (v + s) : Binary64) := by
    unfold Fin64; rw [fin_iff_word64, hb]; omega
  refine ⟨hf, ?_⟩
  rw [val_word hf (by rw [hb]; omega), hb, show (v + s) % 2 ^ 63 = v by omega]
  rcases hs with rfl | rfl
  · rw [ite_eq_left (by omega), ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right (by norm_num)]

/-- A nonzero binary32 is at least `2^-149` in magnitude. -/
theorem abs_ge_149 {x : Binary32} (hx : Mathri.F32.Fin32 x) (h0 : Mathri.F32.val x ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |Mathri.F32.val x| := by
  obtain ⟨k, e, hk, -, he⟩ := Mathri.F32.onGrid_val hx
  rw [hk, abs_mul, abs_of_pos (two_zpow_pos e)]
  have hk0 : k ≠ 0 := by rintro rfl; apply h0; rw [hk]; simp
  have : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ = 1 * 2 ^ e := (one_mul _).symm
    _ ≤ |(k : ℝ)| * 2 ^ e := mul_le_mul_of_nonneg_right this (two_zpow_pos e).le

/-- **The word of `x` in binary64.** -/
theorem dec (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x) (h0 : Mathri.F32.val x ≠ 0) :
    ExecFloat.Binary.toNatBits (extM m x) < 2 ^ 64 ∧
    874 ≤ ExecFloat.Binary.toNatBits (extM m x) % 2 ^ 63 / 2 ^ 52 ∧
    ExecFloat.Binary.toNatBits (extM m x) % 2 ^ 63 / 2 ^ 52 ≤ 1150 ∧
    ExecFloat.Binary.toNatBits (extM m x) % 2 ^ 29 = 0 ∧
    Mathri.F32.val x = (if ExecFloat.Binary.toNatBits (extM m x) < 2 ^ 63 then 1 else -1) *
      wordAbs (ExecFloat.Binary.toNatBits (extM m x) % 2 ^ 63) := by
  obtain ⟨fd, vd⟩ := extM_spec m hx
  set w := ExecFloat.Binary.toNatBits (extM m x) with hwdef
  have hw : w < 2 ^ 64 := toNatBits_lt64 _
  have hlo := abs_ge_149 hx h0
  have h52 : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra h
    have := abs_val_lt_of_word (x := extM m x) (by omega)
    rw [vd] at this
    have : (2 : ℝ) ^ (-149 : ℤ) < 2 ^ (-1022 : ℤ) := lt_of_le_of_lt hlo this
    exact absurd this (not_lt.2 (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hv := val_word fd h52
  rw [vd, ← hwdef] at hv
  have habs : |Mathri.F32.val x| = wordAbs (w % 2 ^ 63) := by
    rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
  obtain ⟨hb1, hb2⟩ := wordAbs_bounds (w % 2 ^ 63)
  rw [← habs] at hb1 hb2
  have hE1 : 874 ≤ w % 2 ^ 63 / 2 ^ 52 := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (lt_of_le_of_lt hlo hb2)
    omega
  have hE2 : w % 2 ^ 63 / 2 ^ 52 ≤ 1150 := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
      (lt_of_le_of_lt hb1 (Mathri.F32.abs_val_lt x hx))
    omega
  refine ⟨hw, hE1, hE2, ?_, hv⟩
  -- the 29 low bits: `x` has 24 significant bits
  obtain ⟨k, hk⟩ := Mathri.F32.exists_int_of_le (Mathri.F32.onGrid_val hx) _ hb1
  set E := w % 2 ^ 63 / 2 ^ 52 with hEd
  have e1 : ((2 ^ 52 + w % 2 ^ 63 % 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) =
      ((k.natAbs : ℕ) : ℝ) * 2 ^ 29 * 2 ^ ((E : ℤ) - 1075) := by
    have h1 := habs
    rw [hk, abs_mul, abs_of_pos (two_zpow_pos _)] at h1
    unfold wordAbs at h1
    rw [← h1, Nat.cast_natAbs, Int.cast_abs, mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  have e2 := mul_right_cancel₀ (two_zpow_pos _).ne' e1
  have e3 : 2 ^ 52 + w % 2 ^ 63 % 2 ^ 52 = k.natAbs * 2 ^ 29 := by exact_mod_cast e2
  omega

/-- **The significand** `1 + F/2^52`. -/
theorem cbSig_spec {w : ℕ} (hw : w < 2 ^ 64) :
    Fin64 (cbSig (BitVec.ofNat 64 w)) ∧
      val (cbSig (BitVec.ofNat 64 w)) = ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) / 2 ^ 52 := by
  have hb : ((BitVec.ofNat 64 w &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64).toNat =
      w % 2 ^ 52 + 1023 * 2 ^ 52 + 0 := by
    rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl,
      or_add _ (Nat.mod_lt _ (by norm_num)), add_zero]
  unfold cbSig
  rw [hb]
  obtain ⟨f, v⟩ := ofWord_val (v := w % 2 ^ 52 + 1023 * 2 ^ 52) (s := 0) (by omega) (by omega)
    (by omega) (.inl rfl)
  refine ⟨f, ?_⟩
  rw [v, ite_eq_left rfl, one_mul]
  unfold wordAbs
  rw [show (w % 2 ^ 52 + 1023 * 2 ^ 52) % 2 ^ 52 = w % 2 ^ 52 by omega,
    show (w % 2 ^ 52 + 1023 * 2 ^ 52) / 2 ^ 52 = 1023 by omega]
  norm_num
  ring

/-- The index `j`. -/
theorem idxJ {w : ℕ} (hw : w < 2 ^ 64) :
    (((BitVec.ofNat 64 w) >>> 45) &&& 127#64).toNat = w % 2 ^ 52 / 2 ^ 45 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.shiftRight_eq_div_pow, show (127#64).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **`R[j]`.** -/
theorem cbR_eq {w : ℕ} (hw : w < 2 ^ 64) (hR : Data.R.length = 128) :
    cbR (BitVec.ofNat 64 w) =
      ExecFloat.Binary.ofNatBits (Data.R.getD (w % 2 ^ 52 / 2 ^ 45) 0).toNat := by
  unfold cbR
  rw [BitVec.toNat_setWidth, idxJ hw, hR]
  congr 4
  omega

/-- The scaled word of `G[128i + j]`. -/
theorem scale_val {gw q s : ℕ} (hg : gw / 2 ^ 52 = 1023) (hq1 : 100 ≤ q) (hq2 : q ≤ 192)
    (hs : s = 0 ∨ s = 2 ^ 63) :
    Fin64 (ExecFloat.Binary.ofNatBits (gw + q * 2 ^ 52 - 150 * 2 ^ 52 + s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (gw + q * 2 ^ 52 - 150 * 2 ^ 52 + s) : Binary64) =
        (if s = 0 then 1 else -1) * (wordAbs gw * 2 ^ ((q : ℤ) - 150)) := by
  obtain ⟨f, v⟩ := ofWord_val (v := gw + q * 2 ^ 52 - 150 * 2 ^ 52) (by omega) (by omega) (by omega) hs
  refine ⟨f, ?_⟩
  rw [v]
  congr 1
  unfold wordAbs
  rw [show (gw + q * 2 ^ 52 - 150 * 2 ^ 52) % 2 ^ 52 = gw % 2 ^ 52 by omega,
    show (gw + q * 2 ^ 52 - 150 * 2 ^ 52) / 2 ^ 52 = 873 + q by omega, hg, mul_assoc,
    ← zpow_add₀ (by norm_num)]
  congr 2
  push_cast; ring

/-- The value of `G[k]`. -/
theorem g_val {gw : ℕ} (hg : gw / 2 ^ 52 = 1023) :
    Fin64 (ExecFloat.Binary.ofNatBits gw : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits gw : Binary64) = wordAbs gw := by
  have := ofWord_val (v := gw) (s := 0) (by omega) (by omega) (by omega) (.inl rfl)
  rw [add_zero, ite_eq_left rfl, one_mul] at this
  exact this

/-- The sign bit of `w`. -/
theorem signW {w : ℕ} (hw : w < 2 ^ 64) :
    ((BitVec.ofNat 64 w) &&& 0x8000000000000000#64).toNat = if w < 2 ^ 63 then 0 else 2 ^ 63 := by
  by_cases hs : BitVec.ofNat 64 w < 0x8000000000000000#64
  · have h : w < 2 ^ 63 := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at hs; exact hs
    rw [and_sign_lt _ hs, ite_eq_left h]; rfl
  · have h : ¬ w < 2 ^ 63 := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at hs; exact hs
    rw [and_sign_ge _ hs, ite_eq_right h]; rfl

/-- `⌊n/3⌋` by a multiplication. -/
theorem div3 : ∀ d < 578, d * 21846 / 65536 = d / 3 := by decide +kernel

set_option maxRecDepth 8000 in
/-- **The scale word**: `G[128i + j]` with `q - 150` added to its exponent and the sign of `w`. -/
theorem cbScale_eq {w : ℕ} (hw : w < 2 ^ 64) (hE1 : 874 ≤ w % 2 ^ 63 / 2 ^ 52)
    (hE2 : w % 2 ^ 63 / 2 ^ 52 ≤ 1150) (hG : Data.G.length = 512)
    (hg : (Data.G.getD (128 * ((w % 2 ^ 63 / 2 ^ 52 - 573) % 3) + w % 2 ^ 52 / 2 ^ 45) 0).toNat
      / 2 ^ 52 = 1023) :
    cbScale (BitVec.ofNat 64 w) = ExecFloat.Binary.ofNatBits
      ((Data.G.getD (128 * ((w % 2 ^ 63 / 2 ^ 52 - 573) % 3) + w % 2 ^ 52 / 2 ^ 45) 0).toNat +
        (w % 2 ^ 63 / 2 ^ 52 - 573) / 3 * 2 ^ 52 - 150 * 2 ^ 52 + if w < 2 ^ 63 then 0 else 2 ^ 63) := by
  unfold cbScale
  simp only
  set wd := BitVec.ofNat 64 w with hwd
  have hwn : wd.toNat = w := by rw [hwd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  set E := w % 2 ^ 63 / 2 ^ 52 with hE
  have hEb : ((wd >>> 52) &&& 0x7ff#64).toNat = E := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hwn, Nat.shiftRight_eq_div_pow,
      show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hn : (((wd >>> 52) &&& 0x7ff#64) - 573#64).toNat = E - 573 := by
    rw [BitVec.toNat_sub, hEb, show (573#64).toNat = 573 from rfl]; omega
  generalize ((wd >>> 52) &&& 0x7ff#64) - 573#64 = nb at hn ⊢
  have hq : ((nb * 21846#64) >>> 16).toNat = (E - 573) / 3 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, hn, show (21846#64).toNat = 21846 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    exact div3 _ (by omega)
  generalize (nb * 21846#64) >>> 16 = qb at hq ⊢
  have hi : (nb - qb * 3#64).toNat = (E - 573) % 3 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, hn, hq, show (3#64).toNat = 3 from rfl]; omega
  generalize nb - qb * 3#64 = ib at hi ⊢
  have hidx : (((ib <<< 7) + ((wd >>> 45) &&& 127#64)).setWidth 32).toNat % Data.G.length =
      128 * ((E - 573) % 3) + w % 2 ^ 52 / 2 ^ 45 := by
    rw [hG, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, hi, idxJ hw,
      Nat.shiftLeft_eq]
    omega
  rw [hidx]
  congr 1
  set gw := (Data.G.getD (128 * ((E - 573) % 3) + w % 2 ^ 52 / 2 ^ 45) 0) with hgw
  have hgl := gw.isLt
  rw [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, hq,
    show (150#64).toNat = 150 from rfl, Nat.shiftLeft_eq, signW hw]
  have hsum : (gw.toNat + (2 ^ 64 - 150 + (E - 573) / 3) % 2 ^ 64 * 2 ^ 52 % 2 ^ 64) % 2 ^ 64 =
      gw.toNat + (E - 573) / 3 * 2 ^ 52 - 150 * 2 ^ 52 := by omega
  rw [hsum]
  split_ifs with hs
  · rw [Nat.or_zero, add_zero]
  · rw [Nat.or_two_pow_eq_add_of_lt (by omega)]

end Mathri.Cbrt.F32
