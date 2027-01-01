/-
The reduction of `Mathri.Atan.Row.ker`, on the words: for `2^-5 ≤ |x| < 4` the word of the binary64
of `x` (`word_ext`), the centre and `r = |x| - c`, which is exact (`red_spec`), and the row the
program reads (`tabAt_eq`).
-/
module

public import Mathri.Atan.F32.CR.Row.Check
import Mathri.F64.Bits
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F64.EFT
import Mathri.F32.Interval
import Mathri.Atan.F32.AtanKer
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Atan.Row

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The magnitude of the binary64 of a binary32 of the word `w` (normal). -/
def mag64 (w : ℕ) : ℕ := (w / 2 ^ 23 + 896) * 2 ^ 52 + w % 2 ^ 23 * 2 ^ 29

private theorem eq_word_of_val {a : Binary64} (fa : Fin64 a) {c : ℕ} (hc : 2 ^ 52 ≤ c)
    (hv : |val a| = wordAbs c) : ExecFloat.Binary.toNatBits a % 2 ^ 63 = c := by
  have h := word_cmp fa hc
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits a % 2 ^ 63) c with h1 | h1 | h1
  · exact absurd (h.1 h1) (by rw [hv]; exact lt_irrefl _)
  · exact h1
  · exact absurd (h.2.2 h1) (by rw [hv]; exact lt_irrefl _)

/-- The binary32 magnitude `w`. -/
noncomputable def abs32 (w : ℕ) : ℝ := ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((w / 2 ^ 23 : ℕ) : ℤ) - 150)

theorem mag64_val {w : ℕ} (h0 : 0 < w / 2 ^ 23) (h1 : w / 2 ^ 23 < 255) :
    Fin64 (ExecFloat.Binary.ofNatBits (mag64 w)) ∧
      val (ExecFloat.Binary.ofNatBits (mag64 w) : Binary64) = abs32 w := by
  have hF : w % 2 ^ 23 * 2 ^ 29 < 2 ^ 52 := by omega
  obtain ⟨f, v⟩ := val_ofNatBits_normal false (w / 2 ^ 23 + 896) (w % 2 ^ 23 * 2 ^ 29) (by omega)
    (by omega) hF
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add, one_mul] at f v
  refine ⟨f, ?_⟩
  unfold mag64 abs32
  rw [v, show (((w / 2 ^ 23 + 896 : ℕ) : ℤ) - 1075) = (((w / 2 ^ 23 : ℕ) : ℤ) - 150) - 29 by
    push_cast; ring, zpow_sub₀ two_ne_zero]
  push_cast
  field_simp
  ring

/-- **The word of the binary64 of `x`**: its magnitude, and its sign. -/
theorem word_ext {x : Binary32} (hx : F32.Fin32 x) {w : ℕ}
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = w) (h0 : 0 < w / 2 ^ 23) :
    |F32.val x| = abs32 w ∧ ExecFloat.Binary.toNatBits (extF x) % 2 ^ 63 = mag64 w ∧
      (ExecFloat.Binary.toNatBits (extF x) < 2 ^ 63 ↔ ExecFloat.Binary.toNatBits x < 2 ^ 31) := by
  obtain ⟨fe, ve⟩ := ext_spec hx
  have hfw := (F32.fin_iff_word x).1 hx
  have h32 := F32.bits32_lt x
  have h1 : w / 2 ^ 23 < 255 := by omega
  have e1 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = w / 2 ^ 23 := by omega
  have e2 : ExecFloat.Binary.toNatBits x % 2 ^ 23 = w % 2 ^ 23 := by omega
  have hv : |F32.val x| = abs32 w := by
    rw [Mathri.Atan.abs_of_word hx (by omega), e1, e2, abs32]
  obtain ⟨fm, vm⟩ := mag64_val h0 h1
  have hm : 2 ^ 52 ≤ mag64 w := by unfold mag64; omega
  have hm2 : mag64 w < 2 ^ 63 := by unfold mag64; omega
  have hmw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (mag64 w) : Binary64) = mag64 w :=
    toNatBits_ofNatBits64 _ (by omega)
  have hc := val_word fm (by rw [hmw]; omega)
  rw [hmw, ite_eq_left hm2, one_mul, Nat.mod_eq_of_lt hm2, vm] at hc
  have hmag := eq_word_of_val fe hm (by rw [ve, hv, hc])
  refine ⟨hv, hmag, ?_⟩
  have hs := sign_word fe (by rw [hmag]; exact hm)
  have ht := F32.val_word_sign x hx
  rw [ve] at hs
  constructor
  · intro h; by_contra hn
    have := hs.1 h; have h2 := ht.2.1 (by omega); linarith only [this, h2]
  · intro h; by_contra hn
    have := hs.2 (by omega); have h2 := ht.1 h; linarith only [this, h2]

private theorem and_high (n : ℕ) : n &&& 0x7fff000000000000 = n % 2 ^ 63 / 2 ^ 48 * 2 ^ 48 := by
  have h1 : (0x7fff000000000000 : ℕ) = (2 ^ 15 - 1) <<< 48 := by norm_num
  have h2 : n &&& (2 ^ 15 - 1) <<< 48 = ((n >>> 48) &&& (2 ^ 15 - 1)) <<< 48 := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hj : 48 ≤ j
    · simp [hj]
    · simp [hj]
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

private theorem centre_word (W : BitVec 64) :
    ((W &&& 0x7fff000000000000#64) ||| 0x0000800000000000#64).toNat =
      W.toNat % 2 ^ 63 / 2 ^ 48 * 2 ^ 48 + 2 ^ 47 := by
  rw [BitVec.toNat_or, BitVec.toNat_and]
  change (W.toNat &&& 0x7fff000000000000) ||| 2 ^ 47 = _
  rw [and_high, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt (by norm_num)]

theorem magn_word (W : BitVec 64) :
    (W &&& 0x7fffffffffffffff#64).toNat = W.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 63

/-- The cell of the word `w`. -/
def cellOf (w : ℕ) : ℕ := w / 2 ^ 19 - 1952

/-- **The reduction**: `r = |x| - c` is exact. -/
theorem red_spec (m : Mode) {w : ℕ} (hw0 : 0x3d000000 ≤ w) (hw1 : w < 0x40800000) {W : BitVec 64}
    (hW : W.toNat % 2 ^ 63 = mag64 w) :
    cellOf w < 112 ∧ ∃ x : ℝ, |x| ≤ 1 ∧ Fin64 (sub64M m (magn W) (centre W)) ∧
      val (sub64M m (magn W) (centre W)) = cellH (cellOf w) * x / 2 ^ 10 ∧
      (∃ n : ℤ, val (sub64M m (magn W) (centre W)) * 2 ^ 28 = n) ∧
      (cellC (cellOf w) + cellH (cellOf w) * x) / 2 ^ 10 = abs32 w := by
  obtain ⟨E, hE⟩ : ∃ E, w / 2 ^ 23 = E + 122 := ⟨w / 2 ^ 23 - 122, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, w % 2 ^ 23 / 2 ^ 19 = j := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, w % 2 ^ 19 = f := ⟨_, rfl⟩
  have hE6 : E < 7 := by omega
  have hj16 : j < 16 := by omega
  have hf19 : f < 2 ^ 19 := by omega
  have hF : w % 2 ^ 23 = j * 2 ^ 19 + f := by omega
  have hcell : cellOf w = 16 * E + j := by unfold cellOf; omega
  obtain ⟨fm, vm⟩ := mag64_val (w := w) (by omega) (by omega)
  have hmag : mag64 w = (E + 1018) * 2 ^ 52 + (j * 2 ^ 19 + f) * 2 ^ 29 := by
    unfold mag64; rw [hE, hF]
  -- the centre
  have hcw : mag64 w / 2 ^ 48 * 2 ^ 48 + 2 ^ 47 = 0 + (E + 1018) * 2 ^ 52 + (j * 2 ^ 48 + 2 ^ 47) := by
    rw [hmag]; omega
  obtain ⟨fc, vc⟩ := val_ofNatBits_normal false (E + 1018) (j * 2 ^ 48 + 2 ^ 47) (by omega)
    (by omega) (by omega)
  simp only [Bool.false_eq_true, ite_false, one_mul] at fc vc
  rw [← hcw] at fc vc
  have em : magn W = ExecFloat.Binary.ofNatBits (mag64 w) := by
    unfold magn; rw [magn_word, hW]
  have ec : centre W = ExecFloat.Binary.ofNatBits (mag64 w / 2 ^ 48 * 2 ^ 48 + 2 ^ 47) := by
    unfold centre; rw [centre_word, hW]
  rw [em, ec]
  have p2 : (2 : ℝ) ^ (((E + 1018 : ℕ) : ℤ) - 1075) = 2 ^ E / 2 ^ 57 := by
    rw [show (((E + 1018 : ℕ) : ℤ) - 1075) = (E : ℤ) - (57 : ℕ) by push_cast; ring,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  have va : abs32 w = 2 ^ E * (2 ^ 23 + (j * 2 ^ 19 + f)) / 2 ^ 28 := by
    unfold abs32
    rw [hE, hF, show (((E + 122 : ℕ) : ℤ) - 150) = (E : ℤ) - (28 : ℕ) by push_cast; ring,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    push_cast; ring
  have vc' : val (ExecFloat.Binary.ofNatBits (mag64 w / 2 ^ 48 * 2 ^ 48 + 2 ^ 47) : Binary64) =
      2 ^ E * (2 ^ 23 + (j * 2 ^ 19 + 2 ^ 18)) / 2 ^ 28 := by
    rw [vc, p2]; push_cast; ring
  have hd : val (ExecFloat.Binary.ofNatBits (mag64 w) : Binary64) -
      val (ExecFloat.Binary.ofNatBits (mag64 w / 2 ^ 48 * 2 ^ 48 + 2 ^ 47) : Binary64) =
      (((2 ^ E * ((f : ℤ) - 2 ^ 18) : ℤ)) : ℝ) * 2 ^ (-28 : ℤ) := by
    rw [vm, va, vc']; push_cast
    rw [show (2 : ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 by norm_num]; ring
  have hEp : (2 : ℤ) ^ E ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hEp0 : (0 : ℤ) < 2 ^ E := by positivity
  have hab : |(2 : ℤ) ^ E * ((f : ℤ) - 2 ^ 18)| ≤ 2 ^ 6 * 2 ^ 18 := by
    rw [abs_mul, abs_of_pos hEp0]
    exact mul_le_mul hEp (abs_le.2 ⟨by omega, by omega⟩) (abs_nonneg _) (by norm_num)
  have hg : OnGrid (val (ExecFloat.Binary.ofNatBits (mag64 w) : Binary64) -
      val (ExecFloat.Binary.ofNatBits (mag64 w / 2 ^ 48 * 2 ^ 48 + 2 ^ 47) : Binary64)) := by
    rw [hd]; exact onGrid_of_int _ _ (lt_of_le_of_lt hab (by norm_num)) (by norm_num)
  have hb : |val (ExecFloat.Binary.ofNatBits (mag64 w) : Binary64) -
      val (ExecFloat.Binary.ofNatBits (mag64 w / 2 ^ 48 * 2 ^ 48 + 2 ^ 47) : Binary64)| ≤
      2 ^ (1023 : ℤ) := by
    rw [hd, abs_mul, ← Int.cast_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-28 : ℤ))]
    have h1 : ((|2 ^ E * ((f : ℤ) - 2 ^ 18)| : ℤ) : ℝ) ≤ 2 ^ 6 * 2 ^ 18 := by exact_mod_cast hab
    calc _ ≤ (2 ^ 6 * 2 ^ 18 : ℝ) * 2 ^ (-28 : ℤ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 2 ^ (0 : ℤ) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fr, vr⟩ := subM_exact m fm fc hb hg
  have hdiv : (16 * E + j) / 16 = E := by omega
  have hmod : (16 * E + j) % 16 = j := by omega
  have hff : (f : ℝ) ≤ 2 ^ 19 := by exact_mod_cast hf19.le
  refine ⟨by omega, ((f : ℝ) - 2 ^ 18) / 2 ^ 18, ?_, fr, ?_, ⟨2 ^ E * ((f : ℤ) - 2 ^ 18), ?_⟩, ?_⟩
  · rw [abs_le]
    constructor
    · rw [le_div_iff₀ (by norm_num)]; linarith only [Nat.cast_nonneg (α := ℝ) f]
    · rw [div_le_iff₀ (by norm_num)]; linarith only [hff]
  · rw [vr, hd, hcell, cellH, hdiv, show (2 : ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 by norm_num]
    push_cast; ring
  · rw [vr, hd, mul_assoc, show (2 : ℝ) ^ (-28 : ℤ) * 2 ^ 28 = 1 by norm_num, mul_one]
  · rw [hcell, va, cellC, cellH, hdiv, hmod]; push_cast; ring

/-- The row the program reads. -/
theorem tabAt_eq (T : List (BitVec 64)) {aw : BitVec 32} (hw0 : 0x3d000000 ≤ aw.toNat)
    (hw1 : aw.toNat < 0x40800000) {k : ℕ} (hk : k < 8) :
    tabAt T aw k = T.getD (8 * cellOf aw.toNat + k) 0 := by
  unfold tabAt cellOf
  congr 1
  have h1 : ((aw >>> 19) - 1952#32).toNat = aw.toNat / 2 ^ 19 - 1952 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change (2 ^ 32 - 1952 + aw.toNat / 2 ^ 19) % 2 ^ 32 = _
    omega
  have h2 : (((aw >>> 19) - 1952#32) <<< 3).toNat = (aw.toNat / 2 ^ 19 - 1952) <<< 3 := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_or, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : k < 2 ^ 3), Nat.shiftLeft_eq]
  ring

/-- What the checks of the rows give: the kernel at the word `w` of a magnitude in `[2^-5, 4)`. -/
theorem ker_acc (m : Mode) {M : ℕ} {k0 : ℤ} {ek : ℕ} {T : List (BitVec 64)}
    (h : ∀ i < 112, rowOK M k0 ek T i = true) {κ : ℝ} (hκ : |κ * 2 ^ 256 - k0| ≤ (ek : ℝ))
    (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {aw : BitVec 32} (hw0 : 0x3d000000 ≤ aw.toNat)
    (hw1 : aw.toNat < 0x40800000) {W : BitVec 64} (hW : W.toNat % 2 ^ 63 = mag64 aw.toNat) :
    Fin64 (ker m T aw W) ∧ 0 < κ * Real.arctan (abs32 aw.toNat) ∧
      |val (ker m T aw W) - κ * Real.arctan (abs32 aw.toNat)| ≤
        1 / 2 ^ M * (κ * Real.arctan (abs32 aw.toNat)) := by
  obtain ⟨hi, x, hx, fr, vr, ⟨n, hn⟩, ha⟩ := red_spec m hw0 hw1 hW
  have hs := rowOK_spec m (h _ hi) hκ h0 h1 fr hx vr hn
  rw [ha] at hs
  have e : inputs m T aw W = [sub64M m (magn W) (centre W), SL.word (T.getD (8 * cellOf aw.toNat + 7) 0).toNat,
      SL.word (T.getD (8 * cellOf aw.toNat + 6) 0).toNat, SL.word (T.getD (8 * cellOf aw.toNat + 5) 0).toNat,
      SL.word (T.getD (8 * cellOf aw.toNat + 4) 0).toNat, SL.word (T.getD (8 * cellOf aw.toNat + 3) 0).toNat,
      SL.word (T.getD (8 * cellOf aw.toNat + 2) 0).toNat, SL.word (T.getD (8 * cellOf aw.toNat + 1) 0).toNat,
      SL.word (T.getD (8 * cellOf aw.toNat + 0) 0).toNat] := by
    simp only [inputs, List.map_cons, List.map_nil]
    rw [tabAt_eq T hw0 hw1 (k := 7) (by norm_num), tabAt_eq T hw0 hw1 (k := 6) (by norm_num),
      tabAt_eq T hw0 hw1 (k := 5) (by norm_num), tabAt_eq T hw0 hw1 (k := 4) (by norm_num),
      tabAt_eq T hw0 hw1 (k := 3) (by norm_num), tabAt_eq T hw0 hw1 (k := 2) (by norm_num),
      tabAt_eq T hw0 hw1 (k := 1) (by norm_num), tabAt_eq T hw0 hw1 (k := 0) (by norm_num)]
  unfold ker
  rw [e]
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

end Mathri.Atan.Row
