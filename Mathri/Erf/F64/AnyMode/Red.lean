/-
The rows of the binary64 `erf` with FMA in the caller's mode (`Mathri.Erf.naRowIR`, docs/erf.md): the index from
the bits of `a + 8 + 1/32`, `a` without its 9 lowest bits, is the one of `Mathri.Erf.nfJ`, in every mode, and the
pair of the row is near `erf`.
-/
module

public import Mathri.Erf.F64.AnyMode.Fn
public import Mathri.Erf.F64.AnyMode.NoFma.Tiny
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf)

set_option exponentiation.threshold 2000

/-- The word of `a + 8 + 1/32`, `a` without its 9 lowest bits. -/
def naS (m : Mode) (am : BitVec 64) : BitVec 64 :=
  bits64 (add64M m (f64w (am &&& 0xfffffffffffffe00#64).toNat) (f64w naH))

/-- A mask of the bits from `k` on drops the others. -/
private theorem and_high (W M : BitVec 64) (k : ℕ) (h : ∀ i : Fin 64, M.getLsbD i = decide (k ≤ i.val)) :
    W &&& M = (W >>> k) <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := h ⟨i, hi⟩
  simp only at this
  rw [BitVec.getLsbD_and, this, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases hk : k ≤ i
  · simp [hk, hi, Nat.not_lt.2 hk, Nat.add_sub_cancel' hk]
  · simp [hk, Nat.lt_of_not_le hk]

private theorem low9 (am : BitVec 64) : (am &&& 0xfffffffffffffe00#64).toNat = am.toNat / 512 * 512 := by
  have h : am &&& 0xfffffffffffffe00#64 = (am >>> 9) <<< 9 := and_high _ _ 9 (by decide)
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := am.isLt
  omega

/-- The two integers agree: `f = 2^49·(t + 1/32)` with `32·t = (M - M % 512)/2^sh`. -/
private theorem idx_eq {M f sh : ℕ} (h1 : 45 ≤ sh) (h2 : sh ≤ 53)
    (h : f * 2 ^ sh = 2 ^ 44 * (M / 512 * 512 + 2 ^ sh)) : f / 2 ^ 45 = (M / 2 ^ sh + 1) / 2 := by
  interval_cases sh <;> omega

private theorem hH : Fin64 (f64w naH) ∧ val (f64w naH) = 8 + 1 / 32 := by
  have := of_decodes (w := naH) (q := 8 + 1 / 32) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem h8 : Fin64 (f64w na8) ∧ val (f64w na8) = 8 := by
  have := of_decodes (w := na8) (q := 8) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The word of a value in `[8, 16)`. -/
private theorem word8 {s : Binary64} (fs : Fin64 s) (h1 : 8 ≤ val s) (h2 : val s < 16) :
    ExecFloat.Binary.toNatBits s / 2 ^ 52 = 1026 ∧
      val s = ((2 ^ 52 + ExecFloat.Binary.toNatBits s % 2 ^ 52 : ℕ) : ℝ) / 2 ^ 49 := by
  have hw := toNatBits_lt64 s
  have hs : ExecFloat.Binary.toNatBits s < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign s fs).2.1 (not_lt.1 h)
    linarith only [this, h1]
  have e : ExecFloat.Binary.toNatBits s / 2 ^ 52 = 1026 := by
    have a : 1026 ≤ ExecFloat.Binary.toNatBits s / 2 ^ 52 % 2048 := by
      by_contra h
      have := abs_lt_of_word fs (T := 1026) (by norm_num) (not_le.1 h)
      norm_num at this
      linarith only [this, le_abs_self (val s), h1]
    have b : ExecFloat.Binary.toNatBits s / 2 ^ 52 % 2048 < 1027 := by
      by_contra h
      have := (le_abs_of_word fs (T := 1027) (by norm_num) (not_lt.1 h)).1
      rw [abs_of_nonneg (by linarith only [h1])] at this
      norm_num at this
      linarith only [this, h2]
    omega
  refine ⟨e, ?_⟩
  rw [val_word fs (by omega), ite_eq_left hs, one_mul, Nat.mod_eq_of_lt hs]
  unfold wordAbs
  rw [e, show (((1026 : ℕ) : ℤ) - 1075) = -49 by norm_num, zpow_neg, ← div_eq_mul_inv]
  norm_cast

/-- **The index**: the bits from 45 on of the sum's word are `1026·2^7 + nfJ`. -/
theorem naS_idx (m : Mode) {am : BitVec 64} (h1 : 0x3c80000000000000 ≤ am.toNat) (h2 : am.toNat < wBig64) :
    (naS m am).toNat / 2 ^ 45 = 1026 * 2 ^ 7 + (nfJ am).toNat := by
  have h2' := h2
  unfold wBig64 at h2
  obtain ⟨fH, vH⟩ := hH
  have l9 := low9 am
  set A := am.toNat with hA
  have ht1 : 2 ^ 52 ≤ A / 512 * 512 := by omega
  have ft : Fin64 (f64w (am &&& 0xfffffffffffffe00#64).toNat) := by
    unfold f64w Fin64
    rw [fin_iff_word64, toNatBits_ofNatBits64 _ (am &&& 0xfffffffffffffe00#64).isLt]; omega
  have vt : val (f64w (am &&& 0xfffffffffffffe00#64).toNat) = wordAbs (A / 512 * 512) := by
    have e : ExecFloat.Binary.toNatBits (f64w (am &&& 0xfffffffffffffe00#64).toNat) = A / 512 * 512 :=
      (toNatBits_ofNatBits64 _ (am &&& 0xfffffffffffffe00#64).isLt).trans l9
    have hv := val_word ft (by rw [e]; omega)
    rwa [e, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at hv
  set t := val (f64w (am &&& 0xfffffffffffffe00#64).toNat) with htd
  have t0 : 0 < t := by rw [vt]; exact wordAbs_pos _
  have t6 : t < 95 / 16 := by
    have e : wordAbs 0x4017c00000000000 = 95 / 16 := by unfold wordAbs; norm_num
    rw [vt, ← e]; exact wordAbs_lt ht1 (by omega)
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ (7 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have sm : |t + val (f64w naH)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vH, abs_of_nonneg (by linarith only [t0])]; linarith only [t6, big]
  have wn : ∀ s : Binary64, (bits64 s).toNat = ExecFloat.Binary.toNatBits s := sp64_bits
  unfold naS
  rw [wn]
  by_cases hs : A < nfJ0
  · -- the sum stays below `8 + 1/16`
    obtain ⟨fs, vs⟩ := addM_spec m ft fH sm
    have tl : t < 1 / 2 ^ 6 := by
      have e : wordAbs nfJ0 = 1 / 2 ^ 6 := by unfold wordAbs nfJ0; norm_num
      rw [vt, ← e]; exact wordAbs_lt ht1 (by omega)
    have g1 : OnGrid (8 : ℝ) := by have := onGrid_of_int 8 0 (by norm_num) (by norm_num); simpa using this
    have g2 : OnGrid ((515 : ℝ) / 64) := by
      have := onGrid_of_int 515 (-6) (by norm_num) (by norm_num)
      rwa [show ((515 : ℤ) : ℝ) * 2 ^ (-6 : ℤ) = 515 / 64 by norm_num] at this
    obtain ⟨b1, b2⟩ := roundAtM_between m g1 g2 (z := t + val (f64w naH)) (by rw [vH]; linarith only [t0])
      (by rw [vH]; norm_num at tl ⊢; linarith only [tl])
    rw [← vs] at b1 b2
    obtain ⟨w1, w2⟩ := word8 fs b1 (by linarith only [b2])
    have e0 : nfJ am = 0#64 := by unfold nfJ; exact ite_eq_left hs
    rw [e0]
    change ExecFloat.Binary.toNatBits (add64M m _ _) / 2 ^ 45 = _
    unfold add64M
    set N := ExecFloat.Binary.toNatBits (ExecFloat.Binary.add (f64w (am &&& 0xfffffffffffffe00#64).toNat) (f64w naH) m)
    rw [w2, div_le_iff₀ (by positivity)] at b2
    have b3 : 2 ^ 52 + N % 2 ^ 52 ≤ 515 * 2 ^ 43 := by
      have : ((2 ^ 52 + N % 2 ^ 52 : ℕ) : ℝ) ≤ ((515 * 2 ^ 43 : ℕ) : ℝ) := b2.trans (le_of_eq (by norm_num))
      exact_mod_cast this
    change N / 2 ^ 45 = _
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [nfJ_toNat (not_lt.1 hs) h2', ← hA]
    unfold nfJ0 at hs
    set sh := 1070 - A / 2 ^ 52 with hsh
    have eE : A / 2 ^ 52 = 1070 - sh := by omega
    have s1 : 45 ≤ sh := by omega
    have s2 : sh ≤ 53 := by omega
    set M := 2 ^ 52 + A % 2 ^ 52 with hM
    have eM : 2 ^ 52 + (A / 512 * 512) % 2 ^ 52 = M / 512 * 512 := by omega
    have eE' : A / 512 * 512 / 2 ^ 52 = 1070 - sh := by omega
    have vt2 : t = ((M / 512 * 512 : ℕ) : ℝ) / 2 ^ sh / 32 := by
      rw [vt]; unfold wordAbs
      rw [eM, eE', show (((1070 - sh : ℕ) : ℤ) - 1075) = -(sh : ℤ) + -5 by omega,
        zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, show (2 : ℝ) ^ (-5 : ℤ) = 1 / 32 by norm_num]
      ring
    -- the sum is `F/2^49`
    obtain ⟨F, hF⟩ : ∃ F : ℕ, F * 2 ^ sh = 2 ^ 44 * (M / 512 * 512 + 2 ^ sh) := by
      refine ⟨2 ^ (53 - sh) * (M / 512) + 2 ^ 44, ?_⟩
      have e : 2 ^ (53 - sh) * 2 ^ sh = 2 ^ 53 := by rw [← pow_add]; congr 1; omega
      calc (2 ^ (53 - sh) * (M / 512) + 2 ^ 44) * 2 ^ sh
          = (2 ^ (53 - sh) * 2 ^ sh) * (M / 512) + 2 ^ 44 * 2 ^ sh := by ring
        _ = _ := by rw [e]; ring
    have vF : t + val (f64w naH) = ((2 ^ 52 + F : ℕ) : ℝ) / 2 ^ 49 := by
      have hF' : (F : ℝ) * 2 ^ sh = 2 ^ 44 * (((M / 512 * 512 : ℕ) : ℝ) + 2 ^ sh) := by exact_mod_cast hF
      have p : (0 : ℝ) < 2 ^ sh := by positivity
      have e : ((M / 512 * 512 : ℕ) : ℝ) / 2 ^ sh = (F : ℝ) / 2 ^ 44 - 1 := by
        rw [div_eq_iff p.ne']
        have := hF'
        field_simp
        linarith only [this]
      rw [vt2, e, vH]; push_cast; ring
    have F1 : F < 2 ^ 52 := by
      have h := vF ▸ (show t + val (f64w naH) < 16 by rw [vH]; linarith only [t6])
      rw [div_lt_iff₀ (by positivity)] at h
      have h' : ((2 ^ 52 + F : ℕ) : ℝ) < ((2 ^ 53 : ℕ) : ℝ) := h.trans_eq (by norm_num)
      have := Nat.cast_lt.1 h'
      omega
    have gF : OnGrid (t + val (f64w naH)) := by
      rw [vF]
      have := onGrid_of_int ((2 ^ 52 + F : ℕ) : ℤ) (-49) (by rw [Nat.abs_cast]; omega) (by norm_num)
      rwa [Int.cast_natCast, zpow_neg, ← div_eq_mul_inv, show (2 : ℝ) ^ (49 : ℤ) = 2 ^ 49 by norm_cast] at this
    obtain ⟨fs, vs⟩ := addM_exact m ft fH sm gF
    obtain ⟨w1, w2⟩ := word8 fs (by rw [vs, vH]; linarith only [t0]) (by rw [vs, vH]; linarith only [t6])
    unfold add64M
    set N := ExecFloat.Binary.toNatBits (ExecFloat.Binary.add (f64w (am &&& 0xfffffffffffffe00#64).toNat) (f64w naH) m)
    have eN : N % 2 ^ 52 = F := by
      rw [vs, vF, div_left_inj₀ (by positivity)] at w2
      have := Nat.cast_injective (R := ℝ) w2
      omega
    rw [← idx_eq s1 s2 hF, ← eN]
    clear_value N
    clear * - w1
    omega

/-! ## The rows' pair -/

/-- `h`, `r` and the factor of the width, from the word of `a`. -/
def naRow (m : Mode) (T : List (BitVec 64)) (am : BitVec 64) : Binary64 × Binary64 × Binary64 :=
  let S := naS m am
  let z := sub64M m (f64w am.toNat) (sub64M m (f64w (S &&& 0xffffe00000000000#64).toNat) (f64w na8))
  let r := (S >>> 41).setWidth 32 &&& 0x7f0#32
  let p := rowKerM true m (rowW T r r) z z
  (p.1, p.2, ExecFloat.Binary.fma (f64w (rwAt T r 12)) (f64w nfEk) (f64w naE0) m)

/-- The factor of the width. -/
theorem naK_near (m : Mode) {wc : ℕ} (fc : isFinW wc = true) (c1 : 1 ≤ dq wc) (c2 : dq wc ≤ 7 / 6) :
    KNear wc (ExecFloat.Binary.fma (f64w wc) (f64w nfEk) (f64w naE0) m) :=
  fmaK_near m (by decide +kernel) (by decide +kernel) fc c1 c2

private theorem center {W : BitVec 64} {j : ℕ} (hj : j < 96) (h : W.toNat / 2 ^ 45 = 1026 * 2 ^ 7 + j) :
    (W &&& 0xffffe00000000000#64).toNat = (1026 * 2 ^ 7 + j) * 2 ^ 45 ∧
      (W >>> 41).setWidth 32 &&& 0x7f0#32 = BitVec.ofNat 32 j <<< 4 := by
  have e1 : W &&& 0xffffe00000000000#64 = (W >>> 45) <<< 45 := and_high _ _ 45 (by decide)
  have e3 : (W >>> 45).toNat = 1026 * 2 ^ 7 + j := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h]
  constructor
  · rw [e1, BitVec.toNat_shiftLeft, e3, Nat.shiftLeft_eq]
    omega
  · have hW := W.isLt
    have m1 : ∀ N : ℕ, N &&& 0x7f0 = N / 2 ^ 4 % 2 ^ 7 * 2 ^ 4 := fun N => by
      have h : N &&& 0x7f0 = ((N >>> 4) &&& 127) <<< 4 := by
        apply Nat.eq_of_testBit_eq
        intro i
        have c : ∀ i : ℕ, (0x7f0 : ℕ).testBit i = (decide (4 ≤ i) && (127 : ℕ).testBit (i - 4)) := fun i => by
          rw [show (0x7f0 : ℕ) = 127 <<< 4 by norm_num, Nat.testBit_shiftLeft]
        rw [Nat.testBit_and, c, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
        by_cases hi : 4 ≤ i
        · simp [hi, Nat.add_sub_cancel' hi]
        · simp [hi]
      rw [h, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (127 : ℕ) = 2 ^ 7 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7f0#32).toNat = 0x7f0 from rfl, m1, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega

/-- **The reduction**: the index of the row and `z`, from those of `Mathri.Erf.nfJ`. -/
theorem na_red (m : Mode) {am : BitVec 64} (h1 : 0x3c80000000000000 ≤ am.toNat) (h2 : am.toNat < wBig64) {j : ℕ}
    (hj : j < 96) (hJ : (nfJ am).toNat = j) (hd : |val (f64w am.toNat) - j / 16| ≤ 1 / 32)
    (gz : OnGrid (val (f64w am.toNat) - j / 16)) :
    let z := sub64M m (f64w am.toNat) (sub64M m (f64w (naS m am &&& 0xffffe00000000000#64).toNat) (f64w na8))
    (naS m am >>> 41).setWidth 32 &&& 0x7f0#32 = BitVec.ofNat 32 j <<< 4 ∧
      Fin64 z ∧ val z = val (f64w am.toNat) - j / 16 := by
  have hS := naS_idx m h1 h2
  rw [hJ] at hS
  obtain ⟨eC, er⟩ := center hj hS
  obtain ⟨f8, v8⟩ := h8
  -- the centre
  set c := f64w (naS m am &&& 0xffffe00000000000#64).toNat with hc
  have fc : Fin64 c := by
    unfold c f64w Fin64
    rw [fin_iff_word64, toNatBits_ofNatBits64 _ (naS m am &&& 0xffffe00000000000#64).isLt, eC]; omega
  have ec : ExecFloat.Binary.toNatBits c = (1026 * 2 ^ 7 + j) * 2 ^ 45 :=
    (toNatBits_ofNatBits64 _ (naS m am &&& 0xffffe00000000000#64).isLt).trans eC
  have vc : val c = 8 + j / 16 := by
    rw [val_word fc (by rw [ec]; omega), ec, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)]
    unfold wordAbs
    rw [show (1026 * 2 ^ 7 + j) * 2 ^ 45 / 2 ^ 52 = 1026 by omega,
      show 2 ^ 52 + (1026 * 2 ^ 7 + j) * 2 ^ 45 % 2 ^ 52 = (2 ^ 7 + j) * 2 ^ 45 by omega,
      show (((1026 : ℕ) : ℤ) - 1075) = -49 by norm_num]
    push_cast
    rw [show (2 : ℝ) ^ (-49 : ℤ) = 1 / 2 ^ 49 by norm_num]
    ring
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ (7 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hjr : (j : ℝ) ≤ 96 := by exact_mod_cast hj.le
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have gj : OnGrid ((j : ℝ) / 16) := by
    have := onGrid_of_int (j : ℤ) (-4) (by rw [Nat.abs_cast]; omega) (by norm_num)
    rwa [show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num, ← div_eq_mul_one_div, Int.cast_natCast] at this
  have e8 : val c - val (f64w na8) = j / 16 := by rw [vc, v8]; ring
  obtain ⟨fd, vd⟩ := subM_exact m fc f8 (by
    rw [e8, abs_of_nonneg (by positivity)]; linarith only [hjr, big]) (by rw [e8]; exact gj)
  rw [e8] at vd
  have fa : Fin64 (f64w am.toNat) := by
    unfold f64w Fin64
    unfold wBig64 at h2
    rw [fin_iff_word64, toNatBits_ofNatBits64 _ am.isLt]; omega
  obtain ⟨fz, vz⟩ := subM_exact m fa fd (by rw [vd]; linarith only [hd, big]) (by rw [vd]; exact gz)
  rw [vd] at vz
  exact ⟨er, fz, vz⟩

/-- **The rows' pair**, for `|x|` in `[2^-30, 95/16)`. -/
theorem naRow_near (m : Mode) {T : List (BitVec 64)} (hT : NfRowsOK true T) {am : BitVec 64}
    (h1 : wTiny64 ≤ am.toNat) (h2 : am.toNat < wBig64) :
    ∃ e B, B ≤ 1 / 2 ^ 55 ∧ |val (naRow m T am).2.1| ≤ 1 / 2 ^ 48 * |erf (wordAbs am.toNat)| ∧
      NearDD (naRow m T am).2.2 (naRow m T am).1 (naRow m T am).2.1 (erf (wordAbs am.toNat)) e B := by
  obtain ⟨fa, va, lo, hi, j, hj, hJ, hd, fz0, vz0, gz0⟩ := nf_red m h1 h2
  obtain ⟨er, fz, vz⟩ := na_red m (le_trans (by unfold wTiny64; norm_num) h1) h2 hj hJ hd
    (by rw [← vz0]; exact onGrid_val fz0)
  unfold naRow
  dsimp only
  rw [er, ← va]
  set z := sub64M m (f64w am.toNat) (sub64M m (f64w (naS m am &&& 0xffffe00000000000#64).toNat) (f64w na8))
  have hz : |val z| ≤ 1 / 32 := by rw [vz]; exact hd
  have gz' : ∃ k : ℤ, val z * 2 ^ 112 = k := by rw [vz, ← vz0]; exact gz0
  rcases Nat.eq_zero_or_pos j with h0 | hj1
  · obtain ⟨N, n, mm, e₁, h⟩ := hT.zero
    have ez : val z = val (f64w am.toNat) := by rw [vz, h0, Nat.cast_zero, zero_div, sub_zero]
    rw [h0, ← ez]
    refine nfZero_near true m (naK_near m) h fz ?_ hz gz'
    rw [ez, abs_of_nonneg (le_trans (by positivity) lo)]; exact lo
  · obtain ⟨C, hp, hk⟩ := hT.cells j hj1 hj
    have h := nfCell_near true m (j := j) (naK_near m) hp hk fz hz gz'
    have e : (j : ℝ) / 16 + val z = val (f64w am.toNat) := by rw [vz]; ring
    rwa [e] at h

end Mathri.Erf
