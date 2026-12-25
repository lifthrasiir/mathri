/-
The reduction and the table of the logarithm of the fast path of `powf_cr` (`Mathri.Pow.F32.Fast.fkIn`):
for a normal `x > 0` other than `1`, `w = z·R - 1` exactly, and `kt + log2(1 + w)` is within
`3.1·2^-53·|log2 x|` of `log2 x` (`fkIn_spec`). `w` and `kt` are at most a few times `|log2 x|`, also
around `1`, so the kernel's errors are relative to `log2 x`.
-/
module

public import Mathri.Pow.F32.CR.Fma.FastFn
public import Mathri.Log2.F64.Table
import Mathri.F32.Bits
public import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Log2
import Mathri.Log2.Table

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf wordAbs32)
open Mathri.Log2 (wAdd wOff l2_bits l2_red_word f64_word l2_decomp l64TabOK l2TabP_spec l2EntryG_spec
  zLo zHi iOne wordAbs_eq)

set_option exponentiation.threshold 2000

/-! ## Words -/

/-- A positive normal binary32, from its word. -/
theorem word_pos {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) :
    F32.Fin32 x ∧ 0 < F32.val x ∧ F32.val x = wordAbs32 (ExecFloat.Binary.toNatBits x) := by
  have f : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (by omega)
  obtain ⟨s1, -, s3, -⟩ := F32.val_word_sign x f
  have p : 0 < F32.val x := lt_of_le_of_ne (s1 (by omega)) (s3 (by omega)).symm
  refine ⟨f, p, ?_⟩
  have := F32.abs_val_word f (by omega)
  rwa [abs_of_pos p, hm] at this

private theorem wordAbs_ext (W : ℕ) : wordAbs (W * 2 ^ 29 + 896 * 2 ^ 52) = wordAbs32 W := by
  unfold wordAbs wordAbs32
  have e1 : (W * 2 ^ 29 + 896 * 2 ^ 52) % 2 ^ 52 = W % 2 ^ 23 * 2 ^ 29 := by omega
  have e2 : (W * 2 ^ 29 + 896 * 2 ^ 52) / 2 ^ 52 = W / 2 ^ 23 + 896 := by omega
  rw [e1, e2, show ((W / 2 ^ 23 + 896 : ℕ) : ℤ) - 1075 = ((W / 2 ^ 23 : ℕ) : ℤ) - 150 + -29 by
    push_cast; ring, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (-29 : ℤ) = 1 / 2 ^ 29 by norm_num]
  push_cast; field_simp; ring

/-- The word of `(double)x`. -/
theorem ext_word {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) :
    ExecFloat.Binary.toNatBits (extF x) = ExecFloat.Binary.toNatBits x * 2 ^ 29 + 896 * 2 ^ 52 := by
  obtain ⟨f, p, hv⟩ := word_pos h1 h2
  obtain ⟨fe, ve⟩ := ext_spec f
  rw [hv, ← wordAbs_ext] at ve
  have lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (extF x) := by
    rw [ve]
    refine le_trans ?_ (wordAbs_bounds _).1
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨-, a2, a3⟩ := pos_word fe lo
  rw [ve] at a3
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits (extF x))
    (ExecFloat.Binary.toNatBits x * 2 ^ 29 + 896 * 2 ^ 52) with h | h | h
  · exact absurd a3 (wordAbs_lt a2 h).ne'
  · exact h
  · exact absurd a3 (wordAbs_lt (by omega) h).ne

private theorem mask (u : BitVec 64) : u &&& 0xfff0000000000000#64 = (u >>> 52) <<< 52 := by
  have e : 0xfff0000000000000#64 = BitVec.allOnes 64 <<< 52 := by decide
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_ushiftRight]
  by_cases h : i < 52
  · simp [h]
  · simp [h, hi, show 52 + (i - 52) = i by omega, show i - 52 < 64 by omega]

/-- `k` from its word: `3·2^51 + n`. -/
private theorem k_word {n : ℕ} (h : n < 512) :
    Fin64 (ExecFloat.Binary.ofNatBits (4843621399236968448 + n) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (4843621399236968448 + n) : Binary64) = 6755399441055744 + n := by
  have := val_ofNatBits_normal false 1075 (2251799813685248 + n) (by norm_num) (by norm_num) (by omega)
  simp only [Bool.false_eq_true, ite_false, zero_add] at this
  rw [show 1075 * 2 ^ 52 + (2251799813685248 + n) = 4843621399236968448 + n by ring] at this
  refine ⟨this.1, this.2.trans ?_⟩
  norm_num; ring

set_option maxRecDepth 8000 in
/-- The word arithmetic: the binary32 word gives the index and the exponent of the binary64 one. -/
private theorem red_word {W : ℕ} (h1 : 2 ^ 23 ≤ W) (h2 : W < 255 * 2 ^ 23) :
    ∃ q j zw : ℕ, 896 ≤ q ∧ q < 1153 ∧ j < 128 ∧ wOff + j * 2 ^ 45 ≤ zw ∧ zw < wOff + (j + 1) * 2 ^ 45 ∧
      zw % 2 ^ 29 = 0 ∧ (0x4338000000000000#64 + ((BitVec.ofNat 32 W + 0x00ccaaaa#32) >>> 23).setWidth 64).toNat =
        4843621399236968448 + (q - 896) ∧
      (((BitVec.ofNat 32 W + 0x00ccaaaa#32) >>> 16) &&& 127#32) = BitVec.ofNat 32 j ∧
      (BitVec.ofNat 64 (W * 2 ^ 29 + 896 * 2 ^ 52) - ((BitVec.ofNat 64 (W * 2 ^ 29 + 896 * 2 ^ 52) + wAdd) &&&
        0xfff0000000000000#64) + 0x4000000000000000#64).toNat = zw ∧
      wordAbs zw * 2 ^ ((q : ℤ) - 1024) = wordAbs32 W := by
  have hix : W * 2 ^ 29 + 896 * 2 ^ 52 < 2047 * 2 ^ 52 := by omega
  obtain ⟨q, j, zw, a1, a2, a3, a4, a5, -, hj, hz, hv⟩ := l2_red_word _ hix
  obtain ⟨-, hj', hz'⟩ := l2_bits _ hix
  rw [hz] at hz'; rw [hj] at hj'
  have hoff : wOff = 4604484950273206955 := rfl
  have hu : (BitVec.ofNat 32 W + 0x00ccaaaa#32).toNat = W + 13413034 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  refine ⟨q, j, zw, by omega, by omega, a3, a4, a5, by omega, ?_, ?_, by rw [mask]; exact hz,
    by rw [hv, wordAbs_ext]⟩
  · rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hu,
      Nat.shiftRight_eq_div_pow, show (0x4338000000000000#64).toNat = 4843621399236968448 from rfl]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hu, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega

/-- A multiple of `2^-24`. -/
private theorem z_grid {zw : ℕ} (h1 : 2 ^ 52 * 1022 ≤ zw) (h : zw % 2 ^ 29 = 0) :
    ∃ n : ℤ, wordAbs zw = n / 2 ^ 24 := by
  unfold wordAbs
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ 52 + zw % 2 ^ 52 = a * 2 ^ 29 := ⟨(2 ^ 52 + zw % 2 ^ 52) / 2 ^ 29, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, zw / 2 ^ 52 = 1022 + e := ⟨zw / 2 ^ 52 - 1022, by omega⟩
  refine ⟨a * 2 ^ e, ?_⟩
  rw [ha, he, show ((1022 + e : ℕ) : ℤ) - 1075 = (e : ℤ) + -53 by push_cast; ring,
    zpow_add₀ (by norm_num), zpow_natCast, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
  push_cast; ring

/-! ## The table -/

theorem fkTab_get {R Lh Ll : List (BitVec 64)} {j : ℕ} (hj : j < 128) :
    (fkTab R Lh Ll).length = 256 ∧ (fkTab R Lh Ll).getD (2 * j) 0 = R.getD j 0 ∧
      (fkTab R Lh Ll).getD (2 * j + 1) 0 =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (wd Lh j + wd Ll j)) := by
  have g : ∀ i < 256, (fkTab R Lh Ll).getD i 0 = if i % 2 = 0 then R.getD (i / 2) 0
      else BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (wd Lh (i / 2) + wd Ll (i / 2))) := by
    intro i hi
    unfold fkTab
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  refine ⟨by unfold fkTab; rw [List.length_map, List.length_range], ?_, ?_⟩
  · rw [g _ (by omega), ite_eq_left (by omega), show 2 * j / 2 = j by omega]
  · rw [g _ (by omega), ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]

theorem tab32_get {T : List (BitVec 64)} (hl : T.length = 256) {i : BitVec 32} {n : ℕ}
    (hi : i.toNat = n) (hn : n < 256) : tab32 T i = wd T n := by
  unfold tab32 wd; rw [hl, hi, Nat.mod_eq_of_lt hn]

theorem wd_sum {R Lh Ll : List (BitVec 64)} {j : ℕ} (hj : j < 128) :
    wd (fkTab R Lh Ll) (2 * j + 1) = wd Lh j + wd Ll j := by
  unfold wd
  rw [(fkTab_get hj).2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  exact ExecFloat.Binary.ofNatBits_toNatBits _

/-! ## On real numbers -/

/-- Around `1`. -/
theorem fk_near {X w kt δ : ℝ} (hk : kt = 0) (hX : X = 1 + w) (hw : |w| ≤ 1 / 256) (hw0 : δ ≤ |w|) :
    |w| ≤ 108 / 100 * |Real.logb 2 X| ∧ |kt| ≤ 3 * |Real.logb 2 X| ∧ δ ≤ |Real.logb 2 X| ∧
      |kt + Real.logb 2 (1 + w) - Real.logb 2 X| ≤ 31 / 10 / 2 ^ 53 * |Real.logb 2 X| := by
  have h := Mathri.Real.logb2_near (z := 1 + w) (by linarith only [(abs_le.1 hw).1])
    (by linarith only [(abs_le.1 hw).2])
  rw [add_sub_cancel_left] at h
  rw [hX, hk]
  have h0 := abs_nonneg w
  refine ⟨by linarith only [h, h0], ?_, by linarith only [h, hw0, h0], ?_⟩
  · rw [abs_zero]; positivity
  · rw [zero_add, sub_self, abs_zero]; positivity

/-- Elsewhere: `T` rounds `Lh + Ll`, `kt` rounds `k + T`. -/
theorem fk_far {L ell k T s lam kt w : ℝ} (hL : L = k + lam + ell) (hw : |w| ≤ 1 / 256)
    (hl : |ell| ≤ 1449 / 1000 * |w|) (hs : |s - lam| ≤ 1 / 2 ^ 94)
    (hT : |T - s| ≤ 1 / 9007199254740992 * |s| + 1 / 2 ^ 200) (hs1 : |s| ≤ 53 / 100)
    (hc : (k = 0 ∧ kt = T ∧ |w| ≤ 108 / 100 * |L| ∧ 1 / 512 ≤ |L|) ∨
      (1 ≤ |k| ∧ |kt - (k + T)| ≤ 1 / 9007199254740992 * |k + T| + 1 / 2 ^ 200)) :
    |w| ≤ 108 / 100 * |L| ∧ |kt| ≤ 3 * |L| ∧ 1 / 512 ≤ |L| ∧ |kt + ell - L| ≤ 31 / 10 / 2 ^ 53 * |L| := by
  rcases hc with ⟨h0, hk, h1, h2⟩ | ⟨h1, h2⟩
  · have e : kt + ell - L = (T - s) + (s - lam) := by rw [hL, hk, h0]; ring
    have a1 := abs_add_le (T - s) (s - lam)
    rw [← e] at a1
    have a2 := abs_add_le (L - ell) (s - lam)
    rw [show L - ell + (s - lam) = s by rw [hL, h0]; ring] at a2
    have a3 := abs_sub L ell
    have a4 := abs_add_le (T - s) s
    rw [sub_add_cancel] at a4
    exact ⟨h1, by rw [hk]; linarith only [a2, a3, a4, hT, hs, hl, h1, h2], by linarith only [h2],
      by linarith only [a1, a2, a3, hT, hs, hl, h1, h2]⟩
  · have e : kt + ell - L = (kt - (k + T)) + ((T - s) + (s - lam)) := by rw [hL]; ring
    have a0 := abs_add_le (kt - (k + T)) ((T - s) + (s - lam))
    have a1 := abs_add_le (T - s) (s - lam)
    rw [← e] at a0
    have b1 := abs_add_le (T - s) s
    rw [sub_add_cancel] at b1
    have b2 := abs_add_le k T
    have b3 := abs_sub (k + T) T
    rw [add_sub_cancel_right] at b3
    -- `k + T` against `L`
    have e2 : k + T = L + ((T - s) + (s - lam) - ell) := by rw [hL]; ring
    have b4 := abs_add_le L ((T - s) + (s - lam) - ell)
    rw [← e2] at b4
    have b5 := abs_sub ((T - s) + (s - lam)) ell
    have b6 := abs_add_le (kt - (k + T)) (k + T)
    rw [sub_add_cancel] at b6
    have hL2 : 46 / 100 ≤ |L| := by linarith only [b1, b3, b4, b5, a1, hT, hs, hl, hs1, hw, h1]
    exact ⟨by linarith only [hw, hL2], by linarith only [b4, b5, b6, a1, h2, hT, hs, hl, hs1, hw, hL2],
      by linarith only [hL2], by linarith only [a0, a1, b4, b5, h2, hT, hs, hl, hs1, hw, hL2]⟩

private theorem far24 {a b c d L : ℝ} {e : Prop} (h : a ≤ b ∧ c ≤ d ∧ 1 / 512 ≤ |L| ∧ e) :
    a ≤ b ∧ c ≤ d ∧ 1 / 2 ^ 24 ≤ |L| ∧ e := ⟨h.1, h.2.1, le_trans (by norm_num) h.2.2.1, h.2.2.2⟩

/-! ## The reduction -/

/-- What `fkIn` gives. -/
structure In (X : ℝ) (w kt : Binary64) : Prop where
  fw : Fin64 w
  fk : Fin64 kt
  hw : |val w| ≤ 1 / 256
  gw : ∃ n : ℤ, val w = n / 2 ^ 52
  wL : |val w| ≤ 11 / 10 * |Real.logb 2 X|
  kL : |val kt| ≤ 3 * |Real.logb 2 X|
  L0 : 1 / 2 ^ 24 ≤ |Real.logb 2 X|
  err : |val kt + Real.logb 2 (1 + val w) - Real.logb 2 X| ≤ 31 / 10 / 2 ^ 53 * |Real.logb 2 X|

set_option maxRecDepth 8000 in
/-- **The reduction.** -/
theorem fkIn_spec {R Lh Ll : List (BitVec 64)} (hT : l64TabOK R Lh Ll = true) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23)
    (hx1 : F32.val x ≠ 1) :
    In (F32.val x) (fkIn (fkTab R Lh Ll) x).1 (fkIn (fkTab R Lh Ll) x).2 := by
  obtain ⟨-, -, -, hrow⟩ := l2TabP_spec hT
  obtain ⟨-, -, hval⟩ := word_pos h1 h2
  obtain ⟨q, j, zw, q1, q2, hj, z1, z2, z3, hk, hi, hzw, hv⟩ := red_word h1 h2
  obtain ⟨r, lh, ll, fR, vR, fh, vh, fl, vl, H⟩ := hrow j hj
  obtain ⟨c1, c2, r0, -, ⟨nr, gr⟩, -, l1, l2, w1, l3, one, other⟩ := l2EntryG_spec H
  have hoff : wOff = 4604484950273206955 := rfl
  obtain ⟨fz, vz⟩ := f64_word (a := zw) (by omega) (by omega)
  obtain ⟨nz, gz⟩ := z_grid (zw := zw) (by omega) z3
  obtain ⟨hlen, tR, -⟩ := fkTab_get (R := R) (Lh := Lh) (Ll := Ll) hj
  obtain ⟨fk, vk⟩ := k_word (n := q - 896) (by omega)
  have i1 : (BitVec.ofNat 32 j <<< 1).toNat = 2 * j := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have i2 : (BitVec.ofNat 32 j <<< 1 + 1#32).toNat = 2 * j + 1 := by
    rw [BitVec.toNat_add, i1, show (1#32).toNat = 1 from rfl]; omega
  unfold fkIn wordOf
  simp only [ext_word h1 h2, hzw, hi, hk]
  rw [tab32_get hlen i1 (by omega), tab32_get hlen i2 (by omega), wd_sum hj,
    show wd (fkTab R Lh Ll) (2 * j) = wd R j by unfold wd; rw [tR]]
  set z : Binary64 := ExecFloat.Binary.ofNatBits zw with hzd
  set K : Binary64 := ExecFloat.Binary.ofNatBits (4843621399236968448 + (q - 896))
  have fR' : Fin64 (wd R j) := fR
  have vR' : val (wd R j) = r := vR
  have fh' : Fin64 (wd Lh j) := fh
  have vh' : val (wd Lh j) = lh := vh
  have fl' : Fin64 (wd Ll j) := fl
  have vl' : val (wd Ll j) = ll := vl
  clear fR vR fh vh fl vl hrow
  push_cast at l2 l3
  -- `z` in its cell
  have d1 : (zLo j : ℝ) ≤ val z := by
    rw [vz, zLo, ← wordAbs_eq]
    rcases Nat.lt_or_eq_of_le z1 with g | g
    · exact (wordAbs_lt (by omega) g).le
    · rw [g]
  have d2 : val z ≤ (zHi j : ℝ) := by
    rw [vz, zHi, ← wordAbs_eq]; exact (wordAbs_lt (by omega) z2).le
  have hz0 : 0 < val z := by linarith only [c1, d1]
  have hw := w1 _ d1 d2
  -- `w`
  have fM : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have er : val z * val (wd R j) + val (d64 wM1) = val z * r - 1 := by rw [fM.2, vR']; ring
  have fw := fma_fin fz fR' fM.1 (by rw [er]; exact hw.trans (by norm_num))
  have gw : val z * r - 1 = ((nz * nr - 2 ^ 52 : ℤ) : ℝ) / 2 ^ 52 := by
    rw [vz, gz, gr]; push_cast; ring
  have vw : val (ExecFloat.Binary.fma z (wd R j) (d64 wM1)) = val z * r - 1 := by
    rw [fma_exact fw ?_, er]
    rw [er, gw]
    have hb : |nz * nr - 2 ^ 52| < 2 ^ 53 := by
      rw [gw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52), div_le_iff₀ (by positivity)] at hw
      have : |((nz * nr - 2 ^ 52 : ℤ) : ℝ)| < 2 ^ 53 := hw.trans_lt (by norm_num)
      rw [← Int.cast_abs] at this; exact_mod_cast this
    have := onGrid_of_int _ (-52) hb (by norm_num)
    rwa [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num, ← mul_div_assoc, mul_one] at this
  -- `k`
  obtain ⟨k, hkd⟩ : ∃ k : ℤ, k = (q : ℤ) - 1024 := ⟨_, rfl⟩
  have hk128 : |k| ≤ 128 := by rw [abs_le]; constructor <;> omega
  have fC : Fin64 (d64 wK) ∧ val (d64 wK) = 6755399441055872 := by
    have := of_decodes (w := wK) (q := 6755399441055872) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have ek : val K - val (d64 wK) = k := by
    rw [vk, fC.2, hkd, Nat.cast_sub q1]; push_cast; ring
  have hkr : |(k : ℝ)| ≤ 128 := by rw [← Int.cast_abs]; exact_mod_cast hk128
  have fA := sub_fin fk fC.1 (by rw [ek]; exact hkr.trans (by norm_num))
  have vA : val (K - d64 wK) = k := by
    rw [sub_exact fA ?_, ek]
    rw [ek]
    have := onGrid_of_int k 0 (hk128.trans_lt (by norm_num)) (by norm_num)
    rwa [zpow_zero, mul_one] at this
  -- `T`
  obtain ⟨fT, hTe, -⟩ := rn_add (A := 52 / 100) (B := 1 / 2 ^ 43) fh' fl' (by rw [vh']; exact l1)
    (by rw [vl']; exact l2) (by norm_num)
  have hTe := weaken_η hTe
  rw [vh', vl'] at hTe
  have hs1 : |(lh : ℝ) + ll| ≤ 53 / 100 := (abs_add_le _ _).trans (by linarith only [l1, l2])
  have hTb : |val (wd Lh j + wd Ll j)| ≤ 54 / 100 := by
    have := abs_le_of_sub hTe; linarith only [this, hs1]
  obtain ⟨fkt, hke, -⟩ := rn_add (A := 128) (B := 54 / 100) fA fT (by rw [vA]; exact hkr) hTb
    (by norm_num)
  have hke := weaken_η hke
  rw [vA] at hke
  have hX : val z * 2 ^ k = F32.val x := by rw [vz, hkd, hv, hval]
  have D := l2_decomp hz0 r0 hX vw
  have hw' : |val (ExecFloat.Binary.fma z (wd R j) (d64 wM1))| ≤ 1 / 256 := by rw [vw]; exact hw
  have el := Mathri.Real.abs_logb2_one_add_le hw'
  have k0 : k = 0 → val (K - d64 wK + (wd Lh j + wd Ll j)) = val (wd Lh j + wd Ll j) := fun h => by
    have e : val (K - d64 wK) + val (wd Lh j + wd Ll j) = val (wd Lh j + wd Ll j) := by
      rw [vA, h]; simp
    rw [add_exact fkt (by rw [e]; exact onGrid_val fT), e]
  suffices h : |val (ExecFloat.Binary.fma z (wd R j) (d64 wM1))| ≤ 108 / 100 * |Real.logb 2 (F32.val x)| ∧
      |val (K - d64 wK + (wd Lh j + wd Ll j))| ≤ 3 * |Real.logb 2 (F32.val x)| ∧
      1 / 2 ^ 24 ≤ |Real.logb 2 (F32.val x)| ∧ _ from
    ⟨fw, fkt, hw', ⟨_, vw.trans gw⟩, h.1.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)),
      h.2.1, h.2.2.1, h.2.2.2⟩
  by_cases h0 : k = 0
  · have hXz : F32.val x = val z := by rw [← hX, h0, zpow_zero, mul_one]
    by_cases hj1 : j = iOne
    · obtain ⟨o1, o2, o3⟩ := one hj1
      have hwz : val (ExecFloat.Binary.fma z (wd R j) (d64 wM1)) = val z - 1 := by
        rw [vw, o1]; push_cast; ring
      refine fk_near ?_ (by rw [hwz, hXz]; ring) hw' ?_
      · rw [k0 h0]
        have e : val (wd Lh j) + val (wd Ll j) = 0 := by rw [vh', vl', o2, o3]; norm_num
        rw [add_exact fT (by rw [e]; exact onGrid_zero), e]
      · rw [hwz, vz, gz]
        have hn : nz - 2 ^ 24 ≠ 0 := fun h => hx1 (by
          rw [hXz, vz, gz, show nz = 2 ^ 24 by omega]; norm_num)
        have h3 : (1 : ℝ) ≤ |((nz - 2 ^ 24 : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
        rw [show (nz : ℝ) / 2 ^ 24 - 1 = ((nz - 2 ^ 24 : ℤ) : ℝ) / 2 ^ 24 by push_cast; ring, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 24)]
        exact div_le_div_of_nonneg_right h3 (by positivity)
    · obtain ⟨o1, o2⟩ := other hj1 _ d1 d2
      refine far24 (fk_far D hw' el l3 hTe hs1 (.inl ⟨by exact_mod_cast h0, k0 h0, ?_⟩))
      rw [vw, hXz]
      rcases le_or_gt (val z) (33 / 32) with h | h
      · have := Mathri.Real.logb2_near hz0 h
        exact ⟨by linarith only [this, o1, o2], by linarith only [this, o2]⟩
      · have := Mathri.Real.logb2_far hz0 (le_trans (by linarith only [h]) (le_abs_self _))
        exact ⟨by linarith only [this, hw], by linarith only [this]⟩
  · exact far24 (fk_far D hw' el l3 hTe hs1 (.inr ⟨by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0, hke⟩))

end Mathri.Pow.F32.Fast
