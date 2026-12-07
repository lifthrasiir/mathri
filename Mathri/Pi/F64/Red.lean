/-
The reduction of the binary64 `sinpi`, `cospi` and `tanpi` (`Mathri.Pi.ppRed`, `ppRH`, `ppRL`):
for `2^-60 ≤ a < 2^52`, `a' = a - 2m` (`m = round(a/2)`), `y = 128·a'`, `K = round(y)` and
`t = y - K` are exact, and `rh + rl` is `t·π/128` to `2^-102` relative (`ppRed_spec`, `ppDD_spec`).
At a binary64 point `a ≥ 2^-60` with `2a` not an integer, `|sin(πa)|` and `|cos(πa)|` are at least
`2^-61` (`sin_pi_lower64`, `cos_pi_lower64`), as the kernel asks.
-/
import Mathri.Pi.F64.Fn
import Mathri.Pi.F32.Red
import Mathri.Real.PiBounds

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Words -/

/-- Flipping bit 63 of a word is IEEE negation. -/
theorem ofNatBits_xor_sign64 (y : Binary64) :
    (ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) ^^^ 0x8000000000000000#64).toNat) : Binary64) =
      -y := by
  apply Configured.Family.toModel_injective
  change Model.ofNatBits _ = ExecFloat.Binary.toModel (-y)
  rw [ExecFloat.Binary.toModel_neg]
  have hb : ExecFloat.Binary.toNatBits y = (ExecFloat.Binary.toModel y).bits.toNat := rfl
  rw [hb]
  generalize ExecFloat.Binary.toModel y = m
  simp only [Model.neg, Model.toggleSign, Model.ofNatBits]
  congr 1
  obtain ⟨b⟩ := m
  have key : ∀ c : BitVec 64, BitVec.ofNat 64
      (BitVec.ofNat 64 (BitVec.ofNat 64 c.toNat ^^^ 0x8000000000000000#64).toNat).toNat =
      c ^^^ BitVec.ofNat 64 (2 ^ 63) := by
    intro c; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  exact key b

theorem sign_mask64 (w : ℕ) (hw : w < 2 ^ 64) :
    (BitVec.ofNat 64 w &&& 0x8000000000000000#64) =
      if w < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.and_two_pow]
  split_ifs with h
  · have : w.testBit 63 = false := Nat.testBit_lt_two_pow h
    simp [this]
  · have : w.testBit 63 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    simp [this]

/-- The sign of `x` put on `d`: `d` for a positive word, `-d` for a negative one. -/
theorem xor_sign_eq (x d : Binary64) :
    (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) ^^^
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64)).toNat) : Binary64) =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then d else -d := by
  rw [sign_mask64 _ (toNatBits_lt64 x)]
  split_ifs
  · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 d),
      ExecFloat.Binary.ofNatBits_toNatBits]
  · exact ofNatBits_xor_sign64 d

/-- The word of `|x|` (bit 63 cleared) is finite of value `|x|`, off the subnormals and zeros. -/
theorem absw_spec {x : Binary64} (hx : Fin64 x) (he : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 0) :
    Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) = |val x| := by
  set a : Binary64 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63)
  have hw := toNatBits_lt64 x
  have ha : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
  have hfx := (fin_iff_word64 x).1 hx
  have hfa : Fin64 a := (fin_iff_word64 a).2 (by rw [ha]; omega)
  have hea : ExecFloat.Binary.toNatBits a / 2 ^ 52 % 2048 ≠ 0 := by rw [ha]; omega
  refine ⟨hfa, ?_⟩
  rw [val_of_word a hfa hea, val_of_word x hx he, ha]
  have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 63 = 0 := by omega
  have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 % 2 ^ 52 = ExecFloat.Binary.toNatBits x % 2 ^ 52 := by
    omega
  have h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52 % 2048 =
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 := by omega
  rw [h1, h2, h3]
  have hp : (0 : ℝ) ≤ ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) *
      2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by positivity
  simp only [show ¬ (0 = 1) from by norm_num, ite_false, one_mul]
  split_ifs
  · rw [mul_assoc, neg_one_mul, abs_neg, abs_of_nonneg hp]
  · rw [one_mul, abs_of_nonneg hp]

/-! ## The exact reduction -/

theorem ppConsts :
    (Fin64 (ExecFloat.Binary.ofNatBits wCd : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wCd : Binary64) = (6755399441055744 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wHalf : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wHalf : Binary64) = (1 / 2 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits w128d : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w128d : Binary64) = (128 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wP1 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wP1 : Binary64) = (7074237752028440 / 2 ^ 58 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wP2 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wP2 : Binary64) = (4967757600021511 / 2 ^ 112 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wPI : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wPI : Binary64) = (7074237752028440 / 2 ^ 51 : ℚ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

/-- A grid point minus a near integer is a grid point: `|w - M| ≤ 2^(E+1)` and, for `M ≠ 0`,
`|w| ≥ 2^E`, with `-1022 ≤ E ≤ 0`. -/
theorem sub_int_grid {w : ℝ} (hw : OnGrid w) {M : ℤ} {E : ℤ} (hE : -1022 ≤ E) (hE0 : E ≤ 0)
    (hwE : M ≠ 0 → (2 : ℝ) ^ E ≤ |w|) (h : |w - M| ≤ 2 ^ (E + 1)) : OnGrid (w - M) := by
  by_cases hM : M = 0
  · rw [hM, Int.cast_zero, sub_zero]; exact hw
  obtain ⟨n, hn⟩ := exists_int_of_le hw E (hwE hM)
  have hk : ((2 : ℝ) ^ (52 - E).toNat) * 2 ^ (E - 52) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    rw [show (((52 - E).toNat : ℕ) : ℤ) + (E - 52) = 0 by omega, zpow_zero]
  have e : w - M = ((n - M * 2 ^ (52 - E).toNat : ℤ) : ℝ) * 2 ^ (E - 52) := by
    rw [hn]; push_cast
    rw [sub_mul, mul_assoc (M : ℝ), hk, mul_one]
  rw [e]
  refine onGrid_of_int_le _ _ ?_ (by omega)
  have h2 : |((n - M * 2 ^ (52 - E).toNat : ℤ) : ℝ)| ≤ 2 ^ 53 := by
    have hp : (0 : ℝ) < 2 ^ (E - 52) := two_zpow_pos _
    rw [e, abs_mul, abs_of_pos hp] at h
    have h3 : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * 2 ^ (E - 52) := by
      rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [h3] at h
    exact le_of_mul_le_mul_right h hp
  exact_mod_cast h2

/-- Rounding to an integer by adding and subtracting `1.5·2^52`. -/
theorem rint_spec {z : Binary64} (hz : Fin64 z) (hb : |val z| ≤ 2 ^ 51) :
    ∃ M : ℤ, |val z - M| ≤ 1 / 2 ∧
      Fin64 (z + ExecFloat.Binary.ofNatBits wCd) ∧
      val (z + ExecFloat.Binary.ofNatBits wCd) = M + 6755399441055744 ∧
      Fin64 ((z + ExecFloat.Binary.ofNatBits wCd) - ExecFloat.Binary.ofNatBits wCd) ∧
      val ((z + ExecFloat.Binary.ofNatBits wCd) - ExecFloat.Binary.ofNatBits wCd) = M := by
  obtain ⟨⟨hCf, hCv⟩, -⟩ := ppConsts
  push_cast at hCv
  set C : Binary64 := ExecFloat.Binary.ofNatBits wCd
  set Z := val z
  rw [abs_le] at hb
  have hkff : Fin64 (z + C) := add_fin hz hCf (by
    rw [hCv]; refine fin_le ?_
    rw [abs_le]; constructor <;> linarith)
  have hkfv : val (z + C) = Model.roundAt fmt (Z + 6755399441055744) := by rw [add_val hkff, hCv]
  set w := Z + 6755399441055744 with hw
  have hn0 : |((round w : ℤ) : ℝ) - w| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round w
  have hrw : |(round w : ℤ)| ≤ 2 ^ 53 := by
    rw [abs_le] at hn0
    have h1 : ((round w : ℤ) : ℝ) < 2 ^ 53 + 1 := by linarith
    have h2 : (0 : ℝ) < ((round w : ℤ) : ℝ) := by linarith
    have h1' : (round w : ℤ) < 2 ^ 53 + 1 := by exact_mod_cast h1
    have h2' : (0 : ℤ) < round w := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have hg : OnGrid ((round w : ℤ) : ℝ) := by
    have := onGrid_of_int_le (round w) 0 hrw (by norm_num)
    simpa using this
  have hkfn : |val (z + C) - w| ≤ 1 / 2 := by rw [hkfv]; exact (round_nearest hg w).trans hn0
  have hkfr : 4503599627370496 ≤ val (z + C) := by
    have h52 := round_nearest (onGrid_int 4503599627370496 (by norm_num)) w
    rw [← hkfv] at h52
    push_cast at h52
    rw [abs_of_nonpos (by linarith : (4503599627370496 : ℝ) - w ≤ 0)] at h52
    rw [abs_le] at h52; linarith
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val (z + C) = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hkff) 52 (by
      rw [abs_of_pos (by linarith only [hkfr])]; norm_num; linarith only [hkfr])
    exact ⟨n, by rw [hn]; norm_num⟩
  refine ⟨N - 6755399441055744, ?_, hkff, by rw [hN]; push_cast; ring, ?_⟩
  · push_cast; rw [← hN]
    rw [show Z - (val (z + C) - 6755399441055744) = -(val (z + C) - w) by rw [hw]; ring, abs_neg]
    exact hkfn
  have hMb : |((N - 6755399441055744 : ℤ) : ℝ)| < 2 ^ 53 := by
    push_cast; rw [← hN]; rw [abs_le] at hkfn; rw [abs_lt]; constructor <;> linarith
  have hf' : Fin64 (z + C - C) := sub_fin hkff hCf (by
    rw [hCv, hN]; refine fin_le ?_
    have : (N : ℝ) - 6755399441055744 = ((N - 6755399441055744 : ℤ) : ℝ) := by push_cast; ring
    rw [this]; linarith [hMb])
  refine ⟨hf', ?_⟩
  rw [sub_val hf', hCv, hN]
  have : (N : ℝ) - 6755399441055744 = ((N - 6755399441055744 : ℤ) : ℝ) := by push_cast; ring
  rw [this]
  exact roundAt_of_onGrid (onGrid_int _ (by exact_mod_cast hMb))

/-- A grid point times `2^k`, `k ≥ 0`, is a grid point. -/
theorem onGrid_mul_pow {v : ℝ} (hv : OnGrid v) (k : ℕ) : OnGrid (v * 2 ^ k) := by
  obtain ⟨m, e, rfl, hm, he⟩ := hv
  refine ⟨m, e + k, ?_, hm, by omega⟩
  rw [zpow_add₀ (by norm_num), zpow_natCast]; ring

set_option maxRecDepth 10000 in
/-- Half a grid point of at least `2^-100` is a grid point. -/
theorem onGrid_half {v : ℝ} (hv : OnGrid v) (hE : (2 : ℝ) ^ (-100 : ℤ) ≤ |v|) : OnGrid (v * (1 / 2)) := by
  obtain ⟨m, e, rfl, hm, he⟩ := hv
  have he' : -160 ≤ e := by
    by_contra h
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-161 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    rw [abs_mul, abs_of_pos (two_zpow_pos e)] at hE
    have h3a := mul_le_mul_of_nonneg_left h1 (abs_nonneg (m : ℝ))
    have h3b := mul_lt_mul_of_pos_right h2 (two_zpow_pos (-161))
    have h4 : (2 : ℝ) ^ 53 * 2 ^ (-161 : ℤ) = 2 ^ (-108 : ℤ) := by
      rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    have h5 : (2 : ℝ) ^ (-108 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  refine ⟨m, e - 1, ?_, hm, by omega⟩
  rw [zpow_sub₀ (by norm_num), zpow_one]; ring

set_option maxHeartbeats 1000000 in
/-- **The reduction is exact**: at `2^-60 ≤ a < 2^52`, with `m = round(a/2)` and `K = round(128·(a -
2m))`, `t = 128·(a - 2m) - K`, a multiple of `2^-105`, and the index is `K` modulo 256. -/
theorem ppRed_spec {a : Binary64} (ha : Fin64 a) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a)
    (hhi : val a < 2 ^ 52) :
    ∃ K m : ℤ, ((ppIdx (ppRed a).2).toNat : ℤ) % 256 = K % 256 ∧ Fin64 (ppRed a).1 ∧
      val (ppRed a).1 = 128 * (val a - 2 * m) - K ∧ |128 * (val a - 2 * m) - K| ≤ 1 / 2 ∧
      |val a - 2 * m| ≤ 1 ∧ ∃ z : ℤ, val (ppRed a).1 = z * 2 ^ (-105 : ℤ) := by
  obtain ⟨⟨hCf, hCv⟩, ⟨hHf, hHv⟩, ⟨h128f, h128v⟩, -⟩ := ppConsts
  push_cast at hCv hHv h128v
  set A := val a with hA
  set C : Binary64 := ExecFloat.Binary.ofNatBits wCd
  have hA0 : 0 < A := lt_of_lt_of_le (two_zpow_pos _) hlo
  have hgA := onGrid_val ha
  -- h = a/2
  have hhf : Fin64 (a * ExecFloat.Binary.ofNatBits wHalf) := mul_fin ha hHf (by
    rw [hHv]; refine fin_le ?_; rw [abs_of_pos (by positivity)]; linarith)
  have hhv : val (a * ExecFloat.Binary.ofNatBits wHalf) = A / 2 := by
    rw [mul_exact hhf (by
      rw [hHv]
      exact onGrid_half hgA (by
        rw [abs_of_pos hA0]
        exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hlo)), hHv]; ring
  set h := a * ExecFloat.Binary.ofNatBits wHalf
  -- n2 = round(a/2)
  obtain ⟨M, hM, -, -, hn2f, hn2v⟩ := rint_spec hhf (by
    rw [hhv, abs_of_pos (by positivity)]; linarith)
  set n2 := h + C - C
  have hM0 : 0 ≤ M := by
    have : (-1 : ℝ) < M := by rw [hhv, abs_le] at hM; linarith
    have : (-1 : ℤ) < M := by exact_mod_cast this
    omega
  have hMb : (M : ℝ) ≤ 2 ^ 51 + 1 := by rw [hhv, abs_le] at hM; linarith
  -- n2 + n2 = 2m
  have h2Mg : OnGrid (2 * (M : ℝ)) := by
    have := onGrid_int (2 * M) (by
      have : (2 * M : ℤ) ≤ 2 ^ 52 + 2 := by
        have : (M : ℤ) ≤ 2 ^ 51 + 1 := by exact_mod_cast hMb
        omega
      rw [abs_of_nonneg (by omega)]; omega)
    simpa using this
  have h2f : Fin64 (n2 + n2) := add_fin hn2f hn2f (by
    rw [hn2v]; refine fin_le ?_; rw [abs_of_nonneg (by positivity)]; linarith)
  have h2v : val (n2 + n2) = 2 * M := by
    rw [add_exact h2f (by rw [hn2v]; rw [show (M : ℝ) + M = 2 * M by ring]; exact h2Mg), hn2v]; ring
  -- a2 = a - 2m
  have hrA : |A - 2 * M| ≤ 1 := by
    rw [hhv] at hM
    have : A - 2 * M = 2 * (A / 2 - M) := by ring
    rw [this, abs_mul, abs_two]; linarith
  have ha2g : OnGrid (A - 2 * M) := by
    have := sub_int_grid hgA (M := 2 * M) (E := 0) (by norm_num) le_rfl (fun h2 => by
      have hM1 : (1 : ℝ) ≤ M := by
        have : (1 : ℤ) ≤ M := by omega
        exact_mod_cast this
      rw [zpow_zero, abs_of_pos hA0]
      rw [hhv, abs_le] at hM; linarith) (by push_cast; norm_num; exact hrA.trans (by norm_num))
    simpa using this
  have ha2f : Fin64 (a - (n2 + n2)) := sub_fin ha h2f (by
    rw [h2v]; exact fin_le (by linarith [abs_le.1 hrA]))
  have ha2v : val (a - (n2 + n2)) = A - 2 * M := by
    rw [sub_exact ha2f (by rw [h2v]; exact ha2g), h2v]
  set a2 := a - (n2 + n2)
  -- y = 128·a2
  have hyf : Fin64 (a2 * ExecFloat.Binary.ofNatBits w128d) := mul_fin ha2f h128f (by
    rw [ha2v, h128v]; refine fin_le ?_
    rw [abs_mul]; norm_num; linarith)
  have hyv : val (a2 * ExecFloat.Binary.ofNatBits w128d) = 128 * (A - 2 * M) := by
    rw [mul_exact hyf (by
      rw [ha2v, h128v]
      have := onGrid_mul_pow ha2g 7
      norm_num at this ⊢; exact this), ha2v, h128v]; ring
  set y := a2 * ExecFloat.Binary.ofNatBits w128d
  have hyb : |128 * (A - 2 * M)| ≤ 128 := by
    rw [abs_mul]; norm_num; linarith
  -- K = round(y)
  obtain ⟨K, hK, hkff, hkfv, hkf'f, hkf'v⟩ := rint_spec hyf (by rw [hyv]; linarith)
  rw [hyv] at hK
  have hKb : |K| ≤ 129 := by
    have : |(K : ℝ)| ≤ 129 := by
      rw [abs_le] at hK hyb ⊢; constructor <;> linarith
    exact_mod_cast this
  set kf := y + C
  refine ⟨K, M, ?_, ?_⟩
  · -- the index
    have hw := toNatBits_int kf hkff (K + 6755399441055744) (by rw [hkfv]; push_cast; ring)
      (by rw [abs_le] at hKb; omega) (by rw [abs_le] at hKb; omega)
    unfold ppIdx
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := toNatBits_lt64 kf
    change ((ExecFloat.Binary.toNatBits kf % 2 ^ 64 % 2 ^ 32 : ℕ) : ℤ) % 256 = K % 256
    omega
  -- t = y - K
  have htg : OnGrid (128 * (A - 2 * M) - K) := by
    refine sub_int_grid (onGrid_val hyf |> fun h => hyv ▸ h) (E := -1) (by norm_num) (by norm_num)
      (fun hK0 => ?_) (hK.trans (by norm_num))
    have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
    have := abs_sub_abs_le_abs_sub (K : ℝ) (128 * (A - 2 * M))
    rw [abs_sub_comm] at this
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith
  have htf : Fin64 (y - (kf - C)) := sub_fin hyf hkf'f (by
    rw [hyv, hkf'v]; exact fin_le (by linarith [abs_le.1 hK]))
  have htv : val (y - (kf - C)) = 128 * (A - 2 * M) - K := by
    rw [sub_exact htf (by rw [hyv, hkf'v]; exact htg), hyv, hkf'v]
  refine ⟨htf, htv, hK, hrA, ?_⟩
  obtain ⟨n, hn⟩ := exists_int_of_le hgA (-60) (by rw [abs_of_pos hA0]; exact hlo)
  refine ⟨n - (256 * M + K) * 2 ^ 105, ?_⟩
  change val (y - (kf - C)) = _
  rw [htv, hA, hn, show (-60 - 52 : ℤ) = -112 by norm_num]; push_cast
  rw [show (2 : ℝ) ^ (-112 : ℤ) = 1 / 2 ^ 112 by norm_num,
    show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num]
  ring

/-! ## `t·π/128` as a double-double -/

theorem pp_pi_dd : |(7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112 : ℝ) - Real.pi / 128| ≤
    1 / 2 ^ 114 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  simp only [Mathri.Real.piLo, Mathri.Real.piHi] at h1 h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- **The double-double `rh + rl` is `t·π/128` to `2^-102` relative**, with the bounds the kernel
asks, for `|t| ≤ 1/2` a multiple of `2^-105`. -/
theorem ppDD_spec {t : Binary64} (ht : Fin64 t) (htb : |val t| ≤ 1 / 2)
    (hz : ∃ z : ℤ, val t = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppRH t) ∧ Fin64 (ppRL t) ∧ |val (ppRH t)| ≤ 1 / 80 ∧
      |val (ppRL t)| ≤ 1 / 2 ^ 51 * |val (ppRH t)| + 1 / 2 ^ 76 ∧
      (val (ppRH t) = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppRH t)|) ∧
      |val (ppRH t) + val (ppRL t) - val t * Real.pi / 128| ≤
        1 / 2 ^ 102 * |val t * Real.pi / 128| + 1 / 2 ^ 128 := by
  obtain ⟨-, -, -, ⟨hP1f, hP1v⟩, ⟨hP2f, hP2v⟩, -⟩ := ppConsts
  push_cast at hP1v hP2v
  set T := val t with hT
  set P1 : Binary64 := ExecFloat.Binary.ofNatBits wP1
  set P2 : Binary64 := ExecFloat.Binary.ofNatBits wP2
  have hη : (0 : ℝ) ≤ η ∧ η ≤ 1 / 2 ^ 200 := by
    refine ⟨(two_zpow_pos _).le, ?_⟩
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by norm_num
  set X := |T| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  -- rh
  have hrhf : Fin64 (t * P1) := mul_fin ht hP1f (by
    rw [hP1v]; refine fin_le ?_; rw [abs_mul]; norm_num; nlinarith)
  have hrhv : val (t * P1) = Model.roundAt fmt (T * (7074237752028440 / 2 ^ 58)) := by
    rw [mul_val hrhf, hP1v]
  have hTP1 : |T * (7074237752028440 / 2 ^ 58)| = X * (7074237752028440 / 2 ^ 58) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)]
  have ehr := roundAt_err (T * (7074237752028440 / 2 ^ 58))
  rw [← hrhv, hTP1, hu] at ehr
  set rh := val (t * P1) with hrh
  -- e1 = t·P1 - rh, exactly
  have hng : Fin64 (-(t * P1)) := neg_fin hrhf
  have he1g : OnGrid (T * (7074237752028440 / 2 ^ 58) + -rh) := by
    by_cases hT0 : T = 0
    · rw [hrhv, hT0]; simp only [zero_mul, Model.roundAt_zero, neg_zero, add_zero]
      exact onGrid_zero
    obtain ⟨z, hz⟩ := hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact hT0 hz
    have hTlo : (2 : ℝ) ^ (-105 : ℤ) ≤ |T| := by
      rw [hz, abs_mul, abs_of_pos (two_zpow_pos _)]
      have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      nlinarith [two_zpow_pos (-105 : ℤ)]
    have := mul_err_onGrid (onGrid_val ht) (hP1v ▸ onGrid_val hP1f) hTlo (Eb := -6) (by
      rw [abs_of_pos (by norm_num)]; norm_num) (by norm_num)
    rw [← hrhv] at this
    have := onGrid_neg this
    rw [show -(rh - T * (7074237752028440 / 2 ^ 58)) = T * (7074237752028440 / 2 ^ 58) + -rh by ring]
      at this
    exact this
  have he1f : Fin64 (ExecFloat.Binary.fma t P1 (-(t * P1))) := fma_fin ht hP1f hng (by
    rw [hP1v, val_neg hrhf]; refine fin_le ?_
    have := abs_le.1 ehr; rw [abs_le]
    have := abs_le.1 htb
    constructor <;> nlinarith)
  have he1v : val (ExecFloat.Binary.fma t P1 (-(t * P1))) = T * (7074237752028440 / 2 ^ 58) - rh := by
    rw [fma_exact he1f (by rw [hP1v, val_neg hrhf]; exact he1g), hP1v, val_neg hrhf]; ring
  -- rl = RN(t·P2 + e1)
  set sv := T * (4967757600021511 / 2 ^ 112) + (T * (7074237752028440 / 2 ^ 58) - rh) with hsv
  have hTP2 : |T * (4967757600021511 / 2 ^ 112)| = X * (4967757600021511 / 2 ^ 112) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 2 ^ 112)]
  have hsb : |sv| ≤ X * (4967757600021511 / 2 ^ 112) + (1 / 2 ^ 53 * (X * (7074237752028440 / 2 ^ 58)) + η) := by
    have := abs_add_le (T * (4967757600021511 / 2 ^ 112)) (T * (7074237752028440 / 2 ^ 58) - rh)
    rw [hTP2, abs_sub_comm, ← hsv] at this; linarith
  have hrlf : Fin64 (ExecFloat.Binary.fma t P2 (ExecFloat.Binary.fma t P1 (-(t * P1)))) :=
    fma_fin ht hP2f he1f (by
      rw [hP2v, he1v, ← hsv]; refine fin_le ?_
      have : X ≤ 1 / 2 := htb
      linarith [hη.2])
  have hrlv : val (ExecFloat.Binary.fma t P2 (ExecFloat.Binary.fma t P1 (-(t * P1)))) =
      Model.roundAt fmt sv := by rw [fma_val hrlf, hP2v, he1v]
  have ehl := roundAt_err sv
  rw [← hrlv, hu] at ehl
  set rl := val (ExecFloat.Binary.fma t P2 (ExecFloat.Binary.fma t P1 (-(t * P1))))
  have hpi := pp_pi_dd
  have hpi0 : (0 : ℝ) < Real.pi / 128 := by positivity
  have hpi1 : (7074237752028440 / 2 ^ 58 : ℝ) - 1 / 2 ^ 114 ≤ Real.pi / 128 := by
    rw [abs_le] at hpi; linarith
  have hsa := abs_nonneg sv
  have hrha := abs_nonneg (rh - T * (7074237752028440 / 2 ^ 58))
  rw [show val (ppRH t) = rh from rfl, show val (ppRL t) = rl from rfl]
  refine ⟨hrhf, hrlf, ?_, ?_, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub rh (T * (7074237752028440 / 2 ^ 58))
    rw [hTP1] at this
    have : X ≤ 1 / 2 := htb
    linarith
  · have h1 := abs_sub_abs_le_abs_sub rl sv
    have h2 := abs_sub_abs_le_abs_sub (T * (7074237752028440 / 2 ^ 58)) rh
    rw [hTP1, abs_sub_comm] at h2
    nlinarith
  · by_cases hT0 : T = 0
    · left; rw [hrhv, hT0, zero_mul, Model.roundAt_zero]
    right
    obtain ⟨z, hz⟩ := hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact hT0 hz
    have hTlo : (1 : ℝ) / 2 ^ 105 ≤ X := by
      rw [hX, hz, abs_mul, abs_of_pos (two_zpow_pos _)]
      have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      rw [show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num]
      nlinarith
    have := abs_sub_abs_le_abs_sub (T * (7074237752028440 / 2 ^ 58)) rh
    rw [hTP1, abs_sub_comm] at this
    nlinarith
  · have e : rh + rl - T * Real.pi / 128 =
        T * ((7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112) - Real.pi / 128) + (rl - sv) := by
      rw [hsv]; ring
    have h1 : |T * ((7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112) - Real.pi / 128)| ≤
        X * (1 / 2 ^ 114) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hpi hX0
    have h2 : |T * Real.pi / 128| = X * (Real.pi / 128) := by
      rw [mul_div_assoc, abs_mul, abs_of_pos hpi0]
    rw [e, h2]
    have := abs_add_le (T * ((7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112) - Real.pi / 128))
      (rl - sv)
    nlinarith

/-! ## Lower bounds at binary64 points -/

/-- `|sin(πa)| ≥ 2^-61` at a binary64 point `a ≥ 2^-60` that is not an integer. -/
theorem sin_pi_lower64 {A : ℝ} (hg : OnGrid A) (hA : (2 : ℝ) ^ (-60 : ℤ) ≤ A) (hn : ∀ n : ℤ, A ≠ n) :
    1 / 2 ^ 61 ≤ |Real.sin (Real.pi * A)| := by
  set n := round A
  set r := A - n with hr
  have hr2 : |r| ≤ 1 / 2 := abs_sub_round _
  have hr0 : r ≠ 0 := by intro h; exact hn n (by linarith)
  have h2 := sin_pi_ge hr2
  have e : Real.sin (Real.pi * A) = Real.sin (Real.pi * r + n * Real.pi) := by congr 1; rw [hr]; ring
  have hpm : |((-1 : ℝ)) ^ n| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [e, Real.sin_add_int_mul_pi, abs_mul, hpm, one_mul]
  have hA0 : 0 < A := lt_of_lt_of_le (two_zpow_pos _) hA
  by_cases hn0 : n = 0
  · have : r = A := by rw [hr, hn0]; simp
    rw [this, abs_of_pos hA0] at h2
    rw [this]
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num] at hA
    linarith
  have hA1 : (2 : ℝ) ^ (-1 : ℤ) ≤ |A| := by
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have := abs_sub_abs_le_abs_sub (n : ℝ) A
    rw [abs_sub_comm] at this
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith
  obtain ⟨N, hN⟩ := exists_int_of_le hg (-1) hA1
  have hrg : r = (N - n * 2 ^ 53 : ℤ) * 2 ^ (-53 : ℤ) := by
    rw [hr, hN, show (-1 - 52 : ℤ) = -53 by norm_num]; push_cast
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    field_simp; ring
  have h1 := ge_of_mul_pow hrg hr0
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h1
  linarith

/-- `|cos(πa)| ≥ 2^-61` at a binary64 point `0 ≤ a` that is not an odd multiple of `1/2`. -/
theorem cos_pi_lower64 {A : ℝ} (hg : OnGrid A) (h0 : 0 ≤ A) (hn : ∀ n : ℤ, A ≠ n + 1 / 2) :
    1 / 2 ^ 61 ≤ |Real.cos (Real.pi * A)| := by
  rcases lt_or_ge A (1 / 4) with hs | hs
  · have := sin_pi_ge (r := 1 / 2 - A) (by rw [abs_le]; constructor <;> linarith)
    rw [show Real.pi * (1 / 2 - A) = Real.pi / 2 - Real.pi * A by ring, Real.sin_pi_div_two_sub,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - A)] at this
    linarith
  · obtain ⟨z, hz⟩ := exists_int_of_le hg (-2) (by
      rw [abs_of_nonneg h0]; norm_num; linarith)
    set m := round (A - 1 / 2)
    set r := A - 1 / 2 - m with hr
    have hr2 : |r| ≤ 1 / 2 := abs_sub_round _
    have hr0 : r ≠ 0 := by intro h; exact hn m (by linarith)
    have hrg : r = (z - (2 * m + 1) * 2 ^ 53 : ℤ) * 2 ^ (-54 : ℤ) := by
      rw [hr, hz, show (-2 - 52 : ℤ) = -54 by norm_num]; push_cast
      rw [show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num]
      field_simp; ring
    have h1 := ge_of_mul_pow hrg hr0
    have h2 := sin_pi_ge hr2
    have e : Real.cos (Real.pi * A) = Real.cos (Real.pi * r + Real.pi / 2 + m * Real.pi) := by
      congr 1; rw [hr]; ring
    have hpm : |((-1 : ℝ)) ^ m| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [e, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, abs_mul, hpm, one_mul, abs_neg]
    rw [show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num] at h1
    linarith

end Mathri.Pi
