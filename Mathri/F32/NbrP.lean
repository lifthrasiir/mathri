/-
The ends of a positive binary32 result, from `2^-149` to just below `2^128`, out of a binary64 kernel value
`y` of known error, in round-to-nearest: `lo = (float)(y - w₁)` and `hi = (float)(y + w₂)`, for `w₁` and `w₂`
a little less than half a binary32 unit of `y` (`nbrW`; below `2^-126` the unit stays `2^-149`). When the word
of `hi` follows that of `lo`, the exact value is strictly between them (`nbr_enclX32C`). `nbrF32F` forms the
ends with one FMA each (`nbr_enclX32F`).

At a power of two, where the unit changes, `w₁` takes the unit of `y·(1 - 2^-25)` and `w₂` that of
`y·(1 + 2^-26)`. So a `y` as near to `2^k` as `2^-46` of it passes too, on either side; with one `w`
(`Mathri.F32.Nbr`), one next to `2^k` fails from a unit away.
-/
module

public import Mathri.F32.Directed
public import Mathri.F64.Cvt
public import Mathri.F64.Nbr
public import Mathri.IR
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.EFT
import Mathri.F32.EndsX
import Mathri.F32.Interval
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (rndF nbrHalf d64)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The word of `2^-150·(1 - 2^-23)`, the least `w`: for the subnormal numbers. -/
def wNbrMin : Nat := 0x368fffffc0000000

/-- `24·2^52 + δ·2^53` for `δ = 2^-23`. -/
def wNbrK : BitVec 64 := 0x0180000040000000#64

/-- The half unit of the binade of the binary64 word `b`, `2^i·(1 - 2^-23)`, before the least one. -/
def nbrW0 (b : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((b &&& 0x7ff0000000000000#64) - wNbrK).toNat

/-- `w` for the binary64 word `b`. -/
def nbrW (b : BitVec 64) : Binary64 := if nbrW0 b < d64 wNbrMin then d64 wNbrMin else nbrW0 b

/-- The ends `(float)(y - w₁)` and `(float)(y + w₂)`. -/
def nbrF32C (y : Binary64) : Binary32 × Binary32 :=
  (rndF (y - nbrW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) - 0x8000000#64)),
    rndF (y + nbrW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + 0x8000000#64)))

/-- `2^(i+24)` for the binary64 word `b`, `2^i` the half unit of its binade, or `2^-126`: `w` by the
constant `2^-24·(1 - 2^-23)`, with which an FMA forms the ends. -/
def nbrE (b : BitVec 64) : Binary64 :=
  if (ExecFloat.Binary.ofNatBits (b &&& 0x7ff0000000000000#64).toNat : Binary64) < d64 0x3810000000000000
  then d64 0x3810000000000000 else ExecFloat.Binary.ofNatBits (b &&& 0x7ff0000000000000#64).toNat

/-- The word of `2^-24·(1 - 2^-23)`. -/
def wNbrC : Nat := 0x3e6fffffc0000000

/-- The ends by FMA. -/
def nbrF32F (y : Binary64) : Binary32 × Binary32 :=
  (rndF (ExecFloat.Binary.fma (-nbrE (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) - 0x8000000#64))
      (d64 wNbrC) y),
    rndF (ExecFloat.Binary.fma (nbrE (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + 0x8000000#64))
      (d64 wNbrC) y))

/-- The test: the word of `hi` is that of `lo` plus one. -/
def nbrNext (lo hi : Binary32) : Prop :=
  BitVec.ofNat 32 (ExecFloat.Binary.toNatBits hi) - BitVec.ofNat 32 (ExecFloat.Binary.toNatBits lo) = 1#32

instance (lo hi : Binary32) : Decidable (nbrNext lo hi) := by unfold nbrNext; infer_instance

/-- The ends where they pass the test, `z` elsewhere. -/
def nbrSelC (p z : Binary32 × Binary32) : Binary32 × Binary32 := if nbrNext p.1 p.2 then p else z

theorem nbrSelC_enclX {p z : Binary32 × Binary32} {Y : ℝ} (hp : nbrNext p.1 p.2 → EnclX p.1 p.2 Y)
    (hz : EnclX z.1 z.2 Y) : EnclX (nbrSelC p z).1 (nbrSelC p z).2 Y := by
  unfold nbrSelC
  split_ifs with h
  · exact hp h
  · exact hz

/-! ## The half units -/

/-- `w` for a word `b` in the binade from `2^(E - 1023)`. -/
private theorem nbrW_spec {b : BitVec 64} (h1 : 800 * 2 ^ 52 ≤ b.toNat) (h2 : b.toNat < 2047 * 2 ^ 52) :
    F64.Fin64 (nbrW b) ∧ ∃ i : ℤ, F64.val (nbrW b) = 2 ^ i * (1 - 1 / 2 ^ 23) ∧
      (i + 1047 ≤ (b.toNat / 2 ^ 52 : ℕ) ∨ i = -150) := by
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits b.toNat : Binary64) = b.toNat :=
    F64.toNatBits_ofNatBits64 _ b.isLt
  have fb : F64.Fin64 (ExecFloat.Binary.ofNatBits b.toNat : Binary64) :=
    F64.fin_ofNatBits _ b.isLt (by omega)
  have vb := F64.val_word fb (by rw [hb]; omega)
  rw [hb, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at vb
  obtain ⟨b1, b2⟩ := F64.wordAbs_bounds b.toNat
  obtain ⟨fw, i, vw, i1, -⟩ := F64.nbrHalf_spec' (k := 24) (K := wNbrK) (D := 2 ^ 30) (by norm_num)
    (by decide) (by norm_num) (by norm_num) fb (by
      rw [vb, abs_of_pos (F64.wordAbs_pos _)]
      exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans b1)
  rw [vb, abs_of_pos (F64.wordAbs_pos _)] at i1
  have e0 : nbrHalf wNbrK (ExecFloat.Binary.ofNatBits b.toNat) = nbrW0 b := by
    unfold nbrHalf nbrW0
    rw [hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e0] at fw vw
  have vw' : F64.val (nbrW0 b) = 2 ^ i * (1 - 1 / 2 ^ 23) := by rw [vw]; norm_num
  obtain ⟨fm, vm⟩ := F64.of_decodes (w := wNbrMin) (q := (1 - 1 / 2 ^ 23) / 2 ^ 150) (by decide +kernel)
  have vm' : F64.val (d64 wNbrMin) = 2 ^ (-150 : ℤ) * (1 - 1 / 2 ^ 23) := by rw [vm]; push_cast; norm_num
  unfold nbrW
  split_ifs
  · exact ⟨fm, -150, vm', .inr rfl⟩
  · refine ⟨fw, i, vw', .inl ?_⟩
    have h3 : (2 : ℝ) ^ (i + 24) < 2 ^ (((b.toNat / 2 ^ 52 : ℕ) : ℤ) - 1022) := by
      rw [zpow_add₀ (by norm_num), show (2 : ℝ) ^ (24 : ℤ) = 2 ^ 24 by norm_cast]
      exact i1.trans_lt b2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    omega

/-- `nbrE` for a word `b` in the binade from `2^(E - 1023)`. -/
private theorem nbrE_spec {b : BitVec 64} (h1 : 800 * 2 ^ 52 ≤ b.toNat) (h2 : b.toNat < 2047 * 2 ^ 52) :
    F64.Fin64 (nbrE b) ∧ ∃ i : ℤ, F64.val (nbrE b) = 2 ^ i * 2 ^ 24 ∧
      (i + 1047 ≤ (b.toNat / 2 ^ 52 : ℕ) ∨ i = -150) := by
  have hm : (b &&& 0x7ff0000000000000#64).toNat = b.toNat / 2 ^ 52 * 2 ^ 52 := by
    have h : b.toNat &&& ((2 ^ 11 - 1) <<< 52) = ((b.toNat >>> 52) &&& (2 ^ 11 - 1)) <<< 52 := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases k : 52 ≤ i
      · simp only [k, decide_true, Bool.true_and, Nat.add_sub_cancel' k]
      · simp only [k, decide_false, Bool.false_and, Bool.and_false]
    rw [BitVec.toNat_and, show (0x7ff0000000000000#64).toNat = (2 ^ 11 - 1) <<< 52 by decide, h,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨E, hE⟩ : ∃ E, E = b.toNat / 2 ^ 52 := ⟨_, rfl⟩
  rw [← hE] at hm ⊢
  unfold nbrE
  rw [hm]
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) = E * 2 ^ 52 :=
    F64.toNatBits_ofNatBits64 _ (by omega)
  have fb : F64.Fin64 (ExecFloat.Binary.ofNatBits (E * 2 ^ 52) : Binary64) :=
    F64.fin_ofNatBits _ (by omega) (by omega)
  have vb := F64.val_word fb (by rw [hb]; omega)
  rw [hb, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at vb
  obtain ⟨fm, vm⟩ := F64.of_decodes (w := 0x3810000000000000) (q := 1 / 2 ^ 126) (by decide +kernel)
  split_ifs
  · refine ⟨fm, -150, ?_, .inr rfl⟩
    rw [d64, vm]; push_cast; norm_num
  · refine ⟨fb, (E : ℤ) - 1047, ?_, .inl (by omega)⟩
    rw [vb]; unfold F64.wordAbs
    rw [show E * 2 ^ 52 / 2 ^ 52 = E by omega, show E * 2 ^ 52 % 2 ^ 52 = 0 by omega,
      show (E : ℤ) - 1047 = (E : ℤ) - 1075 + 28 by ring, zpow_add₀ (by norm_num)]
    norm_num; ring

private theorem wordAbs_le {a c : ℕ} (ha : 2 ^ 52 ≤ a) (h : a ≤ c) : F64.wordAbs a ≤ F64.wordAbs c := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (F64.wordAbs_lt ha h).le

/-- The lower half unit `2^i` is `2^-150`, or `y ≥ 2^(i+24)·(1 + 2^-25)`. -/
private theorem lo_spec {n : ℕ} (h1 : 801 * 2 ^ 52 ≤ n) {i : ℤ}
    (hi : i + 1047 ≤ ((n - 2 ^ 27) / 2 ^ 52 : ℕ)) : (2 : ℝ) ^ i * (2 ^ 24 + 1 / 2) ≤ F64.wordAbs n := by
  obtain ⟨E, hE⟩ : ∃ E, E = (n - 2 ^ 27) / 2 ^ 52 := ⟨_, rfl⟩
  rw [← hE] at hi
  refine le_trans ?_ (wordAbs_le (a := E * 2 ^ 52 + 2 ^ 27) (by omega) (by omega))
  unfold F64.wordAbs
  rw [show (E * 2 ^ 52 + 2 ^ 27) / 2 ^ 52 = E by omega, show (E * 2 ^ 52 + 2 ^ 27) % 2 ^ 52 = 2 ^ 27 by omega]
  have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i ≤ (E : ℤ) - 1075 + 28 by omega)
  rw [zpow_add₀ (by norm_num)] at h
  refine (mul_le_mul_of_nonneg_right h (by norm_num)).trans (le_of_eq ?_)
  push_cast; rw [mul_comm _ ((2 : ℝ) ^ ((E : ℤ) - 1075)), mul_assoc]; norm_num

/-- The upper half unit `2^i` is `2^-150`, or `y ≥ 2^(i+24)·(1 - 2^-26)`. -/
private theorem hi_spec {n : ℕ} (h1 : 801 * 2 ^ 52 ≤ n) {i : ℤ}
    (hi : i + 1047 ≤ ((n + 2 ^ 27) / 2 ^ 52 : ℕ)) : (2 : ℝ) ^ i * (2 ^ 24 - 1 / 4) ≤ F64.wordAbs n := by
  obtain ⟨E, hE⟩ : ∃ E, E + 1 = (n + 2 ^ 27) / 2 ^ 52 := ⟨(n + 2 ^ 27) / 2 ^ 52 - 1, by omega⟩
  rw [← hE] at hi
  refine le_trans ?_ (wordAbs_le (a := E * 2 ^ 52 + (2 ^ 52 - 2 ^ 27)) (by omega) (by omega))
  unfold F64.wordAbs
  rw [show (E * 2 ^ 52 + (2 ^ 52 - 2 ^ 27)) / 2 ^ 52 = E by omega,
    show (E * 2 ^ 52 + (2 ^ 52 - 2 ^ 27)) % 2 ^ 52 = 2 ^ 52 - 2 ^ 27 by omega]
  have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i ≤ (E : ℤ) - 1075 + 29 by omega)
  rw [zpow_add₀ (by norm_num)] at h
  refine (mul_le_mul_of_nonneg_right h (by norm_num)).trans (le_of_eq ?_)
  rw [mul_comm _ ((2 : ℝ) ^ ((E : ℤ) - 1075)), mul_assoc]; norm_num

/-! ## The enclosure -/

/-- A value that rounds to `g` rather than to `g'`, `2s` above it, is at most `s` above `g`. -/
private theorem le_mid {g g' s z r : ℝ} (hs : 0 < s) (hg : g' = g + 2 * s) (hr : r = g)
    (h : |r - z| ≤ |g' - z|) : z ≤ g + s := by
  by_contra hc
  rw [hr, abs_of_neg (by linarith only [hc, hs])] at h
  rcases le_abs.1 h with h | h <;> linarith only [h, hc, hg, hs]

private theorem mid_le {g g' s z r : ℝ} (hs : 0 < s) (hg : g' = g - 2 * s) (hr : r = g)
    (h : |r - z| ≤ |g' - z|) : g - s ≤ z := by
  by_contra hc
  rw [hr, abs_of_pos (by linarith only [hc, hs])] at h
  rcases le_abs.1 h with h | h <;> linarith only [h, hc, hg, hs]

/-- The two half units against a gap `2s` below `2^25·s`, over the reals: `l` and `l + 2s`, the nearest
to `V - w₁` and `V + w₂` up to `ε`, are around `V` with room. -/
private theorem gap_real {V Y e ε l s x₁ x₂ A B : ℝ} (hs : 0 < s)
    (hl : l + 2 * s ≤ 2 ^ 25 * s) (hε : ε ≤ 1 / 2 ^ 52 * V) (he : e ≤ 15 / 2 ^ 52 * V) (hV : |V - Y| ≤ e)
    (hA : |A - (V - x₁ * (1 - 1 / 2 ^ 23))| ≤ ε) (hB : |B - (V + x₂ * (1 - 1 / 2 ^ 23))| ≤ ε)
    (h1 : x₁ ≤ s ∨ (2 * s ≤ x₁ ∧ x₁ * (2 ^ 24 + 1 / 2) ≤ V))
    (h2 : x₂ ≤ s ∨ (2 * s ≤ x₂ ∧ x₂ * (2 ^ 24 - 1 / 4) ≤ V))
    (a : A ≤ l + s) (b : l + s ≤ B) : l < Y ∧ Y < l + 2 * s := by
  obtain ⟨A1, A2⟩ := abs_le.1 hA
  obtain ⟨B1, B2⟩ := abs_le.1 hB
  obtain ⟨V1, V2⟩ := abs_le.1 hV
  have c1 : x₁ ≤ s := by
    rcases h1 with h | ⟨h, h'⟩
    · exact h
    · exfalso; linarith only [h, h', A1, hε, a, hl, hs]
  have hV2 : V < l + 2 * s := by linarith only [c1, A1, hε, a, hs, hl]
  refine ⟨?_, by linarith only [c1, A1, hε, a, hl, hV2, V1, he, hs]⟩
  rcases h2 with h | ⟨h, h'⟩
  · linarith only [h, B2, hε, b, hl, hV2, V2, he, hs]
  · linarith only [h, h', V2, he, hl, hV2, hs]

/-- A word and the next one as `M·2^J` and `(M + 1)·2^J`. -/
private theorem wordVal_next (a : ℕ) : ∃ M J : ℤ, -149 ≤ J ∧ 0 ≤ M ∧
    M + 1 ≤ 2 ^ 24 ∧ wordVal a = M * 2 ^ J ∧ wordVal (a + 1) = (M + 1) * 2 ^ J := by
  unfold wordVal
  by_cases h : a < 2 ^ 23
  · refine ⟨a, -149, le_rfl, by omega, by omega, by rw [ite_eq_left h, Int.cast_natCast], ?_⟩
    by_cases h' : a + 1 < 2 ^ 23
    · rw [ite_eq_left h']; push_cast; ring
    · rw [ite_eq_right h', show a = 2 ^ 23 - 1 by omega]; unfold wordAbs32; norm_num
  · refine ⟨(2 ^ 23 + a % 2 ^ 23 : ℕ), ((a / 2 ^ 23 : ℕ) : ℤ) - 150, by omega, by omega, by omega, ?_, ?_⟩
    · rw [ite_eq_right h]; unfold wordAbs32; rw [Int.cast_natCast]
    · rw [ite_eq_right (by omega)]; unfold wordAbs32
      by_cases h' : a % 2 ^ 23 + 1 < 2 ^ 23
      · rw [show (a + 1) / 2 ^ 23 = a / 2 ^ 23 by omega,
          show 2 ^ 23 + (a + 1) % 2 ^ 23 = (2 ^ 23 + a % 2 ^ 23) + 1 by omega, Nat.cast_add _ 1, Nat.cast_one,
          Int.cast_natCast]
      · rw [show (a + 1) / 2 ^ 23 = a / 2 ^ 23 + 1 by omega, show (a + 1) % 2 ^ 23 = 0 by omega,
          show a % 2 ^ 23 = 2 ^ 23 - 1 by omega, Nat.cast_add _ 1, Nat.cast_one,
          show ((a / 2 ^ 23 : ℕ) : ℤ) + 1 - 150 = (((a / 2 ^ 23 : ℕ) : ℤ) - 150) + 1 by ring,
          zpow_add₀ (by norm_num)]
        push_cast; ring

/-- Below zero the values decrease with the words. -/
private theorem neg_words {a b : Binary32} (fa : Fin32 a) (fb : Fin32 b)
    (ha : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits a)
    (h : ExecFloat.Binary.toNatBits b = ExecFloat.Binary.toNatBits a + 1) : val b < val a := by
  have hb := bits32_lt b
  have k := fun (x : Binary32) (fx : Fin32 x) => val_eq_wordVal (abs_fin fx)
    (by rw [toNatBits_abs32]; exact Nat.mod_lt _ (by norm_num))
  have ka := k a fa
  have kb := k b fb
  rw [val_abs fa, abs_of_nonpos ((val_word_sign a fa).2.1 ha), toNatBits_abs32] at ka
  rw [val_abs fb, abs_of_nonpos ((val_word_sign b fb).2.1 (by omega)), toNatBits_abs32] at kb
  have := wordVal_lt (show ExecFloat.Binary.toNatBits a % 2 ^ 31 < ExecFloat.Binary.toNatBits b % 2 ^ 31 by omega)
  linarith only [this, ka, kb]

/-- A half unit `2^i`, against half the gap `2^J`. -/
private theorem unit_cases {i J : ℤ} (hJ : -149 ≤ J) {c V : ℝ} (h : 2 ^ i * c ≤ V ∨ i = -150) :
    (2 : ℝ) ^ i ≤ 2 ^ (J - 1) ∨ (2 * (2 : ℝ) ^ (J - 1) ≤ 2 ^ i ∧ 2 ^ i * c ≤ V) := by
  rcases le_or_gt i (J - 1) with k | k
  · exact .inl (zpow_le_zpow_right₀ (by norm_num) k)
  · refine .inr ⟨?_, h.resolve_right (by omega)⟩
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show J - 1 + 1 ≤ i by omega)
    rw [zpow_add₀ (by norm_num), zpow_one] at this
    linarith only [this]

/-- The words of `y ∓ 2^-25·y`, and what the two half units are of `y` for them. -/
private theorem word_spec {y : Binary64} (fy : F64.Fin64 y) (hy1 : (2 : ℝ) ^ (-149 : ℤ) ≤ F64.val y)
    (hy2 : F64.val y ≤ (1 - 1 / 2 ^ 20) * 2 ^ (128 : ℤ)) {b₁ b₂ : BitVec 64}
    (h₁ : b₁ = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) - 0x8000000#64)
    (h₂ : b₂ = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + 0x8000000#64) :
    (800 * 2 ^ 52 ≤ b₁.toNat ∧ b₁.toNat < 2047 * 2 ^ 52 ∧ 800 * 2 ^ 52 ≤ b₂.toNat ∧ b₂.toNat < 2047 * 2 ^ 52) ∧
      (∀ i : ℤ, i + 1047 ≤ (b₁.toNat / 2 ^ 52 : ℕ) ∨ i = -150 →
        2 ^ i * (2 ^ 24 + 1 / 2) ≤ F64.val y ∨ i = -150) ∧
      ∀ i : ℤ, i + 1047 ≤ (b₂.toNat / 2 ^ 52 : ℕ) ∨ i = -150 →
        2 ^ i * (2 ^ 24 - 1 / 4) ≤ F64.val y ∨ i = -150 := by
  have hy0 : 0 < F64.val y := (two_zpow_pos _).trans_le hy1
  -- the word of `y`
  obtain ⟨n, hn⟩ : ∃ n, n = ExecFloat.Binary.toNatBits y := ⟨_, rfl⟩
  have hn63 : n < 2 ^ 63 := by rw [hn]; exact (F64.word_pos fy hy0).2.trans (by norm_num)
  have hn1 : 874 * 2 ^ 52 ≤ n := by
    by_contra hc
    have := (F64.word_cmp fy (c := 874 * 2 ^ 52) (by norm_num)).1 (by rw [← hn]; omega)
    rw [abs_of_pos hy0, show F64.wordAbs (874 * 2 ^ 52) = 2 ^ (-149 : ℤ) by unfold F64.wordAbs; norm_num] at this
    exact absurd hy1 (not_le.2 this)
  have hn2 : n < 1200 * 2 ^ 52 := by
    by_contra hc
    have h128 := two_zpow_pos 128
    have e : F64.wordAbs (1200 * 2 ^ 52) = 2 ^ (177 : ℤ) := by unfold F64.wordAbs; norm_num
    have e2 : (2 : ℝ) ^ (128 : ℤ) < 2 ^ (177 : ℤ) := by norm_num
    have k : F64.wordAbs (1200 * 2 ^ 52) ≤ |F64.val y| := by
      rcases (not_lt.1 hc).eq_or_lt with k | k
      · exact ((F64.word_cmp fy (by norm_num)).2.1 (by rw [← hn]; omega)).ge
      · exact ((F64.word_cmp fy (by norm_num)).2.2 (by rw [← hn]; omega)).le
    rw [abs_of_pos hy0, e] at k
    linarith only [k, e2, hy2, h128]
  have vy : F64.val y = F64.wordAbs n := by
    have := F64.val_word fy (by rw [← hn]; omega)
    rwa [← hn, ite_eq_left hn63, one_mul, Nat.mod_eq_of_lt hn63] at this
  have b1 : (BitVec.ofNat 64 n - 0x8000000#64).toNat = n - 2 ^ 27 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
  have b2 : (BitVec.ofNat 64 n + 0x8000000#64).toNat = n + 2 ^ 27 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
  rw [← hn] at h₁ h₂
  subst h₁ h₂
  rw [b1, b2, vy]
  exact ⟨by omega, fun i k => k.imp_left fun k => lo_spec (by omega) k,
    fun i k => k.imp_left fun k => hi_spec (by omega) k⟩

/-- **The two ends**: the roundings of `y - 2^i₁·(1 - 2^-23)` and `y + 2^i₂·(1 - 2^-23)` in binary64, then in
binary32. -/
private theorem ends_enclX {y A B : Binary64} {Y ε : ℝ} {i₁ i₂ : ℤ}
    (hy1 : (2 : ℝ) ^ (-149 : ℤ) ≤ F64.val y) (hy2 : F64.val y ≤ (1 - 1 / 2 ^ 20) * 2 ^ (128 : ℤ))
    (s1 : 2 ^ i₁ * (2 ^ 24 + 1 / 2) ≤ F64.val y ∨ i₁ = -150)
    (s2 : 2 ^ i₂ * (2 ^ 24 - 1 / 4) ≤ F64.val y ∨ i₂ = -150)
    (hA : |F64.val y - 2 ^ i₁ * (1 - 1 / 2 ^ 23)| ≤ 2 ^ (1023 : ℤ) →
      F64.Fin64 A ∧ F64.val A = Model.roundAt F64.fmt (F64.val y - 2 ^ i₁ * (1 - 1 / 2 ^ 23)))
    (hB : |F64.val y + 2 ^ i₂ * (1 - 1 / 2 ^ 23)| ≤ 2 ^ (1023 : ℤ) →
      F64.Fin64 B ∧ F64.val B = Model.roundAt F64.fmt (F64.val y + 2 ^ i₂ * (1 - 1 / 2 ^ 23)))
    (hV : |F64.val y - Y| ≤ ε * F64.val y) (hε : ε ≤ 15 / 2 ^ 52) (h : nbrNext (rndF A) (rndF B)) :
    EnclX (rndF A) (rndF B) Y := by
  have hy0 : 0 < F64.val y := (two_zpow_pos _).trans_le hy1
  have c150 : (2 : ℝ) ^ (-150 : ℤ) = 2 ^ (128 : ℤ) / 2 ^ 278 := by norm_num
  have c149 : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by norm_num
  have z150 : (2 : ℝ) ^ (-150 : ℤ) ≤ F64.val y / 2 := by
    rw [c149] at hy1
    generalize (2 : ℝ) ^ (-150 : ℤ) = p at hy1 ⊢
    linarith only [hy1]
  have h128 := two_zpow_pos 128
  have p1 := two_zpow_pos i₁
  have p2 := two_zpow_pos i₂
  -- the sizes of the half units
  have z1 : (2 : ℝ) ^ i₁ ≤ F64.val y / 2 := by
    rcases s1 with k | k
    · linarith only [k, p1]
    · rw [k]; exact z150
  have z2 : (2 : ℝ) ^ i₂ ≤ F64.val y / 2 ∧ (2 : ℝ) ^ i₂ ≤ 2 ^ (128 : ℤ) / 2 ^ 23 := by
    rcases s2 with k | k
    · constructor <;> linarith only [k, p2, hy2, h128]
    · rw [k]; constructor
      · exact z150
      · rw [c150]; linarith only [h128]
  have hbig : (1 - 1 / 2 ^ 20) * (2 : ℝ) ^ (128 : ℤ) * 2 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hη : F64.η ≤ F64.val y / 2 ^ 100 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hy1 (by norm_num))
    unfold F64.η; norm_num
  have key : ∀ z : ℝ, |z| ≤ F64.val y + F64.val y / 2 →
      |Model.roundAt F64.fmt z - z| ≤ 1 / 2 ^ 52 * F64.val y := by
    intro z hz
    have e := F64.roundAt_err z
    rw [F64.u_val] at e
    exact e.trans (by linarith only [hz, hη, hy0])
  have a1 : |F64.val y - 2 ^ i₁ * (1 - 1 / 2 ^ 23)| ≤ F64.val y + F64.val y / 2 := by
    rw [abs_le]; constructor <;> linarith only [z1, p1, hy0]
  have a2 : |F64.val y + 2 ^ i₂ * (1 - 1 / 2 ^ 23)| ≤ F64.val y + F64.val y / 2 := by
    rw [abs_le]; constructor <;> linarith only [z2.1, p2, hy0]
  obtain ⟨fl, eA⟩ := hA (a1.trans (by linarith only [hy2, hbig, hy0]))
  obtain ⟨fh, eB⟩ := hB (a2.trans (by linarith only [hy2, hbig, hy0]))
  have e1 := key _ a1
  have e2 := key _ a2
  have hAB : F64.val A ≤ F64.val B := by
    rw [eA, eB]
    exact Model.roundAt_mono F64.fmt (by linarith only [p1, p2])
  rw [← eA] at e1
  rw [← eB] at e2
  have hmax : ∀ z : Binary64, F64.Fin64 z → |F64.val z| ≤ (1 - 1 / 2 ^ 21) * 2 ^ (128 : ℤ) →
      Fin32 (rndF z) ∧ val (rndF z) = Model.roundAt fmt (F64.val z) := fun z fz hz =>
    F64.rnd_spec_max fz (hz.trans (by rw [posMax_eq]; norm_num))
  obtain ⟨gl, vl⟩ := hmax _ fl (by
    obtain ⟨q1, q2⟩ := abs_le.1 e1
    rw [abs_le]; constructor <;> linarith only [q1, q2, z1, p1, hy0, hy2, h128])
  obtain ⟨gh, vh⟩ := hmax _ fh (by
    obtain ⟨q1, q2⟩ := abs_le.1 e2
    rw [abs_le]; constructor <;> linarith only [q1, q2, z2.2, p2, hy0, hy2, h128])
  have hle : val (rndF A) ≤ val (rndF B) := by
    rw [vl, vh]; exact Model.roundAt_mono fmt hAB
  set lo := rndF A
  set hh := rndF B
  -- the words
  have t1 := bits32_lt lo
  have t2 := bits32_lt hh
  have wl := (fin_iff_word lo).1 gl
  have wh := (fin_iff_word hh).1 gh
  have hw : ExecFloat.Binary.toNatBits hh = ExecFloat.Binary.toNatBits lo + 1 := by
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  have b0 : ExecFloat.Binary.toNatBits lo < 2 ^ 31 := by
    by_contra hc
    exact absurd hle (not_le.2 (neg_words gl gh (by omega) hw))
  have ul := val_eq_wordVal gl b0
  have uh := val_eq_wordVal gh (by omega)
  obtain ⟨M, J, hJ, hM0, hM1, el, eh⟩ := wordVal_next (ExecFloat.Binary.toNatBits lo)
  rw [← ul] at el
  rw [← hw, ← uh] at eh
  have hs := two_zpow_pos (J - 1)
  have hx : (2 : ℝ) ^ J = 2 * 2 ^ (J - 1) := by rw [zpow_sub₀ (by norm_num), zpow_one]; ring
  have eg : val hh = val lo + 2 * 2 ^ (J - 1) := by rw [eh, el, hx]; ring
  obtain ⟨h1, h2⟩ := gap_real (l := val lo) (s := 2 ^ (J - 1)) (x₁ := 2 ^ i₁) (x₂ := 2 ^ i₂) hs (by
      rw [← eg, eh, hx]
      have : (M : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast hM1
      have := mul_le_mul_of_nonneg_right this hs.le
      linarith only [this])
    le_rfl (mul_le_mul_of_nonneg_right hε hy0.le) hV e1 e2 (unit_cases hJ s1) (unit_cases hJ s2)
    (le_mid hs eg vl.symm (round_nearest (onGrid_val gh) _))
    (by
      have := mid_le hs (by rw [eg]; ring) vh.symm (round_nearest (onGrid_val gl) (F64.val B))
      rw [eg] at this
      linarith only [this])
  rw [← eg] at h2
  have hl0 : 0 ≤ val lo := by rw [el]; exact mul_nonneg (by exact_mod_cast hM0) (two_zpow_pos J).le
  have hgap : ∀ z : Binary32, Fin32 z → val lo < val z → val z < val hh → False := by
    intro z fz k1 k2
    obtain ⟨-, b2⟩ := word_pos fz (hl0.trans_lt k1)
    rw [ul, val_eq_wordVal fz (by omega)] at k1
    rw [uh, val_eq_wordVal fz (by omega)] at k2
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits lo) (ExecFloat.Binary.toNatBits z) with c | c
    · exact absurd (wordVal_le (show ExecFloat.Binary.toNatBits hh ≤ ExecFloat.Binary.toNatBits z by omega))
        (not_le.2 k2)
    · exact absurd (wordVal_le c) (not_le.2 k1)
  refine enclX_of ⟨.inr ⟨gl, h1.le⟩, .inr ⟨gh, h2.le⟩, fun z fz k1 k2 => ?_⟩
    (fun z fz k => hgap z fz (by rw [k]; exact h1) (by rw [k]; exact h2)) (fun _ _ _ => ?_)
    (fun k => absurd k (not_lt.2 (hl0.trans h1.le)))
  · rcases k1 with k1 | ⟨-, k1⟩
    · exact absurd (k1 ▸ gl) (by decide)
    rcases k2 with k2 | ⟨-, k2⟩
    · exact absurd (k2 ▸ gh) (by decide)
    exact hgap z fz k1 k2
  · have := signBit_word (ExecFloat.Binary.toNatBits lo) (bits32_lt lo)
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at this
    rw [this, decide_eq_false_iff_not]; omega

/-- **The ends of a positive `y`** enclose strictly when they pass the test, for `y` within `ε·y` of `Y`,
from `2^-149` to just below `2^128`. -/
theorem nbr_enclX32C {y : Binary64} {Y ε : ℝ} (fy : F64.Fin64 y)
    (hy1 : (2 : ℝ) ^ (-149 : ℤ) ≤ F64.val y) (hy2 : F64.val y ≤ (1 - 1 / 2 ^ 20) * 2 ^ (128 : ℤ))
    (hV : |F64.val y - Y| ≤ ε * F64.val y) (hε : ε ≤ 15 / 2 ^ 52)
    (h : nbrNext (nbrF32C y).1 (nbrF32C y).2) : EnclX (nbrF32C y).1 (nbrF32C y).2 Y := by
  obtain ⟨⟨l1, l2, l3, l4⟩, c1, c2⟩ := word_spec fy hy1 hy2 rfl rfl
  obtain ⟨f1, i₁, v1, s1⟩ := nbrW_spec l1 l2
  obtain ⟨f2, i₂, v2, s2⟩ := nbrW_spec l3 l4
  refine ends_enclX hy1 hy2 (c1 _ s1) (c2 _ s2) (fun k => ?_) (fun k => ?_) hV hε h
  · rw [← v1] at k ⊢
    have fl := F64.sub_fin fy f1 k
    exact ⟨fl, F64.sub_val fl⟩
  · rw [← v2] at k ⊢
    have fl := F64.add_fin fy f2 k
    exact ⟨fl, F64.add_val fl⟩

/-- `nbr_enclX32C` for the ends by FMA. -/
theorem nbr_enclX32F {y : Binary64} {Y ε : ℝ} (fy : F64.Fin64 y)
    (hy1 : (2 : ℝ) ^ (-149 : ℤ) ≤ F64.val y) (hy2 : F64.val y ≤ (1 - 1 / 2 ^ 20) * 2 ^ (128 : ℤ))
    (hV : |F64.val y - Y| ≤ ε * F64.val y) (hε : ε ≤ 15 / 2 ^ 52)
    (h : nbrNext (nbrF32F y).1 (nbrF32F y).2) : EnclX (nbrF32F y).1 (nbrF32F y).2 Y := by
  obtain ⟨⟨l1, l2, l3, l4⟩, c1, c2⟩ := word_spec fy hy1 hy2 rfl rfl
  obtain ⟨f1, i₁, v1, s1⟩ := nbrE_spec l1 l2
  obtain ⟨f2, i₂, v2, s2⟩ := nbrE_spec l3 l4
  obtain ⟨fc, vc⟩ := F64.of_decodes (w := wNbrC) (q := (1 - 1 / 2 ^ 23) / 2 ^ 24) (by decide +kernel)
  have vc' : F64.val (d64 wNbrC) = (1 - 1 / 2 ^ 23) / 2 ^ 24 := by rw [d64, vc]; push_cast; norm_num
  refine ends_enclX hy1 hy2 (c1 _ s1) (c2 _ s2) (fun k => ?_) (fun k => ?_) hV hε h
  · have e : F64.val y - 2 ^ i₁ * (1 - 1 / 2 ^ 23) =
        F64.val (-nbrE (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) - 0x8000000#64)) *
          F64.val (d64 wNbrC) + F64.val y := by rw [F64.val_neg f1, v1, vc']; ring
    rw [e] at k ⊢
    have fl := F64.fma_fin (F64.neg_fin f1) fc fy k
    exact ⟨fl, F64.fma_val fl⟩
  · have e : F64.val y + 2 ^ i₂ * (1 - 1 / 2 ^ 23) =
        F64.val (nbrE (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + 0x8000000#64)) *
          F64.val (d64 wNbrC) + F64.val y := by rw [v2, vc']; ring
    rw [e] at k ⊢
    have fl := F64.fma_fin f2 fc fy k
    exact ⟨fl, F64.fma_val fl⟩

/-! ## The program -/

/-- `w` for the word `b`. -/
def nbrWIR {Γ : List Ty} (b : Exp Γ .u64) : Exp Γ .f64 :=
  .let_ "w0" (.ofBits64 (.isub (.and b (.word 0x7ff0000000000000#64)) (.word wNbrK)))
    (.ite (.lt64 (v# 0) (.f64 wNbrMin)) (.f64 wNbrMin) (v# 0))

/-- `nbrE` for the word `b`. -/
def nbrEIR {Γ : List Ty} (b : Exp Γ .u64) : Exp Γ .f64 :=
  .let_ "e" (.ofBits64 (.and b (.word 0x7ff0000000000000#64)))
    (.ite (.lt64 (v# 0) (.f64 0x3810000000000000)) (.f64 0x3810000000000000) (v# 0))

/-- The end by FMA of `y`, `slow` in the context `[hi, lo, …]`. -/
def nbrF32FIR {Γ : List Ty} (y : Var Γ .f64)
    (slow : Exp (.f32 :: .f32 :: Γ) (.tup [.f32, .f32])) : Exp Γ (.tup [.f32, .f32]) :=
  .let_ "lo" (.rnd (.fma64 (.neg64 (nbrEIR (.isub (.bits64 (.var y)) (.word 0x8000000#64)))) (.f64 wNbrC) (.var y)))
  (.let_ "hi" (.rnd (.fma64 (nbrEIR (.iadd (.bits64 (.var y.succ)) (.word 0x8000000#64))) (.f64 wNbrC)
    (.var y.succ)))
  (.ite (.eq (.isub (.bits (v# 0)) (.bits (v# 1))) (.word 1#32)) (.tcons (v# 1) (.tcons (v# 0) .tnil)) slow))

theorem nbrF32FIR_eval {Γ : List Ty} (y : Var Γ .f64)
    {slow : Exp (.f32 :: .f32 :: Γ) (.tup [.f32, .f32])} (ρ : Env Γ) {z : Binary32 × Binary32}
    (hz : ∀ a b, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons b ρ)) = (z.1, z.2, ())) :
    (nbrF32FIR y slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSelC (nbrF32F (ρ.get y)) z).1, (nbrSelC (nbrF32F (ρ.get y)) z).2, ()) := by
  simp only [nbrF32FIR, nbrEIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSelC nbrF32F nbrNext nbrE rndF
  dsimp only
  split_ifs <;> rfl

/-- The ends of `y`, `slow` in the context `[hi, lo, …]`. -/
def nbrF32CIR {Γ : List Ty} (y : Var Γ .f64)
    (slow : Exp (.f32 :: .f32 :: Γ) (.tup [.f32, .f32])) : Exp Γ (.tup [.f32, .f32]) :=
  .let_ "lo" (.rnd (.sub64 (.var y) (nbrWIR (.isub (.bits64 (.var y)) (.word 0x8000000#64)))))
  (.let_ "hi" (.rnd (.add64 (.var y.succ) (nbrWIR (.iadd (.bits64 (.var y.succ)) (.word 0x8000000#64)))))
  (.ite (.eq (.isub (.bits (v# 0)) (.bits (v# 1))) (.word 1#32)) (.tcons (v# 1) (.tcons (v# 0) .tnil)) slow))

theorem nbrF32CIR_eval {Γ : List Ty} (y : Var Γ .f64)
    {slow : Exp (.f32 :: .f32 :: Γ) (.tup [.f32, .f32])} (ρ : Env Γ) {z : Binary32 × Binary32}
    (hz : ∀ a b, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons b ρ)) = (z.1, z.2, ())) :
    (nbrF32CIR y slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSelC (nbrF32C (ρ.get y)) z).1, (nbrSelC (nbrF32C (ρ.get y)) z).2, ()) := by
  simp only [nbrF32CIR, nbrWIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSelC nbrF32C nbrNext nbrW nbrW0 rndF
  dsimp only
  split_ifs <;> rfl

/-- The ends by FMA or without. -/
def nbrEnds (fma : Bool) (y : Binary64) : Binary32 × Binary32 := bif fma then nbrF32F y else nbrF32C y

/-- The program of `nbrEnds`. -/
def nbrEndsIR (fma : Bool) {Γ : List Ty} (y : Var Γ .f64)
    (slow : Exp (.f32 :: .f32 :: Γ) (.tup [.f32, .f32])) : Exp Γ (.tup [.f32, .f32]) :=
  bif fma then nbrF32FIR y slow else nbrF32CIR y slow

theorem nbrEndsIR_eval (fma : Bool) {Γ : List Ty} (y : Var Γ .f64)
    {slow : Exp (.f32 :: .f32 :: Γ) (.tup [.f32, .f32])} (ρ : Env Γ) {z : Binary32 × Binary32}
    (hz : ∀ a b, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons b ρ)) = (z.1, z.2, ())) :
    (nbrEndsIR fma y slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSelC (nbrEnds fma (ρ.get y)) z).1, (nbrSelC (nbrEnds fma (ρ.get y)) z).2, ()) :=
  match fma with
  | true => nbrF32FIR_eval y ρ hz
  | false => nbrF32CIR_eval y ρ hz

/-- **The ends of a positive `y`** in either form. -/
theorem nbrEnds_enclX (fma : Bool) {y : Binary64} {Y ε : ℝ} (fy : F64.Fin64 y)
    (hy1 : (2 : ℝ) ^ (-149 : ℤ) ≤ F64.val y) (hy2 : F64.val y ≤ (1 - 1 / 2 ^ 20) * 2 ^ (128 : ℤ))
    (hV : |F64.val y - Y| ≤ ε * F64.val y) (hε : ε ≤ 15 / 2 ^ 52)
    (h : nbrNext (nbrEnds fma y).1 (nbrEnds fma y).2) :
    EnclX (nbrEnds fma y).1 (nbrEnds fma y).2 Y :=
  match fma with
  | true => nbr_enclX32F fy hy1 hy2 hV hε h
  | false => nbr_enclX32C fy hy1 hy2 hV hε h

end Mathri.F32
