/-
The results of the accurate binary64 `tgamma` from the cell `n` of the 54-bit grid
(`Mathri.F64.g54`) holding `|Γ(x)|`, with the sign word of `Γ(x)`:

- `tgRnW`: the word of `RN(Γ(x))`, `(n + n mod 2)/2` with the sign bit, `±∞` from the overflow
  threshold on (`rn64_cell`, `rn64_exact`);
- `tgInW`: the words of the ends, those of `Mathri.F64.cellInW` for the cell clamped to the last
  finite one, so that an overflow gives `[M, +∞]` or `[-∞, -M]` (`enclX_cell`).

Unlike `Mathri.F64.cellIn_enclX`, both work up to the largest finite binary64.
-/
module

public import Mathri.F64.CellIn
public import Mathri.F64.CellRound
public import Mathri.Pow.Spec
public import Mathri.Lgamma.F64.CR.AccOut
import Mathri.F64.Interval
import Mathri.F64.EndsS
import Mathri.F64.EndsX
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat ow_add ow_shr ow_sub)

set_option exponentiation.threshold 2000

/-- The cell `n` holds `G > 0`: strictly inside below `2^1024`, the overflow cell from there. -/
def CellOK64 (G : ℝ) (n : ℕ) : Prop :=
  (G < 2 ^ 1024 → g54 n < G ∧ G < g54 (n + 1)) ∧ (2 ^ 1024 ≤ G ↔ n = 2047 * 2 ^ 53)

theorem g54_mono : StrictMono g54 :=
  strictMono_nat_of_lt_succ fun n => (g54_order n).2.1

theorem g54_top : g54 (2047 * 2 ^ 53) = 2 ^ 1024 := by
  rw [Mathri.Lgamma.g54_ovf]; norm_cast

theorem g54_zero : g54 0 = 0 := by
  unfold g54
  rw [ite_eq_left (by norm_num)]
  simp

private theorem g54_mid : g54 (2047 * 2 ^ 53 - 1) = ovf64 := by
  have h := g54_pt (K := 2046) (b := 2 ^ 54 - 1) (by norm_num) (by norm_num) (by norm_num)
  rw [show 2046 * 2 ^ 53 + (2 ^ 54 - 1 - 2 ^ 53) = 2047 * 2 ^ 53 - 1 by norm_num] at h
  rw [h, ovf64_def]
  have e : (2 : ℝ) ^ (((2046 : ℕ) : ℤ) - 1076) = 2 ^ 970 := by
    rw [show (((2046 : ℕ) : ℤ) - 1076) = ((970 : ℕ) : ℤ) by norm_num, zpow_natCast]
  rw [e, Nat.cast_sub (by norm_num), Nat.cast_pow]
  push_cast
  rw [sub_mul, one_mul, ← pow_add]

theorem cellOK_le {G : ℝ} {n : ℕ} (h : CellOK64 G n) : n ≤ 2047 * 2 ^ 53 := by
  by_cases hG : G < 2 ^ 1024
  · have h1 := (h.1 hG).1.trans hG
    rw [← g54_top] at h1
    exact (g54_mono.lt_iff_lt.1 h1).le
  · exact (h.2.1 (not_lt.1 hG)).le

/-! ## The finite words -/

/-- The value of a finite word without sign. -/
theorem val_word_pos {k : ℕ} (hk : k < 2047 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits k : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits k : Binary64) = g54 (2 * k) := by
  have hf : Fin64 (ExecFloat.Binary.ofNatBits k : Binary64) := fin_of_word (by omega)
  refine ⟨hf, ?_⟩
  have hb := bits_lt64 k (by omega)
  rw [val_eq_wordVal hf (by rw [hb]; omega), hb]
  unfold wordVal g54
  by_cases h : k < 2 ^ 52
  · rw [ite_eq_left h, ite_eq_left (by omega), show (-1074 : ℤ) = -1075 + 1 by norm_num,
      zpow_add₀ two_ne_zero]
    push_cast; ring
  · rw [ite_eq_right h, ite_eq_right (by omega), show 2 * k % 2 ^ 53 = 2 * (k % 2 ^ 52) by omega,
      show 2 * k / 2 ^ 53 = k / 2 ^ 52 by omega]
    unfold wordAbs
    rw [show (((k / 2 ^ 52 : ℕ) : ℤ) - 1075) = (((k / 2 ^ 52 : ℕ) : ℤ) - 1076) + 1 by ring,
      zpow_add₀ two_ne_zero]
    push_cast; ring

/-- The value of a finite word with its sign. -/
theorem val_word_sgn (b : Bool) {k : ℕ} (hk : k < 2047 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits ((if b then 2 ^ 63 else 0) + k) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((if b then 2 ^ 63 else 0) + k) : Binary64) =
        (if b then -1 else 1) * g54 (2 * k) := by
  obtain ⟨f, v⟩ := val_word_pos hk
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, one_mul]; exact ⟨f, v⟩
  · simp only [↓reduceIte]
    obtain ⟨n1, n2⟩ := neg_word (w := 2 ^ 63 + k) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at n1 n2
    have fn := n1.2 f
    refine ⟨fn, ?_⟩
    rw [n2 fn, v]; ring

/-! ## Round to nearest -/

/-- The word of `RN(±|v|)`, `|v|` in the cell `n`, from the sign word `s`. -/
def tgRnW (s n : BitVec 64) : BitVec 64 := ((n + (n &&& 1#64)) >>> 1) + s

private theorem sgw_eq (b : Bool) : sgw b = ow (if b then 2 ^ 63 else 0) := by
  cases b <;> rfl

private theorem tgRnW_toNat (b : Bool) {n : ℕ} (hn : n ≤ 2047 * 2 ^ 53) :
    (tgRnW (sgw b) (ow n)).toNat = (if b then 2 ^ 63 else 0) + (n + n % 2) / 2 := by
  have h1 : ow n &&& 1#64 = ow (n % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, ow_toNat (by omega), ow_toNat (by omega)]
    rw [ow_toNat (by omega)]; exact Nat.and_one_is_mod n
  unfold tgRnW
  rw [h1, ow_add, ow_shr (by omega), pow_one, sgw_eq, ow_add, ow_toNat (by split_ifs <;> omega),
    Nat.add_comm]

private theorem inf_word (v : ℝ) (b : Bool) (hs : v < 0 ↔ b = true) :
    (ExecFloat.Binary.ofNatBits ((if b then 2 ^ 63 else 0) + 2047 * 2 ^ 52) : Binary64) =
      infOf64 v := by
  unfold infOf64
  cases b
  · have : ¬ v < 0 := fun h => Bool.false_ne_true (hs.1 h)
    rw [ite_eq_right this]; rfl
  · rw [ite_eq_left (hs.2 rfl)]; rfl

/-- **An exact result**: `|v| = g54 n`, `n` even. -/
theorem rn64_exact (b : Bool) {v : ℝ} (hs : v < 0 ↔ b = true) {n : ℕ} (hn : n < 2047 * 2 ^ 53)
    (he : n % 2 = 0) (h : |v| = g54 n) :
    RN64 (ExecFloat.Binary.ofNatBits (tgRnW (sgw b) (ow n)).toNat) v := by
  rw [tgRnW_toNat b hn.le, show (n + n % 2) / 2 = n / 2 by omega]
  obtain ⟨f, w⟩ := val_word_sgn b (k := n / 2) (by omega)
  rw [show 2 * (n / 2) = n by omega, ← h] at w
  have hv : val (ExecFloat.Binary.ofNatBits ((if b then 2 ^ 63 else 0) + n / 2) :
      Binary64) = v := by
    rw [w]
    cases b
    · have : 0 ≤ v := not_lt.1 fun h' => Bool.false_ne_true (hs.1 h')
      rw [abs_of_nonneg this]; simp
    · rw [abs_of_neg (hs.2 rfl)]; simp
  have hlt : |v| < ovf64 := by
    rw [h, ← g54_mid]
    exact g54_mono (by omega)
  refine ⟨fun _ => ⟨f, ?_⟩, fun h' => absurd h' (not_le.2 hlt)⟩
  rw [hv, roundAt_of_onGrid (by rw [← hv]; exact onGrid_val f)]

/-- **Round to nearest from the cell.** -/
theorem rn64_cell (b : Bool) {v : ℝ} (hs : v < 0 ↔ b = true) {n : ℕ} (h : CellOK64 |v| n) :
    RN64 (ExecFloat.Binary.ofNatBits (tgRnW (sgw b) (ow n)).toNat) v := by
  have hle := cellOK_le h
  rw [tgRnW_toNat b hle]
  by_cases hovf : ovf64 ≤ |v|
  · -- from the midpoint above the largest finite value on
    have e : (n + n % 2) / 2 = 2047 * 2 ^ 52 := by
      by_cases hG : |v| < 2 ^ 1024
      · have h2 := (h.1 hG).2
        have : 2047 * 2 ^ 53 - 1 < n + 1 := by
          rw [← g54_mono.lt_iff_lt, g54_mid]; exact lt_of_le_of_lt hovf h2
        omega
      · have := h.2.1 (not_lt.1 hG)
        omega
    rw [e, inf_word v b hs]
    exact ⟨fun h' => absurd h' (not_lt.2 hovf), fun _ => rfl⟩
  have hlt : |v| < ovf64 := not_le.1 hovf
  have hG : |v| < 2 ^ 1024 := lt_of_lt_of_le hlt (by
    rw [ovf64_def]; exact sub_le_self _ (by positivity))
  obtain ⟨h1, h2⟩ := h.1 hG
  have hn : n < 2047 * 2 ^ 53 - 1 := by
    rw [← g54_mono.lt_iff_lt, g54_mid]; exact h1.trans hlt
  refine ⟨fun _ => ?_, fun h' => absurd h' hovf⟩
  obtain ⟨f, w⟩ := val_word_sgn b (k := (n + n % 2) / 2) (by omega)
  refine ⟨f, ?_⟩
  rw [w, show 2 * ((n + n % 2) / 2) = n + n % 2 by omega]
  cases b
  · have v0 : 0 ≤ v := not_lt.1 fun h' => Bool.false_ne_true (hs.1 h')
    rw [abs_of_nonneg v0] at h1 h2
    rw [roundAt_cell .nearest n h1 h2]
    simp [cellSel]
  · have v0 : v < 0 := hs.2 rfl
    rw [abs_of_neg v0] at h1 h2
    have e := Model.roundAt_neg fmt (-v) .nearest
    rw [neg_neg] at e
    rw [e, show Model.IEEERoundingMode.nearest.negate = .nearest from rfl,
      roundAt_cell .nearest n h1 h2]
    simp [cellSel]

/-! ## The ends -/

/-- The end words from the sign word `s` and the cell `n`, clamped to `2047·2^53 - 1`. -/
def tgInW (s n : BitVec 64) : BitVec 64 × BitVec 64 :=
  cellInW s (if n = 0xffe0000000000000#64 then 0xffdfffffffffffff#64 else n)

private theorem cellInW_nat (b : Bool) {n : ℕ} (hn : n / 2 + 1 < 2 ^ 63) :
    (cellInW (sgw b) (ow n)).1.toNat = (if b then 2 ^ 63 + (n / 2 + 1) else n / 2) ∧
      (cellInW (sgw b) (ow n)).2.toNat = (if b then 2 ^ 63 + n / 2 else n / 2 + 1) := by
  have h1 : ow n >>> 1 = ow (n / 2) := by rw [ow_shr (by omega)]; rfl
  cases b
  · have e : cellInW (sgw false) (ow n) =
        (ow (n / 2) + ow 0 + ow 0, ow (n / 2) + (ow 1 - ow 0) + ow 0) := by
      simp only [cellInW]; rw [h1]; rfl
    rw [e]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ow_sub (by omega) (by omega), ow_add, ow_add, ow_add, ow_add, ow_toNat (by omega),
      ow_toNat (by omega)]
    omega
  · have e : cellInW (sgw true) (ow n) =
        (ow (n / 2) + ow 1 + ow (2 ^ 63), ow (n / 2) + (ow 1 - ow 1) + ow (2 ^ 63)) := by
      simp only [cellInW]; rw [h1]; rfl
    rw [e]
    simp only [↓reduceIte]
    rw [ow_sub (by omega) (by omega), ow_add, ow_add, ow_add, ow_add, ow_toNat (by omega),
      ow_toNat (by omega)]
    omega

/-- The enclosure by the words `k` and `k + 1` (`+∞` for the largest finite `k`). -/
private theorem encl_words {k : ℕ} (hk : k < 2047 * 2 ^ 52) {a : ℝ} (h1 : g54 (2 * k) < a)
    (h2 : a < g54 (2 * k + 2) ∨ k + 1 = 2047 * 2 ^ 52) :
    Encl (ExecFloat.Binary.ofNatBits k : Binary64) (ExecFloat.Binary.ofNatBits (k + 1)) a := by
  obtain ⟨fl, vl⟩ := val_word_pos hk
  have g0 : 0 ≤ g54 (2 * k) := g54_zero ▸ g54_mono.monotone (Nat.zero_le _)
  refine ⟨.inr ⟨fl, by rw [vl]; exact h1.le⟩, ?_, fun z fz hl hg => ?_⟩
  · by_cases hk1 : k + 1 < 2047 * 2 ^ 52
    · obtain ⟨fh, vh⟩ := val_word_pos hk1
      rcases h2 with h2 | h2
      · exact .inr ⟨fh, by rw [vh, mul_add, mul_one]; exact h2.le⟩
      · omega
    · left
      rw [show k + 1 = 0x7ff0000000000000 by omega]; rfl
  have zpos : 0 < val z := by
    rcases hl with hl | ⟨-, hl⟩
    · exact absurd (hl ▸ fl) ninf_not_fin
    · rw [vl] at hl; exact lt_of_le_of_lt g0 hl
  have zl : g54 (2 * k) < val z := by
    rcases hl with hl | ⟨-, hl⟩
    · exact absurd (hl ▸ fl) ninf_not_fin
    · rwa [vl] at hl
  have zs : ExecFloat.Binary.toNatBits z < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign z fz).2.1 (not_lt.1 hc)
    linarith only [this, zpos]
  set w := ExecFloat.Binary.toNatBits z with hw
  have wf : w < 2047 * 2 ^ 52 := by
    have := sp64_fin_lt fz
    rw [← hw, Nat.mod_eq_of_lt zs] at this
    exact this
  have vz : val z = g54 (2 * w) := by
    rw [← (val_word_pos wf).2, hw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [vz] at zl
  have a1 := g54_mono.lt_iff_lt.1 zl
  rcases hg with hg | ⟨fh, hg⟩
  · have := congrArg ExecFloat.Binary.toNatBits hg
    rw [bits_lt64 (k + 1) (by omega), pinf_bits] at this
    omega
  · by_cases hk1 : k + 1 < 2047 * 2 ^ 52
    · rw [(val_word_pos hk1).2, vz, g54_mono.lt_iff_lt] at hg
      omega
    · omega

/-- The strict enclosure by the signed words. -/
private theorem enclX_words (b : Bool) {k : ℕ} (hk : k < 2047 * 2 ^ 52) {v : ℝ}
    (hs : v < 0 ↔ b = true) (h1 : g54 (2 * k) < |v|)
    (h2 : |v| < g54 (2 * k + 2) ∨ k + 1 = 2047 * 2 ^ 52 ∧ 2 ^ 1024 ≤ |v|) :
    EnclX (ExecFloat.Binary.ofNatBits (if b then 2 ^ 63 + (k + 1) else k) : Binary64)
      (ExecFloat.Binary.ofNatBits (if b then 2 ^ 63 + k else k + 1)) v := by
  have g0 : 0 ≤ g54 (2 * k) := g54_zero ▸ g54_mono.monotone (Nat.zero_le _)
  have E := encl_words hk h1 (h2.imp_right And.left)
  have hn : ∀ z : Binary64, Fin64 z → val z ≠ v := by
    intro z fz hz
    set w := ExecFloat.Binary.toNatBits z % 2 ^ 63 with hw
    have wf : w < 2047 * 2 ^ 52 := sp64_fin_lt fz
    have az : |v| = g54 (2 * w) := by
      have d := ExecFloat.Binary.ofNatBits_toNatBits z
      have l := toNatBits_lt64 z
      set t := ExecFloat.Binary.toNatBits z with ht
      have e : t = (if decide (2 ^ 63 ≤ t) then 2 ^ 63 else 0) + w := by
        simp only [decide_eq_true_eq]; split_ifs <;> omega
      have := (val_word_sgn (decide (2 ^ 63 ≤ t)) wf).2
      rw [← e, d, hz] at this
      have g2 := g54_zero ▸ g54_mono.monotone (Nat.zero_le (2 * w))
      rw [this]
      split_ifs
      · rw [neg_one_mul, abs_neg, abs_of_nonneg g2]
      · rw [one_mul, abs_of_nonneg g2]
    rw [az] at h1 h2
    have a1 := g54_mono.lt_iff_lt.1 h1
    rcases h2 with h2 | ⟨h2, h3⟩
    · have a2 := g54_mono.lt_iff_lt.1 h2
      omega
    · rw [← g54_top] at h3
      have := g54_mono.le_iff_le.1 h3
      omega
  cases b
  · have v0 : 0 ≤ v := not_lt.1 fun h' => Bool.false_ne_true (hs.1 h')
    rw [abs_of_nonneg v0] at E h1
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine enclX_of E hn (fun _ _ _ => ?_) (fun hv => absurd hv (not_lt.2 v0))
    unfold signBit
    rw [bits_lt64 k (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  · have v0 : v < 0 := hs.2 rfl
    rw [abs_of_neg v0] at E h1
    simp only [↓reduceIte]
    have E' := encl_neg_word (a := k) (b := k + 1) (by omega) (by omega) (v := v) E
    rw [show k + 1 + 2 ^ 63 = 2 ^ 63 + (k + 1) by ring, show k + 2 ^ 63 = 2 ^ 63 + k by ring] at E'
    refine enclX_of E' hn (fun hv => absurd hv (by linarith only [v0])) (fun _ fh hz => ?_)
    have vh := (val_word_sgn true hk).2
    simp only [↓reduceIte] at vh
    unfold signBit
    rw [bits_lt64 (2 ^ 63 + k) (by omega)]
    simp only [decide_eq_true_eq]
    omega

/-- **The ends from the cell.** -/
theorem enclX_cell (b : Bool) {v : ℝ} (hs : v < 0 ↔ b = true) {n : ℕ} (h : CellOK64 |v| n) :
    EnclX (ExecFloat.Binary.ofNatBits (tgInW (sgw b) (ow n)).1.toNat : Binary64)
      (ExecFloat.Binary.ofNatBits (tgInW (sgw b) (ow n)).2.toNat) v := by
  have hle := cellOK_le h
  have eo : (0xffe0000000000000#64 : BitVec 64) = ow (2047 * 2 ^ 53) := rfl
  have eo1 : (0xffdfffffffffffff#64 : BitVec 64) = ow (2047 * 2 ^ 53 - 1) := rfl
  obtain ⟨m, hm, em, m1, m2⟩ : ∃ m : ℕ, m < 2047 * 2 ^ 53 ∧
      tgInW (sgw b) (ow n) = cellInW (sgw b) (ow m) ∧ g54 (m - m % 2) < |v| ∧
      (|v| < g54 (m - m % 2 + 2) ∨ m / 2 + 1 = 2047 * 2 ^ 52 ∧ 2 ^ 1024 ≤ |v|) := by
    by_cases hG : |v| < 2 ^ 1024
    · obtain ⟨c1, c2⟩ := h.1 hG
      have hn : n < 2047 * 2 ^ 53 := by
        rcases hle.lt_or_eq with h' | h'
        · exact h'
        · exact absurd (h.2.2 h') (not_le.2 hG)
      refine ⟨n, hn, ?_, lt_of_le_of_lt (g54_order n).1 c1,
        .inl (lt_of_lt_of_le c2 (g54_order n).2.2)⟩
      unfold tgInW
      rw [ite_eq_right]
      intro e
      have := congrArg BitVec.toNat e
      rw [ow_toNat (by omega), eo, ow_toNat (by norm_num)] at this
      omega
    · have hG' := not_lt.1 hG
      have e := h.2.1 hG'
      refine ⟨2047 * 2 ^ 53 - 1, by norm_num, ?_, ?_, .inr ⟨by norm_num, hG'⟩⟩
      · unfold tgInW
        rw [ite_eq_left (by rw [e, eo]), eo1]
      · refine lt_of_lt_of_le ?_ hG'
        rw [← g54_top]
        exact g54_mono (by norm_num)
  obtain ⟨c1, c2⟩ := cellInW_nat b (n := m) (by omega)
  rw [em, c1, c2]
  rw [show m - m % 2 = 2 * (m / 2) by omega] at m1 m2
  exact enclX_words b (by omega) hs m1 m2

end Mathri.Tgamma
