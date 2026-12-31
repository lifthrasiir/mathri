/-
The binary32 neighbours of a binary64 value, by its word: the word with its low 29 bits cleared and the
next such word, both exact in binary32 (`cutEnds`). When those bits are farther than `2^15` from `0` and
`2^29`, a real within `2^-38` of the value, relatively, lies strictly between the two (`cut_enclX`).
Unlike the neighbour test of `Mathri.F32.Nbr` this needs no arithmetic in binary64, and it holds next to
a power of two as anywhere else. `cutIR` is the program: the ends, or a slow path's.
-/
module

public import Mathri.F64.Scale
public import Mathri.F32.Directed
public import Mathri.F64.Cvt
public import Mathri.F64.Word
public import Mathri.IR
import Mathri.F32.EFT
import Mathri.F32.EndsX
import Mathri.F32.Neg
import Mathri.F32.Interval
import Mathri.F64.EFT
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem parts (b : ℕ) :
    4503599627370496 + b % 4503599627370496 =
      (4503599627370496 + b % 4503599627370496) / 536870912 * 536870912 + b % 536870912 ∧
    8388608 ≤ (4503599627370496 + b % 4503599627370496) / 536870912 ∧
    (4503599627370496 + b % 4503599627370496) / 536870912 < 16777216 ∧ b % 536870912 < 536870912 := by
  omega

private theorem mask29 (u : BitVec 64) : u &&& 0xffffffffe0000000#64 = (u >>> 29) <<< 29 := by
  have e : 0xffffffffe0000000#64 = BitVec.allOnes 64 <<< 29 := by decide
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_ushiftRight]
  by_cases h : i < 29
  · simp [h]
  · simp [h, hi, show 29 + (i - 29) = i by omega, show i - 29 < 64 by omega]

private theorem low_bits' (n : BitVec 64)
    (h : (65536#64).toNat < ((n + 0x8000#64) &&& 0x1fffffff#64).toNat) :
    32769 ≤ n.toNat % 536870912 ∧ n.toNat % 536870912 < 536838144 := by
  rw [BitVec.toNat_and, BitVec.toNat_add, show (0x8000#64).toNat = 32768 from rfl,
    show (0x1fffffff#64).toNat = 2 ^ 29 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (65536#64).toNat = 65536 from rfl, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num)),
    show 2 ^ 29 = 536870912 from rfl] at h
  omega

/-- The value of the word `W·2^29`, on the grid of binary32. -/
private theorem word_val {W A q : ℕ} (h1 : 1 ≤ q) (h2 : q < 2000) (hA : 8388608 ≤ A) (hA2 : A ≤ 16777216)
    (hW : W = (q - 1) * 8388608 + A) : Fin64 (ExecFloat.Binary.ofNatBits (W * 536870912) : Binary64) ∧
      F64.val (ExecFloat.Binary.ofNatBits (W * 536870912) : Binary64) = A * 2 ^ ((q : ℤ) - 1046) := by
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (W * 536870912) : Binary64) =
      W * 536870912 := ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
  have hf : Fin64 (ExecFloat.Binary.ofNatBits (W * 536870912) : Binary64) :=
    (fin_iff_word64 _).2 (by rw [hb]; omega)
  refine ⟨hf, ?_⟩
  rw [val_word hf (by rw [hb]; omega), hb]
  simp only [show W * 536870912 < 2 ^ 63 by omega, ↓reduceIte, one_mul]
  rw [Nat.mod_eq_of_lt (by omega)]
  unfold wordAbs
  rcases Nat.lt_or_eq_of_le hA2 with h | h
  · rw [show W * 536870912 / 2 ^ 52 = q by omega,
      show 2 ^ 52 + W * 536870912 % 2 ^ 52 = A * 536870912 by omega,
      show ((q : ℤ) - 1075) = (q : ℤ) - 1046 + -29 by ring, zpow_add₀ (by norm_num)]
    push_cast; norm_num; ring
  · rw [show W * 536870912 / 2 ^ 52 = q + 1 by omega,
      show 2 ^ 52 + W * 536870912 % 2 ^ 52 = A * 268435456 by omega,
      show (((q + 1 : ℕ) : ℤ) - 1075) = (q : ℤ) - 1046 + -28 by push_cast; ring, zpow_add₀ (by norm_num)]
    push_cast; norm_num; ring

/-- Two neighbours around a real. -/
theorem adj {lo hi : Binary32} {M J : ℤ} {Y : ℝ} (fl : F32.Fin32 lo) (fh : F32.Fin32 hi)
    (hM : 2 ^ 23 ≤ M) (hl : F32.val lo = M * 2 ^ J) (hh : F32.val hi = (M + 1) * 2 ^ J)
    (h1 : F32.val lo < Y) (h2 : Y < F32.val hi) : F32.EnclX lo hi Y := by
  have hU := two_zpow_pos J
  have hgap : ∀ z : Binary32, F32.Fin32 z → F32.val lo < F32.val z → F32.val z < F32.val hi → False := by
    intro z fz hz1 hz2
    rw [hl] at hz1
    rw [hh] at hz2
    have hz : (2 : ℝ) ^ (J + 23) ≤ |F32.val z| := by
      rw [zpow_add₀ (by norm_num), show (2 : ℝ) ^ (23 : ℤ) = 2 ^ 23 by norm_cast]
      have : (2 : ℝ) ^ 23 ≤ M := by exact_mod_cast hM
      have := mul_le_mul_of_nonneg_right this hU.le
      exact le_abs.2 (.inl (by linarith only [this, hz1]))
    obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val fz) (J + 23) hz
    rw [add_sub_cancel_right] at hn
    rw [hn] at hz1 hz2
    have k1 : M < n := by exact_mod_cast lt_of_mul_lt_mul_right hz1 hU.le
    have k2 : n < M + 1 := by exact_mod_cast lt_of_mul_lt_mul_right hz2 hU.le
    omega
  have hl0 : F32.val lo ≠ 0 := by
    rw [hl]; refine mul_ne_zero ?_ hU.ne'; exact_mod_cast (by omega : M ≠ 0)
  have hh0 : F32.val hi ≠ 0 := by
    rw [hh]; refine mul_ne_zero ?_ hU.ne'; exact_mod_cast (by omega : M + 1 ≠ 0)
  refine F32.enclX_of ⟨.inr ⟨fl, h1.le⟩, .inr ⟨fh, h2.le⟩, fun z fz k1 k2 => ?_⟩
    (fun z fz k => hgap z fz (by rw [k]; exact h1) (by rw [k]; exact h2))
    (fun _ _ k => absurd k hl0) (fun _ _ k => absurd k hh0)
  rcases k1 with k1 | ⟨-, k1⟩
  · exact absurd (k1 ▸ fl) (by decide)
  rcases k2 with k2 | ⟨-, k2⟩
  · exact absurd (k2 ▸ fh) (by decide)
  exact hgap z fz k1 k2

/-- `lo` and `hi` are neighbours of 24 bits, `R` strictly between them. -/
def Adj (lo hi : Binary32) (R : ℝ) : Prop :=
  F32.Fin32 lo ∧ F32.Fin32 hi ∧ ∃ M J : ℤ, 2 ^ 23 ≤ M ∧ -149 ≤ J ∧ F32.val lo = M * 2 ^ J ∧
    F32.val hi = (M + 1) * 2 ^ J ∧ F32.val lo < R ∧ R < F32.val hi

/-- The real-number part: `A + m/2^29` in units `U`, against `R`. -/
theorem between {A m U E R : ℝ} (hU : 0 < U) (hE : E = (A + m / 2 ^ 29) * U) (hA : A + 1 ≤ 2 ^ 24)
    (m1 : 2 ^ 15 + 1 ≤ m) (m2 : m + 1 ≤ 2 ^ 29 - 2 ^ 15) (hR : |E - R| ≤ 1 / 2 ^ 38 * E) :
    A * U < R ∧ R < (A + 1) * U := by
  have p2 := mul_le_mul_of_nonneg_right hA hU.le
  have p3 := mul_le_mul_of_nonneg_right m1 hU.le
  have p4 := mul_le_mul_of_nonneg_right m2 hU.le
  have h := abs_le.1 (hR.trans (by rw [hE]; linarith only [p2, p4, hU] : _ ≤ U / 2 ^ 14))
  rw [hE] at h
  constructor
  · linarith only [h.2, p3, hU]
  · linarith only [h.1, p4, hU]

/-- The exponent of the ends, from a bound of `E`. -/
theorem exp_ge {A : ℕ} {m E : ℝ} {c : ℤ} (hA2 : A < 2 ^ 24) (hE : E = (A + m / 2 ^ 29) * 2 ^ c)
    (m2 : m + 1 ≤ 2 ^ 29 - 2 ^ 15) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ E) : -149 ≤ c := by
  by_contra hc
  have hU := two_zpow_pos c
  have A2 : (A : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast hA2
  have h : (2 : ℝ) ^ c ≤ 2 ^ (-150 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have p : ((A : ℝ) + m / 2 ^ 29) * 2 ^ c < 2 ^ 24 * 2 ^ c := mul_lt_mul_of_pos_right (by linarith only [A2, m2]) hU
  have e : (2 : ℝ) ^ (-126 : ℤ) = 2 ^ 24 * 2 ^ (-150 : ℤ) := by norm_num
  rw [hE, e] at h1
  exact absurd h (not_le.2 (lt_of_mul_lt_mul_left (h1.trans_lt p) (by positivity)))

/-- The upper end is finite for `E ≤ 2^127`. -/
theorem top_le {A : ℕ} {m E : ℝ} {c : ℤ} (hA1 : 2 ^ 23 ≤ A) (hE : E = (A + m / 2 ^ 29) * 2 ^ c)
    (m1 : 2 ^ 15 + 1 ≤ m) (hE2 : E ≤ 2 ^ (127 : ℤ)) :
    ((A : ℝ) + 1) * 2 ^ c ≤ (Model.posMaxFinite F32.fmt).toReal := by
  have hU := two_zpow_pos c
  have A1 : (2 : ℝ) ^ 23 ≤ A := by exact_mod_cast hA1
  clear hA1
  have p1 := mul_le_mul_of_nonneg_right A1 hU.le
  have p3 := mul_le_mul_of_nonneg_right m1 hU.le
  have h4 : (2 : ℝ) ^ (127 : ℤ) = 4 * 2 ^ (125 : ℤ) := by norm_num
  have h5 : 4 * (2 : ℝ) ^ (125 : ℤ) * 7 / 4 ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
  rw [hE, h4] at hE2
  rw [F32.posMax_eq]
  refine le_trans ?_ h5
  generalize (2 : ℝ) ^ (125 : ℤ) = B at *
  generalize (2 : ℝ) ^ c = U at *
  linarith only [hE2, p1, p3, hU]

/-- The two ends, from their values. -/
theorem pair {l h : Binary64} {A : ℕ} {m : ℝ} {c : ℤ} {E R : ℝ} (g1 : Fin64 l) (g2 : Fin64 h)
    (v1 : F64.val l = A * 2 ^ c) (v2 : F64.val h = (A + 1) * 2 ^ c) (hA1 : 2 ^ 23 ≤ A) (hA2 : A < 2 ^ 24)
    (hc : -149 ≤ c) (hE : E = (A + m / 2 ^ 29) * 2 ^ c)
    (top : ((A : ℝ) + 1) * 2 ^ c ≤ (Model.posMaxFinite F32.fmt).toReal) (m1 : 2 ^ 15 + 1 ≤ m)
    (m2 : m + 1 ≤ 2 ^ 29 - 2 ^ 15) (hR : |E - R| ≤ 1 / 2 ^ 38 * E) : Adj (rndF l) (rndF h) R := by
  have hU := two_zpow_pos c
  have A1 : (2 : ℝ) ^ 23 ≤ A := by exact_mod_cast hA1
  have A2 : (A : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast hA2
  have hZ : (2 : ℤ) ^ 23 ≤ A := by exact_mod_cast hA1
  have hZ2 : (A : ℤ) + 1 ≤ 2 ^ 24 := by exact_mod_cast hA2
  clear hA1 hA2
  obtain ⟨b1, b2⟩ := between hU hE A2 m1 m2 hR
  have o1 := F32.onGrid_of_int_le (A : ℤ) c (by rw [abs_of_nonneg (by omega)]; omega) hc
  have o2 := F32.onGrid_of_int_le ((A : ℤ) + 1) c (by rw [abs_of_nonneg (by omega)]; exact hZ2) hc
  rw [Int.cast_natCast] at o1
  rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at o2
  obtain ⟨f1, w1⟩ := rnd_spec_max g1 (by
    rw [v1, abs_of_nonneg (by positivity)]; exact le_trans (by linarith only [hU]) top)
  obtain ⟨f2, w2⟩ := rnd_spec_max g2 (by rw [v2, abs_of_nonneg (by positivity)]; exact top)
  rw [v1, F32.roundAt_of_onGrid o1] at w1
  rw [v2, F32.roundAt_of_onGrid o2] at w2
  exact ⟨f1, f2, A, c, hZ, hc, by rw [w1, Int.cast_natCast], by rw [w2, Int.cast_natCast],
    by rw [w1]; exact b1, by rw [w2]; exact b2⟩

/-- The binary32 neighbours of a binary64 `E > 0` that is none, from its word. -/
def cutEnds (E : Binary64) : Binary32 × Binary32 :=
  let l := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits E) &&& 0xffffffffe0000000#64
  (rndF (ExecFloat.Binary.ofNatBits l.toNat), rndF (ExecFloat.Binary.ofNatBits (l + 0x20000000#64).toNat))

set_option maxRecDepth 8000 in
/-- What the test gives: the ends are the roundings of `A·2^c` and `(A + 1)·2^c`, and `E` is between them, farther
than `2^15` units of `2^(c - 29)` from both. -/
theorem cut_vals {E : Binary64} (fE : Fin64 E) (h1 : (2 : ℝ) ^ (-200 : ℤ) ≤ F64.val E)
    (h2 : F64.val E ≤ 2 ^ (200 : ℤ))
    (hg : (65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits E) + 0x8000#64) &&&
      0x1fffffff#64).toNat) :
    ∃ (l h : Binary64) (A : ℕ) (c : ℤ) (m : ℝ), cutEnds E = (rndF l, rndF h) ∧ Fin64 l ∧ Fin64 h ∧
      F64.val l = A * 2 ^ c ∧ F64.val h = (A + 1) * 2 ^ c ∧ 2 ^ 23 ≤ A ∧ A < 2 ^ 24 ∧
      F64.val E = (A + m / 2 ^ 29) * 2 ^ c ∧ 2 ^ 15 + 1 ≤ m ∧ m + 1 ≤ 2 ^ 29 - 2 ^ 15 := by
  obtain ⟨w1, w2, hv⟩ := pos_word fE (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1)
  have hm := low_bits' _ hg
  unfold cutEnds
  simp only [mask29]
  set b := ExecFloat.Binary.toNatBits E
  have hE0 : 800 ≤ b / 2 ^ 52 := by
    clear hg hm
    by_contra hc
    have := (wordAbs_bounds b).2
    rw [← hv] at this
    have h2 : (2 : ℝ) ^ (((b / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-200 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact lt_irrefl _ (h1.trans_lt (this.trans_le h2))
  have hE1 : b / 2 ^ 52 ≤ 1300 := by
    clear hg hm
    by_contra hc
    have := (wordAbs_bounds b).1
    rw [← hv] at this
    have h3 : (2 : ℝ) ^ (201 : ℤ) ≤ 2 ^ (((b / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 := (h3.trans this).trans h2
    norm_num at h4
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w1.trans (by norm_num))] at hm
  obtain ⟨hAm, hA1, hA2, -⟩ := parts b
  have l1 : ((BitVec.ofNat 64 b >>> 29) <<< 29).toNat = b / 536870912 * 536870912 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    omega
  have l2 : ((BitVec.ofNat 64 b >>> 29) <<< 29 + 0x20000000#64).toNat = (b / 536870912 + 1) * 536870912 := by
    rw [BitVec.toNat_add, l1, show (0x20000000#64).toNat = 536870912 from rfl]
    omega
  rw [l1, l2]
  generalize hA : (4503599627370496 + b % 4503599627370496) / 536870912 = A at hAm hA1 hA2
  generalize hmd : b % 536870912 = m at hAm hm
  obtain ⟨q, hq⟩ : ∃ q, q = b / 2 ^ 52 := ⟨_, rfl⟩
  have hW : b / 536870912 = (q - 1) * 8388608 + A := by omega
  obtain ⟨g1, v1⟩ := word_val (q := q) (by omega) (by omega) hA1 hA2.le hW
  obtain ⟨g2, v2⟩ := word_val (W := b / 536870912 + 1) (A := A + 1) (q := q) (by omega) (by omega)
    (by omega) hA2 (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (q : ℤ) - 1046 := ⟨_, rfl⟩
  rw [← hc] at v1 v2
  have eE : F64.val E = (A + (m : ℝ) / 2 ^ 29) * 2 ^ c := by
    rw [hv]; unfold wordAbs
    rw [show 2 ^ 52 + b % 2 ^ 52 = A * 536870912 + m by norm_num; exact hAm,
      show ((b / 2 ^ 52 : ℕ) : ℤ) - 1075 = c + -29 by rw [hc, hq]; ring, zpow_add₀ (by norm_num)]
    push_cast; norm_num; ring
  have m1 : (2 : ℝ) ^ 15 + 1 ≤ m := by
    have := (Nat.cast_le (α := ℝ)).2 hm.1
    push_cast at this; linarith only [this]
  have m2 : (m : ℝ) + 1 ≤ 2 ^ 29 - 2 ^ 15 := by
    have := (Nat.cast_le (α := ℝ)).2 hm.2
    push_cast at this; linarith only [this]
  exact ⟨_, _, A, c, m, rfl, g1, g2, v1, by rw [v2]; push_cast; rfl, hA1, hA2, eE, m1, m2⟩

/-- **The test of the interval versions**: `E` farther than `2^15` units from every binary32. -/
theorem cut_adj {E : Binary64} (fE : Fin64 E) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ F64.val E)
    (h2 : F64.val E ≤ 2 ^ (127 : ℤ)) {R : ℝ} (hR : |F64.val E - R| ≤ 1 / 2 ^ 38 * F64.val E)
    (hg : (65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits E) + 0x8000#64) &&&
      0x1fffffff#64).toNat) : Adj (cutEnds E).1 (cutEnds E).2 R := by
  obtain ⟨l, h, A, c, m, e, g1, g2, v1, v2, hA1, hA2, hE, m1, m2⟩ := cut_vals fE
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1)
    (h2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) hg
  rw [e]
  exact pair g1 g2 v1 v2 hA1 hA2 (exp_ge hA2 hE m2 h1) hE (top_le hA1 hE m1 h2) m1 m2 hR

theorem cut_pos {E : Binary64} (fE : Fin64 E) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ F64.val E)
    (h2 : F64.val E ≤ 2 ^ (127 : ℤ)) {R : ℝ} (hR : |F64.val E - R| ≤ 1 / 2 ^ 38 * F64.val E)
    (hg : (65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits E) + 0x8000#64) &&&
      0x1fffffff#64).toNat) : F32.EnclX (cutEnds E).1 (cutEnds E).2 R := by
  obtain ⟨fl, fh, M, J, hM, -, hl, hh, k1, k2⟩ := cut_adj fE h1 h2 hR hg
  exact adj fl fh hM hl hh k1 k2

/-! ## Either sign, and the program -/

/-- The test: the low 29 bits of `v` are farther than `2^15` from `0` and `2^29`. -/
def CutOK (v : Binary64) : Prop :=
  (65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) + 0x8000#64) &&& 0x1fffffff#64).toNat

instance (v : Binary64) : Decidable (CutOK v) := inferInstanceAs (Decidable (_ < _))

/-- The neighbours of `v`, the lower one first. -/
def cutPair (v : Binary64) : Binary32 × Binary32 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)).toNat < (0x8000000000000000#64).toNat then cutEnds v
  else ((cutEnds v).2, (cutEnds v).1)

private theorem xor_eq_add (w : BitVec 64) : w ^^^ 0x8000000000000000#64 = w + 0x8000000000000000#64 := by
  have low : ∀ w : BitVec 64, w.toNat < 2 ^ 63 →
      w ^^^ 0x8000000000000000#64 = w + 0x8000000000000000#64 := fun w h => by
    have h0 : w &&& 0x8000000000000000#64 = 0#64 := by
      have := sp64_sign_mask w.toNat w.isLt
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, ite_eq_left h] at this
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ h0]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun v => v.getLsbD i) h0
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
    revert this
    cases w.getLsbD i <;> cases (0x8000000000000000#64).getLsbD i <;> decide
  by_cases h : w.toNat < 2 ^ 63
  · exact low w h
  · have e := low (w - 0x8000000000000000#64) (by bv_omega)
    rw [BitVec.sub_add_cancel] at e
    calc w ^^^ 0x8000000000000000#64
        = ((w - 0x8000000000000000#64) ^^^ 0x8000000000000000#64) ^^^ 0x8000000000000000#64 := by rw [e]
      _ = w - 0x8000000000000000#64 := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      _ = w + 0x8000000000000000#64 := by bv_omega

/-- The words of the ends of `-v`. -/
private theorem word_neg64 (v : Binary64) : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-v)) =
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) ^^^ 0x8000000000000000#64 := by
  rw [← sp64_xor_neg, toNatBits_ofNatBits_lt _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem rnd_xor {w : BitVec 64} (hw : w.toNat % 2 ^ 63 < 2047 * 2 ^ 52) :
    rndF (ExecFloat.Binary.ofNatBits (w ^^^ 0x8000000000000000#64).toNat) =
      -rndF (ExecFloat.Binary.ofNatBits w.toNat) := by
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = w.toNat :=
    toNatBits_ofNatBits_lt _ w.isLt
  have := sp64_xor_neg (ExecFloat.Binary.ofNatBits w.toNat)
  rw [hb, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rw [this]
  exact rndF_neg ((fin_iff_word64 _).2 (by rw [hb]; have := w.isLt; omega))

/-- `cutEnds` of `-v`. -/
private theorem cutEnds_neg {v : Binary64} (hw : ExecFloat.Binary.toNatBits v % 2 ^ 63 < 1151 * 2 ^ 52) :
    cutEnds (-v) = (-(cutEnds v).1, -(cutEnds v).2) := by
  unfold cutEnds
  dsimp only
  rw [word_neg64]
  have hv := toNatBits_lt64 v
  have hb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)).toNat = ExecFloat.Binary.toNatBits v :=
    Nat.mod_eq_of_lt hv
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) = w at hb
  rw [← hb] at hw
  clear hb hv
  have hl : (w &&& 0xffffffffe0000000#64).toNat = w.toNat / 2 ^ 29 * 2 ^ 29 := by
    rw [mask29, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have := w.isLt; omega
  have e1 : (w ^^^ 0x8000000000000000#64) &&& 0xffffffffe0000000#64 =
      (w &&& 0xffffffffe0000000#64) ^^^ 0x8000000000000000#64 := by
    have h0 : 0x8000000000000000#64 &&& 0xffffffffe0000000#64 = 0x8000000000000000#64 := by decide
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun v => v.getLsbD i) h0
    simp only [BitVec.getLsbD_and] at this
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    revert this
    cases w.getLsbD i <;> cases (0x8000000000000000#64).getLsbD i <;>
      cases (0xffffffffe0000000#64).getLsbD i <;> decide
  rw [e1]
  generalize w &&& 0xffffffffe0000000#64 = l at hl
  have e2 : (l ^^^ 0x8000000000000000#64) + 0x20000000#64 = (l + 0x20000000#64) ^^^ 0x8000000000000000#64 := by
    rw [xor_eq_add, xor_eq_add]; bv_omega
  have l2 : (l + 0x20000000#64).toNat = l.toNat + 2 ^ 29 := by
    rw [BitVec.toNat_add, show (0x20000000#64).toNat = 2 ^ 29 from rfl, hl]; have := w.isLt; omega
  rw [e2, rnd_xor (by rw [hl]; omega), rnd_xor (by rw [l2, hl]; omega)]

private theorem cutOK_neg (v : Binary64) (h : CutOK v) : CutOK (-v) := by
  unfold CutOK at h ⊢
  rw [word_neg64, xor_eq_add]
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) = w at h
  rw [BitVec.toNat_and, BitVec.toNat_add, show (0x1fffffff#64).toNat = 2 ^ 29 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h ⊢
  have e : ((w + 0x8000000000000000#64).toNat + (0x8000#64).toNat) % 2 ^ 64 % 2 ^ 29 =
      (w.toNat + (0x8000#64).toNat) % 2 ^ 64 % 2 ^ 29 := by
    rw [BitVec.toNat_add, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl,
      show (0x8000#64).toNat = 2 ^ 15 from rfl]
    omega
  rw [e]; exact h

private theorem neg32 (z : Binary32) : - -z = z := by
  apply ExecFloat.Binary.toModel_inj.1
  rw [ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_neg]
  exact Model.neg_neg _

/-- **The neighbours enclose strictly** every real close to `v`. -/
theorem cut_enclX {v : Binary64} (fv : Fin64 v) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ |F64.val v|)
    (h2 : |F64.val v| ≤ 2 ^ (127 : ℤ)) {R : ℝ} (hR : |F64.val v - R| ≤ 1 / 2 ^ 38 * |F64.val v|)
    (hg : CutOK v) : EnclX (cutPair v).1 (cutPair v).2 R := by
  have hw : ExecFloat.Binary.toNatBits v % 2 ^ 63 < 1151 * 2 ^ 52 := by
    by_contra hc
    have a := (wordAbs_bounds (1151 * 2 ^ 52)).1.trans (word_ge fv (by norm_num) hc)
    have : (2 : ℝ) ^ (127 : ℤ) < 2 ^ (((1151 * 2 ^ 52 / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
      zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    exact absurd (a.trans h2) (not_le.2 this)
  have hp := two_zpow_pos (-126)
  have hv := toNatBits_lt64 v
  have hs := sign_word fv (by
    by_contra hc
    have := abs_val_lt_of_word (not_le.1 hc)
    have k : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact absurd (h1.trans this.le) (not_le.2 (lt_of_le_of_ne k (by norm_num))))
  have key : ∀ {v : Binary64} {R : ℝ}, Fin64 v → 0 < F64.val v → (2 : ℝ) ^ (-126 : ℤ) ≤ |F64.val v| →
      |F64.val v| ≤ 2 ^ (127 : ℤ) → |F64.val v - R| ≤ 1 / 2 ^ 38 * |F64.val v| → CutOK v →
      EnclX (cutEnds v).1 (cutEnds v).2 R := fun fv h0 h1 h2 hR hg => by
    rw [abs_of_pos h0] at h1 h2 hR
    exact cut_pos fv h1 h2 hR hg
  unfold cutPair
  rw [Nat.mod_eq_of_lt (show ExecFloat.Binary.toNatBits v < 2 ^ 64 from hv) |> fun e =>
    (BitVec.toNat_ofNat (w := 64) (ExecFloat.Binary.toNatBits v)).trans e]
  by_cases c : ExecFloat.Binary.toNatBits v < 2 ^ 63
  · rw [ite_eq_left (c := _ < (0x8000000000000000#64).toNat) c]
    exact key fv (hs.1 c) h1 h2 hR hg
  · rw [ite_eq_right (c := _ < (0x8000000000000000#64).toNat) c]
    have h0 := hs.2 (not_lt.1 c)
    have e := F64.val_neg fv
    have k := enclX_neg (key (v := -v) (R := -R) (F64.neg_fin fv) (by rw [e]; linarith only [h0])
      (by rw [e, abs_neg]; exact h1) (by rw [e, abs_neg]; exact h2)
      (by rw [e, abs_neg, show -F64.val v - -R = -(F64.val v - R) by ring, abs_neg]; exact hR)
      (cutOK_neg v hg))
    rw [neg_neg, cutEnds_neg hw] at k
    dsimp only at k
    rwa [neg32, neg32] at k

/-- The neighbours of `y`, or, where the test fails, `slow` in the context `[b, a, m, u, …]`. -/
def cutIR {Γ : List Ty} (y : Var Γ .f64) (slow : Exp (.f32 :: .f32 :: .u64 :: .u64 :: Γ) (.tup [.f32, .f32])) :
    Exp Γ (.tup [.f32, .f32]) :=
  .let_ "u" (.note (.rem "a, b: the binary32 neighbours of the value, by its word; taken when it is near neither.")
    (.bits64 (.var y)))
  (.let_ "m" (.and (v# 0) (.word 0xffffffffe0000000#64))
  (.let_ "a" (.rnd (.ofBits64 (v# 0)))
  (.let_ "b" (.rnd (.ofBits64 (.iadd (v# 1) (.word 0x20000000#64))))
  (.ite (.expect (.ult (.word 65536#64) (.and (.iadd (v# 3) (.word 0x8000#64)) (.word 0x1fffffff#64))) true)
    (.tcons (.ite (.ult (v# 3) (.word 0x8000000000000000#64)) (v# 1) (v# 0))
      (.tcons (.ite (.ult (v# 3) (.word 0x8000000000000000#64)) (v# 0) (v# 1)) .tnil)) slow))))

theorem cutIR_eval {Γ : List Ty} (y : Var Γ .f64)
    {slow : Exp (.f32 :: .f32 :: .u64 :: .u64 :: Γ) (.tup [.f32, .f32])} (ρ : Env Γ) {z : Binary32 × Binary32}
    (hz : ∀ a b c d, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons d ρ)))) = (z.1, z.2, ())) :
    (cutIR y slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((if CutOK (ρ.get y) then cutPair (ρ.get y) else z).1,
        (if CutOK (ρ.get y) then cutPair (ρ.get y) else z).2, ()) := by
  by_cases h : CutOK (ρ.get y)
  · rw [ite_eq_left h]
    unfold CutOK at h
    by_cases c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ρ.get y))).toNat < (0x8000000000000000#64).toNat <;>
      simp only [cutIR, Exp.evalP, Env.get, decide_eq_true_eq, cutPair, h, c, ite_true, ite_false] <;> rfl
  · rw [ite_eq_right h]
    unfold CutOK at h
    simp only [cutIR, Exp.evalP, Env.get, decide_eq_true_eq, hz, h, ite_false]

end Mathri.F32
