/-
The rounding test on a word (`Mathri.Pow.F32.Fast.fkFlag`): a normal binary64 `E` whose low 29 bits are
farther than `2^15` from `2^28` lies farther than `2^15` units of its last place from every midpoint of
binary32, so every real within `2^-38·E` of it has its rounding (`gate_spec`).
-/
module

public import Mathri.F64.Scale
public import Mathri.F32.Directed
public import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.EndsX
import Mathri.F32.Interval
import Mathri.F64.EFT
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A real close to `n·2^c`, `2^23 ≤ n ≤ 2^24`, rounds to it: within half its spacing, and within a
quarter below `2^23·2^c`. -/
private theorem near {v : ℝ} {n c : ℤ} (hc : -149 ≤ c) (h1 : 2 ^ 23 ≤ n) (h2 : n ≤ 2 ^ 24)
    (hv : |v - n * 2 ^ c| < 2 ^ c / 2)
    (hb : (n : ℝ) * 2 ^ c ≤ v ∨ 2 ^ 23 < n ∨ |v - n * 2 ^ c| < 2 ^ c / 4) :
    Model.roundAt F32.fmt v = n * 2 ^ c := by
  have hg := two_zpow_pos c
  have gn : F32.OnGrid ((n : ℝ) * 2 ^ c) := F32.onGrid_of_int_le n c (by
    rw [abs_of_nonneg (by omega)]; exact h2) (by omega)
  have g0 : F32.OnGrid ((2 : ℝ) ^ (c + 23)) := by
    have := F32.onGrid_of_int 1 (c + 23) (by norm_num) (by omega)
    simpa using this
  have e0 : (2 : ℝ) ^ (c + 23) = 2 ^ 23 * 2 ^ c := by rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
  have hn1 : (2 : ℝ) ^ 23 ≤ n := by exact_mod_cast h1
  have hnn : (2 : ℝ) ^ (c + 23) ≤ n * 2 ^ c := by
    rw [e0]; exact mul_le_mul_of_nonneg_right hn1 hg.le
  have hd := F32.round_nearest gn v
  rw [abs_sub_comm (n * 2 ^ c : ℝ) v] at hd
  set w := Model.roundAt F32.fmt v
  have tri : |w - n * 2 ^ c| ≤ |w - v| + |v - n * 2 ^ c| := abs_sub_le _ _ _
  have ee : (2 : ℝ) ^ (c + 23 - 23) = 2 ^ c := by congr 1; ring
  have pos : ∀ {x : ℝ}, (2 : ℝ) ^ (c + 23) ≤ x → (2 : ℝ) ^ (c + 23) ≤ |x| :=
    fun h => h.trans (le_abs_self _)
  have up : (2 : ℝ) ^ (c + 23) ≤ v → w = n * 2 ^ c := fun h => by
    have hw : (2 : ℝ) ^ (c + 23) ≤ w := by
      have := Model.roundAt_mono F32.fmt h
      rwa [F32.roundAt_of_onGrid g0] at this
    exact F32.grid_eq_of_close (F32.onGrid_roundAt v) gn (c + 23) (pos hw) (pos hnn)
      (by rw [ee]; linarith only [tri, hd, hv])
  rcases hb with hb | hb | hb
  · exact up (hnn.trans hb)
  · refine up ?_
    have : (2 : ℝ) ^ 23 + 1 ≤ n := by exact_mod_cast hb
    have h3 := mul_le_mul_of_nonneg_right this hg.le
    rw [e0]; linarith only [h3, (abs_lt.1 hv).1, hg]
  · have e1 : (2 : ℝ) ^ (c + 22 - 23) = 2 ^ c / 2 := by
      rw [show c + 22 - 23 = c - 1 by ring, zpow_sub₀ (by norm_num), zpow_one]
    have e2 : (2 : ℝ) ^ (c + 22) = 2 ^ 22 * 2 ^ c := by rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
    have hlow : (2 : ℝ) ^ (c + 22) ≤ n * 2 ^ c - 2 ^ c / 2 := by
      have := mul_le_mul_of_nonneg_right hn1 hg.le
      rw [e2]; linarith only [this, hg]
    have t2 := (abs_le.1 (tri.trans (by linarith only [hd, hb] : _ ≤ (2 : ℝ) ^ c / 2))).1
    have hw : (2 : ℝ) ^ (c + 22) ≤ w := by linarith only [hlow, t2]
    exact F32.grid_eq_of_close (F32.onGrid_roundAt v) gn (c + 22) (hw.trans (le_abs_self _))
      ((hlow.trans (by linarith only [hg])).trans (le_abs_self _))
      (by rw [e1]; linarith only [tri, hd, hb])

private theorem low_nat {b : ℕ} (h : 65536 < (b + 268468224) % 536870912) :
    b % 536870912 < 268402688 ∨ 268468225 ≤ b % 536870912 := by omega

/-- The low 29 bits. On a word, not on its number: matching the literals of a rewritten hypothesis
makes the kernel unfold `Nat.mod`. -/
private theorem low_bits (n : BitVec 64)
    (h : (65536#64).toNat < ((n + 0x10008000#64) &&& 0x1fffffff#64).toNat) :
    n.toNat % 536870912 < 268402688 ∨ 268468225 ≤ n.toNat % 536870912 := by
  rw [BitVec.toNat_and, BitVec.toNat_add, show (0x10008000#64).toNat = 268468224 from rfl,
    show (0x1fffffff#64).toNat = 2 ^ 29 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (65536#64).toNat = 65536 from rfl, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num)),
    show 2 ^ 29 = 536870912 from rfl] at h
  exact low_nat h

private theorem parts (b : ℕ) :
    4503599627370496 + b % 4503599627370496 =
      (4503599627370496 + b % 4503599627370496) / 536870912 * 536870912 + b % 536870912 ∧
    8388608 ≤ (4503599627370496 + b % 4503599627370496) / 536870912 ∧
    (4503599627370496 + b % 4503599627370496) / 536870912 < 16777216 ∧ b % 536870912 < 536870912 := by
  omega

set_option maxRecDepth 8000 in
/-- **The test.** -/
theorem gate_spec {E : Binary64} (fE : Fin64 E) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ val E) {R : ℝ}
    (hR : |val E - R| ≤ 1 / 2 ^ 38 * val E)
    (hg : (65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits E) + 0x10008000#64) &&&
      0x1fffffff#64).toNat) :
    Model.roundAt F32.fmt R = Model.roundAt F32.fmt (val E) := by
  obtain ⟨w1, w2, hv⟩ := pos_word fE (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1)
  set b := ExecFloat.Binary.toNatBits E
  have hE0 : 897 ≤ b / 2 ^ 52 := by
    clear hg hR
    by_contra hc
    have := (wordAbs_bounds b).2
    rw [← hv] at this
    have h2 : (2 : ℝ) ^ (((b / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-126 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact lt_irrefl _ (h1.trans_lt (this.trans_le h2))
  -- the low bits
  have hm := low_bits _ hg
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w1.trans (by norm_num))] at hm
  obtain ⟨hAm, hA1, hA2, hm29⟩ := parts b
  set c : ℤ := ((b / 2 ^ 52 : ℕ) : ℤ) - 1046 with hc
  have hc149 : -149 ≤ c := by clear hm hAm hA1 hA2 hm29 hg; omega
  have hcg := two_zpow_pos c
  generalize hA : (4503599627370496 + b % 4503599627370496) / 536870912 = A at hAm hA1 hA2
  generalize hmd : b % 536870912 = m at hAm hm29 hm
  have eE : val E = (A + (m : ℝ) / 2 ^ 29) * 2 ^ c := by
    rw [hv]; unfold wordAbs
    rw [show 2 ^ 52 + b % 2 ^ 52 = A * 536870912 + m by norm_num; exact hAm, show ((b / 2 ^ 52 : ℕ) : ℤ) - 1075 = c - 29 by rw [hc]; ring, zpow_sub₀ (by norm_num)]
    push_cast; norm_num; ring
  have hmr : (m : ℝ) < 2 ^ 29 := by exact_mod_cast hm29
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA2r : (A : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast hA2
  have hEu : val E ≤ 2 ^ 24 * 2 ^ c := by
    rw [eE]; refine mul_le_mul_of_nonneg_right ?_ hcg.le
    have : (m : ℝ) / 2 ^ 29 ≤ 1 := by rw [div_le_one (by positivity)]; exact hmr.le
    linarith only [this, hA2r]
  have hR' := abs_le.1 (hR.trans (by linarith only [hEu] : _ ≤ (2 : ℝ) ^ c / 2 ^ 14))
  clear hg hE0 w1 w2 hA hmd hAm
  rcases hm with hlow | hmu'
  · have hml : (m : ℝ) ≤ 2 ^ 28 - 2 ^ 15 - 1 := by
      have : m + 1 ≤ 268402688 := hlow
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this; linarith only [this]
    have d : val E - (A : ℤ) * 2 ^ c = (m : ℝ) / 2 ^ 29 * 2 ^ c := by rw [eE]; push_cast; ring
    have d0 : 0 ≤ (m : ℝ) / 2 ^ 29 * 2 ^ c := by positivity
    have d1 : (m : ℝ) / 2 ^ 29 * 2 ^ c ≤ (1 / 2 - 1 / 2 ^ 14) * 2 ^ c - 2 ^ c / 2 ^ 29 := by
      have := mul_le_mul_of_nonneg_right hml hcg.le
      linarith only [this]
    have pE : Model.roundAt F32.fmt (val E) = (A : ℤ) * 2 ^ c :=
      near hc149 (by exact_mod_cast hA1) (by exact_mod_cast hA2.le)
        (by rw [d, abs_of_nonneg d0]; linarith only [d1, hcg]) (.inl (by linarith only [d, d0]))
    have pR : Model.roundAt F32.fmt R = (A : ℤ) * 2 ^ c := by
      refine near hc149 (by exact_mod_cast hA1) (by exact_mod_cast hA2.le) ?_ ?_
      · rw [abs_lt]; constructor <;> linarith only [hR'.1, hR'.2, d, d0, d1, hcg]
      · rcases le_or_gt ((A : ℤ) * (2 : ℝ) ^ c) R with h | h
        · exact .inl h
        · right; right; rw [abs_of_neg (by linarith only [h])]
          linarith only [hR'.2, d, d0, hcg]
    rw [pE, pR]
  · have hmu : (2 : ℝ) ^ 28 + 2 ^ 15 + 1 ≤ m := by
      have := (Nat.cast_le (α := ℝ)).2 hmu'
      push_cast at this; linarith only [this]
    have d : ((A + 1 : ℕ) : ℤ) * (2 : ℝ) ^ c - val E = (1 - (m : ℝ) / 2 ^ 29) * 2 ^ c := by
      rw [eE]; push_cast; ring
    have d0 : 0 ≤ (1 - (m : ℝ) / 2 ^ 29) * 2 ^ c :=
      mul_nonneg (by rw [sub_nonneg, div_le_one (by positivity)]; exact hmr.le) hcg.le
    have d1 : (1 - (m : ℝ) / 2 ^ 29) * 2 ^ c ≤ (1 / 2 - 1 / 2 ^ 14) * 2 ^ c - 2 ^ c / 2 ^ 29 := by
      have := mul_le_mul_of_nonneg_right hmu hcg.le
      linarith only [this]
    have nb : (2 : ℤ) ^ 23 < ((A + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.lt_succ_of_le hA1
    have nu : ((A + 1 : ℕ) : ℤ) ≤ 2 ^ 24 := by exact_mod_cast hA2
    have pE : Model.roundAt F32.fmt (val E) = ((A + 1 : ℕ) : ℤ) * 2 ^ c :=
      near hc149 nb.le nu (by rw [abs_sub_comm, d, abs_of_nonneg d0]; linarith only [d1, hcg])
        (.inr (.inl nb))
    have pR : Model.roundAt F32.fmt R = ((A + 1 : ℕ) : ℤ) * 2 ^ c :=
      near hc149 nb.le nu
        (by rw [abs_lt]; constructor <;> linarith only [hR'.1, hR'.2, d, d0, d1, hcg]) (.inr (.inl nb))
    rw [pE, pR]

/-! ## The neighbours -/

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
      val (ExecFloat.Binary.ofNatBits (W * 536870912) : Binary64) = A * 2 ^ ((q : ℤ) - 1046) := by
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
private theorem adj {lo hi : Binary32} {M J : ℤ} {Y : ℝ} (fl : F32.Fin32 lo) (fh : F32.Fin32 hi)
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
private theorem between {A m U E R : ℝ} (hU : 0 < U) (hE : E = (A + m / 2 ^ 29) * U) (hA : A + 1 ≤ 2 ^ 24)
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

/-- The two ends, from their values. -/
private theorem pair {l h : Binary64} {A : ℕ} {m : ℝ} {c : ℤ} {E R : ℝ} (g1 : Fin64 l) (g2 : Fin64 h)
    (v1 : val l = A * 2 ^ c) (v2 : val h = (A + 1) * 2 ^ c) (hA1 : 2 ^ 23 ≤ A) (hA2 : A < 2 ^ 24)
    (hc : -149 ≤ c) (hE : E = (A + m / 2 ^ 29) * 2 ^ c) (hE2 : E ≤ 2 ^ (127 : ℤ)) (m1 : 2 ^ 15 + 1 ≤ m)
    (m2 : m + 1 ≤ 2 ^ 29 - 2 ^ 15) (hR : |E - R| ≤ 1 / 2 ^ 38 * E) : Adj (rndF l) (rndF h) R := by
  have hU := two_zpow_pos c
  have A1 : (2 : ℝ) ^ 23 ≤ A := by exact_mod_cast hA1
  have A2 : (A : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast hA2
  have hZ : (2 : ℤ) ^ 23 ≤ A := by exact_mod_cast hA1
  have hZ2 : (A : ℤ) + 1 ≤ 2 ^ 24 := by exact_mod_cast hA2
  clear hA1 hA2
  obtain ⟨b1, b2⟩ := between hU hE A2 m1 m2 hR
  have top : ((A : ℝ) + 1) * 2 ^ c ≤ (Model.posMaxFinite F32.fmt).toReal := by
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
def fkEnds (E : Binary64) : Binary32 × Binary32 :=
  let l := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits E) &&& 0xffffffffe0000000#64
  (rndF (ExecFloat.Binary.ofNatBits l.toNat), rndF (ExecFloat.Binary.ofNatBits (l + 0x20000000#64).toNat))

set_option maxRecDepth 8000 in
/-- **The test of the interval versions**: `E` farther than `2^15` units from every binary32. -/
theorem ends_adj {E : Binary64} (fE : Fin64 E) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ val E)
    (h2 : val E ≤ 2 ^ (127 : ℤ)) {R : ℝ} (hR : |val E - R| ≤ 1 / 2 ^ 38 * val E)
    (hg : (65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits E) + 0x8000#64) &&&
      0x1fffffff#64).toNat) : Adj (fkEnds E).1 (fkEnds E).2 R := by
  obtain ⟨w1, w2, hv⟩ := pos_word fE (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1)
  have hm := low_bits' _ hg
  unfold fkEnds
  simp only [mask29]
  set b := ExecFloat.Binary.toNatBits E
  have hE0 : 897 ≤ b / 2 ^ 52 := by
    clear hg hR hm
    by_contra hc
    have := (wordAbs_bounds b).2
    rw [← hv] at this
    have h2 : (2 : ℝ) ^ (((b / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-126 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact lt_irrefl _ (h1.trans_lt (this.trans_le h2))
  have hE1 : b / 2 ^ 52 ≤ 1150 := by
    clear hg hR hm
    by_contra hc
    have := (wordAbs_bounds b).1
    rw [← hv] at this
    have h3 : (2 : ℝ) ^ (128 : ℤ) ≤ 2 ^ (((b / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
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
  have hc149 : -149 ≤ c := by omega
  have eE : val E = (A + (m : ℝ) / 2 ^ 29) * 2 ^ c := by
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
  exact pair g1 g2 v1 (by rw [v2]; push_cast; rfl) hA1 hA2 hc149 eE h2 m1 m2 hR

theorem ends_spec {E : Binary64} (fE : Fin64 E) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ val E)
    (h2 : val E ≤ 2 ^ (127 : ℤ)) {R : ℝ} (hR : |val E - R| ≤ 1 / 2 ^ 38 * val E)
    (hg : (65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits E) + 0x8000#64) &&&
      0x1fffffff#64).toNat) : F32.EnclX (fkEnds E).1 (fkEnds E).2 R := by
  obtain ⟨fl, fh, M, J, hM, -, hl, hh, k1, k2⟩ := ends_adj fE h1 h2 hR hg
  exact adj fl fh hM hl hh k1 k2

end Mathri.Pow.F32.Fast
