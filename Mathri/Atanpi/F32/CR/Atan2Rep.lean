/-
The representative of the accurate path of the binary32 `atan2pi` programs. From the truncated word
`t` of `f ≈ v` (`val t ≤ f < val (t + 1)`) and the word `r` of `RN(f)`, for `v` far from every point
of the 25-bit grid, the binary64 word `(t + r)·2^28 + 896·2^52 + 2^27` is `val t + ulp/4` (`r = t`)
or `val t + 3·ulp/4` (`r = t + 1`): inside the cell of `v` (`rep_cell`). Less `k·2^52`, it is that
value times `2^-k`, inside the cell scaled by `2^-k`.
-/
module

public import Mathri.Atanpi.F32.Atan2Cell
public import Mathri.F64.Ops
import Mathri.F32.Interval
import Mathri.F32.Cmp
import Mathri.F64.Interval
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F32 (g25 cellIdx)
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Words and values -/

/-- A positive normal binary64 word `E·2^52 + m`: the value `(2^52 + m)·2^(E - 1075)`. -/
theorem val64_word {E m : ℕ} (hE1 : 1 ≤ E) (hE2 : E < 2047) (hm : m < 2 ^ 52) :
    F64.Fin64 (ExecFloat.Binary.ofNatBits (E * 2 ^ 52 + m) : Binary64) ∧
      F64.val (ExecFloat.Binary.ofNatBits (E * 2 ^ 52 + m) : Binary64) =
        ((2 ^ 52 + m : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
  have hw : E * 2 ^ 52 + m < 0x7ff0000000000000 := by omega
  have hf := F64.fin_of_word hw
  refine ⟨hf, ?_⟩
  have hb := F64.bits_lt64 (E * 2 ^ 52 + m) (by omega)
  rw [F64.val_eq_wordVal hf (by rw [hb]; omega), hb]
  unfold F64.wordVal F64.wordAbs
  rw [ite_eq_right (by omega)]
  have h1 : (E * 2 ^ 52 + m) % 2 ^ 52 = m := by omega
  have h2 : (E * 2 ^ 52 + m) / 2 ^ 52 = E := by omega
  rw [h1, h2]

/-- A positive normal binary32 word: `(2^23 + t % 2^23)·2^(t/2^23 - 150)`. -/
theorem val32_word {t : ℕ} (h1 : 2 ^ 23 ≤ t) (h2 : t < 0x7f800000) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits t : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits t : Binary32) =
        ((2 ^ 23 + t % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((t / 2 ^ 23 : ℕ) : ℤ) - 150) := by
  have hf := F32.fin_of_word h2
  refine ⟨hf, ?_⟩
  have hb := F32.bits_lt32 t (by omega)
  rw [F32.val_eq_wordVal hf (by rw [hb]; omega), hb]
  unfold F32.wordVal F32.wordAbs32
  rw [ite_eq_right (by omega)]

/-- The next binary32 word: `(2^23 + t % 2^23 + 1)·2^(t/2^23 - 150)`, across a binade too. -/
theorem val32_next {t : ℕ} (h1 : 2 ^ 23 ≤ t) (h2 : t + 1 < 0x7f800000) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits (t + 1) : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits (t + 1) : Binary32) =
        ((2 ^ 23 + t % 2 ^ 23 + 1 : ℕ) : ℝ) * 2 ^ (((t / 2 ^ 23 : ℕ) : ℤ) - 150) := by
  obtain ⟨hf, hv⟩ := val32_word (t := t + 1) (by omega) h2
  refine ⟨hf, ?_⟩
  rw [hv]
  by_cases hc : t % 2 ^ 23 + 1 < 2 ^ 23
  · have a1 : (t + 1) % 2 ^ 23 = t % 2 ^ 23 + 1 := by omega
    have a2 : (t + 1) / 2 ^ 23 = t / 2 ^ 23 := by omega
    rw [a1, a2, Nat.add_assoc]
  · have a1 : (t + 1) % 2 ^ 23 = 0 := by omega
    have a2 : (t + 1) / 2 ^ 23 = t / 2 ^ 23 + 1 := by omega
    have a3 : 2 ^ 23 + t % 2 ^ 23 + 1 = 2 ^ 24 := by omega
    rw [a1, a2, a3, show (((t / 2 ^ 23 + 1 : ℕ) : ℤ) - 150) = (((t / 2 ^ 23 : ℕ) : ℤ) - 150) + 1 by
      push_cast; ring, zpow_add_one₀ (by norm_num)]
    push_cast; ring

/-- Two positive finite binary32 words of the same value are equal. -/
theorem word32_inj {p q : ℕ} (hp : p < 0x7f800000) (hq : q < 0x7f800000)
    (h : F32.val (ExecFloat.Binary.ofNatBits p : Binary32) = F32.val (ExecFloat.Binary.ofNatBits q)) :
    p = q := by
  have fp := F32.fin_of_word hp
  have fq := F32.fin_of_word hq
  rw [F32.val_eq_wordVal fp (by rw [F32.bits_lt32 p (by omega)]; omega), F32.bits_lt32 p (by omega),
    F32.val_eq_wordVal fq (by rw [F32.bits_lt32 q (by omega)]; omega), F32.bits_lt32 q (by omega)] at h
  rcases lt_trichotomy p q with c | c | c
  · exact absurd h (F32.wordVal_lt c).ne
  · exact c
  · exact absurd h (F32.wordVal_lt c).ne'

/-! ## The cell -/

/-- **The representative lies in the cell of `v`**: with `e = t/2^23`, `M = 2^23 + t % 2^23` and
`b = r - t`, `v` and `(2M + b + 1/2)·2^(e-151)` lie in `(N·2^K, (N+1)·2^K)`, `N = 2M + b`,
`K = e - 151`, with the margin `v/2^80` for `v`. -/
theorem rep_cell {t r : ℕ} (ht1 : 2 ^ 23 ≤ t) (ht2 : t + 1 < 0x7f800000) {f v : ℝ}
    (hf1 : F32.val (ExecFloat.Binary.ofNatBits t : Binary32) ≤ f)
    (hf2 : f < F32.val (ExecFloat.Binary.ofNatBits (t + 1) : Binary32))
    (hfv : |f - v| ≤ v / 2 ^ 127) (hv0 : 0 < v) (far : ∀ n, v / 2 ^ 80 < |v - g25 n|)
    (hr : r < 0x7f800000)
    (hrv : F32.val (ExecFloat.Binary.ofNatBits r : Binary32) = Model.roundAt F32.fmt f) :
    (r = t ∨ r = t + 1) ∧
      ((2 * (2 ^ 23 + t % 2 ^ 23) + (r - t) : ℕ) : ℝ) * 2 ^ (((t / 2 ^ 23 : ℕ) : ℤ) - 151) +
        v / 2 ^ 80 < v ∧
      v + v / 2 ^ 80 <
        ((2 * (2 ^ 23 + t % 2 ^ 23) + (r - t) : ℕ) + 1 : ℝ) * 2 ^ (((t / 2 ^ 23 : ℕ) : ℤ) - 151) := by
  obtain ⟨-, vt⟩ := val32_word ht1 (by omega)
  obtain ⟨-, vt1⟩ := val32_next ht1 ht2
  set e := t / 2 ^ 23 with hed
  set M := 2 ^ 23 + t % 2 ^ 23 with hMd
  set K : ℤ := (e : ℤ) - 151 with hKd
  have hK : -150 ≤ K := by rw [hKd]; omega
  have hpK := zpow_pos (by norm_num : (0 : ℝ) < 2) K
  have e150 : (2 : ℝ) ^ ((e : ℤ) - 150) = 2 * 2 ^ K := by
    rw [hKd, show (e : ℤ) - 150 = (e : ℤ) - 151 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  rw [e150] at vt vt1
  have hM1 : 2 ^ 23 ≤ M := by omega
  have hM2 : M < 2 ^ 24 := by omega
  -- the three points
  obtain ⟨g0, g1⟩ := g25_mult hK (N := 2 * M) (by omega) (by omega)
  obtain ⟨-, g2⟩ := g25_mult hK (N := 2 * M + 1) (by omega) (by omega)
  have p0 := far (cellIdx K (2 * M))
  have p1 := far (cellIdx K (2 * M) + 1)
  have p2 := far (cellIdx K (2 * M + 1) + 1)
  rw [g0] at p0; rw [g1] at p1; rw [g2] at p2
  push_cast at p0 p1 p2 vt vt1
  have hfv' := abs_le.1 hfv
  have hm : v / 2 ^ 127 < v / 2 ^ 80 := div_lt_div_of_pos_left hv0 (by norm_num) (by norm_num)
  -- `2M·2^K + v/2^80 < v < (2M+2)·2^K - v/2^80`
  have l0 : 2 * (M : ℝ) * 2 ^ K + v / 2 ^ 80 < v := by
    rcases le_or_gt v (2 * (M : ℝ) * 2 ^ K) with h | h
    · exfalso
      rw [abs_of_nonpos (by linarith only [h])] at p0
      have : (M : ℝ) * (2 * 2 ^ K) = 2 * M * 2 ^ K := by ring
      rw [vt, this] at hf1
      linarith only [p0, hf1, hfv'.2, hm]
    · rw [abs_of_pos (by linarith only [h])] at p0; linarith only [p0]
  have l2 : v + v / 2 ^ 80 < (2 * (M : ℝ) + 1 + 1) * 2 ^ K := by
    rcases le_or_gt ((2 * (M : ℝ) + 1 + 1) * 2 ^ K) v with h | h
    · exfalso
      rw [abs_of_nonneg (by linarith only [h])] at p2
      have : ((M : ℝ) + 1) * (2 * 2 ^ K) = (2 * M + 1 + 1) * 2 ^ K := by ring
      rw [vt1, this] at hf2
      linarith only [p2, hf2, hfv'.1, hm]
    · rw [abs_of_neg (by linarith only [h])] at p2; linarith only [p2]
  -- the half: `b = 0` below `(2M+1)·2^K`, `b = 1` above
  have hRf : ∀ (N : ℕ), 2 ^ 24 ≤ N → N < 2 ^ 25 → (N : ℝ) * 2 ^ K + v / 2 ^ 80 < v →
      v + v / 2 ^ 80 < ((N : ℝ) + 1) * 2 ^ K →
      Model.roundAt F32.fmt f = g25 (cellIdx K N + N % 2) := by
    intro N h1 h2 a1 a2
    obtain ⟨c0, c1⟩ := g25_mult hK h1 h2
    have := F32.roundAt_cell .nearest (cellIdx K N) (z := f) (by rw [c0]; linarith only [a1, hfv'.1, hm])
      (by rw [c1]; linarith only [a2, hfv'.2, hm])
    rw [this, show F32.cellSel .nearest (cellIdx K N) = cellIdx K N + cellIdx K N % 2 from rfl]
    unfold cellIdx
    rw [ite_eq_left h1]
    congr 1; omega
  have hlt : ∀ q : ℕ, q < 0x7f800000 → F32.val (ExecFloat.Binary.ofNatBits q : Binary32) =
      F32.val (ExecFloat.Binary.ofNatBits r : Binary32) → r = q :=
    fun q hq h => word32_inj hr hq h.symm
  rcases lt_or_gt_of_ne (show v ≠ (2 * (M : ℝ) + 1) * 2 ^ K from fun h => by
      rw [h, sub_self, abs_zero] at p1
      have : 0 < (2 * (M : ℝ) + 1) * 2 ^ K := by positivity
      linarith only [p1, this]) with h | h
  · -- `b = 0`
    have a2 : v + v / 2 ^ 80 < ((2 * M : ℕ) + 1 : ℝ) * 2 ^ K := by
      rw [abs_of_neg (by linarith only [h])] at p1; push_cast; linarith only [p1]
    have hR := hRf (2 * M) (by omega) (by omega) (by push_cast; linarith only [l0]) a2
    rw [show 2 * M % 2 = 0 by omega, Nat.add_zero, g0] at hR
    have hrt : r = t := hlt t (by omega) (by rw [hrv, hR, vt]; push_cast; ring)
    subst hrt
    refine ⟨.inl rfl, ?_, ?_⟩
    · rw [Nat.sub_self, Nat.add_zero]; push_cast; linarith only [l0]
    · rw [Nat.sub_self, Nat.add_zero]; push_cast at a2 ⊢; linarith only [a2]
  · -- `b = 1`
    have a1 : ((2 * M + 1 : ℕ) : ℝ) * 2 ^ K + v / 2 ^ 80 < v := by
      rw [abs_of_pos (by linarith only [h])] at p1; push_cast; linarith only [p1]
    have hR := hRf (2 * M + 1) (by omega) (by omega) a1 (by push_cast; linarith only [l2])
    rw [show (2 * M + 1) % 2 = 1 by omega, g2] at hR
    have hrt : r = t + 1 := hlt (t + 1) (by omega) (by rw [hrv, hR, vt1]; push_cast; ring)
    subst hrt
    refine ⟨.inr rfl, ?_, ?_⟩
    · rw [show t + 1 - t = 1 by omega]; exact a1
    · rw [show t + 1 - t = 1 by omega]; push_cast; linarith only [l2]

end Mathri.Atanpi
