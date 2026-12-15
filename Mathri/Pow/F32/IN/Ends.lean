/-
The ends that the interval versions of the binary32 powers return, as one magnitude word `m`:

    m = L                  [L, L + 1]   (`x^y` strictly between the two)
    m = L + 2^31           [L, L]       (`x^y` is that binary32)
    m = 0x7f800000         [largest finite, +∞]

(`InN`). `PowNear v`: `v` is a binary32, or every binary32 lies more than `2^-100·v` from it, what
the axioms `Mathri.TMD.powf_in_tmd` and `Mathri.TMD.pownf_in_tmd` state. Also: the strict
enclosure by a word and the next (`enclX_step`), and a binary32 within `2^(K-2)` of a grid point
`P·2^K` is that point (`grid_eq`).
-/
module

public import Mathri.F32.Directed
public import Mathri.F32.Interval
import Mathri.F32.EndsX
import Mathri.F32.Grid
import Mathri.F32.RoundNear

@[expose] public section

namespace Mathri.Pow

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000

/-- `v` is a binary32, or every binary32 lies more than `2^-100·v` from it. -/
def PowNear (v : ℝ) : Prop :=
  (∃ z : Binary32, Fin32 z ∧ val z = v) ∨ ∀ z : Binary32, Fin32 z → v / 2 ^ 100 < |val z - v|

/-- The magnitude word `m` gives the strict enclosure `[L, H]` of `v`. -/
def InN (m : ℕ) (v : ℝ) : Prop :=
  ∃ L H : ℕ, L ≤ 0x7f7fffff ∧
    ((H = L + 1 ∧ (m = L ∨ (L = 0x7f7fffff ∧ m = 0x7f800000))) ∨ (H = L ∧ m = L + 2 ^ 31)) ∧
    EnclX (ExecFloat.Binary.ofNatBits L) (ExecFloat.Binary.ofNatBits H) v

/-- **`[L, L + 1]` encloses `v > 0` strictly** when `v` lies strictly between their values (or above
`L` = the largest finite). -/
theorem enclX_step {L : ℕ} (hL : L < 0x7f800000) {v : ℝ}
    (h1 : val (ExecFloat.Binary.ofNatBits L : Binary32) < v)
    (h2 : L + 1 = 0x7f800000 ∨ v < val (ExecFloat.Binary.ofNatBits (L + 1) : Binary32)) :
    EnclX (ExecFloat.Binary.ofNatBits L) (ExecFloat.Binary.ofNatBits (L + 1)) v := by
  set c : Binary32 := ExecFloat.Binary.ofNatBits (L + 1) with hcd
  have hcw : ExecFloat.Binary.toNatBits c = L + 1 := toNatBits_ofNatBits32 _ (by omega)
  have hpw : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) =
      ExecFloat.Binary.ofNatBits L := by rw [hcw, Nat.add_sub_cancel]
  have hc : (Fin32 c ∧ 0 < val c) ∨ c = pinf := by
    rcases h2 with h2 | h2
    · right; rw [hcd, h2]; rfl
    · have fL : Fin32 (ExecFloat.Binary.ofNatBits L : Binary32) := fin_of_word hL
      have hL0 : 0 ≤ val (ExecFloat.Binary.ofNatBits L : Binary32) := by
        have := val_word_sign _ fL
        rw [toNatBits_ofNatBits32 _ (by omega)] at this
        exact this.1 (by omega)
      by_cases hL1 : L + 1 = 0x7f800000
      · right; rw [hcd, hL1]; rfl
      · exact .inl ⟨fin_of_word (by omega), by linarith⟩
  obtain ⟨fP, -, -, aP⟩ := prev_spec hc
  rw [hpw] at fP aP
  have hhi : c = pinf ∨ (Fin32 c ∧ v ≤ val c) := by
    rcases h2 with h2 | h2
    · left; rw [hcd, h2]; rfl
    · rcases hc with ⟨fc, -⟩ | hc
      · exact .inr ⟨fc, h2.le⟩
      · exact .inl hc
  have hlt : c = pinf ∨ (Fin32 c ∧ v < val c) := by
    rcases h2 with h2 | h2
    · left; rw [hcd, h2]; rfl
    · rcases hc with ⟨fc, -⟩ | hc
      · exact .inr ⟨fc, h2⟩
      · exact .inl hc
  refine ⟨⟨.inr ⟨fP, h1.le⟩, hhi, fun z hz hlo hhz => ?_⟩, fun _ z hz e => ?_, fun _ _ _ => ?_,
    fun hv _ _ => ?_⟩
  · rcases hlo with hlo | ⟨-, hlo⟩
    · exact absurd (hlo ▸ fP) (by decide)
    have := aP z hz (by
      rcases hhz with hhz | ⟨-, hhz⟩
      · exact .inl hhz
      · exact .inr hhz)
    linarith
  · have := aP z hz (by
      rcases hlt with h | ⟨-, h⟩
      · exact .inl h
      · exact .inr (e ▸ h))
    linarith
  · rw [signBit_word _ (by omega)]; simp only [decide_eq_false_iff_not, not_le]; omega
  · have hL0 : 0 ≤ val (ExecFloat.Binary.ofNatBits L : Binary32) := by
      have := val_word_sign _ fP
      rw [toNatBits_ofNatBits32 _ (by omega)] at this
      exact this.1 (by omega)
    linarith

/-- **A binary32 next to a grid point is that point**: `v` within `2^(K-2)` of `P·2^K`, with
`-149 ≤ K` and `v ≥ 2^(K+22)` from `K ≥ -147` up. -/
theorem grid_eq {z : Binary32} (hz : Fin32 z) {K P : ℤ} (hK : -149 ≤ K)
    (hb : -147 ≤ K → (2 : ℝ) ^ (K + 22) ≤ |val z|) (hd : |val z - P * 2 ^ K| < 2 ^ (K - 2)) :
    val z = P * 2 ^ K := by
  have hg := onGrid_val hz
  obtain ⟨n, hn⟩ : ∃ n : ℤ, val z = n * 2 ^ (K - 1) := by
    by_cases h : K ≤ -148
    · obtain ⟨n, hn⟩ := roundAt_mul_of_le (val z) (K := K - 1) (by omega)
      exact ⟨n, by rw [← hn, roundAt_of_onGrid hg]⟩
    · obtain ⟨n, hn⟩ := exists_int_of_le hg (K + 22) (hb (by omega))
      exact ⟨n, by rw [hn]; congr 2; ring⟩
  have e1 : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    rw [show K = K - 1 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring_nf
  have e2 : (2 : ℝ) ^ (K - 2) = 2 ^ (K - 1) / 2 := by
    rw [show K - 1 = K - 2 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  have hp : (0 : ℝ) < 2 ^ (K - 1) := zpow_pos (by norm_num) _
  rw [hn, e1, e2] at hd
  rw [show (n : ℝ) * 2 ^ (K - 1) - P * (2 * 2 ^ (K - 1)) = ((n - 2 * P : ℤ) : ℝ) * 2 ^ (K - 1) by
    push_cast; ring, abs_mul, abs_of_pos hp] at hd
  have hlt : |((n - 2 * P : ℤ) : ℝ)| < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have : n - 2 * P = 0 := by
    rw [← Int.cast_abs] at hlt
    have : |n - 2 * P| < 1 := by exact_mod_cast hlt
    exact abs_lt.1 this |>.elim (fun a b => by omega)
  rw [hn, e1]
  have : (n : ℝ) = 2 * P := by exact_mod_cast (by omega : n = 2 * P)
  rw [this]; ring

end Mathri.Pow
