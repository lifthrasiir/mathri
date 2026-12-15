/-
The statement of the cell axiom of the binary32 `tan` CellPoly program (`Mathri.TMD.TanfCell`),
from its binades and listed inputs: a binade's tiles, lanes alone and cover, checked against the
25-bit grid, place every lane but the listed inputs with its margin inside a cell
(`Mathri.F32.tf_binade_cell`); a listed input's lane computed alone lies strictly inside its cell
(`tfNearOK`); and every finite `x ≥ 2^-12` is a lane of the binade of its exponent field
(`Mathri.F32.tf_word`).
-/
module

public import Mathri.Tan.F32.CR.TMDRegions
public import Mathri.Tan.F32.CR.CellPoly.TMD
import Mathri.F32.SinHard
import Mathri.F32.Hard

@[expose] public section

namespace Mathri.LaneGeo

/-- **A listed input**: the enclosure of `2^(P+64)·|tan x|` lies strictly inside the cell `n` of the
25-bit grid, of the normal binade `n / 2^24`: `g25 n = (2^24 + n mod 2^24)·2^(n/2^24 - 151)`. -/
def tfNearOK (q : SQ) (n : Nat) : Bool :=
  match tfTanRaw q with
  | some (_, t) =>
    Nat.ble (2 ^ 24) n && Nat.ble 23 (n / 2 ^ 24) &&
      Nat.blt ((2 ^ 24 + n % 2 ^ 24) * 2 ^ (n / 2 ^ 24 - 23)) t.1 &&
      Nat.blt t.2 ((2 ^ 24 + n % 2 ^ 24 + 1) * 2 ^ (n / 2 ^ 24 - 23))
  | none => false

end Mathri.LaneGeo

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Floats Formats.BinaryInterchange

/-- The cell `n` of a normal binade and its successor. -/
private theorem g25_normal {n : ℕ} (hn : 2 ^ 24 ≤ n) :
    g25 n = ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) * 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) ∧
      g25 (n + 1) = ((2 ^ 24 + n % 2 ^ 24 + 1 : ℕ) : ℝ) * 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) := by
  refine ⟨by unfold g25; rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))], ?_⟩
  unfold g25
  rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
  rcases lt_or_ge (n % 2 ^ 24 + 1) (2 ^ 24) with h | h
  · rw [show (n + 1) % 2 ^ 24 = n % 2 ^ 24 + 1 by omega, show (n + 1) / 2 ^ 24 = n / 2 ^ 24 by omega]
    push_cast; ring
  · rw [show (n + 1) % 2 ^ 24 = 0 by omega, show (n + 1) / 2 ^ 24 = n / 2 ^ 24 + 1 by omega,
      show 2 ^ 24 + n % 2 ^ 24 + 1 = 2 * 2 ^ 24 by omega]
    generalize n / 2 ^ 24 = e
    rw [show ((e + 1 : ℕ) : ℤ) - 151 = 1 + ((e : ℤ) - 151) by push_cast; ring,
      zpow_add₀ (by norm_num)]
    push_cast; ring

/-- **A listed input**, from its word `w` of lane `J` in the binade `E`: `|tan x|` lies strictly
inside the cell `n`. -/
theorem tf_near_of {E J w n : ℕ} (hw : w = E * 2 ^ 23 + J) (hJ : J < 2 ^ 23) (hE1 : 115 ≤ E)
    (hE2 : E ≤ 254) (h : tfNearOK (tfAt (tfChain SinChainData.chain E) (2 ^ 23 + J)) n = true) :
    g25 n < |Real.tan (val (ExecFloat.Binary.ofNatBits w : Binary32))| ∧
      |Real.tan (val (ExecFloat.Binary.ofNatBits w : Binary32))| < g25 (n + 1) := by
  have hcs := tfChain_enc SinChainData.chain_ok SinChainData.chain_len hE1 hE2
  have hl := tfChain_length SinChainData.chain E
  have hq : SEnc tfP1 (tfAt (tfChain SinChainData.chain E) (2 ^ 23 + J)) (xOf E J) := by
    have := tfAt_enc hcs hl (K := 2 ^ 23 + J) (by omega)
    simpa [xOf] using this
  rw [hw, val_lane hJ (by omega) hE2]
  unfold tfNearOK at h
  split at h
  · rename_i pos t ht
    obtain ⟨-, v1, v2, -, -⟩ := tfTanRaw_spec hq ht
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨hn, he⟩, h1⟩, h2⟩ := h
    obtain ⟨g1, g2⟩ := g25_normal hn
    rw [g1, g2]
    set V := |Real.tan (xOf E J)|
    set e := n / 2 ^ 24
    have hs : (2 : ℝ) ^ ((e : ℤ) - 151) * 2 ^ (tfP + 64) = ((2 ^ (e - 23) : ℕ) : ℝ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      push_cast
      rw [← zpow_natCast]
      congr 1
      have : ((tfP : ℕ) : ℤ) = 64 := rfl
      rw [this]; push_cast [show 23 ≤ e from he]; ring
    have hP : (0 : ℝ) < 2 ^ (tfP + 64) := by positivity
    have c1 : ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) * 2 ^ ((e : ℤ) - 151) * 2 ^ (tfP + 64) <
        2 ^ (tfP + 64) * V := by
      rw [mul_assoc, hs]
      exact lt_of_lt_of_le (by exact_mod_cast h1) v1
    have c2 : 2 ^ (tfP + 64) * V <
        ((2 ^ 24 + n % 2 ^ 24 + 1 : ℕ) : ℝ) * 2 ^ ((e : ℤ) - 151) * 2 ^ (tfP + 64) := by
      rw [mul_assoc, hs]
      exact lt_of_le_of_lt v2 (by exact_mod_cast h2)
    rw [mul_comm (2 ^ (tfP + 64) : ℝ)] at c1 c2
    exact ⟨lt_of_mul_lt_mul_right c1 hP.le, lt_of_mul_lt_mul_right c2 hP.le⟩
  · exact absurd h (by simp)

/-- **The statement of the cell axiom**, from every binade and every listed input. -/
theorem tanf_cell_of_regions {near : List (ℕ × ℕ)}
    (hR : ∀ E, 115 ≤ E → E ≤ 254 → ∀ J < 2 ^ 23, hardAt near E J = false →
      TfCellV |Real.tan (xOf E J)|)
    (hN : ∀ p ∈ near, g25 p.2 < |Real.tan (val (ExecFloat.Binary.ofNatBits p.1 : Binary32))| ∧
      |Real.tan (val (ExecFloat.Binary.ofNatBits p.1 : Binary32))| < g25 (p.2 + 1)) :
    Mathri.TMD.TanfCell near := by
  intro x hx h1
  split
  · rename_i n hn
    have := hN _ (lookup_mem hn)
    rwa [ExecFloat.Binary.ofNatBits_toNatBits] at this
  · rename_i hn
    have hnh := lookup_none_hard hn
    obtain ⟨E, J, hE1, hE2, hJ, hwE, hxv⟩ := tf_word hx h1
    rw [hwE] at hnh
    obtain ⟨n, c1, c2⟩ := hR E hE1 hE2 J hJ (hardAt_false hnh)
    refine ⟨n, ?_, ?_⟩ <;> simp only [Mathri.TMD.tanfCellB, hxv] <;> assumption

end Mathri.F32
