/-
The cell path of the binary64 `erfc` kernel (`Mathri.Erfc.c64CellM`): on the word `A` of `|x|`,
`7/16 ≤ |x| < 27.25`, the cell `i = A/2^48 - 0x3fdc`, `z = |x| - c_i` exactly, and `Ph + Pl` within
`2^-57` (relatively) of `erfcx |x|`, with `|Pl| ≤ Ph/512` and `2^-8 ≤ Ph ≤ 1` (`c64Cell_spec`).
-/
module

public import Mathri.Erfc.F64.Cert
public import Mathri.Erfc.F64.Fn
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Erf (dq isFinW erfTab tailM decodes_dq)
open Mathri.Erfc.F64.Data (cells words)

/-- The index from the word `A` of `|x|`. -/
theorem c64Idx_toNat {A : ℕ} (h1 : 0x3fdc000000000000 ≤ A) (h2 : A < 2 ^ 63) :
    (c64Idx (BitVec.ofNat 64 A)).toNat = A / 2 ^ 48 - 0x3fdc := by
  have hA : A < 2 ^ 64 := by omega
  simp only [c64Idx, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA, Nat.shiftRight_eq_div_pow]
  omega

/-- The cell of `|x|`: `z = |x| - c_i` on the grid, at most the radius, and zero or at least
`2^-400`. -/
theorem xcell_split {A : ℕ} (h1 : 0x3fdc000000000000 ≤ A) (h2 : A < 0x403b400000000000) :
    A / 2 ^ 48 - 0x3fdc < 96 ∧
      OnGrid (wordAbs A - xCenter (A / 2 ^ 48 - 0x3fdc)) ∧
      |wordAbs A - xCenter (A / 2 ^ 48 - 0x3fdc)| ≤ xRadius (A / 2 ^ 48 - 0x3fdc) ∧
      (wordAbs A - xCenter (A / 2 ^ 48 - 0x3fdc) = 0 ∨
        (2 : ℝ) ^ (-400 : ℤ) ≤ |wordAbs A - xCenter (A / 2 ^ 48 - 0x3fdc)|) := by
  set E := A / 2 ^ 52 with hEd
  set F := A % 2 ^ 52 with hFd
  have hE1 : 1021 ≤ E := by omega
  have hE2 : E ≤ 1027 := by omega
  have htop : 0x3fdc + (A / 2 ^ 48 - 0x3fdc) = A / 2 ^ 48 := by omega
  have hTE : A / 2 ^ 48 / 16 = E := by omega
  have hTk : A / 2 ^ 48 % 16 = F / 2 ^ 48 := by omega
  set r := F % 2 ^ 48 with hrd
  have hF : F = F / 2 ^ 48 * 2 ^ 48 + r := by omega
  have hr : r < 2 ^ 48 := by omega
  set u : ℝ := 2 ^ ((E : ℤ) - 1075) with hud
  have hu0 : 0 < u := zpow_pos (by norm_num) _
  have hu47 : ((2 : ℝ) ^ 47) * u = (xRadius (A / 2 ^ 48 - 0x3fdc) : ℝ) := by
    unfold xRadius; rw [htop, hTE]; push_cast
    rw [hud, zpow_sub₀ (by norm_num), zpow_natCast]; field_simp
  have hwa : wordAbs A = ((2 ^ 52 + F : ℕ) : ℝ) * u := by
    unfold wordAbs; rw [hud]
  have hc : (xCenter (A / 2 ^ 48 - 0x3fdc) : ℝ) =
      ((2 ^ 52 + F / 2 ^ 48 * 2 ^ 48 + 2 ^ 47 : ℕ) : ℝ) * u := by
    unfold xCenter; rw [htop, hTE, hTk]; push_cast
    rw [hud, zpow_sub₀ (by norm_num), zpow_natCast]; field_simp; ring
  have hz : wordAbs A - xCenter (A / 2 ^ 48 - 0x3fdc) = ((r : ℝ) - 2 ^ 47) * u := by
    rw [hwa, hc]
    have : ((2 ^ 52 + F : ℕ) : ℝ) = 2 ^ 52 + (F / 2 ^ 48 : ℕ) * 2 ^ 48 + r := by
      rw [show 2 ^ 52 + F = 2 ^ 52 + F / 2 ^ 48 * 2 ^ 48 + r by omega]; push_cast; ring
    rw [this]; push_cast; ring
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hz]
    refine ⟨(r : ℤ) - 2 ^ 47, (E : ℤ) - 1075, by rw [hud]; push_cast; ring, ?_, by omega⟩
    rw [abs_lt]; constructor <;> push_cast <;> omega
  · rw [hz, abs_mul, abs_of_pos hu0, ← hu47]
    refine mul_le_mul_of_nonneg_right ?_ hu0.le
    rw [abs_le]; constructor
    · have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      linarith only [this]
    · have : (r : ℝ) + 1 ≤ 2 ^ 48 := by exact_mod_cast hr
      linarith only [this]
  · rw [hz]
    by_cases h0 : r = 2 ^ 47
    · left; rw [h0]; push_cast; ring
    · right
      have h1 : (1 : ℝ) ≤ |(r : ℝ) - 2 ^ 47| := by
        rcases Nat.lt_or_gt_of_ne h0 with h | h
        · have : (r : ℝ) + 1 ≤ 2 ^ 47 := by exact_mod_cast h
          rw [abs_of_neg (by linarith only [this])]; linarith only [this]
        · have : (2 : ℝ) ^ 47 + 1 ≤ r := by exact_mod_cast h
          rw [abs_of_pos (by linarith only [this])]; linarith only [this]
      rw [abs_mul, abs_of_pos hu0]
      have hu : (2 : ℝ) ^ (-400 : ℤ) ≤ u := by
        rw [hud]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact hu.trans (le_mul_of_one_le_left hu0.le h1)

private theorem ok_finC {e : XCell64} (h : e.ok = true) : isFinW e.c = true := by
  simp only [XCell64.ok, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private def dflt : XCell64 := ⟨0, 0, [], 0, 0, 0, 0, 0, 0⟩

/-- **The cell path** on the word `A` of `|x|`, `7/16 ≤ |x| < 27.25`. -/
theorem c64Cell_spec (m : Mode) {x : Binary64} (hx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (h1 : 0x3fdc000000000000 ≤ A)
    (h2 : A < 0x403b400000000000) :
    Fin64 (c64CellM m words (BitVec.ofNat 64 A)).1 ∧ Fin64 (c64CellM m words (BitVec.ofNat 64 A)).2 ∧
      |val (c64CellM m words (BitVec.ofNat 64 A)).1 + val (c64CellM m words (BitVec.ofNat 64 A)).2 -
        erfcx (|val x|)| ≤ xB * erfcx (|val x|) ∧
      |val (c64CellM m words (BitVec.ofNat 64 A)).2| ≤ val (c64CellM m words (BitVec.ofNat 64 A)).1 / 512 ∧
      1 / 2 ^ 8 ≤ val (c64CellM m words (BitVec.ofNat 64 A)).1 ∧
      val (c64CellM m words (BitVec.ofNat 64 A)).1 ≤ 1 := by
  obtain ⟨hk, hg, hzR, hz0⟩ := xcell_split h1 h2
  generalize hkd : A / 2 ^ 48 - 0x3fdc = k at hk hg hzR hz0
  have hidx : c64Idx (BitVec.ofNat 64 A) = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    rw [c64Idx_toNat h1 (by omega), BitVec.toNat_ofNat, hkd]; omega
  generalize hed : cells.getD k dflt = e
  have hmem : k ∈ List.range 96 := List.mem_range.2 hk
  have hok : e.ok = true := hed ▸ List.all_eq_true.1 F64.Cert.cells_ok _ hmem
  have hp : ∀ j < e.S, e.piece j = true := hed ▸ F64.Cert.pieces k hk
  have hlay := List.all_eq_true.1 F64.Cert.layout _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlay
  rw [show cells.getD k ⟨0, 0, [], 0, 0, 0, 0, 0, 0⟩ = e from hed] at hlay
  obtain ⟨⟨hcq, hRq⟩, hlen⟩ := hlay
  have htab := List.all_eq_true.1 F64.Cert.tables _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htab
  rw [show cells.getD k ⟨0, 0, [], 0, 0, 0, 0, 0, 0⟩ = e from hed] at htab
  obtain ⟨⟨htw, hTl⟩, hC⟩ := htab
  have htw' : ∀ j, j < 12 → erfTab (words.T.getD j []) (BitVec.ofNat 32 k) = e.ws.getD j 0 :=
    fun j hj => of_decide_eq_true (List.all_eq_true.1 htw j (List.mem_range.2 hj))
  have hdrop := Mathri.Erf.drop_map_eq hTl hlen htw'
  -- `|x|` and the center
  obtain ⟨fa, -, va, hxa⟩ := sp64_abs hx (by omega)
  have habsW : (absW x).toNat = A := by rw [sp64_absW, hA]
  rw [habsW] at fa va
  rw [hA] at va hxa
  obtain ⟨fc, vc⟩ := of_decodes (decodes_dq (ok_finC hok))
  have hzv : |val (d64 A) - val (f64w e.c)| ≤ 2 ^ (1023 : ℤ) := by
    rw [va, vc, hcq]; refine hzR.trans ?_
    have hR1 : (xRadius k : ℝ) ≤ 1 := by
      unfold xRadius
      have hp : (2 : ℚ) ^ ((0x3fdc + k) / 16) ≤ 2 ^ 1028 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hq : (2 : ℚ) ^ ((0x3fdc + k) / 16) / 2 ^ 1028 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hp
      exact_mod_cast hq
    have h1023 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    exact hR1.trans h1023
  obtain ⟨fz, vz⟩ := subM_exact (m := m) fa fc hzv (by rw [va, vc, hcq]; exact hg)
  have hzr : val (sub64M m (d64 A) (f64w e.c)) = wordAbs A - xCenter k := by
    rw [vz, va, vc, hcq]
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := XCell64.ok_spec hok hp m fz
    (by rw [hzr, hRq]; exact hzR) (by rw [hzr]; exact hz0)
  have hpe : c64CellM m words (BitVec.ofNat 64 A) = xPair m e (sub64M m (d64 A) (f64w e.c)) := by
    have hA64 : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
    unfold c64CellM c64Co xPair tailM XCell64.w
    rw [hidx, hA64]
    dsimp only
    rw [hdrop, hC, htw' 0 (by norm_num), htw' 1 (by norm_num), htw' 2 (by norm_num),
      htw' 3 (by norm_num)]
  have harg : (dq e.c : ℝ) + val (sub64M m (d64 A) (f64w e.c)) = |val x| := by
    rw [hzr, hcq, hxa]; ring
  rw [harg] at r3
  rw [hpe]
  exact ⟨r1, r2, r3, r4, r5, r6⟩

end Mathri.Erfc
