/-
The statements of the axioms `Mathri.TMD.sinhf_cell`, `coshf_cell` and `tanhf_cell`, proved in the
kernel (`sinhf_cell_proved`, `coshf_cell_proved`, `tanhf_cell_proved`): every binary32 `x` of the
domain, `2^-12 ≤ x` below the overflow threshold (below `10` for `tanh`), is listed in
`Mathri.TMD.sinhfCellNear` (`coshfCellNear`, `tanhfCellNear`) and checked alone
(`Mathri.Sinh.F32.CR.CellPoly.NearCert`), or lies in a pair of twin regions of
`Mathri.Sinh.F32.CR.CellPoly.Cert` (`TanhCert`; `Mathri.Sinh.F32.CR.CellPoly.TMDNear`).

The default build keeps the axioms: the certificates take several minutes of kernel time. The
optional target `MathriTMD` builds this module and checks it against the axioms.
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.TMDNear
public import Mathri.Sinh.F32.CR.CellPoly.NearCert
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Hard

@[expose] public section

namespace Mathri.Sinh.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A listed input, from its check (`NearCert`). -/
private theorem near_word {near : List (ℕ × ℕ)} {ts : List NearIn} {fn : ℕ} {F : ℝ → ℝ}
    (hok : ts.all (nearOK fn) = true)
    (hcov : near.all (fun p => ts.any (fun t => t.w == p.1 && t.c == p.2)) = true)
    (hF : ∀ t, nearOK fn t = true →
      g25 t.c < F (val (ExecFloat.Binary.ofNatBits t.w : Binary32)) ∧
        F (val (ExecFloat.Binary.ofNatBits t.w : Binary32)) < g25 (t.c + 1))
    (x : Binary32) {n : ℕ} (hl : near.lookup (ExecFloat.Binary.toNatBits x) = some n) :
    g25 n < F (val x) ∧ F (val x) < g25 (n + 1) := by
  have hm := List.all_eq_true.1 hcov _ (lookup_mem hl)
  obtain ⟨t, ht, htw⟩ := List.any_eq_true.1 hm
  simp only [Bool.and_eq_true, beq_iff_eq] at htw
  obtain ⟨hw, hc⟩ := htw
  have hx : x = ExecFloat.Binary.ofNatBits t.w := by
    rw [hw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx, ← hc]
  exact hF t (List.all_eq_true.1 hok t ht)

/-- A word of the domain: `x = (2^23 + J)·2^(k-36)`, `k = E - 114 ≥ 1`. -/
private theorem word_val (x : Binary32) (h1 : 115 * 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) :
    val x = ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) *
      2 ^ (ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 - 114) / 2 ^ 36 := by
  have hx : ExecFloat.Binary.isFinite x = true := fin_of_magword (by omega)
  have hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by omega
  have hv := val_of_word x hx hE0
  have hS : ExecFloat.Binary.toNatBits x / 2 ^ 31 ≠ 1 := by omega
  simp only [hS, ↓reduceIte, one_mul] at hv
  rw [hv, mul_div_assoc]
  congr 1
  rw [show ((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150 =
      ((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 - 114 : ℕ) : ℤ) - 36 by omega,
    zpow_sub₀ (by norm_num), zpow_natCast]
  norm_num

/-- The blocks of the regions of `sinh` and `cosh`. -/
private theorem nb_eq : ∀ k, 1 ≤ k → k ≤ 19 →
    [0, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128,
      51].getD k 0 = if k < 19 then 128 else 51 := by decide

/-- A word of the domain of `sinh` or `cosh` that is not listed. -/
private theorem good_hyp {sg : Bool} {near : List (ℕ × ℕ)} {reg : ℕ → RegionH}
    {regP : ℕ → List (ℕ × ℕ)} {kp kn : ℕ → ℕ}
    (hspec : ∀ k, 1 ≤ k → k ≤ 19 → Cert.HypOK (reg k) (regP k) sg k (kp k) (kn k) ∧
      (reg k).nb = [0, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128,
        128, 128, 128, 51].getD k 0 ∧
      ∀ J ∈ (reg k).hard, (near.lookup ((k + 114) * 2 ^ 23 + J)).isSome)
    (x : Binary32) (h1 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x42b2d4fd)
    (hl : near.lookup (ExecFloat.Binary.toNatBits x) = none) : CellGood (hyp sg (val x)) := by
  rw [word_val x (by omega) (by omega)]
  generalize ExecFloat.Binary.toNatBits x = w at h1 h2 hl
  set k := w / 2 ^ 23 % 256 - 114 with hkdef
  obtain ⟨hok, hnb, hhard⟩ := hspec k (by omega) (by omega)
  apply cell_region hok (by omega) (J := w % 2 ^ 23)
  · rw [hnb, nb_eq k (by omega) (by omega)]
    split <;> omega
  · intro hm
    have := hhard _ hm
    rw [show (k + 114) * 2 ^ 23 + w % 2 ^ 23 = w by omega, hl] at this
    simp at this

private theorem tanh_lanes : ∀ k, 1 ≤ k → k ≤ 16 → [0, 8388608, 8388608, 8388608, 8388608, 8388608,
    8388608, 8388608, 8388608, 8388608, 8388608, 8388608, 8388608, 8388608, 8388608, 8388608,
    2097152].getD k 0 = if k < 16 then 2 ^ 23 else 2 ^ 21 := by decide

/-- A word of the domain of `tanh` that is not listed. -/
private theorem good_tanh (x : Binary32) (h1 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x41200000)
    (hl : tanhfCellNear.lookup (ExecFloat.Binary.toNatBits x) = none) :
    CellGood (Real.tanh (val x)) := by
  rw [word_val x (by omega) (by omega)]
  generalize ExecFloat.Binary.toNatBits x = w at h1 h2 hl
  set k := w / 2 ^ 23 % 256 - 114 with hkdef
  obtain ⟨hok, hnb, hhard⟩ := TanhCert.tanh_spec k (by omega) (by omega)
  apply cell_tanh_region hok (by omega) (by omega) (J := w % 2 ^ 23)
  · rw [hnb, tanh_lanes k (by omega) (by omega)]
    split <;> omega
  · omega
  · intro hm
    have := hhard _ hm
    rw [show (k + 114) * 2 ^ 23 + w % 2 ^ 23 = w by omega, hl] at this
    simp at this

end Mathri.Sinh.F32.CR.CellPoly

namespace Mathri.TMD

open Mathri.Sinh.F32.CR.CellPoly

/-- **The statement of the axiom `sinhf_cell`, proved**, with no axiom beyond Lean's. -/
theorem sinhf_cell_proved : HypCell Real.sinh 0x39800000 0x42b2d4fd sinhfCellNear := by
  intro x h1 h2
  split
  · rename_i n hn
    exact near_word NearCert.sinhNear_ok NearCert.sinhNear_cover (fun _ h => near_sinh h) x hn
  · rename_i hn
    simpa [CellGood, hyp] using good_hyp (sg := false) Cert.sinh_spec x h1 h2 hn

/-- **The statement of the axiom `coshf_cell`, proved**, with no axiom beyond Lean's. -/
theorem coshf_cell_proved : HypCell Real.cosh 0x39800000 0x42b2d4fd coshfCellNear := by
  intro x h1 h2
  split
  · rename_i n hn
    exact near_word NearCert.coshNear_ok NearCert.coshNear_cover (fun _ h => near_cosh h) x hn
  · rename_i hn
    simpa [CellGood, hyp] using good_hyp (sg := true) Cert.cosh_spec x h1 h2 hn

/-- **The statement of the axiom `tanhf_cell`, proved**, with no axiom beyond Lean's. -/
theorem tanhf_cell_proved : HypCell Real.tanh 0x39800000 0x41200000 tanhfCellNear := by
  intro x h1 h2
  split
  · rename_i n hn
    exact near_word NearCert.tanhNear_ok NearCert.tanhNear_cover (fun _ h => near_tanh h) x hn
  · rename_i hn
    simpa [CellGood] using good_tanh x h1 h2 hn

end Mathri.TMD
