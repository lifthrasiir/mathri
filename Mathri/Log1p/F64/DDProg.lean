/-
The binary64 `log1p` on the kernel of the fast paths of the correctly rounded logarithms
(`Mathri.Log1p.F64.DDFn`, `Mathri.Log1p.F64.DDMid`): each program keeps its promise, given a slow path that
does, for an instance of the kernel (`Mathri.Log1p.LpInst`, `Mathri.Log1p.DmInst`).
-/
module

public import Mathri.Log1p.F64.DDMid
public import Mathri.Log1p.Spec
import Mathri.F64.Class
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log FloatLib.Floats

/-- **`p0`**: `h + l`, and a faithful program outside the domain. -/
theorem p0Prog_spec {P : LFWords} {lo : BitVec 64} (hI : LpInst true P 1 lo) {g : Fn1D}
    (hg : Log1pSpec64 g.run 0) (cold name : String) :
    Log1pSpec64 (ddP0Fn true P lo g cold name).run 0 := by
  have hr := ddP0Fn_run true P lo g cold name
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      (ddP0Fn true P lo g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off hI.lo_le' hI.lo_lt h)]
  obtain ⟨hs, hinf, hm1, hnan, hz⟩ := hg
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_, fun x hx h0 => ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := lpP0_spec hI hd
      rw [zpow_zero, one_mul]
      rw [div_one] at k
      exact k
    · rw [ite_eq_right hd]
      exact hs x hx h1
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [hr, ite_eq_right (lpDom_m1 lo)]; exact hm1
  · rw [off x (fun h => hx ⟨h.1, h.2.1.le⟩)]; exact hnan x hx hi
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0

/-- **`in`**: the neighbour test in front of a strict enclosure. -/
theorem inProg_spec {P : LFWords} {lo : BitVec 64} (hI : LpInst true P 1 lo) {g : Fn1DI}
    (hg : Log1pSpec64In g.run) (cold name : String) :
    Log1pSpec64In (ddInFn true P lo g cold name).run := by
  have hr := ddInFn_run true P lo g cold name
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      (ddInFn true P lo g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off hI.lo_le' hI.lo_lt h)]
  obtain ⟨hs, hinf, hm1, hnan, hz⟩ := hg
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_, fun x hx h0 => ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := lpIn_spec hI hd (by rw [div_one]; exact hs x hx h1)
      rw [div_one] at k
      exact k
    · rw [ite_eq_right hd]
      exact hs x hx h1
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [hr, ite_eq_right (lpDom_m1 lo)]; exact hm1
  · rw [off x (fun h => hx ⟨h.1, h.2.1.le⟩)]; exact hnan x hx hi
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0

/-- **A middle tier**, and a faithful program outside the domain. -/
theorem midProg_spec {P : LFWords} {lo : BitVec 64} {q4 : Bool} {N : ℕ} (hI : DmInst true q4 P 1 lo N) {g : Fn1D}
    (hg : Log1pSpec64 g.run 0) (cold name : String) :
    Log1pSpec64 (ddMidFn true q4 P lo g cold name).run N := by
  have hr := ddMidFn_run true q4 P lo g cold name
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      (ddMidFn true q4 P lo g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off hI.lo_le hI.lo_lt h)]
  obtain ⟨hs, hinf, hm1, hnan, hz⟩ := hg
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_, fun x hx h0 => ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := dmMain_spec hI hd
      rw [div_one] at k
      exact k
    · rw [ite_eq_right hd]
      obtain ⟨f, b⟩ := hs x hx h1
      exact ⟨f, b.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega))
        ((mul_nonneg (by norm_num) (abs_nonneg _)).trans (ulp_ge _)))⟩
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [hr, ite_eq_right (lpDom_m1 lo)]; exact hm1
  · rw [off x (fun h => hx ⟨h.1, h.2.1.le⟩)]; exact hnan x hx hi
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0

end Mathri.Log1p
