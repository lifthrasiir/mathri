/-
The binary64 `log2p1` on the kernel of the fast paths of the correctly rounded logarithms
(`Mathri.Log1p.F64.DDFn`, `Mathri.Log1p.F64.DDMid`): each program keeps its promise, given a slow path that
does, for an instance of the kernel (`Mathri.Log1p.LpInst`, `Mathri.Log1p.DmInst`).
-/
module

public import Mathri.Log1p.F64.DDMid
public import Mathri.Log2p1.Spec
import Mathri.F64.Class
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log1p FloatLib.Floats

/-- **`cr`**: the rounding test in front of a correctly rounded slow path. -/
theorem crProg_spec {P : LFWords} {lo : BitVec 64} (hI : LpInst false P (Real.log 2) lo) {g : Fn1D}
    (hg : Log2p1Spec64CR g.run) (cold name : String) :
    Log2p1Spec64CR (ddCrFn false P lo g cold name).run := by
  have hr := ddCrFn_run false P lo g cold name
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      (ddCrFn false P lo g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off hI.lo_le' hI.lo_lt h)]
  obtain ⟨hs, hz, hm1, hlt, hnan, hinf, hninf⟩ := hg
  refine ⟨fun x hx h1 h0 => ?_, fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := lpCr_spec hI hd (hs x hx h1 h0)
      exact k
    · rw [ite_eq_right hd]
      exact hs x hx h1 h0
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0
  · rw [off x (fun h => absurd h.2.1 (by rw [h1]; exact lt_irrefl _))]; exact hm1 x hx h1
  · rw [off x (fun h => absurd h.2.1 (not_lt.2 h1.le))]; exact hlt x hx h1
  · rw [off x (fun h => nan_not_fin hx h.1)]; exact hnan x hx
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [off ninf64 (fun h => absurd h.1 (by decide))]; exact hninf

/-- **`p0`**: `h + l`, and a faithful program outside the domain. -/
theorem p0Prog_spec {P : LFWords} {lo : BitVec 64} (hI : LpInst false P (Real.log 2) lo) {g : Fn1D}
    (hg : Log2p1Spec64 g.run 0) (cold name : String) :
    Log2p1Spec64 (ddP0Fn false P lo g cold name).run 0 := by
  have hr := ddP0Fn_run false P lo g cold name
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      (ddP0Fn false P lo g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off hI.lo_le' hI.lo_lt h)]
  obtain ⟨hs, hz, hm1, hlt, hnan, hinf, hninf⟩ := hg
  refine ⟨fun x hx h1 h0 => ?_, fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := lpP0_spec hI hd
      rw [zpow_zero, one_mul]
      exact k
    · rw [ite_eq_right hd]
      exact hs x hx h1 h0
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0
  · rw [off x (fun h => absurd h.2.1 (by rw [h1]; exact lt_irrefl _))]; exact hm1 x hx h1
  · rw [off x (fun h => absurd h.2.1 (not_lt.2 h1.le))]; exact hlt x hx h1
  · rw [off x (fun h => nan_not_fin hx h.1)]; exact hnan x hx
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [off ninf64 (fun h => absurd h.1 (by decide))]; exact hninf

/-- **`in`**: the neighbour test in front of a strict enclosure. -/
theorem inProg_spec {P : LFWords} {lo : BitVec 64} (hI : LpInst false P (Real.log 2) lo) {g : Fn1DI}
    (hg : Log2p1Spec64In g.run) (cold name : String) :
    Log2p1Spec64In (ddInFn false P lo g cold name).run := by
  have hr := ddInFn_run false P lo g cold name
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      (ddInFn false P lo g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off hI.lo_le' hI.lo_lt h)]
  obtain ⟨hs, hz, hm1, hlt, hnan, hinf, hninf⟩ := hg
  refine ⟨fun x hx h1 h0 => ?_, fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := lpIn_spec hI hd (hs x hx h1 h0)
      exact k
    · rw [ite_eq_right hd]
      exact hs x hx h1 h0
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0
  · rw [off x (fun h => absurd h.2.1 (by rw [h1]; exact lt_irrefl _))]; exact hm1 x hx h1
  · rw [off x (fun h => absurd h.2.1 (not_lt.2 h1.le))]; exact hlt x hx h1
  · rw [off x (fun h => nan_not_fin hx h.1)]; exact hnan x hx
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [off ninf64 (fun h => absurd h.1 (by decide))]; exact hninf

/-- **A middle tier**, and a faithful program outside the domain. -/
theorem midProg_spec {P : LFWords} {lo : BitVec 64} {q4 : Bool} {N : ℕ} (hI : DmInst false q4 P (Real.log 2) lo N) {g : Fn1D}
    (hg : Log2p1Spec64 g.run 0) (cold name : String) :
    Log2p1Spec64 (ddMidFn false q4 P lo g cold name).run N := by
  have hr := ddMidFn_run false q4 P lo g cold name
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      (ddMidFn false q4 P lo g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off hI.lo_le hI.lo_lt h)]
  obtain ⟨hs, hz, hm1, hlt, hnan, hinf, hninf⟩ := hg
  refine ⟨fun x hx h1 h0 => ?_, fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := dmMain_spec hI hd
      exact k
    · rw [ite_eq_right hd]
      obtain ⟨f, b⟩ := hs x hx h1 h0
      exact ⟨f, b.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega))
        ((mul_nonneg (by norm_num) (abs_nonneg _)).trans (ulp_ge _)))⟩
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0
  · rw [off x (fun h => absurd h.2.1 (by rw [h1]; exact lt_irrefl _))]; exact hm1 x hx h1
  · rw [off x (fun h => absurd h.2.1 (not_lt.2 h1.le))]; exact hlt x hx h1
  · rw [off x (fun h => nan_not_fin hx h.1)]; exact hnan x hx
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [off ninf64 (fun h => absurd h.1 (by decide))]; exact hninf

end Mathri.Log2p1
