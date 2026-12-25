/-
The binary64 `log2p1` on the kernel of the fast paths of the correctly rounded logarithms
(`Mathri.Log1p.F64.DDFn`, `Mathri.Log1p.F64.DDMid`): each program keeps its promise, given a slow path that
does, for an instance of the kernel (`Mathri.Log1p.LpInst`, `Mathri.Log1p.DmInst`; without FMA
`Mathri.Log1p.LnInst`). `cr_of`, `pn_of` and `in_of`: any program `main` on the domain, another one elsewhere.
-/
module

public import Mathri.Log1p.F64.DDMid
public import Mathri.Log1p.F64.NoFma.Mid
public import Mathri.Log1p.F64.NoFma.Spec
public import Mathri.Log2p1.Spec
import Mathri.F64.Class
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- **`cr`**, from a correctly rounded program outside the domain. -/
theorem cr_of {lo : BitVec 64} (h0 : 0x3e50000000000000 ≤ lo.toNat) (h1 : lo.toNat < 0x4340000000000000)
    {f g main : Binary64 → Binary64} (hr : ∀ x, f x = if lpDom lo x then main x else g x)
    (hm : ∀ x, lpDom lo x → (Fin64 (g x) ∧ val (g x) = Model.roundAt fmt (Real.log (1 + val x) / Real.log 2)) →
      Fin64 (main x) ∧ val (main x) = Model.roundAt fmt (Real.log (1 + val x) / Real.log 2))
    (hg : Log2p1Spec64CR g) : Log2p1Spec64CR f := by
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      f x = g x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off h0 h1 h)]
  obtain ⟨hs, hz, hm1, hlt, hnan, hinf, hninf⟩ := hg
  refine ⟨fun x hx h1 h0 => ?_, fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := hm x hd (hs x hx h1 h0)
      exact k
    · rw [ite_eq_right hd]
      exact hs x hx h1 h0
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0
  · rw [off x (fun h => absurd h.2.1 (by rw [h1]; exact lt_irrefl _))]; exact hm1 x hx h1
  · rw [off x (fun h => absurd h.2.1 (not_lt.2 h1.le))]; exact hlt x hx h1
  · rw [off x (fun h => nan_not_fin hx h.1)]; exact hnan x hx
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [off ninf64 (fun h => absurd h.1 (by decide))]; exact hninf

/-- **A tier**, from a faithful program outside the domain. -/
theorem pn_of {lo : BitVec 64} (h0 : 0x3e50000000000000 ≤ lo.toNat) (h1 : lo.toNat < 0x4340000000000000)
    {f g main : Binary64 → Binary64} {p : ℤ} (hp : 0 ≤ p) (hr : ∀ x, f x = if lpDom lo x then main x else g x)
    (hm : ∀ x, lpDom lo x → Fin64 (main x) ∧ |val (main x) - Real.log (1 + val x) / Real.log 2| ≤
      2 ^ p * ulp (Real.log (1 + val x) / Real.log 2))
    (hg : Log2p1Spec64 g 0) : Log2p1Spec64 f p := by
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      f x = g x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off h0 h1 h)]
  obtain ⟨hs, hz, hm1, hlt, hnan, hinf, hninf⟩ := hg
  refine ⟨fun x hx h1 h0 => ?_, fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := hm x hd
      exact k
    · rw [ite_eq_right hd]
      obtain ⟨f, b⟩ := hs x hx h1 h0
      exact ⟨f, b.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
        ((mul_nonneg (by norm_num) (abs_nonneg _)).trans (ulp_ge _)))⟩
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0
  · rw [off x (fun h => absurd h.2.1 (by rw [h1]; exact lt_irrefl _))]; exact hm1 x hx h1
  · rw [off x (fun h => absurd h.2.1 (not_lt.2 h1.le))]; exact hlt x hx h1
  · rw [off x (fun h => nan_not_fin hx h.1)]; exact hnan x hx
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [off ninf64 (fun h => absurd h.1 (by decide))]; exact hninf

/-- **`in`**, from a strict enclosure outside the domain. -/
theorem in_of {lo : BitVec 64} (h0 : 0x3e50000000000000 ≤ lo.toNat) (h1 : lo.toNat < 0x4340000000000000)
    {f g : Binary64 → Binary64 × Binary64} {main : Binary64 → Binary64 × Binary64 → Binary64 × Binary64}
    (hr : ∀ x, f x = if lpDom lo x then main x (g x) else g x)
    (hm : ∀ x, lpDom lo x → EnclX (g x).1 (g x).2 (Real.log (1 + val x) / Real.log 2) →
      EnclX (main x (g x)).1 (main x (g x)).2 (Real.log (1 + val x) / Real.log 2))
    (hg : Log2p1Spec64In g) : Log2p1Spec64In f := by
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      f x = g x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off h0 h1 h)]
  obtain ⟨hs, hz, hm1, hlt, hnan, hinf, hninf⟩ := hg
  refine ⟨fun x hx h1 h0 => ?_, fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := hm x hd (hs x hx h1 h0)
      exact k
    · rw [ite_eq_right hd]
      exact hs x hx h1 h0
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0
  · rw [off x (fun h => absurd h.2.1 (by rw [h1]; exact lt_irrefl _))]; exact hm1 x hx h1
  · rw [off x (fun h => absurd h.2.1 (not_lt.2 h1.le))]; exact hlt x hx h1
  · rw [off x (fun h => nan_not_fin hx h.1)]; exact hnan x hx
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [off ninf64 (fun h => absurd h.1 (by decide))]; exact hninf

/-- **`cr`**: the rounding test in front of a correctly rounded slow path. -/
theorem crProg_spec {P : LFWords} {lo : BitVec 64} (hI : LpInst false P (Real.log 2) lo) {g : Fn1D}
    (hg : Log2p1Spec64CR g.run) (cold name : String) :
    Log2p1Spec64CR (ddCrFn false P lo g cold name).run :=
  cr_of hI.lo_le' hI.lo_lt (f := (ddCrFn false P lo g cold name).run) (g := g.run)
    (main := fun x => lpCr false P x (g.run x))
    (ddCrFn_run false P lo g cold name) (fun _ hd hs => lpCr_spec hI hd hs) hg

/-- **`cr`** without FMA. -/
theorem crProgN_spec {P : LFWords} {W : LNWords} {lo : BitVec 64} (hI : LnInst false P W (Real.log 2) lo) {g : Fn1D}
    (hg : Log2p1Spec64CR g.run) (cold name : String) :
    Log2p1Spec64CR (dnCrFn false P W lo g cold name).run :=
  cr_of hI.lo_le' hI.lo_lt (f := (dnCrFn false P W lo g cold name).run) (g := g.run)
    (main := fun x => lnCr false P W x (g.run x))
    (dnCrFn_run false P W lo g cold name) (fun _ hd hs => lnCr_spec hI hd hs) hg

/-- **`p0`**: `h + l`, and a faithful program outside the domain. -/
theorem p0Prog_spec {P : LFWords} {lo : BitVec 64} (hI : LpInst false P (Real.log 2) lo) {g : Fn1D}
    (hg : Log2p1Spec64 g.run 0) (cold name : String) :
    Log2p1Spec64 (ddP0Fn false P lo g cold name).run 0 :=
  pn_of hI.lo_le' hI.lo_lt le_rfl (f := (ddP0Fn false P lo g cold name).run) (g := g.run)
    (main := fun x => (lpHL false P x).1 + (lpHL false P x).2)
    (ddP0Fn_run false P lo g cold name)
    (fun _ hd => by rw [zpow_zero, one_mul]; exact lpP0_spec hI hd) hg

/-- **`p0`** without FMA. -/
theorem p0ProgN_spec {P : LFWords} {W : LNWords} {lo : BitVec 64} (hI : LnInst false P W (Real.log 2) lo) {g : Fn1D}
    (hg : Log2p1Spec64 g.run 0) (cold name : String) :
    Log2p1Spec64 (dnP0Fn false P W lo g cold name).run 0 :=
  pn_of hI.lo_le' hI.lo_lt le_rfl (f := (dnP0Fn false P W lo g cold name).run) (g := g.run)
    (main := fun x => (lnHL false P W x).1 + (lnHL false P W x).2)
    (dnP0Fn_run false P W lo g cold name)
    (fun _ hd => by rw [zpow_zero, one_mul]; exact lnP0_spec hI hd) hg

/-- **`in`**: the neighbour test in front of a strict enclosure. -/
theorem inProg_spec {P : LFWords} {lo : BitVec 64} (hI : LpInst false P (Real.log 2) lo) {g : Fn1DI}
    (hg : Log2p1Spec64In g.run) (cold name : String) :
    Log2p1Spec64In (ddInFn false P lo g cold name).run :=
  in_of hI.lo_le' hI.lo_lt (f := (ddInFn false P lo g cold name).run) (g := g.run)
    (main := lpIn false P)
    (ddInFn_run false P lo g cold name) (fun _ hd hs => lpIn_spec hI hd hs) hg

/-- **`in`** without FMA. -/
theorem inProgN_spec {P : LFWords} {W : LNWords} {lo : BitVec 64} (hI : LnInst false P W (Real.log 2) lo) {g : Fn1DI}
    (hg : Log2p1Spec64In g.run) (cold name : String) :
    Log2p1Spec64In (dnInFn false P W lo g cold name).run :=
  in_of hI.lo_le' hI.lo_lt (f := (dnInFn false P W lo g cold name).run) (g := g.run)
    (main := lnIn false P W)
    (dnInFn_run false P W lo g cold name) (fun _ hd hs => lnIn_spec hI hd hs) hg

/-- **A middle tier**, and a faithful program outside the domain. -/
theorem midProg_spec {P : LFWords} {lo : BitVec 64} {q4 : Bool} {N : ℕ} (hI : DmInst false q4 P (Real.log 2) lo 1 N)
    {g : Fn1D} (hg : Log2p1Spec64 g.run 0) (cold name : String) :
    Log2p1Spec64 (ddMidFn false q4 P lo g cold name).run N :=
  pn_of hI.lo_le hI.lo_lt (Int.natCast_nonneg _) (f := (ddMidFn false q4 P lo g cold name).run) (g := g.run)
    (main := fun x => dmMain false q4 P (lfOnePlus x).1 (lfOnePlus x).2)
    (ddMidFn_run false q4 P lo g cold name) (fun _ hd => dmMain_spec hI hd) hg

/-- **A middle tier** without FMA. -/
theorem midProgN_spec {P : LFWords} {lo : BitVec 64} {q4 : Bool} {N : ℕ}
    (hI : DmInst false q4 P (Real.log 2) lo 4 N) {g : Fn1D} (hg : Log2p1Spec64 g.run 0) (cold name : String) :
    Log2p1Spec64 (dnMidFn false q4 P lo g cold name).run N :=
  pn_of hI.lo_le hI.lo_lt (Int.natCast_nonneg _) (f := (dnMidFn false q4 P lo g cold name).run) (g := g.run)
    (main := fun x => dmMainN false q4 P (lfOnePlus x).1 (lfOnePlus x).2)
    (dnMidFn_run false q4 P lo g cold name) (fun _ hd => dmMainN_spec hI hd) hg

end Mathri.Log2p1
