/-
The binary64 `atan` of `Mathri.Atan.Geo.fn` with the branch-free ends of `Mathri.Atan.endsIR` in front of its slow path
(`fnE`), and its promise (`atanE_spec`).
-/
module

public import Mathri.Atan.F64.Geo.Fn
public import Mathri.Atan.F64.Geo.Tier
public import Mathri.Atan.F64.Ends
public import Mathri.Atan.F64.P0.XInst

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.ArcGeo FloatLib.Floats

/-- `fn` for `atan`, the ends before `slow`. -/
def fnE (cs : List Col) (os : List SL.Op) (slow : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "Inside the range of the table the polynomial of the cell; then the two ends; every other x
      takes the full program.") <|
   .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLoT))
    (.word (wHiT - wLoT))) true) (kerIR false cs os (SL.varIR _ 0))
    (.let_ "ux" (.bits64 (v# 0)) (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
      (endsIR false (slow.cold cold (v# 2)))))⟩

/-- On a slow path with the values of the ends it is `fn`. -/
theorem fnE_run (cs : List Col) (os : List SL.Op) {slow : Fn1D} (h : endsF slow.run = slow.run)
    (cold name : String) (x : Binary64) :
    (fnE cs os slow cold name).run x = quickShellF wLoT wHiT (ker false cs os) slow.run x := by
  obtain ⟨τ, h1, h2⟩ := kerIR_eval (asn := false) (cs := cs) (os := os) (SL.varIR _ 0) x
  rw [SL.varIR_run, h2] at h1
  have e := endsIR_eval false (slow.cold cold (v# 2)) (g := slow.run) x (slow.cold_eval cold (v# 2) _)
  rw [h] at e
  unfold fnE Fn1D.run Exp.eval quickShellF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · exact h1
  · exact e

/-- `atan64XF` has the values of the ends. -/
theorem endsF_x (fm : Bool) (W : A64Words) : endsF (atan64XF fm W) = atan64XF fm W :=
  endsF_eq (M := fun x => a64Sgn (a64AtanX fm W (d64 (absW x).toNat)) x) fun _ => rfl

/-- The slow path of `mathri_atan_p0` and `_p22` has them. -/
theorem endsF_xp0 : endsF F64.P0.XInst.atan_p0.fn.run = F64.P0.XInst.atan_p0.fn.run := by
  have h : F64.P0.XInst.atan_p0.fn.run = atan64XF true F64.P0.Data.W := funext (atan64XIR_eval _)
  rw [h]; exact endsF_x _ _

/-- **`atan`**: a table that passes, with a faithful slow path. -/
theorem atanE_spec {A : Anch} (hS : Std A) (ha : A.asn = false) (hA : ∀ p < A.N, A.ok p = true)
    {D : ℕ} {p : ℤ} (hp : 0 ≤ p) (he : EndOK p D) (hD : 0 < D) {os mid : List SL.Op} {cs : List Col}
    (ho : OpsOK os mid cs) (hl : 2 ≤ cs.length) (hT : TabOK A 8 mid D cs) {slow : Fn1D}
    (hs : AtanSpec64 slow.run 0) (hE : endsF slow.run = slow.run) (cold name : String) :
    AtanSpec64 (fnE cs os slow cold name).run p :=
  atan_shell (fun x => by
    rw [fnE_run cs os hE cold name x]
    unfold quickShellF outF
    split_ifs with h1 h2
    · rfl
    · rw [← hE]
      have h3 : ¬ (absW x - 0x3e40000000000000#64).toNat < (0x0510000000000000#64).toNat := by
        have h2' : (absW x).toNat < 0x3e40000000000000 := h2
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
      have h4 : (absW x).toNat < (0x7ff0000000000001#64).toNat :=
        lt_trans (show (absW x).toNat < 0x3e40000000000000 from h2) (by decide)
      unfold endsF
      rw [ite_eq_right h3, ite_eq_left h4]
      exact ite_eq_left h2
    · rfl) hp (fun x fx h1 h0 hx hf => by
    have k := ker_spec hS hA ho hl hT hD fx h1 h0 (by rwa [ha])
    rw [ha] at k
    simp only [F, Bool.false_eq_true, ↓reduceIte] at k
    exact he k fx (h1.trans (by norm_num)) hf) hs

end Mathri.Atan.Geo
