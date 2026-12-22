/-
The polynomial obligations of the binary32 `tgamma` kernel from a certificate on rationals, for
any degree: `PolyOKe` of a polynomial `P` from its words, the bounds of `P - glit` on `mE` pieces
and of `glit - 7/3` on 8 (`Mathri.Tgamma.base_spec`), and Horner's error.
-/
module

public import Mathri.Tgamma.F32.Kernel
public import Mathri.Tgamma.F32.Cert.G
public import Mathri.Tgamma.F32.Cert.L

@[expose] public section

namespace Mathri.Tgamma.F32.Cert

open Mathri.Tgamma Mathri.Tgamma.F32.Data

theorem of_all {p : ℕ → Prop} [DecidablePred p] {m : ℕ}
    (h : ((List.range m).all fun i => decide (p i)) = true) : ∀ i < m, p i := fun i hi => by
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  simpa using this

/-- `decodes` on two lists, by structural recursion (the kernel reduces it). -/
def decAll : List ℕ → List ℚ → Bool
  | [], [] => true
  | w :: ws, c :: cs => Mathri.F64.decodes w c && decAll ws cs
  | _, _ => false

theorem forall₂_of_decAll : ∀ {ws : List ℕ} {cs : List ℚ}, decAll ws cs = true →
    List.Forall₂ (fun w c => Mathri.F64.decodes w c = true) ws cs
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
    simp only [decAll, Bool.and_eq_true] at h
    exact .cons h.1 (forall₂_of_decAll h.2)
  | [], _ :: _, h => by simp [decAll] at h
  | _ :: _, [], h => by simp [decAll] at h

/-- **The polynomial** `P` of words `W.P`, within `E` of `Γ(3 + t)`, with Horner's error `ep`. -/
theorem polyOKe_of {W : TgWords} {P : List ℚ} {E ep : ℚ} {mE : ℕ} (hmE : 0 < mE)
    (hdec : decAll W.P P = true) (hsmall : ∀ c ∈ P, |c| ≤ 8) (hne : P ≠ [])
    (hE : ((List.range mE).all fun i =>
      decide (pieceB (dP P glit) (-1 / 2) (1 / mE) i ≤ E - glit.e)) = true)
    (hep : 11 / 2 ^ 53 ≤ ep) (herr : Mathri.Exp10m1.hornerE (1 / 2) P + E ≤ 13 / 10 * ep)
    (hbnd : Mathri.Exp10m1.hornerB (1 / 2) P + E ≤ 4) : PolyOKe W P E ep where
  dec := forall₂_of_decAll hdec
  small := hsmall
  ne := hne
  approx h hh := by
    have := base_spec (P := P) (E := E) (Lo := 13 / 10) (L0 := 7 / 3) (mE := mE) (mL := 8) G.tm
      hmE (by norm_num) (of_all hE) (of_all L.ok) hh
    exact ⟨this.1, by have := this.2; push_cast at this; exact this⟩
  ep_ge := hep
  err := herr
  bnd := hbnd

/-- The same coefficients with or without `fma` in the Horner scheme. -/
theorem polyOKe_fma {W : TgWords} {P : List ℚ} {E ep : ℚ} (h : PolyOKe W P E ep) (b : Bool) :
    PolyOKe { W with fma := b } P E ep :=
  ⟨h.dec, h.small, h.ne, h.approx, h.ep_ge, h.err, h.bnd⟩

end Mathri.Tgamma.F32.Cert
