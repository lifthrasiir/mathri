/-
The cells of the binary64 `tgamma` kernel: `Γ(L + c + z)` for `L = 1, 2, 3` and `|z| ≤ R` around a
center `c` with `|c + z| ≤ 1/2`, as a double-double `s + l` from `Mathri.F64.hddM`
(`P(z) = c0 + c1·z + z²·Q(z)`, tail `c1l + z·Q(z)`), checked on rationals against the Taylor
model `glit` of `Γ(3 + h)` on `|h| ≤ 1/2` (`Mathri.Tgamma.F32.Cert.G.tm`):

    |P(z)·m(z) - Γ(3 + c + z)| ≤ pabs(P·m - glit(c + ·), R) + glit.e,   m(z) = Π_{L ≤ j ≤ 2} (j + c + z)

since `Γ(3 + c + z) = m(z)·Γ(L + c + z)`; dividing by `m(z) ≥ Π (j + c - R)` bounds `P - Γ(L + c + ·)`
(`GCell.ok_spec`).
-/
module

public import Mathri.Erf.F64.Poly
public import Mathri.Tgamma.F32.Cert.G
import Mathri.Real.GammaBounds

@[expose] public section

namespace Mathri.Tgamma

open Mathri.Real Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.Erf (dq isFinW tailM tailBr tailEr tail_spec hi27_self forall₂_dq decodes_dq
  hornerR_eq_pv)
open Mathri.Tgamma.F32.Data (glit)
open Mathri.Exp10m1 (hornerR)

set_option exponentiation.threshold 2000

/-! ## A cell of a double-double head -/

/-- The words `c0h, c0l, c1h, c1l, q₀, …` of a cell of radius `R`. -/
structure DCell where
  ws : List ℕ
  R : ℚ

namespace DCell

def w (e : DCell) (k : ℕ) : ℕ := e.ws.getD k 0
def qs (e : DCell) : List ℚ := (e.ws.drop 4).map dq
/-- `P(z) = c0 + c1·z + z²·Q(z)`. -/
def P (e : DCell) : List ℚ := (dq (e.w 0) + dq (e.w 1)) :: (dq (e.w 2) + dq (e.w 3)) :: e.qs
def Br (e : DCell) : ℚ := tailBr e.R |dq (e.w 3)| e.qs
def Er (e : DCell) : ℚ := tailEr e.R |dq (e.w 3)| e.qs
/-- The bound on `|l|`. -/
def L (e : DCell) : ℚ := hddL |dq (e.w 0)| |dq (e.w 1)| |dq (e.w 2)| e.R e.Br
/-- The bound on `|s + l - P(z)|`. -/
def E (e : DCell) : ℚ := hddE |dq (e.w 0)| |dq (e.w 1)| |dq (e.w 2)| e.R e.Br e.Er

/-- The checks of the words. -/
def ok (e : DCell) : Bool :=
  decide (4 < e.ws.length) && e.ws.all isFinW && decide (e.w 2 < 2 ^ 64) &&
    decide (e.w 2 % 2 ^ 27 = 0) && e.qs.all (fun q => decide (|q| ≤ 8)) &&
    decide (|dq (e.w 0)| ≤ 4) && decide (|dq (e.w 1)| ≤ 1) && decide (|dq (e.w 2)| ≤ 4) &&
    decide (|dq (e.w 3)| ≤ 1) && decide (e.Br ≤ 4) && decide (1 / 2 ^ 400 ≤ |dq (e.w 2)|) &&
    decide (e.R * |dq (e.w 2)| ≤ |dq (e.w 0)|) && decide (1 / 2 ^ 1000 ≤ |dq (e.w 0)|) &&
    decide (0 ≤ e.R) && decide (e.R ≤ 1 / 2)

/-- The pair `(s, l)` of the cell at `z`. -/
noncomputable def eval (e : DCell) (m : Mode) (z : Binary64) : Binary64 × Binary64 :=
  hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z (tailM m (f64w (e.w 3)) z (e.ws.drop 4))

end DCell

private theorem qcast {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

private theorem fin_dq {w : ℕ} (h : isFinW w = true) : Fin64 (f64w w) ∧ val (f64w w) = dq w :=
  of_decodes (decodes_dq h)

/-- **A cell of a double-double head**: `s + l` within `E` of `P(z)`, `|l| ≤ L`. -/
theorem DCell.ok_spec {e : DCell} (hok : e.ok = true) (m : Mode) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ e.R) (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) :
    Fin64 (e.eval m z).1 ∧ Fin64 (e.eval m z).2 ∧
      |val (e.eval m z).1 + val (e.eval m z).2 - pv e.P (val z)| ≤ e.E ∧
      |val (e.eval m z).2| ≤ e.L := by
  simp only [DCell.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, hfin⟩, hw64⟩, h27⟩, h8⟩, hA0⟩, hA0l⟩, hA1⟩, hA1l⟩, hBr⟩,
    h400⟩, hc0⟩, h1000⟩, hR0⟩, hR2⟩ := hok
  have hfw : ∀ k, k < 4 → isFinW (e.w k) = true := fun k hk => by
    refine List.all_eq_true.1 hfin _ ?_
    have : e.ws.getD k 0 = e.ws[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < e.ws.length)]
    unfold DCell.w; rw [this]; exact List.getElem_mem _
  obtain ⟨f0, v0⟩ := fin_dq (hfw 0 (by norm_num))
  obtain ⟨f1, v1⟩ := fin_dq (hfw 1 (by norm_num))
  obtain ⟨f2, v2⟩ := fin_dq (hfw 2 (by norm_num))
  obtain ⟨f3, v3⟩ := fin_dq (hfw 3 (by norm_num))
  have hqfin : (e.ws.drop 4).all isFinW = true :=
    List.all_eq_true.2 fun x hx => List.all_eq_true.1 hfin x (List.mem_of_mem_drop hx)
  have hqne : e.qs ≠ [] := by
    unfold DCell.qs; intro h; simp only [List.map_eq_nil_iff, List.drop_eq_nil_iff] at h; omega
  have h8' : ∀ c ∈ e.qs, |c| ≤ 8 := fun c hc => of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  obtain ⟨fr, hρ, hr⟩ := tail_spec m (R := e.R) (A := |dq (e.w 3)|) hR0 hR2 f3 fz
    (by rw [v3, Rat.cast_abs]) hA1l hz (forall₂_dq hqfin) h8' hqne
  set r := tailM m (f64w (e.w 3)) z (e.ws.drop 4) with hrd
  have h400' : (2 : ℝ) ^ (-400 : ℤ) ≤ |val (f64w (e.w 2))| := by
    rw [v2, ← Rat.cast_abs]; have := qcast h400; push_cast at this ⊢
    exact (by norm_num : (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400) ▸ this
  have hc0' : (e.R : ℝ) * ((|dq (e.w 2)| : ℚ) : ℝ) ≤ |val (f64w (e.w 0))| := by
    rw [v0, ← Rat.cast_abs]; exact_mod_cast hc0
  have h1000' : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val (f64w (e.w 0))| := by
    rw [v0, ← Rat.cast_abs]; have := qcast h1000; push_cast at this ⊢
    exact (by norm_num : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000) ▸ this
  obtain ⟨fs, fl, hsl, hl⟩ := hddM_spec m (A0 := |dq (e.w 0)|) (A0l := |dq (e.w 1)|)
    (A1 := |dq (e.w 2)|) (R := e.R) (Br := e.Br) (Er := e.Er) f0 f1 f2 fz fr
    (by rw [v0, Rat.cast_abs]) (by rw [v1, Rat.cast_abs]) (by rw [v2, Rat.cast_abs]) hz hr hρ hA0
    hA0l hA1 (hR2.trans (by norm_num)) hBr (hi27_self hw64 h27) h400' hz0
    (Or.inr ⟨hc0', h1000'⟩)
  have hP : val (f64w (e.w 0)) + val (f64w (e.w 1)) + val z * val (f64w (e.w 2)) +
      val z * (val (f64w (e.w 3)) + val z * hornerR (val z) ((e.ws.drop 4).map dq)) =
        pv e.P (val z) := by
    rw [v0, v1, v2, v3, hornerR_eq_pv]; unfold DCell.P DCell.qs; simp only [pv_cons]; push_cast
    ring
  rw [hP] at hsl
  exact ⟨fs, fl, hsl, hl⟩

/-! ## The cells of `Γ` -/

/-- `p(a·x)` as a polynomial in `x`. -/
def pscale (p : List ℚ) (a : ℚ) : List ℚ := (p.zipIdx).map fun (c, i) => c * a ^ i

private theorem pv_zipIdx_map (a : ℚ) (x : ℝ) : ∀ (p : List ℚ) (n : ℕ),
    pv ((p.zipIdx n).map fun (c, i) => c * a ^ i) x = (a : ℝ) ^ n * pv p (a * x)
  | [], n => by simp [List.zipIdx]
  | c :: cs, n => by
    simp only [List.zipIdx_cons, List.map_cons, pv_cons, pv_zipIdx_map a x cs (n + 1)]
    push_cast
    ring

theorem pv_pscale (p : List ℚ) (a : ℚ) (x : ℝ) : pv (pscale p a) x = pv p (a * x) := by
  have := pv_zipIdx_map a x p 0
  simpa [pscale] using this

/-- `Π_{L ≤ j ≤ 2} (j + c + s)` as a polynomial in `s`. -/
def mP : ℕ → ℚ → List ℚ
  | 1, c => pmul [1 + c, 1] [2 + c, 1]
  | 2, c => [2 + c, 1]
  | _, _ => [1]

/-- Its lower bound on `|s| ≤ R`. -/
def mLo : ℕ → ℚ → ℚ → ℚ
  | 1, c, R => (1 + c - R) * (2 + c - R)
  | 2, c, R => 2 + c - R
  | _, _, _ => 1

/-- The relative bound of a cell, `2^-57`. -/
def gB : ℚ := 1 / 2 ^ 57

/-- A cell of `Γ(L + (C + z)/32)`, `|z| ≤ R`: its double-double head, the word of `C` (32 times its
center) and its level. -/
structure GCell where
  d : DCell
  c : ℕ
  L : ℕ

namespace GCell

/-- `P(z)·m((C + z)/32) - glit((C + z)/32)` as a polynomial in `z`. -/
def D (g : GCell) : List ℚ :=
  padd (pmul g.d.P (pscale (mP g.L (dq g.c / 32)) (1 / 32)))
    (psmul (-1) (pscale (pshift glit.p (dq g.c / 32)) (1 / 32)))
/-- The bound of `|D|` on `|z| ≤ R`, from two pieces. -/
def DB (g : GCell) : ℚ := pbnd g.D (-g.d.R) (2 * g.d.R / 2) 2
/-- The bound on `|P(z) - Γ(L + (C + z)/32)|`. -/
def Ea (g : GCell) : ℚ := (g.DB + glit.e) / mLo g.L (dq g.c / 32) (g.d.R / 32)
/-- The bound on `|s + l - Γ(L + (C + z)/32)|`. -/
def ET (g : GCell) : ℚ := g.d.E + g.Ea

def ok (g : GCell) : Bool :=
  g.d.ok && isFinW g.c && decide (1 ≤ g.L) && decide (g.L ≤ 3) &&
    decide (0 < mLo g.L (dq g.c / 32) (g.d.R / 32)) && decide (|dq g.c| ≤ 16) &&
    decide (g.ET ≤ gB / 2) && decide (g.d.L ≤ 1 / 2 ^ 6) && decide (pabs g.d.P g.d.R ≤ 4)

end GCell

/-- `Γ ≥ 1/2` from `1/2` on. -/
theorem gamma_ge_half' {y : ℝ} (hy : 1 / 2 ≤ y) : 1 / 2 ≤ Real.Gamma y := by
  rcases le_or_gt 1 y with h | h
  · exact gamma_ge_half h
  · have h1 := gamma_ge_half (y := y + 1) (by linarith only [hy])
    rw [Real.Gamma_add_one (by linarith only [hy])] at h1
    have hG : 0 < Real.Gamma y := Real.Gamma_pos_of_pos (by linarith only [hy])
    have : y * Real.Gamma y ≤ Real.Gamma y := by
      have := mul_le_mul_of_nonneg_right h.le hG.le; linarith only [this]
    linarith only [h1, this]

private theorem gamma_shift3 (L : ℕ) (hL1 : 1 ≤ L) (hL3 : L ≤ 3) (c : ℚ) {s : ℝ} (hs : 0 < L + c + s) :
    Real.Gamma (3 + (c + s)) = pv (mP L c) s * Real.Gamma (L + c + s) := by
  interval_cases L
  · push_cast at hs; simp only [mP, pv_pmul, pv_cons, pv_nil]; push_cast
    rw [show (3 : ℝ) + (c + s) = (2 + c + s) + 1 by ring, Real.Gamma_add_one (by linarith only [hs]),
      show (2 : ℝ) + c + s = (1 + c + s) + 1 by ring, Real.Gamma_add_one (by linarith only [hs])]
    ring
  · push_cast at hs; simp only [mP, pv_cons, pv_nil]; push_cast
    rw [show (3 : ℝ) + (c + s) = (2 + c + s) + 1 by ring, Real.Gamma_add_one (by linarith only [hs])]
    ring
  · simp only [mP, pv_cons, pv_nil]; push_cast; ring_nf

private theorem mLo_le (L : ℕ) (hL1 : 1 ≤ L) (hL3 : L ≤ 3) {c R : ℚ} (h0 : 0 < mLo L c R)
    (hc : |c| ≤ 1 / 2) (hR2 : R ≤ 1 / 2) {s : ℝ} (hs : |s| ≤ R) : (mLo L c R : ℝ) ≤ pv (mP L c) s := by
  have hs1 := neg_abs_le s
  have hs2 := le_abs_self s
  interval_cases L
  · simp only [mLo] at h0 ⊢; simp only [mP, pv_pmul, pv_cons, pv_nil]; push_cast
    have hc1 := (abs_le.1 hc).1
    have h2pos : (0 : ℚ) < 2 + c - R := by linarith only [hc1, hR2]
    have hpos : (0 : ℚ) < 1 + c - R := by
      by_contra hn; push Not at hn
      nlinarith [h0, h2pos, hn]
    have hp1 : (0 : ℝ) < 1 + c - R := by exact_mod_cast hpos
    have a1 : (1 + c - R : ℝ) ≤ 1 + c + s := by linarith only [hs, hs1]
    have a2 : (2 + c - R : ℝ) ≤ 2 + c + s := by linarith only [hs, hs1]
    have := mul_le_mul a1 a2 (by linarith only [hp1]) (by linarith only [hp1, a1])
    linarith only [this]
  · simp only [mLo, mP, pv_cons, pv_nil]; push_cast; linarith only [hs, hs1]
  · simp only [mLo, mP, pv_cons, pv_nil]; push_cast; norm_num

/-- **A cell of `Γ(L + ·)`**: `s + l` within `2^-57·Γ(L + (C + z)/32)` of it, for `|z| ≤ R` and
`|C + z| ≤ 16`, with `|l| ≤ 2^-6`, `1/2 ≤ Γ(L + (C + z)/32)` and `|s| ≤ 5`. -/
theorem GCell.ok_spec {g : GCell} (hok : g.ok = true) (m : Mode) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ g.d.R) (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|)
    (hcz : |(dq g.c : ℝ) + val z| ≤ 16) :
    Fin64 (g.d.eval m z).1 ∧ Fin64 (g.d.eval m z).2 ∧
      |val (g.d.eval m z).1 + val (g.d.eval m z).2 - Real.Gamma (g.L + (dq g.c + val z) / 32)| ≤
        gB * Real.Gamma (g.L + (dq g.c + val z) / 32) ∧
      |val (g.d.eval m z).2| ≤ 1 / 2 ^ 6 ∧ 1 / 2 ≤ Real.Gamma (g.L + (dq g.c + val z) / 32) ∧
      |val (g.d.eval m z).1| ≤ 5 := by
  simp only [GCell.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, hcw⟩, hL1⟩, hL3⟩, hm0⟩, hc⟩, hET⟩, hLL⟩, hPb⟩ := hok
  obtain ⟨fs, fl, hsl, hl⟩ := DCell.ok_spec hd m fz hz hz0
  set s := (g.d.eval m z).1
  set l := (g.d.eval m z).2
  set c : ℚ := dq g.c / 32 with hcd
  have hR2 : g.d.R ≤ 1 / 2 := by
    simp only [DCell.ok, Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
  have hzc : ((dq g.c : ℚ) + val z) / 32 = (c : ℝ) + val z / 32 := by rw [hcd]; push_cast; ring
  rw [hzc, ← add_assoc]
  have hcz' : |(c : ℝ) + val z / 32| ≤ 1 / 2 := by
    rw [← hzc, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]; linarith only [hcz]
  have hz32 : |val z / 32| ≤ ((g.d.R / 32 : ℚ) : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; push_cast
    linarith only [hz]
  have hc' : |c| ≤ 1 / 2 := by
    rw [hcd, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 32)]; linarith only [hc]
  -- Γ on the cell
  have hy : (1 / 2 : ℝ) ≤ g.L + c + val z / 32 := by
    have h1 : (1 : ℝ) ≤ g.L := by exact_mod_cast hL1
    have := (abs_le.1 hcz').1; linarith only [this, h1]
  have hG := gamma_ge_half' hy
  have hsh := gamma_shift3 g.L hL1 hL3 c (s := val z / 32) (by linarith only [hy])
  have htm := Mathri.Tgamma.F32.Cert.G.tm (c + val z / 32) (by push_cast; exact hcz')
  simp only at htm
  rw [hsh, ← pv_pshift glit.p c (val z / 32)] at htm
  have hD : |pv g.D (val z)| ≤ g.DB := by
    have h1 := neg_abs_le (val z)
    have h2 := le_abs_self (val z)
    have hR0 : (0 : ℚ) ≤ g.d.R := by exact_mod_cast (abs_nonneg _).trans hz
    have := abs_pv_le_pbnd g.D (w := 2 * g.d.R / 2) (by linarith only [hR0]) 2 (-g.d.R) (s := val z)
      (by push_cast; linarith only [hz, h1]) (by push_cast; linarith only [hz, h2])
    unfold GCell.DB; exact this
  have e32 : ((1 / 32 : ℚ) : ℝ) * val z = val z / 32 := by push_cast; ring
  have eD : pv g.D (val z) = pv g.d.P (val z) * pv (mP g.L c) (val z / 32) -
      pv (pshift glit.p c) (val z / 32) := by
    unfold GCell.D; rw [pv_padd, pv_pmul, pv_psmul, pv_pscale, pv_pscale, e32]; push_cast; ring
  have hm := mLo_le g.L hL1 hL3 hm0 hc' (by linarith only [hR2]) hz32
  have hm0' : (0 : ℝ) < mLo g.L c (g.d.R / 32) := by exact_mod_cast hm0
  -- |P - Γ| ≤ Ea
  have hPG : |pv g.d.P (val z) - Real.Gamma (g.L + c + val z / 32)| ≤ g.Ea := by
    have h1 : |pv (mP g.L c) (val z / 32) * (pv g.d.P (val z) - Real.Gamma (g.L + c + val z / 32))| ≤
        g.DB + glit.e := by
      have e1 : pv (mP g.L c) (val z / 32) * (pv g.d.P (val z) - Real.Gamma (g.L + c + val z / 32)) =
          pv g.D (val z) + (pv (pshift glit.p c) (val z / 32) -
            pv (mP g.L c) (val z / 32) * Real.Gamma (g.L + c + val z / 32)) := by rw [eD]; ring
      rw [e1]
      have := abs_add_le (pv g.D (val z)) (pv (pshift glit.p c) (val z / 32) -
        pv (mP g.L c) (val z / 32) * Real.Gamma (g.L + c + val z / 32))
      rw [abs_sub_comm] at htm
      linarith only [this, hD, htm]
    rw [abs_mul, abs_of_pos (hm0'.trans_le hm)] at h1
    unfold GCell.Ea; push_cast
    rw [le_div_iff₀ hm0']
    have := mul_le_mul_of_nonneg_right hm (abs_nonneg (pv g.d.P (val z) -
      Real.Gamma (g.L + c + val z / 32)))
    linarith only [this, h1]
  have hT : |val s + val l - Real.Gamma (g.L + c + val z / 32)| ≤ g.ET := by
    unfold GCell.ET; push_cast
    have := abs_sub_le (val s + val l) (pv g.d.P (val z)) (Real.Gamma (g.L + c + val z / 32))
    linarith only [this, hsl, hPG]
  have hET' := qcast hET
  have hLL' := qcast hLL
  have hPb' := qcast hPb
  have hB : (gB : ℝ) = 1 / 2 ^ 57 := by unfold gB; push_cast; ring
  push_cast at hET' hLL' hPb'
  rw [hB] at hET' ⊢
  refine ⟨fs, fl, ?_, hl.trans hLL', hG, ?_⟩
  · have := mul_le_mul_of_nonneg_left hG (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 57)
    linarith only [hT, hET', this]
  · have hPv := abs_pv_le hz g.d.P
    have a1 := abs_sub_abs_le_abs_sub (val s + val l) (pv g.d.P (val z))
    have a2 := abs_add_le (val s + val l) (-val l)
    rw [add_neg_cancel_right, abs_neg] at a2
    have hE : (g.d.E : ℝ) ≤ 1 / 2 ^ 58 := by
      have h1 : (0 : ℝ) ≤ g.Ea := (abs_nonneg _).trans hPG
      unfold GCell.ET at hET'; push_cast at hET'; linarith only [hET', h1]
    linarith only [hsl, a1, a2, hPv, hPb', hE, hl, hLL']

/-- A list passes a check if its chunks of `k` do. -/
theorem all_of_chunks {α : Type} (p : α → Bool) (k : ℕ) :
    ∀ (n : ℕ) (l : List α), l.length ≤ k * n → (∀ j < n, ((l.drop (k * j)).take k).all p = true) →
      l.all p = true
  | 0, l, hl, _ => by
    have : l = [] := List.length_eq_zero_iff.1 (by simpa using hl)
    subst this; rfl
  | n + 1, l, hl, h => by
    rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), all_of_chunks p k n (l.drop k) ?_ fun j hj => ?_⟩
    · simp only [List.length_drop]; rw [Nat.mul_succ] at hl; omega
    · have := h (j + 1) (by omega)
      rwa [List.drop_drop, show k + k * j = k * (j + 1) by ring]

end Mathri.Tgamma
